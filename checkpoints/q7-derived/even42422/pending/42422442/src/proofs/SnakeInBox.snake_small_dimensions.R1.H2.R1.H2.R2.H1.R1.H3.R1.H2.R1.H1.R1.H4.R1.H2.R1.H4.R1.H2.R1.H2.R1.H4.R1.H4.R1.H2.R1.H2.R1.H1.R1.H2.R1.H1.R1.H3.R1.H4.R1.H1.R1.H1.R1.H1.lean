import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s21836 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 105565330604086) (lf 1106053) (lf 1106053)) (node (lf 1071961176664260774) (lf 130854232637496) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 101553901350691461298487368) (lf 7986913337)) (node (node (lf 13624500363) (lf 9298113868637915480104) (lf 13624500363) (lf 13624500363)) (lf 1515577) (lf 1810525) (lf 3178821)) (node (node (lf 963870385950048390) (lf 9298113888429124780108) (lf 963870385950048390) (lf 963870385950048390)) (lf 1548461) (lf 7986798631) (lf 13087473688)) (node (node (lf 8486285992611741450374) (lf 130851414065166) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 114912455614661) (lf 7449731119) (lf 8264925054926368129048))) (node (node (node (lf 4630814725) (lf 138551351017536) (lf 4630814725) (lf 4630814725)) (node (lf 31339638464533) (lf 1998964) (lf 31339638464533) (lf 31339638464533)) (lf 16309182611) (lf 16980484285)) (node (node (lf 11678113926) (lf 7379562416274619760686) (lf 11678113926) (lf 11678113926)) (lf 3825639449) (lf 2072797) (lf 3424597)) (node (node (lf 84122707067016) (lf 6789140484234552836104) (lf 84122707067016) (lf 84122707067016)) (lf 12953559225) (lf 7584161833) (lf 13691805772)) (node (node (lf 128104447402149) (lf 82473304375316) (lf 128104447402149) (lf 128104447402149)) (lf 7181295691) (lf 1657386792527921232) (lf 8265096191712208519192))) (node (node (node (lf 10134560903) (lf 15033172046) (lf 10134560903) (lf 10134560903)) (node (lf 6936804533563976614036) (lf 114361557975096) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1761367) (lf 3416479)) (node (node (lf 14161207443) (lf 9298023803242437673012) (lf 14161207443) (lf 14161207443)) (lf 864792845495992488) (lf 1990885) (lf 3178861)) (node (node (lf 319523) (lf 7231952413996934955016) (lf 319523) (lf 319523)) (lf 112713432342661) (lf 15906726059) (lf 864790095440904244)) (node (node (lf 11611234443) (lf 134150485868566) (lf 11611234443) (lf 11611234443)) (lf 121509793800333) (lf 16309182643) (lf 98967589650476))) (node (node (node (lf 110511187370119) (lf 9297933724652820332584) (lf 110511187370119) (lf 110511187370119)) (node (lf 105015777091751) (lf 134153707094086) (lf 105015777091751) (lf 105015777091751)) (lf 1108007568553853078) (lf 3522861)) (node (node (lf 14295670933) (lf 9298059838636526469184) (lf 14295670933) (lf 14295670933)) (lf 1564843) (lf 7852564549) (lf 3219847)) (node (node (lf 8412526037914533249156) (lf 114358605185036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 963880284776317062) (lf 139104396091597) (lf 105563317338136)) (node (node (lf 846771849111306380) (lf 101166210285606) (lf 846771849111306380) (lf 846771849111306380)) (lf 62127843434573) (lf 1103514964915290292) (lf 11677581358)))) (node (node (node (node (lf 1597573) (lf 116560447045686) (lf 1597573) (lf 1597573)) (node (lf 8781505959233624260750) (lf 114362497499206) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 132506252353737) (lf 1693418338862825528)) (node (node (lf 11610988683) (lf 7084360466799689891884) (lf 11610988683) (lf 11610988683)) (lf 3825655861) (lf 6241820749) (lf 3408201)) (node (node (lf 31337759301653) (lf 8855401042256591503444) (lf 31337759301653) (lf 31337759301653)) (lf 4362592311) (lf 15638257863) (lf 13087604776)) (node (node (lf 31338833174565) (lf 9076626824669780443150) (lf 31338833174565) (lf 31338833174565)) (lf 114912455614601) (lf 1080995317913796782) (lf 7084369463003828371480))) (node (node (node (lf 13221568645) (lf 117661166649416) (lf 13221568645) (lf 13221568645)) (node (lf 93091568025198314593222676) (lf 134155988795496) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 12544200348022960848916) (lf 210014640521278)) (node (node (lf 122889) (lf 900815588220796974) (lf 122889) (lf 122889)) (lf 3825541145) (lf 794719) (lf 3490135)) (node (node (lf 101165338624136) (lf 6789149491433807593480) (lf 101165338624136) (lf 101165338624136)) (lf 1614019) (lf 132506789404841) (lf 14362894422)) (node (node (lf 101716168319113) (lf 90170020102166) (lf 101716168319113) (lf 101716168319113)) (lf 1053954476615417994) (lf 132507192074449) (lf 98967321215016))) (node (node (node (lf 11208351879) (lf 123159530176596) (lf 11208351879) (lf 11208351879)) (node (lf 9002857884217955877012) (lf 129754720993336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 12618104419007622332438) (lf 3383707)) (node (node (lf 46732801155093) (lf 963869282075787316) (lf 46732801155093) (lf 46732801155093)) (lf 864792845361676440) (lf 1990887) (lf 3457393)) (node (node (lf 1466531) (lf 9076626821371245559816) (lf 1466531) (lf 1466531)) (lf 7822338331541218279556) (lf 1941613) (lf 1135012670153392192)) (node (node (lf 15771984011) (lf 8560036937906308562980) (lf 15771984011) (lf 15771984011)) (lf 8707800064226900869260) (lf 8389566517) (lf 112161729380396))) (node (node (node (lf 110512261111941) (lf 7822230227550390878248) (lf 110512261111941) (lf 110512261111941)) (node (lf 135802102669479) (lf 130855843250256) (lf 135802102669479) (lf 135802102669479)) (lf 761931) (lf 3375413)) (node (node (lf 47832447000599) (lf 963875879145553984) (lf 47832447000599) (lf 47832447000599)) (lf 4362575917) (lf 16443580645) (lf 3441021)) (node (node (lf 88859811084653856798556166) (lf 130851279847436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1646665) (lf 139104127590573) (lf 116558433779736)) (node (node (lf 1062952877763625100) (lf 127554489745446) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 5436465225) (lf 974935) (lf 131953073193006)))) (node (node (node (node (lf 1597575) (lf 138550679928886) (lf 1597575) (lf 1597575)) (node (lf 12148170899) (lf 127557308317776) (lf 12148170899) (lf 12148170899)) (lf 131956429430984) (lf 2072701)) (node (node (lf 13758734477) (lf 7379517379178834346028) (lf 13758734477) (lf 13758734477)) (lf 31339772715033) (lf 15101305037) (lf 3457357)) (node (node (lf 1677893641) (lf 6789068426640514777096) (lf 1677893641) (lf 1677893641)) (lf 516143) (lf 16040911015) (lf 13087653934)) (node (node (lf 57728185999399) (lf 127552879132686) (lf 57728185999399) (lf 57728185999399)) (lf 128107132035209) (lf 131407344877742) (lf 864774696573861912))) (node (node (node (lf 11074183301) (lf 13690847308) (lf 11074183301) (lf 11074183301)) (node (lf 134702322573461) (lf 135255768875116) (lf 134702322573461) (lf 134702322573461)) (lf 117112149942421) (lf 16980517057)) (node (node (lf 5435924489) (lf 8265105211006091182126) (lf 5435924489) (lf 5435924489)) (lf 106115288719529) (lf 1843297) (lf 3408225)) (node (node (lf 14765162636) (lf 108860778528776) (lf 14765162636) (lf 14765162636)) (lf 1613893) (lf 128108474212521) (lf 16107724912)) (node (node (lf 1044936279962468516) (lf 135249997512726) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 100344237589254090412032012) (lf 16175145169) (lf 112161460944936))) (node (node (node (lf 13356032135) (lf 131955757547606) (lf 13356032135) (lf 13356032135)) (node (lf 65424767508519) (lf 108864805060676) (lf 65424767508519) (lf 65424767508519)) (lf 135804116164759) (lf 3309861)) (node (node (lf 12147925139) (lf 9298167918430513791028) (lf 12147925139) (lf 12147925139)) (lf 516147) (lf 1925315) (lf 3252619)) (node (node (lf 88255274414891845003001860) (lf 127552476479496) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 1630279) (lf 68726792233005) (lf 1135019269370642508)) (node (node (lf 11068316684945203691532) (lf 127554355527716) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 61028331806791) (lf 139104664576181) (lf 123156845821996))) (node (node (node (lf 900812293645844612) (lf 7896026211044618059816) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 135802505322663) (lf 9076897076931306881104) (lf 135802505322663) (lf 135802505322663)) (lf 1558297154291384394) (lf 3359031)) (node (node (lf 118207768879239) (lf 8265105220901695832128) (lf 118207768879239) (lf 118207768879239)) (lf 8389107757) (lf 15906676933) (lf 3359103)) (node (node (lf 127005338443943) (lf 108861046964236) (lf 127005338443943) (lf 127005338443943)) (lf 57729796874311) (lf 8855504637150434525356) (lf 138548666662936)) (node (node (lf 11142328850567594852390) (lf 9076626837863919976486) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 5436448841) (lf 135805995245751) (lf 109963242962996)))) (node (node (node (node (lf 1335443) (lf 116561118134336) (lf 1335443) (lf 1335443)) (node (lf 16308920467) (lf 135253889826896) (lf 16308920467) (lf 16308920467)) (lf 16309199059) (lf 1711436585126035516)) (node (node (lf 95667109314694) (lf 900814488709169196) (lf 95667109314694) (lf 95667109314694)) (lf 35737953542169) (lf 16980353237) (lf 3539279)) (node (node (lf 101715094462613) (lf 8707538817509052563464) (lf 101715094462613) (lf 101715094462613)) (lf 105565935550638) (lf 1908841) (lf 12886237248)) (node (node (lf 57727112224777) (lf 9076842997451894620174) (lf 57727112224777) (lf 57727112224777)) (lf 1044945627757707400) (lf 62129856913489) (lf 8855355973274968883224))) (node (node (node (lf 2617368583) (lf 131955086458956) (lf 2617368583) (lf 2617368583)) (node (lf 134702591025317) (lf 7674728341350577111096) (lf 134702591025317) (lf 134702591025317)) (lf 990909030104334484) (lf 16913400000)) (node (node (lf 10134659219) (lf 8264961099116549947444) (lf 10134659219) (lf 10134659219)) (lf 106115288703129) (lf 123709958095056) (lf 3514795)) (node (node (lf 532505) (lf 129751499767816) (lf 532505) (lf 532505)) (lf 97926681115941660810297348) (lf 1049465172316979368) (lf 878301994438541356)) (node (node (lf 1044936279962452104) (lf 108861718052886) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 112713566560397) (lf 16443662547) (lf 123156577386536))) (node (node (node (lf 2751668233) (lf 138554572243056) (lf 2751668233) (lf 2751668233)) (node (lf 93696104730989123407855638) (lf 114362497499206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1108007568553951430) (lf 3391789)) (node (node (lf 14295441557) (lf 9298059833138968330294) (lf 14295441557) (lf 14295441557)) (lf 1564861) (lf 8929278100447367282850) (lf 3449251)) (node (node (lf 125906229502117) (lf 9076842994153359736840) (lf 125906229502117) (lf 125906229502117)) (lf 118210990497927) (lf 139104127639725) (lf 94568200896536)) (node (node (lf 11068532865973856010252) (lf 101166076067876) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 100949364644900102929465358) (lf 139104664330421) (lf 100067235512366))) (node (node (node (lf 11476770955) (lf 8855337967672552390696) (lf 11476770955) (lf 11476770955)) (node (lf 9076653869361651925142) (lf 135255903092846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1827027) (lf 3375425)) (node (node (lf 819738705199775878) (lf 1135017065582280776) (lf 819738705199775878) (lf 819738705199775878)) (lf 16980123837) (lf 15369543845) (lf 3473791)) (node (node (lf 127005875364007) (lf 101164599672846) (lf 127005875364007) (lf 127005875364007)) (lf 44535120437257) (lf 1957999) (lf 8264898033328603856920)) (node (node (lf 131403384971431) (lf 114361557975096) (lf 131403384971431) (lf 131403384971431)) (lf 62128917192777) (lf 135805928128694) (lf 117659824472116))))) (node (node (node (node (node (lf 1138821) (lf 109963377180726) (lf 1138821) (lf 1138821)) (node (lf 1071952929991475342) (lf 134152767569976) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 123709085556937) (lf 7986815033)) (node (node (lf 909820592747806859) (lf 8855401018067335692328) (lf 909820592747806859) (lf 909820592747806859)) (lf 35737953558581) (lf 6510321749) (lf 3227973)) (node (node (lf 1253401) (lf 8265105227498765598796) (lf 1253401) (lf 1253401)) (lf 16980091053) (lf 6912794663) (lf 810737553325326360)) (node (node (lf 8486322021408760414342) (lf 134149948997646) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 128106595147973) (lf 132507192090799) (lf 6715425574329711493144))) (node (node (node (lf 9463472261) (lf 112163608428616) (lf 9463472261) (lf 9463472261)) (node (lf 64325255864357) (lf 2015350) (lf 64325255864357) (lf 64325255864357)) (lf 8929188018558074372242) (lf 1139544861982818492)) (node (node (lf 1006739465) (lf 864786791201767470) (lf 1006739465) (lf 1006739465)) (lf 35737953443865) (lf 1826911) (lf 3490133)) (node (node (lf 101165338640532) (lf 90169080578056) (lf 101165338640532) (lf 101165338640532)) (lf 106115624304824) (lf 7047028777) (lf 1597518)) (node (node (lf 101716168335497) (lf 1212436) (lf 101716168335497) (lf 101716168335497)) (lf 15772262603) (lf 132507192107241) (lf 9298167903037351002136))) (node (node (node (lf 11208302727) (lf 16107044942) (lf 11208302727) (lf 11208302727)) (node (lf 9002857885867424759972) (lf 8560226100085774745656) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 65426780905495) (lf 3449251)) (node (node (lf 14161436819) (lf 8855337974269622157364) (lf 14161436819) (lf 14161436819)) (lf 864792845495992472) (lf 1876163) (lf 3375473)) (node (node (lf 1351843) (lf 7674674271766769500168) (lf 1351843) (lf 1351843)) (lf 125908377215173) (lf 16040943819) (lf 954870335466537012)) (node (node (lf 15772000427) (lf 135249997512726) (lf 15772000427) (lf 15772000427)) (lf 130305886822541) (lf 1108019665060905138) (lf 100067101294636))) (node (node (node (lf 110512261111943) (lf 6715425583125804515368) (lf 110512261111943) (lf 110512261111943)) (node (lf 105015777091735) (lf 135253218738246) (lf 105015777091735) (lf 105015777091735)) (lf 9076798001593970114710) (lf 3359023)) (node (node (lf 117110136283269) (lf 918839882334961728) (lf 117110136283269) (lf 117110136283269)) (lf 1466539) (lf 7852564517) (lf 3375485)) (node (node (lf 8412526040113556504708) (lf 1146892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1035937878814244998) (lf 139104396091565) (lf 109961363914776)) (node (node (lf 1062952877763674276) (lf 108862791794726) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 5436465229) (lf 9298262528114529304756) (lf 116559910174766)))) (node (node (node (node (lf 1138823) (lf 117659958689846) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 1622086) (lf 1466419) (lf 1466419)) (lf 123159329734856) (lf 206716105818168)) (node (node (lf 13758472331) (lf 7379508371979579588652) (lf 13758472331) (lf 13758472331)) (lf 35737953558569) (lf 8389369941) (lf 3375437)) (node (node (lf 1677910025) (lf 9298167936022699835476) (lf 1677910025) (lf 1677910025)) (lf 532543) (lf 15638257831) (lf 11544059948)) (node (node (lf 22542605918217) (lf 108861181181966) (lf 22542605918217) (lf 22542605918217)) (lf 128106595147913) (lf 1080995317913796782) (lf 8264961083723387158552))) (node (node (node (lf 10000375941) (lf 123158724870216) (lf 10000375941) (lf 10000375941)) (node (lf 101716973740197) (lf 135255500439656) (lf 101716973740197) (lf 101716973740197)) (lf 12544308438262509879316) (lf 210014103650366)) (node (node (lf 5435940873) (lf 9298059828740921819182) (lf 5435940873) (lf 5435940873)) (lf 106115288719541) (lf 778327) (lf 3359067)) (node (node (lf 12684796045) (lf 8560036922513145774088) (lf 12684796045) (lf 12684796045)) (lf 1630403) (lf 128108608430249) (lf 15033720928)) (node (node (lf 128105521160357) (lf 91269531746326) (lf 128105521160357) (lf 128105521160357)) (lf 1679437) (lf 16175194321) (lf 100066832859176))) (node (node (node (lf 13355835527) (lf 131955623329876) (lf 13355835527) (lf 13355835527)) (node (lf 9002857885867424645268) (lf 130854232637496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 12618104422856248573974) (lf 3375377)) (node (node (lf 10268876947) (lf 7896161325630509187124) (lf 10268876947) (lf 10268876947)) (lf 516157) (lf 1892547) (lf 3482023)) (node (node (lf 1351717) (lf 107761266884616) (lf 1351717) (lf 1351717)) (lf 8412634141899923931268) (lf 68727060930637) (lf 1080973872671359048)) (node (node (lf 8633859947400709554314) (lf 101166076067876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 8707854109071898132620) (lf 7852433461) (lf 11543363628))) (node (node (node (lf 110512261243017) (lf 8264952085320225423400) (lf 110512261243017) (lf 110512261243017)) (node (lf 135802102669463) (lf 134154378182736) (lf 135802102669463) (lf 135802102669463)) (lf 778323) (lf 3391797)) (node (node (lf 100615582834835) (lf 1008911876090347584) (lf 100615582834835) (lf 100615582834835)) (lf 8389140541) (lf 15638241477) (lf 3473789)) (node (node (lf 88859811120682653817520134) (lf 135249326424076) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 44535120453701) (lf 139104127393965) (lf 117657945423896)) (node (node (lf 1433647) (lf 134151559610406) (lf 1433647) (lf 1433647)) (lf 6510223439) (lf 974903) (lf 138550143057966)))) (node (node (node (node (lf 1204363) (lf 109964048269376) (lf 1204363) (lf 1204363)) (node (lf 16308936883) (lf 129756331606096) (lf 16308936883) (lf 16308936883)) (lf 1080987069898653896) (lf 1711436585663037532)) (node (node (lf 918828891447050372) (lf 7379562415175108132908) (lf 918828891447050372) (lf 918828891447050372)) (lf 3825655849) (lf 16980386013) (lf 3490125)) (node (node (lf 31337759285257) (lf 81372987424776) (lf 31337759285257) (lf 31337759285257)) (lf 12953575607) (lf 16577781959) (lf 12080930868)) (node (node (lf 57727112241161) (lf 130851414065166) (lf 57727112241161) (lf 57727112241161)) (lf 1044949476249747652) (lf 1974385) (lf 8265006119719660945432))) (node (node (node (lf 13221666949) (lf 116561923440716) (lf 13221666949) (lf 13221666949)) (node (lf 103916265447589) (lf 134156391448686) (lf 103916265447589) (lf 103916265447589)) (lf 134704470319253) (lf 16980385985)) (node (node (lf 663565) (lf 8855401021365870575662) (lf 663565) (lf 663565)) (lf 106115288719513) (lf 1585320401457348688) (lf 3440993)) (node (node (lf 14765490324) (lf 114358336749576) (lf 14765490324) (lf 14765490324)) (lf 46734412161093) (lf 132506789159081) (lf 16912769148)) (node (node (lf 1044928033423917192) (lf 101165136543766) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 100344827939109294114947084) (lf 1085498367919587536) (lf 11274928168))) (node (node (node (lf 7305658333200028598407) (lf 138552827412566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 65424767508503) (lf 114362363281476) (lf 65424767508503) (lf 65424767508503)) (lf 135804653068487) (lf 3162407)) (node (node (lf 14295408787) (lf 8265006136212335362102) (lf 14295408787) (lf 14295408787)) (lf 516139) (lf 1925283) (lf 3375481)) (node (node (lf 99517413531813) (lf 130851011411976) (lf 99517413531813) (lf 99517413531813)) (lf 47834058006599) (lf 110016824868412175078228012) (lf 138551552344142)) (node (node (lf 11068532865973856059428) (lf 129753378816036) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 44535523106831) (lf 134706483601589) (lf 131952938975276))) (node (node (node (lf 900812294652502150) (lf 8855256902879259574312) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 135801968320663) (lf 134155988795496) (lf 135801968320663) (lf 135801968320663)) (lf 1827037) (lf 3424567)) (node (node (lf 118209782161559) (lf 9298167925027583557696) (lf 118209782161559) (lf 118209782161559)) (lf 12953559221) (lf 15906676901) (lf 3383707)) (node (node (lf 100616656707719) (lf 82472901722126) (lf 100616656707719) (lf 100616656707719)) (lf 44535120453641) (lf 9298240007368015970476) (lf 6641584554839210524696)) (node (node (lf 11142328850567594852366) (lf 108862791794726) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 62128917192781) (lf 135805189939383) (lf 112162266251316)))) (node (node (node (node (lf 7158066364012550996100) (lf 117660629778496) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8929043885775664726162) (lf 1900648) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 14295916691) (lf 16980549869)) (node (node (lf 9597698182) (lf 8855337969871575646252) (lf 9597698182) (lf 9597698182)) (lf 4362543157) (lf 1810645) (lf 3244369)) (node (node (lf 101715094462601) (lf 9076473698983914684424) (lf 101715094462601) (lf 101715094462601)) (lf 1581121) (lf 7584161895) (lf 13087801408)) (node (node (lf 57728185999369) (lf 8781713106670514438158) (lf 57728185999369) (lf 57728185999369)) (lf 1044949476249747592) (lf 62129722695761) (lf 963853888912998424))) (node (node (node (lf 2617434119) (lf 138552156323916) (lf 2617434119) (lf 2617434119)) (node (lf 134702591025301) (lf 107764488110136) (lf 134702591025301) (lf 134702591025301)) (lf 1098999269653364884) (lf 16913268928)) (node (node (lf 12013707411) (lf 7379562419573154644020) (lf 12013707411) (lf 12013707411)) (lf 101716973658265) (lf 106994141370981130044981282) (lf 3162467)) (node (node (lf 794649) (lf 130851011411976) (lf 794649) (lf 794649)) (lf 97926681115943859833552900) (lf 1080992019110232232) (lf 864785697394393132)) (node (node (lf 1400875) (lf 114359276273686) (lf 1400875) (lf 1400875)) (lf 130306155323589) (lf 16443662515) (lf 131952670539816))) (node (node (node (lf 4899151881) (lf 7379472340983537303592) (lf 4899151881) (lf 4899151881)) (node (lf 101717107957927) (lf 127556637229126) (lf 101717107957927) (lf 101717107957927)) (lf 999917328870719638) (lf 3440941)) (node (node (lf 117110136316053) (lf 918834384776822838) (lf 117110136316053) (lf 117110136316053)) (lf 1548467) (lf 1876069) (lf 3506553)) (node (node (lf 6641602578041397330052) (lf 78074720927756) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 127007083520135) (lf 130307900154029) (lf 95667712540696)) (node (node (lf 95119232770189) (lf 8560118002699601379364) (lf 95119232770189) (lf 95119232770189)) (lf 100949364644900102929432590) (lf 1135041812513980628) (lf 105564793733166))) (node (node (node (lf 13624254603) (lf 9298059825442386935848) (lf 13624254603) (lf 13624254603)) (node (lf 9076626847213796245654) (lf 135256305746036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1827019) (lf 3408193)) (node (node (lf 963853893275631750) (lf 9298239987019668127816) (lf 963853893275631750) (lf 963853893275631750)) (lf 12685058221) (lf 1892455) (lf 3506559)) (node (node (lf 127005338427527) (lf 114358739402766) (lf 127005338427527) (lf 127005338427527)) (lf 57729259970569) (lf 7584211023) (lf 7379472332187444281368)) (node (node (lf 105015105872015) (lf 1507384) (lf 105015105872015) (lf 105015105872015)) (lf 6510223433) (lf 135805122822326) (lf 123157382692916))))) (node (node (node (node (node (lf 1204357) (lf 112162400469046) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260750) (lf 135252279214136) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 132505178579145) (lf 7852597305)) (node (node (lf 1155085) (lf 9298239969427482083368) (lf 1155085) (lf 1155085)) (lf 31339772813353) (lf 6510321741) (lf 3293509)) (node (node (lf 1677910037) (lf 1008923970718318670) (lf 1677910037) (lf 1677910037)) (lf 2072765) (lf 16040927463) (lf 864780748853870616)) (node (node (lf 8486322024707295297670) (lf 135249460641806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 110514274869385) (lf 132507192058031) (lf 7084360455804573614104))) (node (node (node (lf 10000343173) (lf 13422411848) (lf 10000343173) (lf 10000343173)) (node (lf 93091568025198314593337380) (lf 129757942218856) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 64327135043605) (lf 210014640652382)) (node (node (lf 122893) (lf 7896071250339426730030) (lf 122893) (lf 122893)) (lf 4362543145) (lf 6510338135) (lf 3359063)) (node (node (lf 828746454143238280) (lf 8560027915313891016712) (lf 828746454143238280) (lf 828746454143238280)) (lf 565315) (lf 108807456308923179341512744) (lf 14228414548)) (node (node (lf 128105521160359) (lf 108861583835156) (lf 128105521160359) (lf 128105521160359)) (lf 13758980235) (lf 16175194349) (lf 94569274638376))) (node (node (node (lf 13355786375) (lf 16912449614) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424759956) (lf 9002947957855609290808) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 12618104422856248672326) (lf 3482023)) (node (node (lf 945853788350218387) (lf 9298059832039456702516) (lf 945853788350218387) (lf 945853788350218387)) (lf 833265998702641304) (lf 1876131) (lf 3408241)) (node (node (lf 1368227) (lf 101164197019656) (lf 1368227) (lf 1368227)) (lf 125908377247941) (lf 15772246187) (lf 1080962877555081268)) (node (node (lf 11745452171) (lf 91270471270436) (lf 11745452171) (lf 11745452171)) (lf 8707854109071898132676) (lf 2007157) (lf 105564659515436))) (node (node (node (lf 92919001325701) (lf 7084360464600666636328) (lf 92919001325701) (lf 92919001325701)) (node (lf 135802505339063) (lf 8781713137456840015942) (lf 135802505339063) (lf 135802505339063)) (lf 778333) (lf 3457327)) (node (node (lf 7822230218758660702340) (lf 7896125303430559924288) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 104466222563498) (lf 6778560549) (lf 3391869)) (node (node (lf 1368103) (lf 127552744914956) (lf 1368103) (lf 1368103)) (lf 8486466154191170060422) (lf 132507057627309) (lf 112160387203096)) (node (node (lf 1062944631225090188) (lf 114360350015526) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 53331750412361) (lf 1135041811574325428) (lf 117659421818926)))) (node (node (node (node (lf 1204359) (lf 123157516910646) (lf 1204359) (lf 1204359)) (node (lf 3691421747) (lf 127556637229126) (lf 3691421747) (lf 3691421747)) (lf 131955422757064) (lf 206716105719864)) (node (node (lf 11610988677) (lf 8264952087519248678956) (lf 11610988677) (lf 11610988677)) (lf 35737953558553) (lf 8389369933) (lf 3391821)) (node (node (lf 3825410071) (lf 76974940848136) (lf 3825410071) (lf 3825410071)) (lf 4228309039) (lf 16577847527) (lf 13087637548)) (node (node (lf 57727112241189) (lf 114358739402766) (lf 57727112241189) (lf 57727112241189)) (lf 114912455598217) (lf 131957436268718) (lf 9297978751853001097240))) (node (node (node (lf 11074117765) (lf 131954818023496) (lf 11074117765) (lf 11074117765)) (node (lf 101716973740181) (lf 130857722298476) (lf 101716973740181) (lf 101716973740181)) (lf 12544308434414017740820) (lf 1720439936224313406)) (node (node (lf 663567) (lf 963865983540903982) (lf 663567) (lf 663567)) (lf 101717107974313) (lf 778319) (lf 3318163)) (node (node (lf 14832279693) (lf 101164197019656) (lf 14832279693) (lf 14832279693)) (lf 1663171) (lf 132506789388489) (lf 15033983072)) (node (node (lf 128105521160329) (lf 101165136543766) (lf 128105521160329) (lf 128105521160329)) (lf 59928551710789) (lf 16175177961) (lf 105564391079976))) (node (node (node (lf 11208417415) (lf 138552693194836) (lf 11208417415) (lf 11208417415)) (node (lf 1499191) (lf 134152767569976) (lf 1499191) (lf 1499191)) (lf 135804116164807) (lf 3178789)) (node (node (lf 99516071190675) (lf 8265096207105371308084) (lf 99516071190675) (lf 99516071190675)) (lf 499763) (lf 1892515) (lf 3506545)) (node (node (lf 29140078370853) (lf 108860778528776) (lf 29140078370853) (lf 29140078370853)) (lf 8412670170696942895236) (lf 68727060930605) (lf 1135017068199903304)) (node (node (lf 1417261) (lf 114360215797796) (lf 1417261) (lf 1417261)) (lf 8707854107422429315212) (lf 68727329169461) (lf 116559775957036))) (node (node (node (lf 756688309476966532) (lf 9297969753449839362088) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 135801968418983) (lf 135253889826896) (lf 135801968418983) (lf 135801968418983)) (lf 778315) (lf 3424565)) (node (node (lf 118207768879251) (lf 1080969471202017344) (lf 118207768879251) (lf 118207768879251)) (lf 4094074925) (lf 15638241445) (lf 3506557)) (node (node (lf 100617059377319) (lf 9002839847275296391180) (lf 100617059377319) (lf 100617059377319)) (lf 57729259987013) (lf 9298240007368016167116) (lf 123155503644696)) (node (node (lf 61026049810471) (lf 135251071254566) (lf 61026049810471) (lf 61026049810471)) (lf 7583965263) (lf 7986667575) (lf 100067638165556)))) (node (node (node (node (lf 1335435) (lf 112163071557696) (lf 1335435) (lf 1335435)) (node (lf 12282388627) (lf 130855843250256) (lf 12282388627) (lf 12282388627)) (lf 5839167571) (lf 1711436585663037500)) (node (node (lf 1171471) (lf 7896071249239915102252) (lf 1171471) (lf 1171471)) (lf 3825655833) (lf 1843421) (lf 3359055)) (node (node (lf 3825410057) (lf 6789077433839769534472) (lf 3825410057) (lf 3825410057)) (lf 12953575599) (lf 16577781927) (lf 12215148598)) (node (node (lf 31338833158153) (lf 134149948997646) (lf 31338833158153) (lf 31338833158153)) (lf 936859236700815496) (lf 62129856946281) (lf 8855337958876459368472))) (node (node (node (lf 13221798021) (lf 117661435084876) (lf 13221798021) (lf 13221798021)) (node (lf 103916265447573) (lf 135255903092846) (lf 103916265447573) (lf 103916265447573)) (lf 134704470204565) (lf 16175079617)) (node (node (lf 663561) (lf 7084369478396991160372) (lf 663561) (lf 663561)) (lf 101717107875993) (lf 15101321425) (lf 3473761)) (node (node (lf 14765490316) (lf 1114120) (lf 14765490316) (lf 14765490316)) (lf 97926681115943860034904130) (lf 1080992019110461640) (lf 16913031292)) (node (node (lf 8560118005452542083208) (lf 9076626829067826954262) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 114912724082885) (lf 1990771) (lf 116559507521576))) (node (node (node (lf 1122313) (lf 131956428636256) (lf 1122313) (lf 1122313)) (node (lf 65424633159703) (lf 127556503011396) (lf 65424633159703) (lf 65424633159703)) (lf 122609976533143) (lf 3211559)) (node (node (lf 10268876933) (lf 900819986267308086) (lf 10268876933) (lf 10268876933)) (lf 417835) (lf 1990851) (lf 3408249)) (node (node (lf 95119098552453) (lf 134149546344456) (lf 95119098552453) (lf 95119098552453)) (lf 98531217821732469624815622) (lf 132507057873101) (lf 1135023667417153620)) (node (node (lf 11068532857727317475340) (lf 130852890460196) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 61028331806735) (lf 139104664461525) (lf 138550008840236))) (node (node (node (lf 900812294652502148) (lf 8265006128515753967656) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7010591510958326464662) (lf 135255500439656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1810643) (lf 3359035)) (node (node (lf 118209782145171) (lf 954873077803106376) (lf 118209782145171) (lf 118209782145171)) (lf 12953559213) (lf 16443547845) (lf 3408255)) (node (node (lf 127005875314855) (lf 90169483231246) (lf 127005875314855) (lf 127005875314855)) (lf 57729259986953) (lf 9298226494919463764140) (lf 6715371531134182948888)) (node (node (lf 11142328850567594819598) (lf 107764488110136) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 6510223437) (lf 135805928259798) (lf 12080234548)))) (node (node (node (node (lf 2483101701) (lf 123158187999296) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 1933420) (lf 1482805) (lf 1482805)) (lf 16309215443) (lf 16980549821)) (node (node (lf 95667109314694) (lf 8265105209906579554348) (lf 95667109314694) (lf 95667109314694)) (lf 31339638497305) (lf 16980353229) (lf 3375445)) (node (node (lf 101715094446217) (lf 6125057697579801018376) (lf 101715094446217) (lf 101715094446217)) (lf 1441187619047702584) (lf 7584161893) (lf 13423108168)) (node (node (lf 101716168335525) (lf 9003083042754686468110) (lf 101716168335525) (lf 101716168335525)) (lf 1044949476249731208) (lf 1657386792662171728) (lf 1008889885857792024))) (node (node (node (lf 4765048839) (lf 14227767374) (lf 4765048839) (lf 4765048839)) (node (lf 134702859460757) (lf 8560172056890246201400) (lf 134702859460757) (lf 134702859460757)) (lf 1098995421161226388) (lf 16107962560)) (node (node (lf 14161191059) (lf 7822284277342989189172) (lf 14161191059) (lf 14161191059)) (lf 106115288604825) (lf 1892581) (lf 3178857)) (node (node (lf 794689) (lf 134149546344456) (lf 794689) (lf 794689)) (lf 117111747322053) (lf 1080992018976014504) (lf 810743601377476654)) (node (node (lf 3154485291) (lf 127553416003606) (lf 3154485291) (lf 3154485291)) (lf 114912724033677) (lf 16577880275) (lf 138549740404776))) (node (node (node (lf 4899282953) (lf 7527046293573482151976) (lf 4899282953) (lf 4899282953)) (node (lf 101717107957911) (lf 129755660517446) (lf 101717107957911) (lf 101717107957911)) (lf 1108007568553951382) (lf 3457325)) (node (node (lf 12147925125) (lf 8265105215404137693238) (lf 12147925125) (lf 12147925125)) (lf 1548459) (lf 7047258181) (lf 3539321)) (node (node (lf 8412526040113757855906) (lf 90169349013516) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 127008023044231) (lf 132507057823949) (lf 98966247473176)) (node (node (lf 130303739125901) (lf 107763145932836) (lf 130303739125901) (lf 130303739125901)) (lf 1712209) (lf 1135041812513980596) (lf 109962840309806))) (node (node (node (lf 11476787339) (lf 9298077839840896450600) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651826838) (lf 9003074085033454960744) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1728715) (lf 3522881)) (node (node (lf 963870386017198226) (lf 1080976068271784012) (lf 963870386017198226) (lf 963870386017198226)) (lf 1548469) (lf 7047274535) (lf 3539327)) (node (node (lf 6715398561535624495238) (lf 1163278) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 57729796874249) (lf 7584210991) (lf 8264916047727113371672)) (node (node (lf 131403384938639) (lf 127555697705016) (lf 131403384938639) (lf 131403384938639)) (lf 7583965257) (lf 1112522164304265398) (lf 131953475846196))))) (node (node (node (node (node (lf 1335429) (lf 12214452278) (lf 1335429) (lf 1335429)) (node (lf 1071961176664227982) (lf 1605700) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 132506252353741) (lf 206716105818216)) (node (node (lf 5167751181) (lf 7379481350381815316524) (lf 5167751181) (lf 5167751181)) (lf 31339772813337) (lf 8389402717) (lf 3162439)) (node (node (lf 13745439023113) (lf 1080981565829988430) (lf 13745439023113) (lf 13745439023113)) (lf 1564735) (lf 16577798375) (lf 11275624488)) (node (node (lf 1384489) (lf 101164599672846) (lf 1384489) (lf 1384489)) (lf 128107132035271) (lf 131957436268774) (lf 8264952076524132401176))) (node (node (node (lf 11074084997) (lf 116561655005256) (lf 11074084997) (lf 11074084997)) (node (lf 93091568025198314593337364) (lf 130857453863016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 12544308438262509879364) (lf 210014640652350)) (node (node (lf 5435940877) (lf 8855301942174068244526) (lf 5435940877) (lf 5435940877)) (lf 4362543129) (lf 6510338127) (lf 3424599)) (node (node (lf 101165338640520) (lf 91268592222216) (lf 101165338640520) (lf 101165338640520)) (lf 581699) (lf 132506789404873) (lf 14228676692)) (node (node (lf 128104447402121) (lf 114359142055956) (lf 128104447402121) (lf 128104447402121)) (lf 15772246155) (lf 16175194345) (lf 95668786282536))) (node (node (node (lf 10134610055) (lf 117661971955796) (lf 10134610055) (lf 10134610055)) (node (lf 9002839869819446395028) (lf 127555697705016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 12618104422856248672278) (lf 3547567)) (node (node (lf 1220629) (lf 918833285265195060) (lf 1220629) (lf 1220629)) (lf 864792845495894168) (lf 1925351) (lf 3441009)) (node (node (lf 1400995) (lf 8560117987306438590472) (lf 1400995) (lf 1400995)) (lf 8412670172896167502018) (lf 1071986469458493610) (lf 1135014320561684532)) (node (node (lf 15772016811) (lf 6789149506826970382372) (lf 15772016811) (lf 15772016811)) (lf 8117504253868195217548) (lf 8389566549) (lf 109962706092076))) (node (node (node (lf 110511187370117) (lf 7379508369780556333096) (lf 110511187370117) (lf 110511187370117)) (node (lf 101717107859607) (lf 127557308317776) (lf 101717107859607) (lf 101717107859607)) (lf 761939) (lf 3522863)) (node (node (lf 1237015) (lf 8265060184905422045248) (lf 1237015) (lf 1237015)) (lf 4362575925) (lf 15906709733) (lf 3416479)) (node (node (lf 30239724216359) (lf 129751768203276) (lf 30239724216359) (lf 30239724216359)) (lf 1035945575395639430) (lf 139104127590605) (lf 10201186328)) (node (node (lf 1062952877763674252) (lf 1359910) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 62127843434569) (lf 2023543) (lf 123156980039726)))) (node (node (node (node (lf 1335431) (lf 131953610063926) (lf 1335431) (lf 1335431)) (node (lf 12282405043) (lf 1704016) (lf 12282405043) (lf 12282405043)) (lf 131956429430988) (lf 206715971502136)) (node (node (lf 13758472325) (lf 9297969755648862617644) (lf 13758472325) (lf 13758472325)) (lf 4362543159) (lf 15101305045) (lf 3440973)) (node (node (lf 31337759301641) (lf 78074452492296) (lf 31337759301641) (lf 31337759301641)) (lf 516151) (lf 16040911047) (lf 11678277678)) (node (node (lf 31338833174537) (lf 8781587005880947834894) (lf 31338833174537) (lf 31338833174537)) (lf 128106595131529) (lf 131957436235950) (lf 7379562404179991855128))) (node (node (node (lf 13221601413) (lf 138551887888456) (lf 13221601413) (lf 13221601413)) (node (lf 99517816152213) (lf 134156257230956) (lf 99517816152213) (lf 99517816152213)) (lf 12544308438262509764628) (lf 16980517089)) (node (node (lf 106505) (lf 1008901980485697582) (lf 106505) (lf 106505)) (lf 101717107974297) (lf 15101321431) (lf 3375457)) (node (node (lf 12617678988) (lf 107761266884616) (lf 12617678988) (lf 12617678988)) (lf 1728707) (lf 132506789388457) (lf 16107462768)) (node (node (lf 828755251310133384) (lf 1228822) (lf 828755251310133384) (lf 828755251310133384)) (lf 59928820162629) (lf 16175177937) (lf 109962437656616))) (node (node (node (lf 13355901063) (lf 123159664394326) (lf 13355901063) (lf 13355901063)) (node (lf 31339772698647) (lf 135252279214136) (lf 31339772698647) (lf 31339772698647)) (lf 118211661586583) (lf 3195173)) (node (node (lf 117108257235091) (lf 8855401024664405458996) (lf 117108257235091) (lf 117108257235091)) (lf 499755) (lf 1990891) (lf 3539313)) (node (node (lf 88255274378863047984037892) (lf 114358336749576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8412670172895966150788) (lf 62129722466349) (lf 1135017065582231619)) (node (node (lf 59926403915789) (lf 1343524) (lf 59926403915789) (lf 59926403915789)) (lf 8707854109071898083468) (lf 139104664576213) (lf 117659287601196))) (node (node (node (lf 900803497552822404) (lf 7084369471799921393704) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 135801968418967) (lf 8781713142954398154832) (lf 135801968418967) (lf 135801968418967)) (lf 680011) (lf 3522869)) (node (node (lf 100615582834823) (lf 9298113881832055013440) (lf 100615582834823) (lf 100615582834823)) (lf 8389107765) (lf 16443613413) (lf 3539325)) (node (node (lf 96218610196615) (lf 107761535320076) (lf 96218610196615) (lf 96218610196615)) (lf 40136939708425) (lf 9298240007368016167084) (lf 131951596797976)) (node (node (lf 61026049777679) (lf 8560118003799113007142) (lf 61026049777679) (lf 61026049777679)) (lf 53331750395977) (lf 7986667575) (lf 105565196386356)))) (node (node (node (node (lf 1597579) (lf 12885540928) (lf 1597579) (lf 1597579)) (node (lf 16308953267) (lf 134154378182736) (lf 16308953267) (lf 16308953267)) (lf 14430150867) (lf 1711436585662906428)) (node (node (lf 5301985295) (lf 8265006130714777223212) (lf 5301985295) (lf 5301985295)) (lf 35737953542185) (lf 14832804045) (lf 3457359)) (node (node (lf 84122774184073) (lf 82472499068936) (lf 84122774184073) (lf 84122774184073)) (lf 12819292335) (lf 15503777959) (lf 13087719478)) (node (node (lf 57728185999397) (lf 135249460641806) (lf 57728185999397) (lf 57728185999397)) (lf 8560226109437932765320) (lf 62129856946257) (lf 918817892102406168))) (node (node (node (lf 2617319431) (lf 123158993305676) (lf 2617319431) (lf 2617319431)) (node (lf 101716973625493) (lf 135256305746036) (lf 101716973625493) (lf 101716973625493)) (lf 1098999269653364932) (lf 16913400032)) (node (node (lf 1225023080049508360) (lf 7527091336166825705524) (lf 1225023080049508360) (lf 1225023080049508360)) (lf 106115288703145) (lf 15101305041) (lf 3490145)) (node (node (lf 120958896734348) (lf 127552476479496) (lf 120958896734348) (lf 120958896734348)) (lf 97926681079912863791333380) (lf 1080992019110461608) (lf 878301994170105896)) (node (node (lf 1044936279962468488) (lf 107762206408726) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 114912724082829) (lf 16577896691) (lf 117659019165736))) (node (node (node (lf 4899020805) (lf 138553498501216) (lf 4899020805) (lf 4899020805)) (node (lf 93696104730989123407855654) (lf 135253084520516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 135804116066455) (lf 3375405)) (node (node (lf 12147957909) (lf 8855337975369133785142) (lf 12147957909) (lf 12147957909)) (lf 1414164371881738282) (lf 1990819) (lf 3424633)) (node (node (lf 125905692598437) (lf 135249057988616) (lf 125905692598437) (lf 125905692598437)) (lf 127008023060679) (lf 132507057873069) (lf 92369177608216)) (node (node (lf 11068532865973856059404) (lf 134151425392676) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 100948774286038799349235726) (lf 139104664461493) (lf 98967723868206))) (node (node (node (lf 9597722763) (lf 900812289685913640) (lf 9597722763) (lf 9597722763)) (node (lf 9076653869361651925158) (lf 134156257230956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810635) (lf 3522875)) (node (node (lf 118209782145159) (lf 1080973869248528456) (lf 118209782145159) (lf 118209782145159)) (lf 1581245) (lf 16443547813) (lf 3441023)) (node (node (lf 100617059360903) (lf 91268994875406) (lf 100617059360903) (lf 100617059360903)) (lf 57729796874309) (lf 9298240007367613317292) (lf 7084306412609045069848)) (node (node (lf 96218744414351) (lf 108863999754296) (lf 96218744414351) (lf 96218744414351)) (lf 7583965261) (lf 135805928259766) (lf 116560312827956)))) (node (node (node (node (lf 4630683653) (lf 131954281152576) (lf 4630683653) (lf 4630683653)) (node (lf 31339638579237) (lf 1949806) (lf 31339638579237) (lf 31339638579237)) (lf 14430134419) (lf 16980484317)) (node (node (lf 11678113930) (lf 8855401020266358947884) (lf 11678113930) (lf 11678113930)) (lf 3825639465) (lf 1810637) (lf 3391829)) (node (node (lf 828746454143238280) (lf 90169080578056) (lf 828746454143238280) (lf 828746454143238280)) (lf 12953575609) (lf 7584161865) (lf 13423370312)) (node (node (lf 92919941079177) (lf 6789077440436839301140) (lf 92919941079177) (lf 92919941079177)) (lf 5302231115) (lf 1657386792662138960) (lf 1080947480969461784))) (node (node (node (lf 9597689991) (lf 14362001486) (lf 9597689991) (lf 9597689991)) (node (lf 134702322458773) (lf 108863999754296) (lf 134702322458773) (lf 134702322458773)) (lf 1098999269653250196) (lf 3187075)) (node (node (lf 12013723795) (lf 8265006135112823734324) (lf 12013723795) (lf 12013723795)) (lf 7084382990303170461848) (lf 1925349) (lf 3211625)) (node (node (lf 303139) (lf 135249057988616) (lf 303139) (lf 303139)) (lf 125907840344261) (lf 16040960235) (lf 878301994975412276)) (node (node (lf 11745468587) (lf 130851950936086) (lf 11745468587) (lf 11745468587)) (lf 130306155323533) (lf 16577880243) (lf 95669054717996))) (node (node (node (lf 92919001325703) (lf 8855211866882985787432) (lf 92919001325703) (lf 92919001325703)) (node (lf 135802102669491) (lf 130855172161606) (lf 135802102669491) (lf 135802102669491)) (lf 1108003719927611542) (lf 3506477)) (node (node (lf 14295408773) (lf 8855401025763917086774) (lf 14295408773) (lf 14295408773)) (lf 1564851) (lf 7047258149) (lf 3187075)) (node (node (lf 8412490009117514285188) (lf 101164465455116) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1035945575462789314) (lf 132507057823917) (lf 100065759117336)) (node (node (lf 130303739076749) (lf 108862657576996) (lf 130303739076749) (lf 130303739076749)) (lf 53331750412365) (lf 1135041812513849524) (lf 112161863598126))) (node (node (node (lf 13624270987) (lf 963862685006020648) (lf 13624270987) (lf 13624270987)) (lf 9076653868811560468630) (lf 122060556353738) (lf 3547567)) (node (node (lf 963870386017198214) (lf 1135019264605536332) (lf 963870386017198214) (lf 963870386017198214)) (lf 16980091061) (lf 7449927719) (lf 10939990040)) (node (node (lf 8486322024707362447522) (lf 127552879132686) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 12101532530700077006856) (lf 62129856700463) (lf 783709903281045528)) (node (node (lf 855780147877691534) (lf 129754720993336) (lf 855780147877691534) (lf 855780147877691534)) (lf 7584096337) (lf 7986913385) (lf 138550545711156))))))
set_option maxRecDepth 524288 in
private def p21836 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2bee2f4862495f30bc42a8861880eb12342a58a9880e701d4000807295ef00cc1a44ad98026003404d4ac38a860ea2543c07b076e024a540ca910d5d29f64fd8603144523e6275834691eb051413381a503052366274853691af085c17248d5841e09da462c9971322180c4c348c3882e11fa370c1bf03c11ab627c803506951a1635686848c9f1b8432748ab85061dca454c5091131228605d82e4913701fc04d436186560d8244cc32b06c5224628785170401222e0a2888a90f30cac43c488b8306142c28b8398910f004c07c469791161a5a43dc53f0b0d21e628b836290ef14540c14185828a0612433c0b901f11e5620184b88f1f1254542477b86021b0234ac6950de61aba3a7c0df01a6006a3a6c1bf04091b0624d8a808d77125c21c46a98a260d9e19583668d4f0cac28b83668d4b051428b81848d0f124420183c68cdf1bcc34a46658b6e176a323c6470cdd194e28b81828c931bcc35246458c8a1a5a31fc6e70cb116d654a86b08aa71a9437986e28a3b1ae4354451b8c861a9a25dc49f07b70bdc09a43a185ea2b421aac49f150d0cd62508354864f06fc56141f5880e100c1ee8335105a12440fa863301420c9c2be8a1e864f22ac45483270af611a4543888683eb18e405083ab03ea20921aac305026907d619381f506160c444504327812e1f720fac57b095a18ac37886490d8616742cf851d0a36148437c86450d2e199430883db07b20e843ee832703ea07cc0a0803d037a154c360863f0ca61a1c35d816b06aa12ec12685eb088216d42fc8a788e9717241778616866b1e3c203840309222b643198335150e0bdc56a832305022bdc17b81330a7621e43a580d7046e286c4e78075033224d23a5c8790502226c17b874b1186056c46b814d05661e5403a8059123d0cd62488403080e1e3c56c8633066a0bcc1918adb151a0aac29d8a8707ba04cc56a81350476038403a83bf0ef61d3447c887711ea153429085c714f91d362bd88670e9e21ea320c2f706450cd619a84910806101c3c78ad90c660bdc19182b1056614ec54383dd15aa04d403a83bf0ef61d342a68a250a4219023a6c74d118a21ec0ad885b8a4205344e8477b90b61dec2908059126d219e2a68469015224e219acad905ee1e3c56c833505020c8a19ac3350922100c203878f15b218cc1ee8a87026a0efc19182bd0a7619042908867144a153447c874f8e9e2362433c89911221d3e2f58aee8c8321dc43d885b10ce15ec2e482ef0a9a190430a43358922100c56c86330f1e07ac1918335030e0b1219ac3dd026a0ef43f883350bd6200a19aca87066a235444888d90af62b842a686e58dca167219ac133018e2a1c106833511f222642e482ef0a9a089c30a86818cda1b643744335841a0c3c1d58ae115ce1bc437b851b0a3a192432186d30ce6096412b803b028205a4329863f0d02182c2e485cb0e9e0cd45034af7951a0ac446b48fb8b7211fa47bc50d0b0d235e47b88fb1186235c25681330b920bbc18785eb041a031c314822715eb1bc4379866895e706fc1004af18a0e14d229ec4bd0bed14ee29d84bd0a792bbe2908ae695db1324267858695d712f425f8586953f12b454f4ae98a1a17da573c57b15c22b962cf86e58de21bcc36146c98c8a1b22320c6e50c821b142cf85210f5d2b8e54886e295c312b42bd862495bf0bd41914add857a0c8a56dc2b915152b6620384030922204c4168a87027220943e38aaf095a15ec18582e9053623843154ad784fe0b8c1044ad5811e04d2569c14702920b92568c1bf03cd2b3e1d2847e959b0b741004acb860615ac3114ac98a42167a563c04701352b16324867104b12ac6558831c9587054c17d81e0958319ec335c6e70cd52afe196832f08fd2af61068226957710542154ab9882a111a54bca970b412ade2a681d6956b083c559c1bf05f60b92558ca950cf511a6178854d0b3a1b0c36286490c821a54372861908ca11a2557c7630fe22ab617e80d702652aae09a813105fa0392554c2b5024d2a9e06d8128951f13a429a46df89ea0d322c7c64d0b1b1b7c32940a18b1a131c2c7409f813e002c050478f8922100c20383dd151e0c1c16c878f062e204c41687dd104a04e42bf84ad0ec618ac543813301ae1bc43e387f10c920ba414d867906391e3e20184070f1e20b2470c6fd063a19f6323867c8f1f100c3c788028ccf191c333478f8806101c1ee8a8f060e1e3c409828f063a19e432486f1104a15ec4704aa18afa23862f58626917715ec25685eb0c491e3e24884030f1d222e36586f88f1f0b6409a8133077e222c17482ed05e222ec47080d70c461e3c11d8893852a27ea445ca87112604e4173888a951f1244319831f062a2a845474aa58c5607cc37c8aa38d961992550c82f05e22a1c3e34a8f860e0b8416c882d0fba209441780970afe12b431586f10df22a3c32486450a92153432586c30cca1f1c2cf81f503ce14642908165010a1ebc05b8055036d2a7e2bd862a91172a1c099877b01ae222a331c6f30cc52a7605c801a9537105c21d4a998b3a186454bc6c5152b1b9c3724a93807e026a548c6f30de12a3e37886f90c92191437186970c3211a623483d8951b0adc545c2f306452a2617d81e2950f0244542c30102692a0e26784bf060a12840998a810c46035c2f04a8181b204ca53fc3a30789) (ReplayFast.packedGroup 6 0xe8c2a34bf3841e09e25f8c1870a752fbe1c3824a97db010c0364221803e088409f403b8076093c0b54beb89ee05825f4c20f062e09e25f3c47308b92f9617d8ad097c7036c54d4be181da03125efc4ed02bd2f7618a8a8c97b7123c21c8bd988f212e25b2c44f16c92ec62828bb097af060c0c08161156a057a5eac4f902c12f4e014838d00e12f4627c815e979f009c0ad4b85808a2e12379c0d705fa0f3e24f813287930f2423b83ce83fb07f4379454185660c8a0eec2e5039707742a081ca979b083c1204bcb8a2a06025e4c1c709b1187630e85de978f10d41a74bc5898e15b20e5c07903952f0e5758b068b47141427385a30a6d2f0624f8bb2977f139c29b4bbd8a1e0d9a5ddc49b08712ee616c827e976f13ac1a54bb5835a01ca5d9c2f702652ec62d38534975f141c5b14ab7956e272a5d6c49f02612eae21c847d078d1a6e23d84b88d071a6c3414ba9886a09f25d3c04506c11b6602286d897470e940414ad7862e2b5a5b0c4f106952d262d3853a961f0c543204aff95d62bfa57dcaed17251b9e37389cc95ab12540984ab793a206444e246f38a2206021b2c51706c91b9e05689748db314241b246d185e22d22210c00508411b2e1788ab68d730ca45d146b7807a2d8219dc5ff161d0c962558afa82a3127c56a413f827e05420b4c325067505060a081688d571ae435b46a38d721a8a349c6b90d251a4636586908cdb1b64336468d8dce1a32238c6f308e119c637986708d371b4434d44718d5611c25d2c50f06bd092e195824a968f050c5a34b0d828a2c32561c32d15852bde1948af695bf0c5456f48f9865223e20e5c147039506060a2818082ff05140bf43a9865a0ea20b1c14302c505860a1816082bb050c0ae415f8286057a0bec14502f90d261948348869f0ca41a7436586560d9210dc1490435108e197842282b7050c0ad434b86520d2a1a3c329068d09ce026827291eb013447a46a580a21a92356c3290d592b2e24e8aca97470ef41a54ba185c60b8413b4b9f882e11620f4c23105c907960f282dd03d12e761c28898973701141b34b998a1e22625cbc53f0ad92dd62788b74956b0c5c55a46758086068c33a4b9584b60b925c9c50d0be921de0368003013909ce0a2827310ed2e460a282690a2a05fa2bbc49f0aed19d60a28674971f1ac434fc6e70d3d1a9e02886a6971b05040f7816886730c9419c416b828205aa5c5c2ff05c92d9e2778b6696db012c1b346758a2a2db2229c5150be91136229844c86c70cac022836285af1bcc33a82d696df14245b74b8985f609225b0c24f16c12e1e2db85f6970b0cac284838b06c5194e0a28652887f0094036443d887a11d421f4b8381ca126c1ed434d86520d325c0c49b02612dfe283853696fb0bdc0974b7b85c607fa5bcc2dd03fd2dde189827505b60c8a5bac329005e2dd211ac235045a0b92280c1410a012dd61e1834a96df13ac5b7444d889a11fa5b9c0f3024d2dc630d863884db09b413882e4830705140c14b178a120e0c27585388a03140458b4b6f870614d25b6c26903052dae2d185050b152da62d1887a96cf16dc30d85da96cb115423f4b638b6e17d25b0c1410a0605aa47ac50b11e92d7e23d83c488c3133c2c8445f88be11e4230487980a221e236fc41708b909f619486de84f709ec16f827c96bb008c50a4b5782822d5a5adc005000203e25acc00101f52d5e27e803b02d50d7e195835e8497012c1b1424784960b6c1234b55891e2d4e25784b88ca701443294b5181b22d3e24d843a911f100c2f24889911e23041788888911f0bac17382e9111d03fe011806d0016024a07ec0ff001a03f25a6c143005a056a142c29d050a0a5c3c4496985520a943c2496592ca25842cc89688bcb123c25c45df8bca13042ef45778026022c55545738aee12fc2b94b4b880612441e74b49891a021c57c855103ae23be375865d8d9619723cfc5c90b9623ba3ccc13101722aaa33fc67f0f3e0f8c3cc467f87ee0fb43cb46618cfe19825a3c4f902c511a61f68468968b16dc2ee4b418b6e13d42ee4963871a018c5a089629687124c31c4b419636283c056897c967f099412f82e496772cec3b74b3d8dfe04e438c4b3b8272207a59cc31704e926464c88986966f02e407d4995897a12fc2c44991932218144ca4b338eb604ec3f3465996661962535ca6714d618145204b358b6e2ba258cc0b901c9258e50780b312c5029658c80a512f5026603b8098942b01dc04945fb914203922fcc5f9099217ea509ca13142a16545084b338dce1bd2598c0d3164d2cbe3b7813b10a92cb618a874c9657125425c46fd8602078a33bc6fd05ae19fc33b4b2984b21bdc339c6d90ce529c62f58a7088430ca42608421069e126c069843a964f126c0994b2596462c9409e8760964b1db4591c13b02722072590c26b08b52c7e18a8588814b02944b04b1d8832170a58dc07701352c6605680b312b529f653e8a1a8383051c0e0801a962f09440b54b15862a0c8a589ca7b0c0a293a588c20f05c92c3e3008a46961b068c288804303011bc637886f30d392c2e0df81fe96131ba4350c6d90d412c1e28285368daf1ba430586438c861b5a582c4870c250cde1928336829f04fc0a74b03808201ba4cfc0af016a2582088c111021604544cf4b0185de185257fc5050a692bf624b833d078d)) (q (ReplayFast.packedGroup 6 0xadc610889310051c7e0e7881318aa1ebc2c9853b0e3d20960e78813104a1274319882b02762abc41281cf102618cc415813b0ec6127417c84130f8e28ac15e8c369967120c2594c3786461504183831510061f7461b820d037a19da515c21d0c6220b417c87c70f5e14ec14f8521029a28ac4ed815d195b13dc279862294570acc4e8880302ba17ac26084bd0bee28aa412c1cf10462094415863310253156318882c904b209435881cf102612142548631105a0fcc2594c37895230da412c4130f8e19ec0e788130d1a18cc318882b105a12142a783f310491c7e2908a1a8e3b06f40eb467b810a0cd20e7c41318aa040c09e882b092a2abc14d81ce8cb70fb42a68cb085a3123457c41cf8f8e32cc17482d1039e196c411867b0e3e20ba33dc2e90a9a20b4203830b063a19e433d8a91152a311c3a5882708ca2d5465641cf996602140e7833515aa20bc06380d90452209c33686e9188d0b461688085066a1c72659c5c90b9620bc4138b01860a1b02168c49505a2031c09983050e3b20bc38e8b008cb7125432d882f060a04cc36080c7104e32cc2e582d09967153c317882c85a30ba4168465b891a1d2c2a8871c85a332cc33d831d05a60b440eb82270cda196a659c63f0cd632ca65ec6ab085e0ebc259482587660e7c4124cbb85a2089a65cc39f076532d62e3860a9967075c16a822699630c2c2bd8c53895a1b9238ec2e90dd21bac377866d0cba19f418e82d305a2075c0428c1b15aa0bf406387f10b92089a209c41318aa104c081871d027a20ac18083550ef61254411882702662abc24480c7196620bc2e682e7050232c46294cb385ce0a0438fc62f06161c7c41646478c8e1b72653c6a108551c7e18e86791522329a38eccb3105e0c0c2098cb5105a040c38f871d027a20ac3bd84951922209c557813305ce0a6c2e580c706160c7433c867b1522198c335822705aa082c106880301de32dc3ee857d03e2189c0b285e704f532de0bb8b38996b32d4659882e996b104c317813d105532ce081841305d604f4415830106aa1dec24a8823104e2abc099848d0b8e0a6c3a580c719631bbc63e867d05a20c722abc55f0aae1362657c30b190712ac6414cad8c5217a44144ca9861618a2653ca9f1049150618985408827204c1aa88230826120424a84a1093620bc4158827102612a46548cab0fe2314c37686ab194e12ca655cc211872200a653cca7105532a625486fb0d5612cc653c3df1049314e17785cd0c2d104e20987630276314c4154ca38a3a111a62bc6e50b3a11b462b86c498a70bd409a808506aa208c3198635105e20b4629848d1946184c3a585c70fe231144134ca387ee123417a86e30dd62a4434886c9076611b461c8803062631e43d78ca185620c8a209c35510460bd438f871d0ef6209c2448ca70fe232844178335094202340448133018e032c00d863310560fd42548631105a104c2e584b30d621a7c2158415105203c463b87af0a7614845334ca18e3a1c7c65387f106aa208c3bd882709120bbc2e686170dd2190c650835510461dec41384890e3a1c7c65387f10b9a0bbc30b86ed0d560bd465180c706460c4c401820d051231f2651c35510461dec413848905ea04cc24a882b07ea328a653c2f50572035c094812f0246008c044804100e2006c0a98211048132962548c38994712a42594ca185020acc4018c9f8bd6182a64ec4150bd210ac37886289937054c1204c998afa18aa64bc47b07953256278834c99272ac430b4c358916182c61a8616992312543c7813300560224065801a991f083463ec2ef18f9323627a834a991712540994c898bd618a462086088db71a8c36d4c8788360312642c18b13d1320e2f486289903078463fc4f302c131f6113866d18f71ba430b4c798a42168263bc2bd00be049a63aca970c2531ce06b824498e3054c638861b03c531c60a9824298df105c22d4c6d82ce095a635c39f07b131a6290860898cf012400d4c658afa1b92611c4c11845318e37686ab096531862f58c5f988630e262ec48b0e95316e11d85de98b3013c43346e58dca18aa62bc68d0765315609c876298a720b42a5882298a30c443ee4c4f8a260d7a626c5810c55312e37a8c49952a1d2a34bc62b0d2e0f62623c48b0b8e185a622c0e10265310e3058c418c861bda61fc495176530f62f7862898772a4461cc30f186f17ac314469988f210da0bfc50b02fd199e3338698986b190c374451d8a3a1bea619c51306c530c634986ec985f1ba4321860e985b0ea423f4c2b83c2070c2b64c29887610dc613c03316c1309627785dd1847133c2b64c2186262a2e1558a8a82b700c40ad4c1f82da07fa60ec49507b5306e24a81349833013c1b04c17862e2e541044c15822e2cda609c02702bd1b661c586d8825b04b423f4a9d954607ca281c047153905062818140971717842ed820f1715304605d821a83fb01240fe4c0f8cd2089a5fdc4f917f52fde0188bf6981b13b45834c0b8b76086a604c02b065210d400d808b069d301e27c803517ad301601884f7047e0582601c02f0691115622a8366980313e401a834e97ff01ec5614bfd899e12fc2f04bfb806a0d320edc1db05c92fe61c086b8975300cc5d446b9805e1ae25fbc1ab09da138e11b81608447088c271433789ca0cda5f7c50917dd138e271813e97eb) (q (ReplayFast.packedGroup 6 0x35a66b48193033227126b6c5270b651a5e25686969ad700fc02181fe996f03bc65b4aa1861a2a826b4c91f031a249a6b3c34f180200bc0f04d4b8a0e352c2fb4d658b5a06c248dc5ef01d2246a6b1c5e911b9358610782749abf0fdc1d94d5d85f60374046812e9ab701b44ad8025025d25ee548833692b7008c036490f921e256c058897a814f243c48680a7126535662ed82429aaf010407c4d55804601ba6a9c3fd1aa3147c2cf4d4f96b601040364d4d8622320a6a5c4c10a6d21de01f88769797010c5e54d498086060a50eca1f1436165450e41598abe05626a3c08d03c1341e24d8d069a8b0bac30b41ed83da189a2fec50d0bf931c617f8c70989b12b46264d4381e20d6422f4d4188ea11f41e64d2d829234b264bc473192d12062408aac8387070c1724d2b812234aa69fc129024601040384d3d882e2d420f6c2d503da095a61ac5c7186934161688c311a090b3e06e82ce830309e402681809a77176c1224d3981a2037400d4d37892e3422682c48d0aa2341269ac017013534ce147880c9a630cfc5cd4bc985c60b745e44d2f8426170a696c2110035339e0218ce69a57127c09b4d2981a2006a693cb9b000200a41b3839a9a4b080468e82049a4704cc68d813497932b4c5e482e49a430c244064d1f80960e6268ec0490305346e01580929a3304d4099802b1429345e10982e49a2b011c04e4d13805e0d3a688c5bd09b1343e1df840e97370e745cd83929a1b010c0be4d0b85aa07c2684c33d078908ae11582e49a0f038409b4ced893633b2682c0871a070f8c65c4d01883210da5fac1c317e933fe29985b299fb0fb42ce4cfb860202440f34cf9860202445684b1385fa2c4a54bc54b07ee2a5c38fc54b0e3d33de06b82fd026d33d617e813282b30bec0ac8cf3837e078a2c1c5830b0a1362632c31118c932261878c88981313d46044cbd890610aa2bbc0030aed326627a8cbc988b0c4464c420780be081a61ec417186d175e1ef85d6954b12b455241d3853e074a19bc30f187905060108336807b00f40a044558a1e115260ac04118292c4e24d8c44949b2c4c2ff86031499302e17b86c0846308c46054bc789ea2f1a5e8c03517a10d960288364968f00d45a34cf18d5a2dd40f04cef826a33240494ced826604d403b874e99d705cc01f81b281bf037c09b4ce982da2ce261ec4ab187932f61a3849f197932461808c9099cf00fc1014ce582e216145794ce385fa1b0260fc317183d319e100820500ee319a670c2eb188d302e05d8c0a978f00cc5e34cdf921e25fc0c9897699bb000444c44e5877e1032110c4e50441163e016858e99ab139c66a4cdb81e6048a66cc11700d9163e27981df02bd053e2c7814e99af008c0384cd58b5a14da5b5c53f16d52da62828b6899a7142c29b41a1834214da2bac4cf0ae91446288858699a3143c43d4ccf898e15d2666c50b0301332e28b8051180d15762aa855d09b1332619a802b1405331e20283410739331620b8438998707141024cc186520cb41e245d7890a32e22e8c5d10bae1362552c1bd012e2a9265fc4c9097a1782552c3110b022a9265ec4f517520d34167c08f026d076623e847b08b907560ec82cf03a932ae26484cb099a1784598801a994f05b41014c7382e609ea501c4a11405091e06b824698c71ba433682288d4712143518cbc98ab13dc0b14a2b894228aa103c2b502e606ba101c20705c2080a628c0d917011ebe17e87ae95f312146318af895bb06dc56e81ae987305b413d4c3781b210e25d0cba104012c9e078812695bb13b40b14abd8a9e0f846584aaf8bd22ae254ec495155928ae06b8a03860a04ca0e9c5c905e2153430a86e90dd619b432e81d2905f15e40b28315040120b60de86d0818b032c20f80c4904f0c5456e4825857a2c3a411c2f70a81204e65386e89007191c30747c793fe186c501422985da053414f82288f5f035c097466783e6199c1ec4763862a2b6a38fc48d0c311a062f5820d0cee18a2331c16f02ee0b12209c60b188218a20e7c08510490576279815c8193073c40980c9105a104c33187628827032441681cf10262a7434084130f8e1c7c41782f1039e204c243828109521ebc3f882f319562b6c37a82df152a185c2e28c728f5f0a043a58289053e1b8c40187af15220c4c2a082db05ba209c314862518a215e43ee4681819220b420987c70e3e20bc0e7881314561d8c31a882b0d0212a441186e3152230e4401882986261902413c5e70bd209e407988289047032441681cf1026104c3e3871f105e28ac31a882b090e0bc43a58af9188e208c4138497155d1a0624382f105720af415987f10f5e200c106814d0b921d2c3408224953b18d44154a2b839e204c064882d0cc718d409d882a8193104c3e3871f105e0bc40e788130a9a198c14080c90fe20aac15b88030f5e17ac2908a2b0c861832515c6f70dd230e4232861881930a042a682f10b92185437486eb0cda19740e987af057a0ac43b18803157a031c064882705ee2c9a449c3b308da12ca0e9c14d03a60b541124825818e04ba331c1cf1026209419183150cc520960e782f710251f760b682008cc7104c3e387dd037a1c7c417854d05e215f4628882508ca186454c86e3015a198c0f948258afa18ac37286f9015a2a7238fc1cf1026104c3e3882505da1fc42508aaf0e3e) (ReplayFast.packedGroup 6 0x390619182f90c6d38fe1c28ba699b3010466c4e3d8cde0f6271dcdb901c9138e01884e2980306443d54bfb897a17d20a0cbfb08063002053c141075e029a594c4f5165108be1178c109c27384c3dc4e39807e01ba71bc4af18dd274e0ca89d29c6b125c21b48618a9e21826a2c495026d2ca62478a9a8c27083459444718dae35121d6c5c7091a10542528cb30d5e1ac434f8a95084e184c1d684709c671b2435a4e3185060c72717c50906bd38b614d88e09b2b159c2ea86228cef06f433b8c44902731742e688129a5b01246664c37893630da16ac2b505a931361888c4c88ab013c22a4cab897a32aa633cd9518cd32762558c9c8d030c3c340424985fa34e469682489c57344c4e38e2992960ddc4a849ef85e2185a13cc2d904f1033606689ee9c4f24cc0c589e49c4b32944054e2389ea0d3a710c31905c938766d48134847f1284501823f1c3924861e189209c3f07242a3492f926e24bc1b689309c3b0bfc3114e1b802600140494e038286380a683c4a10c45174e17e8d068427084c2e94e1986f6294a70bcd390265344e6898a5506de296a701c14703c5344e1ba837b14a127be20f89ee99df128419a807719dd063e499818f13c9333e27484ed0485267e4cf8348990b0bfc6424be182761d5a4cfc2fd01ba00bc097490d9c06267c059890c963b273c4f3818b126915d626085749393050c4e449ef84222f824edc4bd199d174e2e98b1c81c7036c071806c939305140d749c794b2299c1ba894e924b13c41a3492189e2344a119c045004e01c2115c233045524763ba828f0eed064e4928921032606340cc891c924324940cd81911239064e4908193138d249649289c90312065448e49c993de062c4a3492593b627240c7892493d3385c4f089e90336249a70bce17126e06444964e178326063c4fe4e15899212f42ed4d598286052426b84c51ab1384e09e87ac9c2320b43e24901890e121424189009b0312c459249a393f624d408989a29a7709142db8d811a75041e4d78935020e268a470c30b11c2320a707c4d50986178232cc71d0cb23112223c4470e9505765e8815d169a0f22706cc4515c61c7a6f6c5c51bd9382e077817704f538265a6815b025d351e172825b03fd242e36085e091a3351c40648cd919a242c46848cd8b92233261ec49b1879381e24d81349c0b0ac415b821a9b3b011c07d4d479b3a1db20aac1551a8d09be04680d5025d02fe13780be9c07267c4994401807e100404d468380061a0a700c0030002026a6ffc02700d9344655f8d1108fd37f610d82e49bf706c40d7806b0a6902fe05f8d0b8b7e086a1ecc4ad012e0f62636c1670526342c636417d82fa3434026811e9be7127c06a8df285ab03ac16a4df98c7e1b2a620cc410c1937de078803f024d34ae1808d2a81bf126c180808d01bd18b6187862c919b171c4664def8a9a37ba6fac2e7044d37ce0478130911b0b9c174888c9be300bc50a4def8b92185267dc56519f50f662c083d888c313242304ded818e089a6f5c003002603926f4ca03199203926f3caeb172d379618182e49bc7055c0f24de189ea178229fc1e10a7e13cc2b64ddf8026003404e46bb8d762d0421d4ddd897e1772485c5cb1215234e2e0841f043522e646988b9117d234e14d828911a5089610682249bb705b46ecc31715e5375e1c4806e843308641724dd581422602650c313194118b6255862c83db08340f643d9873e0f8c1ec48af8af622ba6e9c54b18ad2ca60748b289ba3085413c41ed8bd607b26e7c2f90645373618a8ca09b97105421448b9851e22e26e4c5b7197e17da56bc16d15ad371e04a81fe85ab0854674421f85aa087c0e84b29861e17bc59483369b8b06fc56881e3005a13b40b04dc3833227f26e0c4e90a6e13242ee4d1d8a1634726dfc4bd0bb936f601a8bd49b7713a42ee4db9800a003403641e783ce078c0168bea9b6f0e2422d4d638bd6358a6dac30b153d144629f85109b670ba40eb4db19636012c01f83969b5f165c5004dad861e362a6d5c2050402012458d4da9801600040494da785fe176424c86229b4b17ac5734c2f85e214846178c469b47132429b4da190ce04ca6cfc2f3162930be2e38c2e888f119c22346758cea2a4e1008203038a2a4a6cec0e9109d366e04a82029b33105c475c33d0d75239e4758d0511cd365e02682029b2b051c0a282009b270bc42a686cb11de18526c8c2411b02057a6c7c03f163536360b882028c5b17bc3164b398cc21b3a0fbc1f71671362e2bd83ed18a5362620b8c3b892e0cf421b49619256080a487c6e3095a30ea461c49711851a0e000809c8803000c03640a78d061002051c0a7121e028c0558960859f127c17e82ce9b0f16dc29e85da9a532c4c17e849f0de605442bb8d2919e9328e25585ef066e10540748ca29b0b2a546234d7985a223bc6bc4d838bd630d26c0c24109ee0912333c311012e160425683e3073e199a6bfc68d0d3e0ec423784269afb0a5461a4d7b85e2311a6bcc0870aa207526bbc1b10372010c0c24561893a15843114d75808e03e20f6c30d152219c40f682d69ae706f40e84d71807e01b20a0c3af028107ce2be81f29adf125c1e2492b8a2a17da494c19713d12476494891d032e24aa6b4c46b0d3e10aa62bc3f7062215f462b4c858942280c11d862293a335a44e88c85126d)))) (q (q (ReplayFast.packedGroup 6 0x369234cc719027a1caa238c57b07c21b9212ac14902862e22120c14902860902129c48b0b8e11c2120c24101b63562128c5e5091e1a62121c4af08b907ce1ca81ad072507be25089c082cf135c64d8313099a17dc0f981ef062a090c15b87070bd605144f681670e1d090e26b8c9b062613342fb81f303de0b640a281490286090c120870b13921ccc39e825304a226b2129c25504a6278239eca0504a626c2399c00f0032045c07c470b899a131453e85370c621c2a0f9c1f319351c2e26284d701c2176a0f9c3130e2907be0f9861103de326c1898715099a131426b85f70e7907ce0f78c9b062a0c4c00780190e161ccc38987150e1e06f417687450e0e07cc07c86ff06261c54143820d060e133426b85f70bd626c416b8105181d07ce15e84cd098a05140a181f28e8b05140a18167029a271239ec5dd0ea507ce3188dfa83df1c2c68484d719360c4c26685f706260c54319872b060e134c2668631063e2c7c38a85eb194a1be45518d29028a1cf43a281bd03de07ca694c5eb05122812684c7330b921c4a67cc4051a1133b61c6843c8317272c496818b13c11bbe08a810b136515b637586ef0cba19f46d982d306390f3e26984c506aa0c042b68e02802b001c00a83cf012532e61828ad299370bdc5694c6b87c231aa5f1c5d917c529de2848b6c8c0329243008a7699230ffc1f5884298cf0ec4237842882f705ec1014bf3817204ca5f2c2e71c592f562e58c9c935731742da8cb282d7172c215414f8ad633e200ec01d031600dc0a7816a84a7094c12789ec84a326c412889aa80cf019c030801a979301dc0158008973b012c1b043c78682023c1e34b59895e2e7a55fc5b10a75140e0178921069e13d431140098012140a55dc0091c2d09260048248956f002469c4a81801234a2538c009179128d60048cec93a700246334929801232422abc0090aad160e00485828abb00242ae45d1801217423a7c0090e9d070600481c089b3002426c401b8012006a48ac899098e0ea2488c0451739204e2458812920f00a41a448d59866116a459c5df168210e22b7c4e70add22b641d82f10f91209628581a71a9115be2d6856e8ee7355409a473f808a01ba39bc7370b0215ec4594737915a15f448347358a0e17d2398c2d902651cb620b84368e4f00d45e88be517a907560a681d482230444488810512291c6e38d877705361dca38dc2a1054e219238bc9211bc2188a388c00516b1004606b8c9a80130044396813d00111a3e350868e8997171c2458c9c8013002438d43f987f20cb462240099cc6302c004835500221cb441184ca8bc70c4c2f1470d85562352384c4a918891c0618a8af28997392438b8ca51502132a0f7c9ed03de28d233bc32d1949178e1558bf28013004439680090e0113564ff89d31271130e2f48a7886532adc72a81891251091e6528017950232ca004c0090986005c0af832907ba00443968c0b09aa2aec12387090e6a121c38689ef0dda1aac265c727095232ca123c2b9048d005e41283290022132c2618009002e178c04987af02c619dc20745e3904a0ca426584c300121bcc0b185e30cef0af441185b11aed178e55f84a309aa209419483dd0e6232e4632871089ab302c17b83290012005c19a84a11456024c1df8e0f0c450cbe18886768657046c22f43299cc6394439f8e511cc60cac008872d1cba18c4261800906520cbc24f8c37155a058c4118e4b139a135439b432b86560ca4299806b072d135626584d50bee130c2f1870914e1398e00887010e59398624f83c69cbf0ac44144e5d941e0044724872c9cb70c442c080970d2d389e71389cc9cb32b8c1684e5593c206344fe4cc185662b7a3a3c2df15b51c26384874699731c342a687349927058c0d949a185961c7a39fc32b06520e5426584c306560ca472c83928e73044c4d047378e7e1cdc0a687388e0304ec3804c49896631243584abf893e2afa55dc4c309aa177458985da9563172c55d4a6f87c232e2532c56319e527061828136848b0bcc122499b8b8e1d0a3aac29302ce27c23a9c5eb146d1d4616f83228e870bac649472985de2ac462e472388862702384c5c70e11091610782ab04891c8610782ab062609d2384c5c90e850cb654084b2802312540088e51081218bc3aa86350a6612e425787350e521c6c38482eb054a2382008c32d002113462f489968023134426580110b0e1d54261832b065218cc29a8537072a01ac59d872307da15ec53440118e620cb466080110ea615ec26884cb0b0e130c2b6875107c23954537401189a2132c2c384c3002233042b68723065615ec4cd854b0e41266e5378a6507a6266a660c4d1098633041aa856e9cb301ac29b4e57895e116272ac54b0e691d56196875506560ca41c980c8972b2e545054e53895e116a728c755019139362c3820296170c5458547558652394c3aa8e5106d2132c2618e4c9ca3394c1948e509ca70cac5054e5194360db45034755941e0dac50347478eaa172c3a34d358c2218da008c0111a6933062488cc0865b0cb419784b51c9f12dc23f4e4d8b6214d2725c3eb0e4539261fa872082d310940b44b959446110c4d7426184c22e52666c4bd098e15c2445c88b062e3332689c97d015224d2497cd13125d1866178854d090e1862723c5230a3e1eea722c439191a10ea721c60314c5) (q (ReplayFast.packedGroup 6 0xa045d589ed0ff1202e2e485c711951ede427813d103509be180826e8e871d0c3fc4645912a1edc32246cb91de1b2a3dbc9051816202c3f287cf108e0bc40de85c7188e312c37586ed093e12ec379865d0d562ecc04287f90bbe074406380cb10260534047846b0f6e32cc02f80b51279091e25482469163023c25d48a5857a06d2405c905090e0d5441a83f5095212cc3578a91194a208c4054895914a225445888a498db1f9404b883e98971f9441a882d0f9d310606b8122986f03540468b7c920b214c482876a981319e45488db5107d2fd60188160920b04e44824af78a3e183254fc54b1abd24165e4881b0c6a24124d0c7e5107e2a943e74905979224141aa8c1d010a21443e7854d107e0fb42bd8d8b0b3a0b4c6fc86c4920b2f2460e808510a220d441f868b8a961234681868b0d222a4437589a1153d240e2468dd28acb15940488c9691d30e4c2898b9a91cb300c57b8ad4912b225455288e891630d5447283d911d122762bf809708d11916458889d06aa240c48283d98c8a0f6244ec89d154a24123cdc4a70f352f26427813b0ed52eae2f5880a9713171c63a47438b921d0a401c52104520a7c4014b819406001c19a45db8292176a571cc4715c6329259eca950e1d2c7e164827a95a7051c6d548eb81a623aa55bcac105052a6e4f585368f2b0ef439d474f860a1e5464c874f03dd28d60788a349503018451ac335011f022c047800e93d713a427389c8892f101424b492989362a6a3cac033175232544e446458c8a1be4626474f924227222ecc4a1082e1764070843a8e931a7c35883f509651a3e2f4868e8e83046c5c0473b860a128428181ef00662f1c1a784f113911a3e150860a8853147c30343b187621a3c21447318922101c25c4725810a0ec20fac49103ea12e238cc35f06c212f4000834a8e2b013c44c471380521cfa383c5490b8a2722366c6930d991c162bd83ed0d2d1c0e2048b528dfb100c5eb46b989221e52127c24f13e5119e1798b10885b10b4233842e8ccf1fa404b88428bb706fc16d821503c62b44016800e892f0cf424b80d9186e1ae45d5841b0832051404580670a4e0e722e8c28f052a0a243c245898926188a2c1c2e9063915762438c4b1949155e1828cee89b306f433344d7801e03940448e0689a72a7c1f68ae4800f001c5e44067800e019a004c0070011133600387188493001c12444c5800e34421e7c007156d09560038a8082cf001c51a4149800e155a0a3c0070b050516003855c8287001c2e8411b800e1d3a00dc007125100660038c08802b001c26c400f8036001e00a80070bb62cf2003c1450032050c19484cd030e131429b85ad002a051c00382a5053e0aa4381811b0e09001e00a8007001e00640c3806d163d046e5448166802b00544fd811b054a006208dc1450032050c00a832909ae0954269874902360c0417e83cf0e75046e00a8019030e001c0a4811b15a6051400c8143002a0ca412a84d30e92046c39d84d7079f1d046dd814d17ea275a08dc1450032050c00a811b065109560a2801902860054194816705ea046e1e785ad1c05005608d801514561dec12a411b8bb6131426b85890bba046c00c8187099a051c0a187490e821c1c66a8bf513ae053437e873a8e0f046c2c48749098a135c2ee8bf5003205140a189d713d606345144589940604742c446b9935a11f4475411b8b121ae418d8019030e0b0431c811b023a0c6c00c8187099a051400784d7029218ec24a813102660b6413f85f516a6102466b46b9823a280a2c4c019028a050c58e4241890e129c1f28c48803331043838b890d722cf40a28143036216c40d78b89099a135c0a484d3048218ec24a8b530bea006413d8277182a1cc200cc4c509ae177400c85888d731c1c5c484c509ae31b426982bb056a18ec2ee871300331254262800f0032314406c8d3d087610f40808479024212e403586b88e2731b426982b50576162626b84c50bba133426b85f70e2a1c4c2c4872498db2e2459e4c418e0e2e24269863897eb17243a04bd7892a2d4a5c4c167079e2e242edc167063e176a5c4c16705ea380c0a281431ac92b4e06b8d908bb70c045694255898a135c00a80d70bb609524cdc2a513352d1667086e3152232ba00ac2fd01ae00543d7474385361d0a120c2fd04812c7e0a281430315055e0ab8cf2893b12743114abb8bd231046414a718086009c27b8bd694cb133c2b84a3389f2138a4f6c4870b921b5c3a549e1880635ba4e4c3051a0d271615985f8847308e45f549c19b0a1ac24d6c49719f10f1e24f83c682d3007c0b44613850e184a4cfc02519b11c36189870c8e5b123c396490b893a36523a2c4e916891cf61708a708ab7156c5fa472f8512310a395c3171a8d0c361868c6c8e330bf455d470f85da37ba10fc2cd043d1b96589899e8b87085c2e14699837e33ea1e7c3cf09a71b94269869885070a0c1068df48dff0c0c53246e58c62134c65c872b062a0c1c25082f9098a135c09d870f0e5e1bfc254857d07fe1b0451586e50a92178431144d38c5e1c6418d84d3167916262e5875289a72a7438983050e7a1d1426984cd0b121b04397870f0e4a15f42e58a328e8b32e418b8a9d060a1b04389872509ae0c1439e84cd0bee172c3a987148e3318cc38c473d898a135c54e890a8e670c5c13f470b8a3e) (ReplayFast.packedGroup 6 0x10742fb4d6f882e35946af806e97532d845d486229acb00a401284389abf01040228c6e9ab310746ac4d5d90f230cc13d4d598be2170a47fc1b7035e13b45d848b78bd622da459c74b109910ee459843a91b7117c20e8ae8918f0fac1fa88db11fe15744634d55939e279c0c68a1a831f063c4fc4d0b85ca234c685845c9a8f00a47114c2b837e0bd464083a0978b12f45e241e59856079269dc0970ecd1a0e6ef868301c931ae20b8c6a91a7234c1724d39801e21fc0414be389322f8a694c817012e1f6a688c39300520e6a684c41708b2013c36f4d078a12117a67dc5810fb533e60148b608b7317842dc845899df0e6c1ca84eb069d3366023886691830c0409948bd8ab22ff44e445438a86174603f83a881ef03dc2e888bc81ef174446040f581ee03d400748c1854e0a6c3c148bd8f120a8445a479f8f3e23042e388bc99af0a54437459186020b940e181bf0b21335643f8a84997b32f461e4be788ea2f9a65ecc8d1a7932e625e8507069e0e62657c20f04fd10ae2e3842a91fb0ffc1f583f511f9245648a847e82ab06fc0aa4c9b804a07ba64cc0e5001e02240f74c978026107c61641558602055264ac089175703c45d5487f811221fa2b1c56315a131f6078845b008a0482636c2151bc931ae1808475083e2a14099808d01c9318e0228dd697930ea426784c70bed1e5e1f583f50f2d238e4e485630c7923761f583f511c51d1e241848510650c362f5830c841712cc7198ac8802f005c46e8d8115be0c540df8355060212c409d876507ea082c351877114060cd46648de5017608d426b89d31ad6198c2078aed15d638140b08e2717c11a8e2588d3484170d5409d8765090a2b7c1408315037e0c0431887710d461da424d8b1317661d7406385c905ca082c63e46a3827618c43b883550eca0fd43a386a30eb923765e483010d82005c1aa8c630ec631ac46e8c6d109923766608763062a09bc0df8a03066a379406588dc98db12c442c85df0ffe0ffc2e5840f142d31ae25886110bbe32442078a170b8e17243fb4c639792312e258863c97930c0400b86c106aa2f2456f8763198218c41408c4b048f20ec426881107ea091a625c3010d82312c3fb855d1011312e25483550b8e31843f6880507ea26aa5e4c13d0602005c36081bf06aa206440a848307ea12a42598bc90d5e20845488a2b0dfe158c65289c9100213dc18b88d70bc12f2618086c1027a20641aa881507ea120c25489ab09661fbc3578a91194a2ad44004bab81da003a0e7c3f3090a171c2a58b050dd21bac37686a10d221aac259846d08d60ecc0e78cbc93db0a5463049018b9623ae65285eb0e5d047e07680cb0245005e4f683550276005c589811f0eca1da409d83f50e8f3084123875e823f35745898301155a28ac06b82b9019a1ebc23a84730112003c078811f008a118c3a38d3a802f04ec1aa80170eb62eac3b246a3890a1d2c37686ab02760f7c3b3401793da0d546058c3712020cd43188089002e1f7c4198839095210be4758708802f280c065800f01e2302c1fa801710961f8c2be87090df21b242cf852118ee1ed200bc3f5179210bc3eb84a9002e1c22217c48507ea280c06580c70d46172c2548cb30d5e1ac4548869f194a10bc3ec833305662c9c06446a3866a021450180c70b9612142548c570e121a8c37d4bc98fd20f64421490186aa27b460589011792302641d83f5095212cc3578a91194a208c4084bc993da0d545e487f30aba208c4024bc993da302c1fa84a917921f8c4d587d6979327b460583f509520f6441e89ab0fe92eae1ec8766964f003c0338b2687bf129c1ef8cb294cb0f7c00b8c4c8fbb0d6422d469587ea129c3ee8695196527b61aa813d102a27163ed89a187b2205a4cec46b10252426025800e80230c0400848cb98661b7a428c8cb0ed6208c4284905842e1cd2428c6450ed618c431988cb18162142477cd2300f20b94118c231182227242608a6490a3213c25488511c4a211c475c3ff002d237e0df82e511bb274c467caed1821232e322876b0c662f22464c26111ae051c100489f801a000407247f9804a38ea3dbc1c502351dae32287b70c5e206c09c88510ed62a743fc82e705360c2c604831c8e6705e4399489588060cf41ca48838b96183a10fc63f043d21fe046800e90e3106c47545bd810e153c0eb40c18b7a0304211480b8ad2156400a47dd894e025c2bf8c6a8f9f0c5c3ee47438bd6237a394c5eb10e119de25486768c8b19144294679892212d423f46458c8a241433c87290e86302c54e82f7183a30fc31a83551016209c04280c70f9e233c484889f11060bbc6318c468f9f202c3e782f10a9a364c30a82d30dd2362c33688c9045221fa3a1c6450cf21ca44828315092a2a7417b8c1d187e18d406587431636346402481bf19821c043a9caed1bf91d0e605880b0ea6302c2ef8adf13060474054893c8e531914482867918162a742ef8a9d1816202c04f8c6d0c6a028439b899c8cf3206c48286450e860c2c54e82eb107e1fe4256829b0e520c7442386790d82314454882d905ba18ac2bc8daa8ea720fc41a8d050f9d1d0e44a8645120a2a743a1877b13411d0e18587430916211a322c8cb0f6e0c6c3228315120a302c17b832310462b6c4e288dd119a177c3a948cb8f6e0c6c3228315120a0bdc191882315b6))) (q (ReplayFast.packedGroup 6 0x109c5828cb3093e0ebc3b241cb82760c4464186fb0d561bdc28d85e91b0212942208b13066a280c3b480c7090610543788c9d1966111419885c507ba0d441b589c9019218c40e583930ede119c5b5857d0bf229e239cc7610ed22d143b846958e72245a0e8ca911c95073e42887bf0b6a07440e780170b6a1a541ec87ca8d2b16d4318882d154a21122ebccb310962b243da41cf8bae302c515801705e61a5441681ce8d2b21644268695108910be3e18ae30f9907463df85b503a210ba456c7cb100e392441e41d1802e0ae417986f30f9206f45158c0b01ae1ebc41d88ad1066021462386eb0cba07440a58ae3179a201230cc007024d10be3df85b5085e18c42da8af914ca0cb62548487065910be00b8e3b05e612c424f842f026a021457c8b2f0c321b2e09d87588c3306f4365861895f304ec3b845818b0215f4421442f8bb212a4258813b165e10bc3b44a6582761d9a3dfc76b027a1efc40a85b514ca208400b8e1094cb205471d8be30952206453288168fcb01dc00747e1890e120c42647bf8de636022dac7d707bf385c5bd83df0de6302c3ef87e307ea0eb43f285b5002e2be43df43df96f6385c3ed8ce30de61f8c3ef83df0fc12dee70b8a2b0fd52bd62648dbe8437170410d48ed8622132a194c329179e27a23cdc52d1a611d0e2c088ec865b31341f5832c894f0a5464f43e5894e0f9425946498bd21d0a2f6c4a50f35094e2f68252888f172430586d30daa192454a8446958b03ac6e84ac185b62ee2550ce29129d1c7e019834a8c5b013c07d45d58fa21c7c3fd45699582147431642e78ad217544e4422585ce17ac1128af51951220e0268126852f0a5c55046478c8e220a560c4ab1cb92ae62d38202953f143c44c40cf842a033c64348f7999a2efa457c2ab041e333c29b8cd30a0e1c32455c72f0c5121ae154852115751c962be88ae859b0b3456241c7838e23da38fc14d0f710f5e14d83d68d2f2dec13f402d860a1284656802c8d2317a46218d4c8cdf2b04114462b812a1c122a9c9770a750f5e152886a85071db4141863507ad10b669d875a885712ac2f48ab90aa6311a1ebc7650ede18cc3b88c1d010a1a2c3b342978afa0a5a186c41508550a0e141876085d73964641428385061db43b282eb16261d9c1cf830b095a18bc3b8848d0eba1d2c3718a910cde320c6268ca90c561dac3ad85e70af22d545ac83dd08120d4443c8d9b07ad0bae3b484890c5e1dc42e38ce10dd21bac350869105d60f7420480c9066610b421380c708de1c9456a42eb892a2d145a9876a85071db418687610eca2cec3b3839f07ee12541808133018e1e3c04282eb0ee20c2c1ec8d8b1b6a15ec34b875b0a921bd426980950b1219ac29085c50eae33cc270823f0ebe0a0c3ae42eb85d62a7c618871e8de3320c3788dca8f070fdc735430d861a1d923bac48917a90c363b787610eb22af43b342978df22a8c37b867306190a2e14b828b11550a5e3ba82970f0539b60ef81b29ccf0b740e28d229bdf380471c4c799cce0d7a62bcb2d1b5638046154b39837e0be46368def02f205dc43f880b07411966043854f18ae19620eacc7916720752735cc6518af119462b4705873e1c124b0c45b08be107457489609cd30c0c2b484e90c45399e5ce850e98db06fc18b8c6c8a1f143c43c820292d30e7428483948e371c6c14f89688eff15f43bf4e6590fe1e3a731ce1b1b5203ea701c5e91c05397607485ef157107be0018001011a07ba72ac2ab1799073e3e981cf0f9931fe0ce8c7e8d6b071458846938d261ad24bdc80112f61aba725c3371c9539466648b191405392e6a687d89c930bc45714e3b9c3e175e6c0813b002e1d640438e3b0ede153c2eb4e3b9c7618c43b84e3b9a0a1d9a2ebc76707e612a424285d70d1a1ac42594e35896218da018c031036536362c28d8c9c5b1f4c2a888589c4b05b40da4b11862e2c42711c8a109ad0a7638d829d12d11a4e3648c788cbf153c1f986930cbe1c7270fc13b0ec9385e09d875a912712c45974693890a1aac349889288cf280c17b831308ce22846f44e0f8eb2381e55287669c0712a419686248a8b15141d44dfd8a96153c3ea4d3986221d6a2a2c54505c92ea60198ba89883070469c4a9f891a2a7a598c301166129c615c8c4080230aec0084a3581da28d2233c31308cd067e0cf8a7093c30cf44f045638606158a389c3850e25375e01f895a89c306fc60f416989c205a2692cadf037e0c5417a8dd68adb0ba42b645b5894e1f821efcce10b6a0f7a476c57d11d91cfe1d38e1e879f326c39f41ef879e07ba016c163006200b40f74c9b8046326a013c1b1036e009c03745db837e176a30fc1bf0c3e34926fdc50908b137e65268a729beb357c6b2806c8e8b1d1422f4cf185ea3282370c6ad19e2078a10cc9eb0a69052667281bf033a05bc3708cf310fe08640a44db392fa02ac49a4d779aee117a4bbcdb30a6d25d64ba897f031a25da4f2c9e5031a28426f7c31311ad30b615e81b68bb705dc2ed82e48c3f05842d281e284b72c2c12d8de48ab3187c2ac8c2c9bcb0c540df82f505c9176e10b81790bb5377e04b87b29baf08ac0f0477f8af61dfa6e9c10f137536ce1ab850708bd2d7e2398b5e9b2b0e6c1ca84eb160d14f6260853c9a83350471a4d91833624ca598cb3110fd36162bd87e09aef) (q (ReplayFast.packedGroup 6 0x3324501833505f204ec25883550cfe15f418a81bf15be0b94450823513a621fc331840f15da2bac6b58e0502c2389c3ab457d802e21441aa813b0cfe224c70f875b0afa121470143eb9992280c19a82f901d628ac06583eb062a330446f43eb94060fac6058a2b018e03ac00b8851095223f432f84b30d5e2a443848d4d115a1f8a376cd811406031c075877b14560d5437646478e86191a376c0eb002e1e6c40a468f8d1e1b4c36a8a910cd632ec31446ab8e961dc234fcd991bda3622346c1bf0602208c58887ee8cbf12143a38c0b102919660df831711ae051c2edc3170bb62bca323c8a70af6228a30cc80b19e5181e14787ec8c0312944d545dd85ba2e8a2ebc2b5158a21fc0778c728b9b38ec00b80ea8b6b03ac3ac4581837e315a2bfc7eb012e2112269c145080a0f2a217c50b04f5090631f824082b7010407d4131969a056c0984429827a1f6a062cbab018a003a13cc2db04f1072e0e5875c82e716040b987e887e717a439443eb86aa03aa194c18706510f9618b8ba087670bcc457430d89160c321d8cb131609086e2558aae840f1e5c14141cb843a072a061c0c3043507c618b88c882930c040a441d58a2632e20b5c57b09a503ae0758c0b02d506d63008a3082d705ac3e6816b01d6073c3e085cb036a1f541778823085d06d60b581cf0f8203ac17c854111d61f0a0b5c1cf036a03ac0b587f70fc222cc3718a9110460fe20dac1b50c6203aa0dac0eb05ee05ac0e781b50fee1f84425884d05da0ffc2a681d3153223742bf883c836b03ac50180cb066a073c016816b0fee212c17683ff036a1f8c0de884b07fe12a41888c450afa196437c86fb10662a8c36486ab011e07c42cf85d700be059428c88a4836b212c3fb8335010a0bdc0f5882711ba07542a489c9197e2a6c42d416b81d6073c0b585df036a0ecc2e68a20836b1ffc17882070dda1aac2548cb307d61fd20b9c5811b0905ae075863101d6073c0da816b0b9623ac411880e82d70ffc0e780eb02e606d419a80851406031c17c84830b9622b44018851095219dc659816b0d5e2a4462283b1057a01ac413812701e61f621d8ca0301961eac3d882b301e62a0409341b58ffa0ffc241867710461fb20b9c0c9039e05cc1fd80eb0762172c0da80c717662df424f80850952120c25989ab0d62177441d41b5836a0ece41183b28763120c3ff82f1188e1bb435583e50fe906d64ce89aa82e703ac31880eb1406031c0e7802d07f6120c2da84a909661ac40b9869f156221420b9c48305ee280c0638335010a0ec432381b50b961acc3218172836b20e43d883f3104e1f7a0b9ca0301960cd41fd82f7011e28d433b8607057a209c02f8429101e05cc0da827b0a0e0862214c3f308521f642f38c728c0f391c3dd87ab0c0e0fcc15985e71c161e9a2daca03018e0cd404283b101960fec24187fd0fe6147c25483f30cee023c42984b30b6a1fb42a486b302ee0acc07789c90c8609ec2e285e7085111be30c812887f3329440443f389520fe406443b3909a2404408416b85da12142a783f30d26197c25986b10d1a1a7c1d9846f02d623763f188270f6903ae09e80eb0f891d2658088208bbb0ccc6bf44ef89de1772075c13d0e92208407589ef10291d26075813d0aae0cd45808a03102a073c46e84a91032031c04283b10192121425986b10fde172c33582290f5a01ac689446d903220543b5846d090a1fbc3a48ab08c8f172c14f85230c8e08a23cdc48508da1fbc40d881f10320fcc3cd49ef9a0a205a236c4a510350fbe0798aa8876312141f783330cf61ac4259846d08d60ec233dc68d0d3e319a184cab7061238c224bc2b51c49090633d81d6840f311c3ff40eb81d604f43e240eb827a12a462581cf0fde205c1f580eb104226ac40c849704820322075c13d07d6073c3f784b11602280c19a802d1032031c06584830966172c04786b10cee19ac4008229040e384a067c0eb019d1c263fe87090b6927062bd859c915b12a4241879b89662e3c55846cb897a1e6a1efc2b51871073e0e7848307be2c4c240c13b0ed10f7e24081ce865b0ae458a41cf839e0cb46c043378e7a151a196c1cf14561bcc58984a9065a04f446e432d827a20843e289c11031082e09d875e839f073c58986cb043a072c10586311b3e2be415582f102761da4571875e8417073c10e81cb17ba2f8425484b1165e2994648857b0415073e3798b1313de184410e8bcd07be073c22084a510460cb419b84b307d622b2196c32d0f952f3630884b1179927be51586f31811270617889c109651b5e36b89ee90a7214c6594bcd85722f32349c54f07e61a4c25948539c66168241acc0b0f890cde35786b115222a5442982d1100a0cdc41a485390220cdc42941259756017c0924c87805e32325e6cd9f0c7508f63298bcd0305011e0238d9682031ebc3798e1b1b5204020f4c23d03d130c60b781b497c7364450846238b5e188a28dc51b0dee0c925eac6531a922f3628a845e977329fc2c34b7b95b23672582c49f0aee1332564c89116d929e61b98a5a8f7f255c48b844312991d966d98a0e8a57080c0ff85050e79119e4dd844314b105ee2c2817a888b14ac2988014884f35dc22d43af838a2e8a0e5c1cf0b6a072c09d8d81162612943b887690fc20c4464184150996171c37a86fb018e1a7c54a86ab1766) (ReplayFast.packedGroup 6 0x31c31980cf06aa1ffc3fe87c10fee132c2e382d31b25033e0e880950c6604f410f80ef03a2025417b8315187e032c06a8c1d0c6a06fc411875313a5025609e81d1012a0d5416882091112082c3ff8b450fee23840678606841702541688209027a0d543fe87ff0f82196c3fa420985a2074404a8355027a2c0419a862f005a1f0417488e1051e0a943f682090f51025609e809504160b44118830b0ffe1f0417587f2846318bc0e8420b83a2025409e849506021dec3178133018e082a04ac09505a218e409e8b011406031c11842d1827a1fba118c7f30fee1fc4185833309121bc204ac095027a1fbc3fe87c10fea2af43f9421f8ffe1f043fa8d050fe502560e8813d092a0c043bd8133018e0254105c7ef04161ffa04ac44101de074400d877b0e7622f410f813d0129087e030839512d21a9c0258e4c812b1dec3c78089117a0ea400d8061001a06fc1808495088212d423f84230b822bb41728047060e0c5c09382c102de080c04a87fd0fea1c143f94161902a205c68287c4827b04f460580ef03a218cc2ef82f7104e18d422088230bf205842e485e9146d058642c884d0f7a204425585cb0a420a7c644413d97ca058409e85c9095620041448c6082c32f940b040cf81b21254067420786021e3c04485da82c303bc0e8821f0c5e125409e816101b21dec41a88171a0a033c40a41618bd21724177820710321f140b0848b0856031c36b80e702660a0414f82db19d21eb2067c731019e11e435d413d83a204f410fc23117ca087c2f48821160220641688800843f087c118c6110c71081e1808206843f2f943a4881f043e074441088190f8a280c19a802d0b96031c10488030f590826077844105aa0ad4104808f00be32dc7058905092d0826077816d05aa280c1828317092a110468c8e671a461cec10488d700f62e4c211847f07be115425a8c1515d60e545d88496843f074424a80ef0f1e207c220821f060204cc0638355103220543d685e90b96122414f8c690db62ac210fc3171bb62bec2eb41d183da08c410f8c0b002e11040e8880d10920b4614485cb0956317a129c0170fa1091e31b8159140508c6411821e8453005c3e888371a0a210210fcbe501d504062a880870ada0b42077c0ef02022a743eb821f02022a7407787c1154a1fd210fc10101de0d5454e87f307b21fd2105c7f719c22c24186417d87b22102080c0170fce03bc118820b03da11040be810114e105f600b82b901ae11042fc81d115b60b7c008817d101a1d543dc420b8452087c10580ea8463208c07782290c2218ea10fc017043d08a60f680171456215a10fc1ed05fa1b04424420b802e2034699825283db005c3fd41cf851207b20acc335060a128447740ef97ca03bc10f8635039d03be3ed80ef0f8a2a9440b40ef82b2082c10f40cf98a21b0406c80cf011e03bc09080431581087e075821d02b2005c6058611088223342ef88230bf228dc0e8c0171ac5073e0ac81cf043e1f6c6058c3f03a21f8a10fc1cf02b2087c6058c3f018e08c41148c3f018e302c0ac84ab188a058437a8b3d0f9908a661f80c718160564114823191da212a114c35502b230fc0638c0b05de12ac1888e0d099620ca10fc1cf02b2207c10587c5113a205a105c49506021dec103c133103207460638160839f34d40ac4161882a204a0accbe502b2058431886350397005c42b416182b2073c31987eb02b205840e78633097602141aa8c0b0956216442681cb0fa9073e0ac8161002e1f9c00b84bb010a0d5460584ab109221543e881cb988a172c17686f50d22087c197416182b2058431987eb02b205843198c3f018e302c188883b0eea21320b0c01702b2215c00b8c0b0fce005c50180c7062220dc3ba884882b304ec075813d8c5e208209dc09f0142191c694898081d7005c40e40999822388200bc13d002e05840e58099027603ac1aa81cf0eba03ac24f8bb3018e0d5424386110b6a1aac2ae85c90dd2082c72f866d04522f82075c6a301d61d740e782f7062a06fc69281591a2e2b4a0e5c01702c204ec0e583551c1e1d6a0e5c1cb01d7121c2e685ed040e312204ccd81002f03ac1aa823105ea05843088099162a1d8c4118281118e03ac3bd801706aa184432284a5090e12cc35786b10d662a4454a864307f231741d688b719690266075823102c2184400b864503a202cc05a80ad07f6032441185e90bf225ac49f898500c202620e8c0eb0c22005c32284a5090e12cc357882303a108c60b0861101d6005c32284a5090e1dec1aa8247103220541fa8230848f03ac1aa8815134210a2118c60109661a344bd416182c204ec1188771046203ac3bd83551042208c12342318c62360450180c701d61dec51583550c62005c23641619c6a1bb41f58893027605842da81cf0eba0bb41ff83350462022c258802d1406031c66482f909021d9c241890b090a1d7c1068ca50512369437a851f0cd61a7c0644485827616d40e7875d112603d46e687570aa6216a241c13b07fe1da424185cb0cee200c3af8dcd17c1120609d889302c20ffc0e7875d066a08c404584b1005a280c06388510bd222b4240811b0ece2b9c28c85210a3e2f84064816f00c606ca118c4b1062a05840e784a114060be409d84a91cce0b941188dcd1126387c2da8757090a1a4a258c16102761d6c70385b482c3))))) (q (q (q (ReplayFast.packedGroup 6 0x31418e84af092a344c5a9801b02b21cc42d885ab1a32239404f82d905ba080443c817c82b3026431c414b83a21fdc2e387fe8277074410f4119927a02a44c140c58132006404a8851092a082a053c1591bf1026600c8a03018a04740538b01066a125404a885116a6006c065862f01320efc0478a83139237dc02f8043197e0ca42c3820313f604ec14d87a88133006450180c5022e0c1419a8495012a21442578b5300363324543847f083a18bc2ab8d2300f2046404c814b081905662e2833b149a29d20a5c38912c1046600d809510a200643178a03018a045c08e8557066a0c1424a8b53014e348c03c81190b12103400d8ccd0a920254428849516a60f74035838910f6117c1368203065204ec18581730f66314c3dd41198036025442880190c5e280c0628117023a155c19a8305014e12546918079160232fc5fe8119081a2d4a08cc09510a212545a9801b00d60e242c3845f04da080c19487b30f4e2a943d240c5812a214400c84af092a2d4c00d833519922a1c23f841d140618bc580830507ba031428c89eb0bc216242a483bf0aae23dc6668219070e0fbc0ac85f7084e0c1c08c81f502960a6c303414b8612203c2f5894901522622062c0c5003218bc18281b10b120cd424a809510a213945a940c580320cd424a8305003602544288b53036216241df8d2300f212bc3178ccd0aae152450180c502320a046648a87018e00b458083dd075a21ec226814b04620c1c0fa829f05a20c2440785eb12b202a44cc43099b161684367867d0b061f2a168c5ff132e02a44ab429f85a232c414f41f5902e362c40f41b18032280c06281191602025442884af197e06c40fa84270496344a16ac54f102907d624a809510a22d4c257862f056a10340fa8e47143506c600c809510a212bc00d86b903610a7e40787fd053e1f4a168c7f5100e1f2c14fc2ed0611052e15a8c1704c2274409d87b10f761ecc55e87a4818b006424a809510a22d4c317812707ae28d420640198296006431d80a7812a21445018b01022e27ac05385ad13920b4416a40a793d60a7c19640198c76052c00c89c90b5a18f200ccb01029627ac6648019069a0254428861b197e178410c841d0b6e16c40538a3516be1172053c017012a2144580814b13d617842db8019197e08642d885930b8a33241a68a03003600b419a85571b5222a422f80f3023222e40534019812a214419a8a03019633240a589eb060a18f42d685a70a66149c54189c9002a16dc2dd8d431636023c062801900f20b94445820301dd0f7e05a8a16863b036469e8c51187a321c6f98121175a022c5d54229893e023c00785dd0269075600b822910ad05ee00b889711ce23ca0a5c63b140605ec08e8b0102961d3c19a80cb03aa0c74047432f90f2274218ecd13065e012c49741d5940605ec08e801b0363155c689417b82960cd450180c71992006c182817b0c7a06c403880eb1b520c2c18e85608363280c0bd80cb1992006c0168335060a017c0078079036227ea0bdc0171602052c3a7809510a2049c0798a351172032420581d4829702544288a030196031c6648b0100360cd418284a10c7a052c08e83ad06b2023c00785570e7601e41ce86230b8a03ac0bd82c10e5603ba0bdc17b056a005c0f683091019052e31e83351406032c0638cc900360c14250809510a22c9c03b83d700d6052c075830b063a188c056431d802e05ec0a585c51c2607b418e866f0fa10f5e19a8cc91406032c593807b160212840938b65075b0e6c3ca839887170ef4601432f802e20aa196c21915e2341a175caa105d6299c1bc8a5485d70df470c42e9925a27e4058895e85ab32fc2f085b706c6117a168c52707160e3c22f8c3d170e17c42f0429f80d625da0d8c017029622e40d8826d14f908c670d809300f2342a117c0170ba9082600b87b883ab2a84523837b147505ee00b888c8297005c1eb88bf053e21d2053c9f912f2029c1e989f6814f005c3e389cb13f227d44968379014d006e0a58c37012a2144180801b037e0c544138823185602245d58581041205ec2d28ae903c6075411782e484130c544698aed04122ba412142098c6e0b944678a0282f71304264861e8037052c61b8355012a214409e849516a6006c0788c770c6a05ec2064207840e22042e48868840f171c2e5886c82f7025442880f1001a002c6a1835900c22c9c04f817a83830c040e0887f03c102b64bc80ad13f107561378301026604bc64a8be682f72e44029414b86020254428814b095e006c360835504de03c410481bf02f6012c01f8df708be2cfc21384bd0a0e07546b3817d925e03220bdc2090296025442884af092a006c0788b5302fa18e42d5817b040e080c028842684171c0c31c4209812a21440a583010d821254099817d04122d4c2d8820b023a089604f8d128417177c5108a1b0c0a27ea104c17d0c7107462e585c9109905f604a88510296006c180849504de0d54360878f16a612bc3178503117a002c04a8851081a0ea46a1835900c207541cc89eb0989052e31d8017027a053c18080eb0c7a238c37f8563029613dc044865911722c042e284a1117a17841d488fb0946005c3fd8225101904f61aa80ef802e1f9c0be8836812b025417e80ef065a033e0678095153a18ea067ca2b012b074409e80950c6a302c60e8c3f010a) (q (ReplayFast.packedGroup 6 0x119430b82d70dc516664de844314e915162a2847e89970e642258403178d122e6ef87a680b7016c06443e7891219ea1d8c28307ce101c3b787670af60a0c1f3840301920f741d888bb0df21b246a844818a9a122c5c443e789961254141869309020ec4064876707ce1c2a265c3b110a217bc12684810bf21d9c1f68a1887630a0c1aa83b10eb111a6290816a876312043b3828309960ec4234852107da05ac5738d390ebe179c0bb870c88d3132c24087670af61d5c5ee842d0c6611a42cc44cb8eba12043b3857b05060d5426587571cbe1d7a2ccce5f0f19132e2c982f7030e0534704885b17862752241c4cb061a171c24582cb0d4231ea240c6350edd040624184808033094c00c82b9052e0cb40e58d9f105a0faa00cc0d719ea0a5c06781cb065a094c00c810083b335642f888fb03b20e9407a43c1890e12e20ceca130b32187a089c8790702145c488890d006a332c089819d0b360f040288077012213345a3459b8506004450a4599942616642cd8a2c8d3725fc49b80ab1421121e28b8051095e0d9a0cec517122221e41c087648227044c665819d13f5044e24388790702145c48886a3073a1d9434d80070226269a351c0b50d37145c4888934890f21e41c0851712222432088c12913460a0a087c111021e121a337c1210cdd1a5e4df810b12a5147e28f80c88b9f173c68045c18b820baa1cecdd3129d06e622281b885d70bac1ce80c88d2b1a544fc410f8212043c48946958b3228022afcb610abe0d2a349c40316a516d63538b6d03fd0d4e1a980c886c316d41b0468f8b4e2ef422545b5977a35b41b3446b8bd22812153c61106750a4e15382a9054a0a4c3c442a7854e2472225c39b0b6a03221cbc3971c56032214bc61108d60cec2c98a2b164a280c14b83151c8208b455984a2852f280c5998297063e08b4225429785fe1d44308833b0b26390417084a318e2082414b831c88d728ac6108b24889708ec0ee433386660322224c44b08d61122346c07f12110f6e1ed80988947094c58983bf0d1a0fac5ee83150c82082414084a3185e072a251c68d07d60c543208c21063a32142a484a28d1b1a3412946639842397c347825303da08bc176867f1ae6195c54881eb0cc51a3e129867f05ee0fac6e688230c6208241178e0907ea072c02c895d1af2247c19680731bae1014373468d954a084233fc085097607da33ec30f115519de15085e909561a3a209c30f082519c635a8dea894f17a43b54413852a17ac25384130daa11946b4459d8a9e0fdc2ce466f820e0a0a336c29111690b3614a82cc8cd70d2c59483488b7701b403980450725168e17a8dc50b46139c2dd4663842231341f54627986e006c04a87af10a202245d58a7085af17ac1878289041a2a4433881cf05ae189c12b83eb037620ba179c2f31ca90cee18481cb067618c45924097812e0faa19dc1cb06760c2204bc09704210cee31885d485a3177c1fd89d68103020417241f7810e0cb20bdc2e303ed033e239847505a2026430080cf01ae0cec066817b0cbf31f443f417b893e05ea220c2af08810b4659182d08a1f143c1b145bb99a61c022dac9c70b6a16ec4a6465b81d2201a32cc4c117f5191e57a8b62838f07fc0e382028c47169c31b461f944a165c51345518aa2187c430887c8c3f15342a5885c8aa320e442f85511109181e18b86968c031ebc04c45ed89fe2e322eec5df148a04e43cf45db9352276408789228baf26e451f810f129902fe5ac80bf18dd175651580988b9b172451745c18a6e25a429d45bb86e225422dac37d14f1160e525810d137d160623a8bd8854f0a9c66b457d995e2c7a2b6c28b050a1e122b1cabb10351586245899a8abf13d42c4447788ee1a6a2aecbe716a5036e06d8cda8aaf1ad455a8d22888f0a84223453f882e107c072451d87120d8a281c02f176d13965a184b8896711445e4847e843717a410d851d15c112c614a84b0888f12ac2f48446896317ac18782cd8b8e129c61a82cd0da512a65348afb14d912966a488830305128e18784979b160842243c6951365121643d8bb8890737f43e4854d10751206716883888db326c5f64131846e04c21ebc3d7042e2a941f74455880a18da147c5eb0e5e2b84108401981d60064147831c80332c9400c82810883025406b8cdb10a110a62e482ba88470e3c014834c882b068c5f641dd93920c140ee8334802f005c3924283802e0a0a1ffc01711a10fee00b88cc87f3005c69043f5802e1db21f7c0170ef90fae00b87e687af005c3c043bf802e21221d6c0170f410e1e00b884e8677005c478432d802e20da18ec01710190c2600b885485a3005c3c942bb802e1e1a14fc0170f1509be00b87a28463005c3bc4217802e1e72108c0171081082e04a885083eb00fc68f415782ae376c105830103e9082e0ab8ddb062e33941058147042e1642105c55f1bc5055e27080770602084410581570cb108461808dcd0c71082e2af865883eb06fc29f8ad083631254556809883431cf4102412589da0682008c01b012a0aec00880d710a208443d7826f0112049443f4161892a33d20acc04b177904ee19e8d370c3610da062c1611041026600c8495012a214425781b1018a05643988099082e359465e40998132006404a8851095e0564398801b027602640e8c5df144106c604a88510032) (ReplayFast.packedGroup 6 0xd141d4421d88e611d45908458841b0d4c22441f7888e041433b41e7852e079c31880991649079e31e81e706120a5c0fb81ec83cf18440f385930675079e31e83eb061206fc1d089c9011a022414b81e70036053c14181ed043a0a84106421d8bce17a42f58387063a0ac459c80f504f508362e2821118862b820ebc87b03c106f618a831d061e17ac0de83f508ca07b458980110b8e0b340e7c105082506f656d80c281af094c0de81d70612198c18e833b05e2035c3688bc10659035e06385eb039e07b406b8b1307ea35f400841cf841a073c2e48289181d075e12981bd0cfe0bdc25181ed05da07dc2a481d70cae1974375821d03960cd407581cf19420c7210ec4a303da1c3c12941f784a607dc10e867f12ce153419a81ca83ef094c14781cb0a9a1734129828f0396153417685c50c2a1bac32e81f7010a1c7414341f7897607da147c25305f208445528b1507d507de129832d03ee153c3c18286843b03ac10e82530b260c7c158824705620c7419082d70b8a0a3a16bc49d039615342e64287961e0faa075c253043a08245a680ea844f0c3c14b81ed050e083417682d70cd2089c2e289c90a92125a330cd41000e10f232fcb130eb90ebe201833d10e20e4c175804500d2023c0078afd00fe0eba30fc3b107e917ee1d1856e85eb16dc6f0422b837e0c5c55a85fa83c30c540df82f5165a1c046d58e0115a207841158c7e8b572c4c161440b926a0dbc50344059436281c1b68a0a83ab0b645bc40ef812a102a075c14d139d025604a8409080a16ac31880ef0c3e075204ac409080a03ac09c82830132035c04a40cf819e0262325c139050518a65c18b7c8c3f0c540df8dab0b5e0e8230bc317037e35aa233c46714d9110e4cb89730886262a142c28b050a21bc1438864850b0a14336460d918a361c4c843b78a7a029a181ce15014d01ee03d83b683cf0c0c30d81e68c13123c20b8c6f0d1a11fa300c5e910a1033e14b80cf15590ede1db83a88bdb23d408845bb897a0d8a0d1c1a319a5168e4d98a3f0886293a291cd09113112364e1810b12ad0efe2f68a608347068c0d2844a852316ec175423580ba016c11841bb9626094c0dd831d05e20a446c140c98a46032205bc085016e38f432540118636206400886171099004618d8819077e18d40dd87cd03a608d40088768846b212c18d881903761f340e982f51942202414a831b103206ec3e683bf03a6184417a8ca1101230fc30f8355018e1f8c4198bdd091a1fdc0a58c8e837706ec11a884d0b46212c44e883c8b470c6c3048818846b0c6c30b881883770c6c40c83bf046a0c6c40c83bf0c02184418d88190fc60c540e983bf187e307417b802b010a2a34413814b01ca364c0dd88a086370c6c2d141d383a620642d1c3bf036204e43b441d3877e074c11ac6331099074e0e986091095074e11a87cd05e21ed42d1876900b20efc29081d30a9a2a5c3fb8833183a0214314860d108e1bf403989368c1b148415485e910d60b4c30681d70cc21b72314c5930b461da43da83bf0a760ecc37e8809108e0c3c43542358f6a0efc304884b0a42185c42686290fc60c540df8adf187e0d54419848d0a960fdc63a8235029518a6304884b0c2e213430fc3bf183a0d5404289031065185e31983be8c1318d41df45a3877e168c300c6351095168e3da85a30f9a0efc319884d03a62a743fb45a38f6a14842c983bf0c66168c3f1831108d220f22d1c7630296177c2d18a2889530f844e043e7895e12d425443338b5612e2064c33301920f9c34445ef8d3a1a8454886e919060b2c30b455d88be0e242ae45ed8e4629ea2e7c389070a2f6a2e5c2d1023a30fc16045258f5a205c577881e8933123c722437f895e160446a855c85f7148c28f87ba85a306c4160c0cd055f0acc1578098819b033416086f300310b0616882c0819b0b44066811d058228ac17d80cf02650b4615c8627179e0dfc15c811d1816280c168437f8572189c11740cd823a025618d86010932025455686f30ed611d42398019019a197a1b4c3690a490ce61b4833881930dfc064437b86f6032202ec05d0191015e02b80c887e30fc406443e987d203221fec3fd01910de61bc80c886ef0ddc064437586ea03221b9c37301910dc61b880c886df0dbc064436d86da03221b5c36b01910df61be80c88a47148c06445998b32296a2dac69513f9167644885b48adb06fc7334559880a1b2a1edccf707b502fe25780be853b040c14e449986360262211c4990b9d00e601c85ec824b142c09240c188a20302151c4eb08450a662b58558851b0a8c14c828d10c50a2e145856d0eed166e24a8ad5004a2aaa1ffcba71c5e0baa1cec4eb0e3d0a9e1aa828284b30e7452040c383da0c7412b862704a60bb416b80c284af18f431d8593054d030e06184ad0421030e371831d03da0a24106830f0bd61a0431481bb0dee19cc12b816504b20fd40618611188e18ec60583be818706ec36986c3063a07b414485eb0676072c2c9863d05f2189c12981bd07d60c54100857905ca16746a980c3065a03241ff8c690c12082428c806b18590ffe2e285cb18760efa12cc31d0bd60c3c144820d0c521bdc339825702ca096436986690206119433e83ff0676172c2c98af7077e18f4064869f065a08440778705062a371a232c5eb0c221724177863b0cfa))) (q (ReplayFast.packedGroup 6 0xcf422a8394822b015456e40cb800e027415b8115019502a602e8355000e046405482b70139046600386ef0197190418a83d68153017417b8151178212ec0038017015102ee02a8d128153022c1aa8055058a02142ef8c550236344c024804b0e8a06ca042ca2107f6362402d842904dd0176003801718161bcc1fd81d0800f015400b82f7183a30fc24a802b000e0ec400d8a9d1816082c0658b53096a177c0758085063e0af40408403077a22c402e8abf040e05f4054804b130502065438d2300f20202042c00707620154105849516a603ac25a8635183a30fc015801b18162a7400b82f7024e11bc0788bab037601e42b985df00562a1c02a840d01020c5409680a102321074060844f0a8e02ec1a7801502c60e6428589cf0372021410340bb80aa12f40c28a7d00422f7c10389cf010b06540c5408191a611fa003c1eb095e02140818c1d187e015400380810dde3364689400780b6015420b80071a25020602d81eb092a12bc18f86fd0206307461f802b05ee020411680bb0ada0b9205dc05504490206072853f017602020f5c085002e191408180fd00aa17e40f3c5e90919021602d8059187e031c60e8085092a005c41482b105561ef43d981d70c8a1c0c37e87bb0d161ec2003c0770136001c3ee41d78f521ef40e9c2ef0b9219da08ac0a9022a261a075c20b05662dca04bc45f172a214200bc01703a6025c0df8de50c6607ac0f3856b062a18c450183350c8202ec43f840f03c2075c6b5804b0a0a112a04bc63303a607ac0f38315012e280c06382f7066a18cc0e9863106120a5c1fa81ed04a603ac6e682270639074e04f80168187208c061402d82aa05bc00740178c6618c4184829705ee005c0f5831503ce15240e9802d139e0c8c108822f1b5a0ac418e41d3965a144458540978c660a5c3188823012e159c3138246812f18c431984a10c82302c1ed82bd1242343c16085c0802f18cc3188309012e005c6ea41bb89762f040a8808b01722c6400780f10415036e20f8e52813318dc04c863900be03cc093855d00d62f2c5bb4099856618e202fc05f1046095a02fc21701b603cc25784b70376074c6ae8c6f1ca62a7420f816901320f6c31a840d043a023c02f82fb029629ca10ec53b056a00840da842f0a69085e07982170446049c159821d16a6095a111c2230626074c32042238446175431d422381e60dfa10bc0f3037635740e9c2b50b9506ee07982af024d06d629d802115e1036e06d81d30c6606d40dd41d38362036a0ddc0db153a177a06dc1cf037603cc12b82b30a822ddc17c827910f2036a0e7cc2104ad06ee2ef8bfd197e186c12b86310612104454785870339036e2f880db168236ec20241439ac21c8417086390a8e050a0dacb55095e03cc1598e370dbe049c289851c82d318cc0d8401b953a006a03fc07f139d05360868944827f281c38c8a0a819f12b4238408181021512064cdb50af62b92057c09d05fa306c042816101ba2c4c54e8283092a04e40e987ad102a12240578821019218bc5a98b3b07ba205c290839f05aa396c6d2828f0fb608ac40040c9813a2c4c54e828303a604e43d680af10421254064862f1675032640d82a905fa14842b18ca3062220042ab87da815f027454e82830272205458981d305fa306c0428161018e04e43d68059091212542e380af0192206c2f7830c81931eb43818b3b102e152c29082d4815f0fc4064409d852e2c4c04e80af088200643138e130396033c1fc8561063502be04e8b13052e2c9414181d30396308418e85c7039e12c204ec6f3164a08241aa809d09460c2204ecb2518422c4c2c9833b013a2c94610859303760cea04ec3ef075a0a7c10b890f1af501fe11882bb029a0fba02bc095081d00f61468284807716a420640398a76008429a403787fa0e82010c021068a283a010c037004200e468940378a6212f412580370076104c49a403b804200e60d389e6806f13ac50340218a5e14c422384e9030e06d401c8a2109ce13ac2068411092201fc0b284e9004200fc232809c804313ac20884bd0496139c206849100fe13b424b80371296248c4a68021044619342c686b7007a245c0f58d14806f12f41258411096a10341d584ed09d6139c27484bf00ae00dc057803b12de2774528807b0446393c326858d0d6e14044db8a570cc2030201dc4bd049613b41b789df12e2088c32686510b1a1a1457f816914be269427f8007007626e201cc97d0a5e13a42738531082200e40da816508c900e60da852f088e13b427584db030e26546948a1f0072195432789cf13f60a6c09f8021140d06d62978531082214c4297844702ca112404f8633088e13b427384e90a5e14644be86670afe0bdc1918ca105c20c1c29e81e302d606d42a687ca80ff01fc03b83cc892f251451d836f147d119657f86390b120b645664449862a0c8c57f8acc870f0e1c5294447868a283c29884eb035a102c5f78d128817102c505441386de282a1f0c10112710e1e499836f14110d162978531068a0e1c1d0c3f110710e1e27384eb07ba14bc1a2830909222d7c25c43458a620ff2143c4bd050e002c44c432d868a0cb41bc8377128d0d1651c894306f6290a196c94106fa28f216bcae1102d0b561f08a6f0d9a1682166c61b18510a3e3e282d5103d0206040847e851315440da4287897e) (q (ReplayFast.packedGroup 6 0x394089872c81ef0174004816d003a00b406f892b099e12bc34c8495192d03ae02e84cf095e1a6418084951a8a325c43f40df80ba00b4004816f02da055400d8301092a04cc02e84af10ce055a016c05d001200740b6801b01fa1a641418155000e125401682c3017500b602e816d02de10540378409078203e200ec05d001205bc0b68155000e006c18081bf01ee0b0c00e802d08fa0b940fd8c41083e0212016c05d00120c040b6800702de037c2fc84af003612540168da108b500b602e800902da17e42578007026a006c16180f702aa115c272805d0036318c01640df80ba006c16180f7060212546d0805d0486021200ec05d003600240b78155060206fc16f8e2301d5002602e801b054e01740be801b0012001c16180f701be0c0400e802d16b605244d1805d0012006c07e8b5b0d32037c66c886718b214fc0b1401d800e00720bec05d0036002400382c301be06dc0be8533003b007431c417d80ba006c00480070586037c07b80eb11fe080c66c802c82c7017400d849500a6080c07e8bff095e11fa0acc1f51635055e29f845c829f31e40a6413580ba006c153403d807a0a2a06fc05d01be0c0424a81351b1e080c0a7815706aa007400480070036056467981a901f105662d28de682af017418080df0012001c00d82bf1ab6011407c414f808a2ef207cc0f702a1037e02e800901be006c24a84af01d6009429f845b18c62d4a075c05d0602322a06fc05d00360c0424a8bf31aad007602e80090036007406f8d570172280a06fc05d029e03e40ab84af1936006c06f83cf1c72258206fc05d1936018c0758e37070a0d5c06f40eb80ba12bc00d849501d5055e02e8c9b0036353c036804518d6394a07cc05d0036001c16180f7010b1dac01fc5f908d5007602e801d0036002400382c301ee053c1418301092a0544257803f010a39a40aa81af02ae05645ac84170a0e17dc5c384230842162407c800b0531056602e84af00360c0458c8d4503be27246e485b882af017425780db021e31bc07241518ed603f42fc85a2810b0174317801b092a00fc7348d4b0aa62d64728403f80ba12bc00d8495029a1cec5ac8e370966002c443401d80ba006c00480070586053c141862f039a125401f80850e762dbc1a18381036e36f40c98b53058603dc3b580fd0bf20fcc00e8a4709fa27c2042c05d007e006c0048007058603dc0a78283039a021427d84bd0a12144c1ab81b70ed603f400ec10f17ea291c2ed85e909be26d44a489f101d2007206fc05d00361254257835901be03ae45e8c971931021602e803f0036002400382c301ee053c1418495010a12bc1ac80df117a325c6f440df80ba12bc24a82e7082e108c662847f002a0e9c08d408580ba006c07e802c807f017400d8009000e0b0c07b814f0c5e00fc06f82190109037e02e803f00360b0c07b862f0a120216206832c807f0174180873b01be157a004c05d010a31b400d800909c22e046f4805d18da05542708ddb029e0c0431781bf062e235c075859d15f609ec0ab816700ba18bc1808495007e33ac0a88135026610340ef84cb1391055e0d585050c31054602e83970736157a004c0851992017400d80091406021602e8301092a0214099414d873205f205fc20102b207fa05dc6ef017502363c7805c810b021402e80bf011a1e3a0a4c1bf19022b4209ec89500b903ae02e84af0c1102fe02e801b0013001c1648008805b1bbc4a2400980ba0c0424a8135011206fc18b88d7003608040ff800904f609d410a822b09ae012c05f8b92800f017418081bf187e18d456f83550c66001c72f802d1bb22bac5cb84e303c500b618081bf000e098456f400780ba0c5460e808915be30fc00d8301037e0b1400388a10059001e02e8355187e031c319801b07622c2c3808543027a2144003881103a61fb2003c05d187e3074585870106aa150c09e85f910a215e400d8cd9062a001c04483b1037e15a448d80111ad603aa09ec05d003612542578c6b08fd04664e78119031504c65e28bbe823306240ca892681af24d41b98a0a818706cc352844a813b05fc3528d0d0895017602e83eb00ba095c09e80d680bb017412b8315013a2b6470082f7162a030c3148b1b007e033600c89348187095c00c801718160af415983fb0bbe033449e405d84ae0c5404e80c300ba095c18a809d05ee2c5408c825b16160524162411980ba095c00b81cb0cc606f208ac49b03aa307c3db813281df000c00080230e8103ae3a080231662024a065c2f7181606ea04eca8d0139017602e863c8177053448b40a985d6139c2e0407f81d22044241880880af045c6db4019800e015c00c820b1cbe03f403f89ae810b0d540ab407f800e0064105810b07e9017600b863680af006410583f500b2082202ac04b1135006600c800700aa015c075828306aa2f0424f8313039e397c320813100fd015e00c8059000e397c1044019800e005c02e80571816189c00c808507f6177c1ef408581de103a02bc0550506016c02b80850176027c56f81e1121a2c6c1ac862308950216141805b00ae01544868da9163602ea02ec00700aa005c17b83551782054402e80a919b2219c026804f019606ec08a82c5010a315421a81b30c6e14cc205411585ee02a41aa805d1782336406581bb10ce013c0268151000e015400b8115046a) (ReplayFast.packedGroup 6 0x36c281844a850f17e428685f5062e1182142c5f90a1a17d42df827484fb03dc0e8427984f20f8c42183f704f320e41f6883084e70ff43b74271883216dc5a7419992660664508426f9182024c0c5426d834e37bc101402780e6011436c8365004d098607b81b305ee227c3b942578f5a04e43ab400f87460e9400a835d001d03b66e088d9057203b2127c0a115f6181a002c005004607d2110c02f0441093618b81c6846b18e46d382c8845f000c5db844a81af035c50742218066062a108c509007107960b88417044d04fe50d8331126a05bc1ba813f141605c4226852283970c2c55d41c99182034c66a411d83d6082a01bc11d039600dc0e484e715e200e42068509178a078406d824b10a2119c60a8a028393072c08e840d0391072e08e85af0b5a072611781eb07fd047635684f116ea33e40e4811d0396005c19081e50ae5072e67c811d081a072a0f4ca1b126a0dd450541cd92ae29d41ba8a62839733e408e892502de18e40f082cc823b16bc2d6811c8393309c67c811083231c445814085810a286a08ec44b05d60474492400383121c6420b817102de11fc143834b0e3e0004001418991f20d1c4838349097a3374225416582e205bc6b7414386a62962091c5ad0791036e1c380db12960dac4a6411d83121c641ff40ed954e385206dc38706e60de4528405f803e0d440b880df0382008420b8d650432017c0dc406180d6018406d88230479036e411801f06a20c540328a9280cf01ac00f835102e20e440f0845b08b203cc6a5402180ce0082038c2bd0b95008600f8351048e0084202406781da010408b81eb0316023c206406591b6084202fc17117561144128402180520d3413e82a300be007c1a8853d0656029a00fc171003e0194035805f004201c40e581b100ce0af4151834d04fa0eda038c021003e01ac032834b069216ec06d40678312105c20683b50399008601081eb003e019c03881b100d601940b882bd02ae048c5d5844f04a21032038c07100d604740d88017046901c60358171082e2eec08b88ca80cf007c010806b08090086010805782ae06c2010c01f00d6008429a85091415007e02b801f03d5017600a8147066d015e2e58041008a0184021805f00ae095c52d4057947e27cc0e48c00803f007c01280230315007e03883890722017452d826f14a2172c1378117147e03cc0388057134a019c4f984fd0322007c11089df0c0a29840d78bea803f007c26e86510c9e1a1435f833906d210943018a6114c62d9c59a8a5d0b2a297a033c5cb147e09cc721405d80e20e441c485cb024601746028a3f04c2296a02ec0710712277c03881430712172c13c8a3f071205944f9838900ba019c22f85cb024609bc02b8bd5179609c40e2826103d209b20b2c19709b60e2422f809504de015c0b284fd049e09344dc8b5715d609842c68a5f16ce1af452e859506d109e613c807083d307a430e427987120e44506414387120e4413c8a5b0712025413780570b960a140a18a3f049f084420e845f15d2065c52f81c910e618142ca8a6116ce29720e4c24f1371050e1c4805d00ce084420e847d08ea117c04a817104de015c2e585f3098a072451f826116ce2e2c2f08143062e0282142c38900ba019c108841d08be09bc02b85cb17aa2f2c13881c51716098451f42798712277a02bc17102de062420b8d5f1aca2eec02b807084df05c413781891abe2f4a137c25b0b9628fc151825b0052296c13789a5022e08440f0838d04fa0982137c17104b60a8c52d80290b96031c69f81c11a8e09863028a6084b700a4022838500e1095e22f850704a705c42134209902e0fb440f400382de0824001891484a3037c567424b82e200e40da8dfa848f00e40da8d06848733ec40b423586c630cc18142319416283c1b58a06845f08bc5298a5106e22952117c22f14b20db4533422f86d60ddc52d40db8432105c08b820880bb036c02e416982d2017200dc01b00b9089e727805c844b0ccc02e422387ce017210ec5cf00b9086671b805c842f0ebc02e42119ca60172104c49900b9081e243805c83f71bf402e41f58b3601720f6c66b00b907ae5eb805c83c72cac02e41e18b0201720efc47700b9074e272805c82c3058402e41b1836201720e8c70300b9073e472805c839b19e402e41cb8e6201720e0c6b900b906f64f0805c8377094402e41b996b201720dbc72d00b906ce61f805c8283050402e41af953a01720d5cb5300b906a660d805c8327307402e418b95aa01720c4cb5500b90616447805c83072d2c02e417f8bca01720bec68700b905c6257805c82df123c02e41638c5e01720abc63500b90556203805c8293100c02e41358972017207cc4b500b903de24a805c81d7124c02e40df89220172042ca0706f624d2026cb6d0d4e080a01ec05d092214145b58a7f0b1500b602e84910a0a121200ece5700b9001e02e8495060204cc02e804d060206fc003831711423992003c05d003a006c00382c9005a00f4042404d80ba006c003801d001205dc01e82bf00a20544016c05d06021254099805d0012006c016800100a2013429f8e52805b0174732805d003a002400d8301000a003420f80d3017200b41158182805b017425785150a2e118a00ec05d001205bc0b6801b003a00b406f892b01d6219c20e8171170e055472980f70382)))) (q (q (ReplayFast.packedGroup 6 0xcfc1018041028e01c43b58b95049a17f204bc315005a00a40c3800f00d62fb40368d7102ae01040e38096805b0304007818700d602e401683928183061c0358072805b02e4059802c8173052403940b3871e01ca016c02d016602e410188250a160c5c0d040b99bae0f24730847b038216b429d402d89ce0f246eb895b0086080c5a4852d005902ce0a3802c810b080c18b820105c607145638732801f003c0c3825b016501c606f81aa806b037c00a83a309a5003e007803502fa05240ef4035801e01c401a8085030e05241c2802300d60a42059c071006a003c042c1c1040e274203cc0df00f101c600783830a12052406f818700e201e600a8a7f0aaa14da038c3830292139c5af81c0806b061c038800f00f200d40c38bd1146634aa038c187001e01e40a4807106b60bac0358dfe80e3061c007814900e2037c00a84f3051901c606f807080f3052406f8509070613b400a8071874629fc2c78e60806b003c0a48187006a01141c280711bfd00d6007814905d6044c4f4401f802a156c0af400f803e061c1198035001e021200fc03500f221e41a8818713a2007c0394079974e0cba01ac1870a1214e42768035007600e201acb8510f2389c10883e900f9003e0c38b17030e096c00783bb00f1003e0078035030e096c03c40358166061c12d887913d200ec5fc80b9028200d411c8a330e4e24a45ce8cdf143a199a05cc18704b60cba059c879030e096c059400f90f2061c12d800f016713e44e8400f973200040068ba502e20d3400788c280f301e450d40998132273c0ca8197126d02664e78dc3125902061ca80da803b0074322815b172901e649a837d141d01c600d818705d60b441c98351003e23a453e406b803606c2033c0df026901866118c25178a17d4053405f899e3772010c4c11b45006e10581af0042015c00d824704960784065840c8037018402f82b3057207ec0b880f703260bdc08e801b063e0202030c0d50365017e010805700ce04a406a802100d6141c2858057002e07ec02f813100ce03b400d8bdf00c101ae00d802100be015c29b84ed0982019c09380f3094a005c0fd813101da17dc030c1190511017e02b81fb002e017c00d857280bf006c010805703f6019c094805f083a11140c980570056024c095873f104e028202fc1eb0042015c033812902e2064c0158a870259008600b80b30172015c01080b305ee006c07b805700be348c0c980791b5206cc08b8d1900e2047c0d78017017205c40358061047a342c18a832909161832030c01700ae026407980608173007c1a8817102de06bc20b8b9f0432045c21d40b38166005c02b801b003215cc1f040b383f60214059812101be06ac0b881fb076a089c22781e88167036405980df064206ac0fd8085071606a2059c1af0166049c094801702e2177c0c9811d00360354543812d0182029a059c0b3024e03c409480b9116102ce61e812701e604a45e380a708a22d44019853d069d026e2f48736812b196c41f408d8b920bbc0fb407d80ae1d9c09c8157102d01561ce812e8077055c059809500fa00ec43c808d00aa080a046c155012a2e640058ac28077023401d809a80fb023401d809b00fa02cc04a80f708fe05c463c407d818a01f405e847908ea023401d80b3012a015c11285b1029a21e41018e0100962c6c55540c5811a00ec0598095018a105c2d8814e818b03e4113409b8b62053203ec0b300760234062813f00ae0554023818b01362b646ba807d062e0804133811083170314059803b011a04fc0238155012a080c54f85ed029904fe04a85a90b0a1c540a640c58076055433740bb8e9a081466182dd012604ba05bc929168206e2046c03b0166055404a80570442073c372834b000e12fc0468431016e05c40f280c5150e06a205bc155012a073c02b803b01661b94003808d086208841a584bf0ed602dc0d480bb018b0b640aa80f70ada089423f85d1040902ee01d809502aa08845db834b097a073c23d813e816f025402b815505061c6405986e5000e02341108bb701ee15b450a812b1b522cdc05d872b0399023611081ed0316398c337403b811a015c04a80730166055401d826c811b02cc02b80951bde143c0aa80b7005202341a5806f0ed613d432c8041077e288c2ff8598816f02cc02b80951bde143c20240b382ae055406287db102a02cc05b84d90f8902de04a805702aa0a0c06287db102a34a4059805b01ee0f7405b8a84818b015c0aa864a8167015c0aa82830272205a046c165120d000e1758003089500c604a8057031600c414181df15fa227c6f5809b014900c6018813905421fba018c335011a025401881df15fa0312018c335006202542ef814b0bba02cc4b6403184fa00c2062c139018900c604a890d00ae0b242998095010616cc0d482d905b6062c01882c3161a305413f8461172500c60418057059214cc1618095062e05b467f85850352062c16d82dd03aa2b240188b7b15b209fc0728b630376258c225403180d200c2041c057059214cc16180950352023419a82db05b20b742d287cf053e05fc0ef8afd013e276c14d808305321d04031844a853f015c16481a905ba0b0c3e7818b012a1a0c052429b93b615d42fa4299840e0d9c027827e80bb051402e41cd8bf217a40e642979b1a0172146cb5f026909c613887348517) (q (ReplayFast.packedGroup 6 0x11e09e80f901ad00d60b88047006a0cf460c80f90895011e0b8871108e603e4225804f0c5a2cdc023403582e211cc23c8439006a0532028c1711cc5012e0b884730e2230540ad8047802609ba01fc139041100be3b7809f01421dfc216898080470e240d54015802a019c082885101d2005c03f8811162602343f640158bf2006c07e89b08007055c0658057002a008c0398047005e06fc370803b000600fc4548080808f01f400a802307d2015c039803b060a0bf40238003115208c40a18189073a02dc3b54047802a008c02b8073007e032a017c01501ee3874017403f800200ec001822f010221e40258ab8805f015c0118073002a00ec00188a904620a2c02a402381ee008c0e8802e8047032c07b8023008e00fc0e886a70d522ef41f24047807e008c0658057009e0d6c0288359009a00bc18b82850af900fe011801501ee032c02b82c7062e00fc02883590ada02fa01fc057058e0b2417e80cb0046005407b81d1062e02ac07b8b7b0e2203ec59b826703fe004c09b81bf012500be3b58057058e0a4c01f402384fa015c00a8283019600ec03680590102112c18b85a7008e00bc677802302ee014c6ec8df1018900be700802f0149008e065801504fa016418b803b00da112c2d380470102015c1418cef011e02ec0878ad90162008a047c057002a0a0c065811b01a607144e980c4808f015c5bd8711008e2cdc05d406d80ae100413e80cb00b20c5c03685a7040a339c16e8d5a80db09f402c80570802005407b80cb007634445f6806d0016075430b8d2280b3015c07640238ba60b2200ac109002a032c34c81630076015c00784c109920444011827d0a72026416382c90be235641098c5b02c1008e00a80cb00ae01cc6dc840100461c4c022808f1ab6060c16c82dd0b4a0812011c05700e605c420e82510076116c01180f51a9d005606581630076015c3b58109001e132400a80910b4e013402c8db90166339c047812280b3042403e803b00ae04f406a80590e71005601d80cb0d32042400784c1022203cc00a8c79089504460ae82cf02bd03ce079810980ae095a079c0cb0d32003c26084c91826015c200807300fa00ec5cd8d27070a2fb44e789e512ea0f4c4f1818d141903c601d81e281db0b1c149815081bf05bc20b8df481b71f6c1ec8aa5102a0d543e240cb80ae032c1418157015e0b2414e89fa81b336e40ad40cb813e032c4be807d0076283c1ea8a1e8197055c02b8461001e095a062c03b00ae174c164829d05d102e63b78273142502c601787e4815b105c081805b0a3e0594125895081570c5c1b386a90b3a0b8c39940a3982a06ca04ec0a115da0c5c295409b8d4e081c22e4095984217e2048c187001e130429c40678036187a02ec44d0d5100ae01586710456346a01ac04f166d00b60c88851080a06d45ca402188362eea00fc5e90856120c0848c34802b00544e88187001e112c663801e802b003c26081870042112c2e08341002a274400fc0df040e1a9c0ec8652802b003c26081870b822f44010844b02260d044f48239159618e2007c187001e01ac0168095002a007c0a48081089613ac6ca8cd300ce00d45e88b1c806b0b1c6ec809f0122028a00fc0ad002b0054007802d0076035a00ac02d001e00ec2258527010213ac01a83b900ba00540a2834100fa037c0c381ab0bea169c2a3801f05c60b8404d8b1d089623d4696807910a1026e0c381190302027204ac15700d602e4058802d001e05240408341015604f430f81871b2a03140c3808109d614dc2638cd316fe041c04a8bf7163902562468697002e09ec2eb82590dde192404d859707a21c0404a856f123103160c380fd07662c640d940b983f602c6055818702ae14ea056cbf1015700b4007844b029207a2038c1991399019e062806701560524016818700e202e40fe80ad032a066c4e781250d3501c60358071005a003c0c380b102f205dc0658397180e0262065c187024a2efc26a89cf032a36bc4fc40b1862e27a408c83e5040213b4283873c815703140a4802d00d60284058818f00b202ac038809f0efe2602058c067029201ac0c380b119a634b4065871b0159032e10782fd199d02c605080c5005a003c0a4806b072e026406580710b6a25940588be28197061c0488bd0818b00b4007814900d6031406580d5014205240c3806b005a003c03380c50e36032c06a80b9041e0c5c0fc82fd05c9035649d893307a224c2065c2a9054a1e42062c02d125902e60c389e9181a0462038c0590edd019e0c3806b05260524016806b030e24b44fc80671402016417480ad0ede16d42cb8d1d13fe163c08c40678292003c01681871b2900f60c38d5517962e52016c18700d602e4016806700e600f40388877018a36e40ad807d001e032c19e8079172616cc1e181f4819700f40c3806b017201cc038800f072503163b586310c8901e6233844307a617a45314071817202cc038403d830e01ac016800f007a01e46dc807301720e4c19e80a103ea03061e1819c80f301ac0c3802d0cce21dc4be403d80f200b40c3806b016602e401e806716fe025e4288173098501e60c3806b016602e406f84e7051901c6293852d00f1019e0b8818700d602e40334023804a0d040118d11078e326c69585fb079100b604b802d0052061c007806b017201cc5f6806d1ae2) (ReplayFast.packedGroup 6 0x16f2000c00101bd004e00980ac80bb004c030405b8026093a02cc0130411015e009828e80ab004c292405380261dba028c0011b6d013e0098100809b004c00081d28097004c0b9404980262f12023c00112c100fe00986668077004c59d4039802615ca01ac013103d00ce000847e8063004c050400d8026203c4038805001a2042017c013102e208440f800d102900160358005160500b6000817e80572ad4003401f8002070200ec1fb0a3d006e0098638803300040c240038006352a00ac1691bd10016077800480270004078400d8af60fdc2a58d8b059601d2000c00102e2007400a83130002006417b80130036003450f8935144619d40b9401d8bd2007200dc157000100360008171001a003e3008014801b0004050831505ee03e40d980c70c82005c0c9806715d62bb400e801b1b9a00340eb8b0709c6001c00780ff04f201c200ec17110a1004e1918000801b3084000c17104160002004cbe918721c6a000c009000204e40b181710ed6000439c8be50cbd00063b0800900fa000c01d81710ed600041f483e3011a20542b281630f8a208455282f10fb6007c10b8010800305c43b5803b0bd2000453685f9001a004c04f8d290486263a009c00302e2329c3e78b7b02f500362f4803b14da15e428d807d000600ec2f481710bf22e4c14384610b6e16fc0b6827501ce08340468a6a801305c43b585e90012205c40f82090af6088a004c00902721d9a004c009061605c43b58b3b027211a40b582830e7200bc3ab8519042e147a004c30b000205c43b58473167604e419a83ed08d232c40b58283005e1d5c5f285490a32147c0a4808b0eba2d7c11f84cd12c630c2000c0010012003431c803b006900360b8874f02c603e41ff802d01010026006816300020024006803b000614cc0b8801303e6112c688892109e20d3c03182550105004e000800d001200ec0018533003a16940b8876b040e080c009401d88e62b647008aab124236c2006c009000205c400680f90c720cd449081f319a200745cd8367009a2e14027802f02e61a5a00ec2070c720cd42848159040600bc01f8a0e801b03e4000800905920bf40d4892102c2037416381710c7202a4148840108da27ac5b48b7f00b2025a004c0010012003423981710e221e6407e826b16f61dac23d84790c72000c15685df1632170c46080510ab20a5c009c73900fa04e406d400d990a3942004c00102e21dac23d8473001205241e383c50796003431c8a03060a32144e4871701ca227c16182c905ea32fc5768ad906ce2b5c233803f005d003600081710ed6058c39c8001001a258c001400d800605c43b58107018e316c006807f02160ab40a58954801b26ec05a8916801303e400480af05910026004800102e21dac23c801d055a003431c807d0a6616cc00982dd183e11845c98ac1013601e2009c07d02e211cc09981a9113e00ac1b08052801b05c46f4873b060a27246648013001a07cc6558366803b05c423c85f90586058417e823b045a32140688237035234bc01881710bf211e431c85330b660d8400e868e8063018c6d48cf30632070c22280c280130004239809f15b238045558b1b00ee2854024826f00120c0411b8cf2800305c43b5847b08e611e40008d65082a00cc07c8039000601f42998063008e26b41b085b30096072458982c300aa2d74018405582e20454029c461172601e2023c001007200cc07c800300c614cc0b1804712c60e4a023c17108e611e471f821d06ce10dc264823b09dd00e607c8033000211cc23c8d65082a11ec31c813b007208d46d38063035a0b0c025863902e22cec1828167049e067201cc47908e611ec07c80330c7204ec13c800102e21dac5b88621086e2d3c1c28c1508ce17e4132825f167e15b40ee403381f200040b88ba7176a10146f7819108e611e46b2841516260b0c0198639006b01f41f48a0e806705c4239816314060c1419a8b3b049e03045d4400181f20004019803505d600e419e8283091a05c4253403982e21dac0f3844b02e20d7c5ce876b0072000c6c6842d09a100e62258171174a0bac31c80b916ea0cd2000c03302e211ec23984790bf21964134826504be03e422582eb00ba313c289800b00020cf45b18b4f0072000c1568003008e16446494047800600c468d8e6d0b6500e60b8844b0a262d8c57d844b02e218e402681dc806703e42d58171006629dc3b58035008e119c04084eb013e014c0d18279027a00e457f808480a70c5c00181a5158209fc17181f0808f05c40198a770102027c02380030a66035a023c1710a0e17d426785f904d22ebc2758afb15e2376419e8571139218e2019c519050205c43b5847308f2011c2fc8659175e09a421b803315f62bc4101833d04f226340e58d28806705c4023827108f211cc5d78437006617e41348035000614cc627839d00a6034c1144047806a05c43b5804700aa0a0c02b8467027a09ca02bc47308f208445b7805b086d01560b8876b006a011c239847900aa08445b7843700ae016e23d8b7103790156233808104f20cf402d87be808f05c4001807d0a5214cc1af8078806b05c438880fd04c60974135803500aa011c07c8081176e01b4046c533000501b60b8876b00af09e402b4059813a080a02bc5e914d9011e0b880fd04c609741358035008e01560b885090531))) (q (ReplayFast.packedGroup 5 0x5c0028103000605bc000885101b2003c1898013002a006c0638025087e35c4005804505ee064c320802d0032075c02d8ce7172a097c1c88d2303b600f200dc00500060024676802c802b010c5f6843f005210f2009c00f00261c8402180e28007001c00181b28027091400740038206001c00b80050ff2267c012843f1ae22fb40228721001e117c0fd8253008e019400180490096287401f89928013001c08180090036004c00e8001002a267c0128bed002e1c846c340158206006c00e80010012004c00380150cca13dc1798d86803b004c003801d01c206ca00ec015000e00243328e5f0a79004e0038017000e006c0048013020600042db8af51cbe17da00dc00900360054323401b800e00242fc85b708a6028c3904009800e040c00d800f0626002400e815b01b2305410a82b104ee05d40cf82f31b9e177a00ec009000e006c00785e300250026003801b001e05bc00485e3002e06cc0c9805f005a10cc03d803280130014081815b182a0024010401b800a006c0dc83890059006e00d8005003a117c5f38022803b001c081804110ce06ca00dc0070626005454585de802b005c0034013802e177a002c103000e00140b2800f020600140b2819100e6001c158802716ee040c0398043034e01bc01484048023397c0074005820601cc0038261000a2f7415b804b0062160a004c38d0059001e0048139006a001c00c80130a3e0ff43b585e915ce205a003c139102a006c00480110bb21fbc00a80071389005640a80350f8a015c17688171b1612a416980610d8900460048b130ed604e42558815006a0fdc00d87ef0542184c400801100561f6c348870718c900462f48035102a1f1402b82ed00221bd416b4011806a18fc2de82d3019e205a004c139001200bc1aa80110012040c09c803b1042007c3e2851f07fa1202004c139006a002440a8011091200543e28057010e205c25486cd1a05005609c8009002a00743ed8035102a0fdc01588010bd600dc02a802b10020c3c0df81ef006a205419381531512022430d824900c6344c3158816806f04e40048015003a1f6c17f8037047e33ca00ec9a11029005600480eb02060cd450180151bd6386c05e88bd075200ca004c1390206004440b84ad00da214403885c5001227b44004009801200d440b857b00b200742cf400980e2171401a88170af612b436186c71522190c3128c450bce1f6c0fd8cc90aee147c07a860f05020022038c035102e15ec4e48acb0a921f1467e8d8b0d8a0b4c165824080db00d440b857b04360c9437c86c900da17144e4854919f901b601a88170af60c9437b86430bd2043430540618c7e) (q (ReplayFast.packedGroup 2 0x334006800b0012000c002800100d2040c58c853f01ee01440d5400d800e002c00280090002018c00b82b7032603440fd8e5f10fe013c01c800d052a2922005c1b3000d00260008011000d000e0168005072200240008007071a06dc00782b1014e052400b8cf1012a0174027821f05422922000c0070012) (ReplayFast.packedGroup 1 0x18001000a01ac141400587ba0524000806b00a6147c002400380060132002c0030002014c3b080c90ecd000e0338001800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21836 : (runProg 6 (evenMask 217) (s21836,get4 s21836 0) p21836).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h15 h24 h44 h60 h63 h64 h78 h79 h80 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R (R (R (R Z6465 u24 24) u44 44) u88 88) u108 108)
  have u77 := (R (R (R (R Z6466 u24 24) u44 44) u88 88) u108 108)
  have u125 := (R (R (R (R Z6468 u24 24) u44 44) u88 88) u108 108)
  have u16 := (R (R (R (R (R Z7427 u24 24) u44 44) u80 80) u88 88) u108 108)
  have u128 := (R (R (R (R (R Z7672 u24 24) u44 44) u64 64) u88 88) u108 108)
  have good : Claims4 f s21836 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5247 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1196 u88 88),(R (R Z7639 u24 24) u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2051,(R u60 Z3056 60)⟩,⟨⟨(R u65 Z239 65),Z5401,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1413,Z2329,Z3632⟩,⟨⟨(R Z564 u79 79),Z5800,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u93 (R u78 Z1534 78) 93),(R u49 Z2590 49),(R (R Z4056 u15 15) u79 79)⟩,⟨⟨Z985,(R (R Z7114 u24 24) u88 88),Z985,Z985⟩,Z1845,(R u63 Z2807 63),Z4974⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5266 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1321,(R (R (R (R Z7670 u24 24) u44 44) u88 88) u108 108),Z1321,Z1321⟩,(R u109 Z2128 109),(R u128 Z3199 128)⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z5532,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,(R u60 Z1429 60),(R u109 (R u78 Z2365 78) 109),Z3710⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z6795,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u128 Z1645 128),(R u60 Z2646 60),(R (R Z4220 u15 15) u79 79)⟩,⟨⟨Z1019,(R (R Z7181 u44 44) u108 108),Z1019,Z1019⟩,(R u45 Z1885 45),(R (R Z2866 u24 24) u64 64),Z5037⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5287 u15 15) u79 79) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1354,(R (R Z7705 u44 44) u108 108),Z1354,Z1354⟩,Z2189,Z3331⟩,⟨⟨(R u65 Z447 65),Z5606,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1461 u124 124),(R u113 Z2508 113),Z3810⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6829,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1751,(R u113 Z2714 113),Z4426⟩,⟨⟨(R u93 Z1076 93),(R (R Z7380 u44 44) u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z1968,(R u113 Z2939 113),(R (R Z5209 u15 15) u79 79)⟩⟩,⟨⟨⟨Z176,Z5325,Z176,Z176⟩,⟨Z1391,(R (R Z7779 u44 44) u108 108),Z1391,Z1391⟩,(R Z2240 u108 108),Z3534⟩,⟨⟨(R u78 Z504 78),Z5715,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u93 Z1490 93),(R u49 Z2530 49),Z3868⟩,⟨⟨Z933,(R (R Z6974 u24 24) u88 88),Z933,Z933⟩,(R Z1813 u103 103),Z2774,(R (R Z4926 u15 15) u79 79)⟩,⟨⟨(R Z1142 u88 88),(R (R Z7567 u24 24) u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,Z2033,(R Z2996 u124 124),(R (R (R Z5227 u15 15) u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5251 u15 15) u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1200,(R (R Z7652 u24 24) u88 88),Z1200,Z1200⟩,Z2073,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u78 Z281 78),Z5432,(R u78 Z281 78),(R u78 Z281 78)⟩,(R u60 Z1417 60),(R u45 Z2334 45),Z3653⟩,⟨⟨Z568,Z5839,Z568,Z568⟩,(R u29 Z1554 29),(R u113 Z2604 113),(R (R Z4192 u15 15) u79 79)⟩,⟨⟨Z991,Z7126,Z991,Z991⟩,Z1851,(R Z2835 u127 127),Z4991⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5271 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1333,(R (R Z7675 u24 24) u88 88),Z1333,Z1333⟩,(R Z2158 u44 44),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z5543 u103 103),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,(R u60 Z1433 60),(R u63 (R u45 Z2385 45) 63),Z3722⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z6807,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,(R u113 (R u65 Z1695 65) 113),Z2661,(R (R Z4232 u15 15) u79 79)⟩,⟨⟨Z1029,(R (R Z7313 u44 44) u108 108),Z1029,Z1029⟩,(R Z1920 u103 103),Z2872,(R (R Z5195 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5293 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1358,(R (R Z7713 u44 44) u108 108),Z1358,Z1358⟩,(R Z2213 u44 44),Z3341⟩,⟨⟨Z475,(R Z5626 u103 103),Z475,Z475⟩,(R Z1465 u124 124),(R u113 Z2512 113),Z3829⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6837,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1760,Z2734,Z4546⟩,⟨⟨(R u93 Z1088 93),Z7495,(R u93 Z1088 93),(R u93 Z1088 93)⟩,Z1973,(R u60 Z2959 60),(R (R Z5213 u15 15) u79 79)⟩⟩,⟨⟨⟨Z183,Z5345,Z183,Z183⟩,⟨Z1395,(R (R Z7799 u44 44) u108 108),Z1395,Z1395⟩,(R u45 Z2299 45),Z3563⟩,⟨⟨Z522,(R Z5726 u103 103),Z522,Z522⟩,(R u29 Z1502 29),(R u113 Z2550 113),Z3876⟩,⟨⟨Z959,(R (R Z6978 u24 24) u88 88),Z959,Z959⟩,Z1818,Z2778,(R (R Z4930 u15 15) u79 79)⟩,⟨⟨(R Z1147 u88 88),(R (R Z7572 u24 24) u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u8 Z2037 8),(R u63 (R u60 Z3005 60) 63),(R (R Z5231 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5256 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1286 93),(R (R Z7661 u24 24) u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R Z2081 u72 72) u103 103),Z3158⟩,⟨⟨(R u78 Z293 78),Z5444,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1421,(R u109 Z2357 109),Z3675⟩,⟨⟨(R u16 Z576 16),Z6753,(R u16 Z576 16),(R u16 Z576 16)⟩,(R u63 (R u29 Z1568 29) 63),(R u113 Z2614 113),(R (R Z4200 u15 15) u79 79)⟩,⟨⟨Z998,(R (R Z7152 u44 44) u108 108),Z998,Z998⟩,Z1863,(R (R Z2839 u103 103) u127 127),(R Z5004 u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5277 u15 15) u79 79) u103 103),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1343,(R (R Z7680 u24 24) u88 88),Z1343,Z1343⟩,Z2171,(R u128 Z3305 128)⟩,⟨⟨(R u8 Z366 8),Z5572,(R u8 Z366 8),(R u8 Z366 8)⟩,Z1444,Z2435,Z3759⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R Z6820 u24 24) u88 88),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,Z1712,Z2670,(R (R Z4240 u15 15) u79 79)⟩,⟨⟨(R Z1037 u88 88),(R (R Z7341 u24 24) u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z1946,(R u128 Z2883 128),(R (R Z5199 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5299 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1369,(R (R Z7734 u44 44) u108 108),Z1369,Z1369⟩,Z2231,Z3495⟩,⟨⟨(R u78 Z491 78),Z5645,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u29 Z1473 29),(R u113 Z2516 113),Z3854⟩,⟨⟨Z907,(R (R Z6863 u44 44) u108 108),Z907,Z907⟩,Z1765,Z2754,Z4616⟩,⟨⟨(R Z1116 u24 24),(R (R Z7506 u24 24) u88 88),(R Z1116 u24 24),(R Z1116 u24 24)⟩,Z1983,Z2979,(R (R Z5217 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5357,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1404,Z7815,Z1404,Z1404⟩,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3572⟩,⟨⟨Z547,Z5738,Z547,Z547⟩,(R u29 Z1509 29),(R u113 Z2554 113),Z3880⟩,⟨⟨Z969,(R (R Z7002 u44 44) u108 108),Z969,Z969⟩,Z1824,Z2783,(R (R Z4935 u15 15) u79 79)⟩,⟨⟨(R Z1170 u24 24),Z7586,(R Z1170 u24 24),(R Z1170 u24 24)⟩,(R u8 Z2043 8),Z3041,(R (R Z5237 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5261 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1299 93),(R (R Z7665 u24 24) u88 88),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u109 Z2115 109),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z5465 u103 103),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,Z1425,(R u109 Z2361 109),Z3688⟩,⟨⟨Z594,Z6774,Z594,Z594⟩,(R (R Z1604 u79 79) u127 127),Z2628,(R (R Z4210 u15 15) u79 79)⟩,⟨⟨Z1005,Z7161,Z1005,Z1005⟩,(R Z1868 u108 108),Z2846,Z5025⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5281 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1348,Z7689,Z1348,Z1348⟩,(R Z2184 u108 108),(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩,⟨⟨(R u65 Z434 65),Z5593,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1451,(R (R Z2483 u80 80) u108 108),Z3763⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (R Z6824 u24 24) u88 88),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,Z1736,(R Z2678 u124 124),Z4324⟩,⟨⟨(R Z1041 u88 88),(R (R Z7363 u44 44) u108 108),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z1957,(R u113 Z2927 113),(R (R Z5203 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z5308 u15 15) u79 79),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1383,(R (R Z7769 u44 44) u108 108),Z1383,Z1383⟩,(R Z2236 u108 108),Z3528⟩,⟨⟨(R u78 Z498 78),Z5670,(R u78 Z498 78),(R u78 Z498 78)⟩,(R u93 Z1484 93),(R u113 Z2521 113),Z3861⟩,⟨⟨Z927,Z6872,Z927,Z927⟩,Z1800,Z2769,(R (R Z4922 u15 15) u79 79)⟩,⟨⟨(R Z1121 u24 24),(R (R Z7515 u44 44) u108 108),(R Z1121 u24 24),(R Z1121 u24 24)⟩,Z2001,Z2991,(R (R Z5223 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5378,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1409,(R (R Z7828 u44 44) u108 108),Z1409,Z1409⟩,(R u109 Z2318 109),Z3614⟩,⟨⟨(R Z559 u79 79),(R Z5766 u103 103),(R Z559 u79 79),(R Z559 u79 79)⟩,(R u93 Z1530 93),(R u113 Z2558 113),Z3884⟩,⟨⟨Z980,(R (R Z7107 u24 24) u88 88),Z980,Z980⟩,Z1831,Z2787,Z4947⟩,⟨⟨Z1187,(R (R Z7635 u24 24) u88 88),Z1187,Z1187⟩,Z2047,(R (R Z3048 u124 124) u127 127),(R (R Z5241 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5248 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1197 u88 88),(R (R Z7640 u24 24) u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2067,(R u60 Z3061 60)⟩,⟨⟨(R Z244 u77 77),Z5404,(R Z244 u77 77),(R Z244 u77 77)⟩,Z1414,(R u45 Z2330 45),Z3635⟩,⟨⟨Z565,Z5802,Z565,Z565⟩,(R u93 Z1535 93),(R u49 Z2591 49),Z4070⟩,⟨⟨Z986,(R (R Z7115 u24 24) u88 88),Z986,Z986⟩,Z1847,Z2817,Z4979⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5268 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1322,(R (R (R (R Z7671 u24 24) u44 44) u88 88) u108 108),Z1322,Z1322⟩,Z2133,(R Z3209 u125 125)⟩,⟨⟨(R u8 Z354 8),(R Z5534 u103 103),(R u8 Z354 8),(R u8 Z354 8)⟩,Z1430,Z2382,Z3713⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z6799 u44 44) u108 108),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,(R (R Z1653 u80 80) u88 88),(R u60 Z2648 60),(R (R (R Z4224 u15 15) u79 79) u103 103)⟩,⟨⟨Z1023,(R (R (R (R Z7231 u24 24) u44 44) u88 88) u108 108),Z1023,Z1023⟩,(R u109 Z1905 109),Z2867,Z5049⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5288 u15 15) u79 79) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1355,Z7706,Z1355,Z1355⟩,Z2209,Z3333⟩,⟨⟨(R u65 Z452 65),Z5613,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1462 u124 124),(R u113 Z2509 113),Z3826⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6831,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1752,(R u113 Z2719 113),Z4444⟩,⟨⟨(R u93 Z1077 93),(R (R Z7381 u44 44) u108 108),(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z1969,(R Z2942 u125 125),(R (R Z5210 u15 15) u79 79)⟩⟩,⟨⟨⟨Z177,Z5340,Z177,Z177⟩,⟨Z1392,(R (R Z7780 u44 44) u108 108),Z1392,Z1392⟩,Z2241,Z3536⟩,⟨⟨Z505,(R Z5717 u103 103),Z505,Z505⟩,(R u93 Z1493 93),(R u49 Z2531 49),Z3873⟩,⟨⟨Z934,(R (R (R (R Z6975 u24 24) u44 44) u88 88) u108 108),Z934,Z934⟩,(R Z1814 u103 103),Z2775,(R (R Z4927 u15 15) u79 79)⟩,⟨⟨(R Z1143 u88 88),(R (R Z7569 u24 24) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u8 Z2034 8),Z2997,(R (R Z5228 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5252 u15 15) u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1254,(R (R (R (R Z7653 u24 24) u44 44) u88 88) u108 108),Z1254,Z1254⟩,(R (R Z2078 u72 72) u103 103),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R u78 Z282 78),Z5433,(R u78 Z282 78),(R u78 Z282 78)⟩,Z1418,(R u45 Z2335 45),Z3671⟩,⟨⟨(R u16 Z570 16),Z5845,(R u16 Z570 16),(R u16 Z570 16)⟩,(R u63 (R u29 Z1557 29) 63),(R u113 Z2605 113),(R (R Z4194 u15 15) u79 79)⟩,⟨⟨Z992,(R (R Z7138 u44 44) u108 108),Z992,Z992⟩,Z1854,(R Z2836 u103 103),Z4997⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5272 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1335,(R (R Z7676 u24 24) u88 88),Z1335,Z1335⟩,(R Z2159 u44 44),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u8 Z360 8),Z5549,(R u8 Z360 8),(R u8 Z360 8)⟩,Z1440,(R u63 (R u45 Z2394 45) 63),Z3733⟩,⟨⟨(R u78 Z714 78),Z6812,(R u78 Z714 78),(R u78 Z714 78)⟩,(R u113 (R u65 Z1701 65) 113),Z2664,(R (R Z4234 u15 15) u79 79)⟩,⟨⟨Z1030,(R (R Z7320 u24 24) u88 88),Z1030,Z1030⟩,Z1924,(R u128 Z2874 128),(R (R Z5196 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5294 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1359,(R (R Z7714 u44 44) u108 108),Z1359,Z1359⟩,(R Z2214 u44 44),Z3392⟩,⟨⟨(R u78 Z486 78),Z5632,(R u78 Z486 78),(R u78 Z486 78)⟩,(R u29 Z1468 29),(R u113 Z2513 113),Z3830⟩,⟨⟨Z883,(R (R Z6841 u44 44) u108 108),Z883,Z883⟩,Z1761,Z2748,Z4574⟩,⟨⟨Z1091,(R (R Z7501 u24 24) u88 88),Z1091,Z1091⟩,Z1974,(R u60 Z2962 60),(R (R (R Z5214 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨Z187,Z5347,Z187,Z187⟩,⟨Z1396,(R (R Z7800 u44 44) u108 108),Z1396,Z1396⟩,(R u45 Z2302 45),Z3564⟩,⟨⟨Z541,(R Z5727 u103 103),Z541,Z541⟩,(R u29 Z1504 29),(R u113 Z2551 113),Z3877⟩,⟨⟨Z960,(R (R Z6980 u24 24) u88 88),Z960,Z960⟩,Z1819,Z2780,(R (R Z4931 u15 15) u79 79)⟩,⟨⟨Z1148,(R (R Z7575 u24 24) u88 88),Z1148,Z1148⟩,(R u8 Z2039 8),(R u63 (R u60 Z3006 60) 63),(R (R Z5233 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5258 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1287 93),(R (R Z7662 u24 24) u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2082 u72 72),(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R Z296 u72 72),Z5454,(R Z296 u72 72),(R Z296 u72 72)⟩,(R u60 Z1422 60),(R u109 Z2358 109),Z3677⟩,⟨⟨Z579,(R (R Z6757 u44 44) u108 108),Z579,Z579⟩,(R u93 Z1580 93),(R u113 Z2615 113),(R (R Z4202 u15 15) u79 79)⟩,⟨⟨Z999,(R (R Z7154 u44 44) u108 108),Z999,Z999⟩,(R Z1865 u108 108),Z2840,Z5007⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5278 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1344,(R (R Z7682 u24 24) u88 88),Z1344,Z1344⟩,Z2172,(R u128 Z3306 128)⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z5573,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,Z1445,(R (R Z2456 u44 44) u64 64),Z3760⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z6821 u24 24) u88 88),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,Z1723,Z2673,(R (R Z4246 u15 15) u79 79)⟩,⟨⟨(R Z1038 u88 88),(R (R Z7346 u44 44) u108 108),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z1948,(R Z2889 u88 88),(R (R (R Z5200 u15 15) u79 79) u103 103)⟩⟩,⟨⟨⟨Z139,(R (R Z5301 u15 15) u79 79),Z139,Z139⟩,⟨Z1370,(R (R Z7741 u44 44) u108 108),Z1370,Z1370⟩,Z2232,Z3498⟩,⟨⟨(R u78 Z492 78),Z5658,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u29 Z1474 29),(R u113 Z2517 113),Z3858⟩,⟨⟨Z920,(R (R Z6865 u44 44) u108 108),Z920,Z920⟩,Z1770,Z2759,(R Z4644 u103 103)⟩,⟨⟨(R Z1117 u24 24),(R (R Z7507 u24 24) u88 88),(R Z1117 u24 24),(R Z1117 u24 24)⟩,Z1984,Z2982,(R (R Z5218 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5359,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1406,(R (R Z7820 u44 44) u108 108),Z1406,Z1406⟩,(R u109 Z2313 109),Z3575⟩,⟨⟨Z548,Z5745,Z548,Z548⟩,(R u93 Z1527 93),(R u113 Z2555 113),Z3881⟩,⟨⟨Z970,(R (R Z7061 u44 44) u108 108),Z970,Z970⟩,Z1825,Z2784,Z4939⟩,⟨⟨(R Z1172 u24 24),(R (R Z7598 u44 44) u108 108),(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2044,Z3045,(R (R Z5238 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5262 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1304,(R (R (R (R Z7667 u24 24) u44 44) u88 88) u108 108),Z1304,Z1304⟩,(R u109 Z2116 109),(R u128 Z3195 128)⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z5469,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,(R u60 Z1426 60),(R u109 (R u78 Z2362 78) 109),Z3691⟩,⟨⟨Z599,Z6777,Z599,Z599⟩,Z1606,(R u60 Z2633 60),(R (R Z4212 u15 15) u79 79)⟩,⟨⟨Z1009,Z7163,Z1009,Z1009⟩,(R Z1869 u108 108),Z2852,(R Z5030 u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5283 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1349,(R (R Z7690 u44 44) u108 108),Z1349,Z1349⟩,(R Z2185 u108 108),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R u65 Z440 65),Z5598,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1453,(R u49 Z2505 49),Z3765⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z6825 u24 24) u88 88),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,Z1737,(R Z2679 u124 124),Z4326⟩,⟨⟨Z1042,(R (R Z7370 u44 44) u108 108),Z1042,Z1042⟩,Z1962,(R u113 Z2928 113),(R (R Z5204 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5317,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1388,(R (R Z7776 u44 44) u108 108),Z1388,Z1388⟩,(R Z2237 u108 108),Z3530⟩,⟨⟨Z501,(R Z5672 u103 103),Z501,Z501⟩,(R u93 Z1485 93),Z2522,Z3863⟩,⟨⟨Z930,(R (R Z6889 u24 24) u88 88),Z930,Z930⟩,Z1801,Z2770,(R (R Z4923 u15 15) u79 79)⟩,⟨⟨Z1127,Z7516,Z1127,Z1127⟩,Z2002,(R Z2993 u124 124),(R (R Z5224 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5380,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1410,(R (R Z7830 u44 44) u108 108),Z1410,Z1410⟩,(R u109 Z2319 109),Z3615⟩,⟨⟨(R Z560 u79 79),Z5784,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u93 Z1531 93),Z2575,Z3885⟩,⟨⟨Z981,(R (R Z7110 u24 24) u88 88),Z981,Z981⟩,Z1834,(R u63 Z2795 63),Z4956⟩,⟨⟨Z1191,(R (R (R (R Z7636 u24 24) u44 44) u88 88) u108 108),Z1191,Z1191⟩,(R u8 Z2048 8),(R (R Z3050 u124 124) u127 127),(R (R Z5242 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5249 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1198 u88 88),(R (R Z7641 u24 24) u88 88),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2068,(R u60 Z3067 60)⟩,⟨⟨Z247,Z5413,Z247,Z247⟩,Z1415,(R u45 Z2331 45),Z3639⟩,⟨⟨(R u16 Z566 16),(R Z5823 u103 103),(R u16 Z566 16),(R u16 Z566 16)⟩,(R u93 (R u78 Z1536 78) 93),(R u113 Z2602 113),Z4078⟩,⟨⟨Z988,(R (R Z7116 u24 24) u88 88),Z988,Z988⟩,Z1848,Z2820,Z4980⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5269 u15 15) u79 79) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1329,(R (R Z7673 u24 24) u88 88),Z1329,Z1329⟩,Z2156,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z5536,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,(R u60 Z1431 60),(R u45 Z2383 45),Z3716⟩,⟨⟨(R Z615 u108 108),Z6800,(R Z615 u108 108),(R Z615 u108 108)⟩,(R u49 (R u1 Z1669 1) 49),Z2651,(R (R Z4226 u15 15) u79 79)⟩,⟨⟨Z1024,(R (R Z7258 u44 44) u108 108),Z1024,Z1024⟩,(R u109 Z1906 109),(R u128 Z2868 128),(R (R Z5193 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5290 u15 15) u79 79) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1356,Z7709,Z1356,Z1356⟩,(R Z2210 u44 44),Z3335⟩,⟨⟨(R Z455 u77 77),Z5615,(R Z455 u77 77),(R Z455 u77 77)⟩,(R Z1463 u124 124),(R u113 Z2510 113),Z3827⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z6832 u44 44) u108 108),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1755,(R u113 Z2726 113),Z4454⟩,⟨⟨(R u93 Z1082 93),(R (R Z7489 u24 24) u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z1971,Z2946,(R (R Z5211 u15 15) u79 79)⟩⟩,⟨⟨⟨Z181,Z5341,Z181,Z181⟩,⟨Z1393,Z7787,Z1393,Z1393⟩,(R u45 Z2297 45),Z3540⟩,⟨⟨Z509,Z5719,Z509,Z509⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u49 Z2532 49),Z3874⟩,⟨⟨Z936,(R (R Z6976 u24 24) u88 88),Z936,Z936⟩,Z1815,Z2776,(R (R Z4928 u15 15) u79 79)⟩,⟨⟨(R Z1144 u88 88),(R (R Z7570 u24 24) u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,Z2035,(R Z2998 u124 124),(R (R Z5229 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5253 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1255 29),(R (R Z7654 u24 24) u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R (R Z2079 u72 72) u103 103),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R u78 Z290 78),Z5438,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1419,(R u45 Z2337 45),Z3672⟩,⟨⟨(R u16 Z571 16),(R (R Z6719 u24 24) u88 88),(R u16 Z571 16),(R u16 Z571 16)⟩,(R u29 Z1564 29),(R u113 Z2612 113),(R (R Z4196 u15 15) u79 79)⟩,⟨⟨Z993,(R (R Z7145 u44 44) u108 108),Z993,Z993⟩,Z1857,(R (R Z2837 u103 103) u127 127),Z5000⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5273 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1336,(R (R Z7678 u24 24) u88 88),Z1336,Z1336⟩,(R Z2160 u44 44),(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z5560 u103 103),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,Z1441,(R u63 (R u45 Z2396 45) 63),Z3756⟩,⟨⟨(R u78 Z715 78),(R (R Z6818 u24 24) u88 88),(R u78 Z715 78),(R u78 Z715 78)⟩,(R u113 (R u65 Z1704 65) 113),Z2666,(R (R Z4236 u15 15) u79 79)⟩,⟨⟨Z1035,(R (R Z7332 u24 24) u88 88),Z1035,Z1035⟩,Z1930,(R u128 Z2877 128),(R (R Z5197 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5296 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1360,(R (R Z7715 u44 44) u108 108),Z1360,Z1360⟩,Z2229,Z3488⟩,⟨⟨Z488,Z5633,Z488,Z488⟩,(R u29 Z1469 29),(R u113 Z2514 113),Z3831⟩,⟨⟨Z894,(R (R Z6849 u44 44) u108 108),Z894,Z894⟩,Z1762,Z2749,Z4582⟩,⟨⟨Z1095,(R (R Z7504 u24 24) u88 88),Z1095,Z1095⟩,Z1975,Z2965,(R (R Z5215 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5350,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1401,(R (R Z7801 u44 44) u108 108),Z1401,Z1401⟩,(R u45 Z2303 45),Z3566⟩,⟨⟨Z542,(R Z5728 u103 103),Z542,Z542⟩,(R u29 Z1505 29),(R u113 Z2552 113),Z3878⟩,⟨⟨Z967,Z6989,Z967,Z967⟩,Z1821,Z2781,(R (R Z4932 u15 15) u79 79)⟩,⟨⟨Z1161,(R (R Z7576 u24 24) u88 88),Z1161,Z1161⟩,(R u8 Z2040 8),(R u60 Z3009 60),(R (R Z5235 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5259 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1292 93),(R (R Z7663 u24 24) u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u45 Z2084 45),(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z300,Z5458,Z300,Z300⟩,(R u60 Z1423 60),(R u109 (R u78 Z2359 78) 109),Z3680⟩,⟨⟨(R u16 Z582 16),Z6768,(R u16 Z582 16),(R u16 Z582 16)⟩,(R u93 Z1581 93),(R u113 Z2616 113),(R (R Z4206 u15 15) u79 79)⟩,⟨⟨Z1003,(R (R Z7155 u44 44) u108 108),Z1003,Z1003⟩,(R Z1866 u108 108),Z2841,Z5017⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5279 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1345,(R (R Z7683 u24 24) u88 88),Z1345,Z1345⟩,Z2182,(R u128 Z3310 128)⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z5587,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,Z1447,(R u128 Z2469 128),Z3761⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R (R (R Z6822 u24 24) u44 44) u88 88) u108 108),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,Z1733,(R Z2675 u124 124),(R (R Z4248 u15 15) u79 79)⟩,⟨⟨Z1039,Z7351,Z1039,Z1039⟩,Z1951,Z2893,(R (R Z5201 u15 15) u79 79)⟩⟩,⟨⟨⟨Z141,(R (R Z5303 u15 15) u79 79),Z141,Z141⟩,⟨Z1380,(R (R Z7748 u44 44) u108 108),Z1380,Z1380⟩,Z2233,Z3500⟩,⟨⟨(R u78 Z496 78),(R Z5664 u103 103),(R u78 Z496 78),(R u78 Z496 78)⟩,(R u29 Z1477 29),(R u113 Z2518 113),Z3859⟩,⟨⟨Z921,(R (R Z6866 u44 44) u108 108),Z921,Z921⟩,Z1789,Z2763,Z4668⟩,⟨⟨(R Z1118 u24 24),(R (R Z7508 u24 24) u88 88),(R Z1118 u24 24),(R Z1118 u24 24)⟩,Z1987,Z2989,(R (R Z5220 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5368,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1407,(R (R Z7821 u44 44) u108 108),Z1407,Z1407⟩,(R u109 Z2314 109),Z3589⟩,⟨⟨Z554,(R Z5761 u103 103),Z554,Z554⟩,(R u93 Z1528 93),(R u113 Z2556 113),Z3882⟩,⟨⟨Z971,(R (R Z7083 u24 24) u88 88),Z971,Z971⟩,Z1828,Z2785,Z4940⟩,⟨⟨(R Z1173 u24 24),(R (R Z7633 u24 24) u88 88),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R u8 Z2045 8),(R (R Z3046 u124 124) u127 127),(R (R (R Z5239 u15 15) u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5263 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,(R (R (R (R Z7668 u24 24) u44 44) u88 88) u108 108),Z1307,Z1307⟩,(R u109 Z2121 109),(R u128 Z3197 128)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5494,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,Z1427,(R u109 Z2363 109),Z3707⟩,⟨⟨Z605,Z6793,Z605,Z605⟩,(R (R Z1628 u24 24) u64 64),(R u60 Z2639 60),(R (R Z4214 u15 15) u79 79)⟩,⟨⟨Z1017,Z7167,Z1017,Z1017⟩,(R Z1870 u108 108),(R (R Z2864 u24 24) u64 64),(R Z5031 u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5285 u15 15) u79 79) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1352,Z7691,Z1352,Z1352⟩,(R Z2186 u108 108),(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩,⟨⟨(R u65 Z441 65),Z5601,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1456,(R u113 Z2506 113),Z3793⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z6826 u24 24) u88 88),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,Z1749,(R Z2680 u124 124),Z4370⟩,⟨⟨(R u29 Z1044 29),(R (R Z7377 u44 44) u108 108),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z1963,(R u113 Z2933 113),(R (R Z5206 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5318,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1389,(R (R Z7777 u44 44) u108 108),Z1389,Z1389⟩,(R Z2238 u108 108),Z3531⟩,⟨⟨(R u78 Z502 78),Z5693,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u93 Z1486 93),(R u49 Z2525 49),Z3864⟩,⟨⟨Z931,(R (R Z6947 u24 24) u88 88),Z931,Z931⟩,Z1811,Z2772,(R (R Z4924 u15 15) u79 79)⟩,⟨⟨Z1131,(R (R Z7524 u44 44) u108 108),Z1131,Z1131⟩,Z2030,(R Z2994 u124 124),(R (R Z5225 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5388,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1411,Z7834,Z1411,Z1411⟩,(R u109 Z2322 109),Z3619⟩,⟨⟨(R Z561 u79 79),(R Z5792 u103 103),(R Z561 u79 79),(R Z561 u79 79)⟩,(R u93 (R u78 Z1532 78) 93),(R u49 Z2579 49),Z3886⟩,⟨⟨Z983,(R (R (R (R Z7111 u24 24) u44 44) u88 88) u108 108),Z983,Z983⟩,Z1837,(R u63 Z2796 63),Z4961⟩,⟨⟨Z1193,(R (R Z7637 u24 24) u88 88),Z1193,Z1193⟩,(R u8 Z2049 8),(R Z3051 u127 127),(R (R Z5243 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5250 u15 15) u79 79) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1199 u88 88),(R (R (R (R Z7645 u24 24) u44 44) u88 88) u108 108),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2070,(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩,⟨⟨(R u8 Z263 8),Z5421,(R u8 Z263 8),(R u8 Z263 8)⟩,Z1416,(R u45 Z2332 45),Z3642⟩,⟨⟨Z567,(R Z5824 u103 103),Z567,Z567⟩,Z1553,(R u113 Z2603 113),(R (R Z4190 u15 15) u79 79)⟩,⟨⟨Z989,(R (R Z7121 u44 44) u108 108),Z989,Z989⟩,Z1850,(R (R Z2834 u103 103) u127 127),Z4986⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5270 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1330,(R (R Z7674 u24 24) u88 88),Z1330,Z1330⟩,(R Z2157 u44 44),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u8 Z357 8),Z5538,(R u8 Z357 8),(R u8 Z357 8)⟩,(R u60 Z1432 60),(R u45 Z2384 45),Z3719⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z6806 u24 24) u88 88),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,(R u49 (R u1 Z1675 1) 49),Z2660,(R (R Z4228 u15 15) u79 79)⟩,⟨⟨Z1025,(R (R Z7265 u44 44) u108 108),Z1025,Z1025⟩,(R u109 Z1917 109),(R u128 Z2871 128),(R (R Z5194 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5292 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1357,(R (R Z7712 u44 44) u108 108),Z1357,Z1357⟩,(R Z2212 u44 44),Z3339⟩,⟨⟨Z459,(R Z5617 u103 103),Z459,Z459⟩,(R Z1464 u124 124),(R u113 Z2511 113),Z3828⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6833,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1759,(R Z2731 u125 125),Z4464⟩,⟨⟨(R u93 Z1083 93),Z7490,(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z1972,(R u60 Z2958 60),(R (R Z5212 u15 15) u79 79)⟩⟩,⟨⟨⟨Z182,Z5342,Z182,Z182⟩,⟨Z1394,(R (R Z7797 u44 44) u108 108),Z1394,Z1394⟩,(R u45 Z2298 45),Z3543⟩,⟨⟨Z512,Z5720,Z512,Z512⟩,(R u29 Z1501 29),(R u113 Z2549 113),Z3875⟩,⟨⟨Z941,(R (R Z6977 u24 24) u88 88),Z941,Z941⟩,(R Z1817 u103 103),Z2777,(R (R (R Z4929 u15 15) u79 79) u103 103)⟩,⟨⟨(R Z1145 u88 88),(R (R (R (R Z7571 u24 24) u44 44) u88 88) u108 108),(R Z1145 u88 88),(R Z1145 u88 88)⟩,Z2036,Z2999,(R (R Z5230 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5254 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1281 93),(R (R (R (R Z7660 u24 24) u44 44) u88 88) u108 108),(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R (R Z2080 u72 72) u103 103),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R u78 Z291 78),Z5441,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u60 Z1420 60),(R u109 Z2356 109),Z3674⟩,⟨⟨Z573,(R (R Z6736 u24 24) u88 88),Z573,Z573⟩,(R u63 (R u29 Z1566 29) 63),(R u113 Z2613 113),(R (R Z4198 u15 15) u79 79)⟩,⟨⟨Z997,Z7148,Z997,Z997⟩,Z1860,(R (R Z2838 u103 103) u127 127),Z5002⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5275 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,(R (R Z7679 u24 24) u88 88),Z1341,Z1341⟩,(R Z2162 u44 44),(R u128 Z3304 128)⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z5561 u103 103),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,Z1442,(R u109 Z2409 109),Z3758⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z6819 u24 24) u88 88),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,(R u113 (R u65 Z1705 65) 113),Z2667,(R (R Z4238 u15 15) u79 79)⟩,⟨⟨(R Z1036 u88 88),(R (R (R (R Z7336 u24 24) u44 44) u88 88) u108 108),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z1936,(R u128 Z2880 128),(R (R Z5198 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5298 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1368,(R (R Z7716 u44 44) u108 108),Z1368,Z1368⟩,Z2230,Z3489⟩,⟨⟨Z489,Z5639,Z489,Z489⟩,(R u29 Z1470 29),(R u113 Z2515 113),Z3832⟩,⟨⟨Z906,(R (R Z6856 u44 44) u108 108),Z906,Z906⟩,Z1763,Z2750,Z4583⟩,⟨⟨Z1114,(R (R (R (R Z7505 u24 24) u44 44) u88 88) u108 108),Z1114,Z1114⟩,Z1976,Z2978,(R (R Z5216 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5352,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1402,Z7808,Z1402,Z1402⟩,(R u45 Z2306 45),Z3570⟩,⟨⟨Z546,Z5736,Z546,Z546⟩,(R u29 Z1507 29),(R u113 Z2553 113),Z3879⟩,⟨⟨Z968,(R (R Z6994 u44 44) u108 108),Z968,Z968⟩,Z1822,Z2782,(R (R Z4933 u15 15) u79 79)⟩,⟨⟨Z1167,Z7582,Z1167,Z1167⟩,Z2041,(R u63 Z3018 63),(R (R Z5236 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5260 u15 15) u79 79) u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1293 93),(R (R Z7664 u24 24) u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u109 Z2110 109),(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u8 Z310 8),Z5459,(R u8 Z310 8),(R u8 Z310 8)⟩,Z1424,(R u109 Z2360 109),Z3684⟩,⟨⟨Z593,(R (R Z6772 u44 44) u108 108),Z593,Z593⟩,(R u93 Z1590 93),(R u113 Z2617 113),(R (R Z4208 u15 15) u79 79)⟩,⟨⟨Z1004,(R (R Z7156 u44 44) u108 108),Z1004,Z1004⟩,Z1867,Z2843,(R Z5021 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5280 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1347,(R (R Z7685 u24 24) u88 88),Z1347,Z1347⟩,(R Z2183 u108 108),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩,⟨⟨(R (R u8 Z376 8) u24 24),Z5589,(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,Z1450,(R u128 Z2475 128),Z3762⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z6823 u24 24) u88 88),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,Z1735,(R Z2676 u124 124),Z4268⟩,⟨⟨(R Z1040 u88 88),(R (R Z7355 u44 44) u108 108),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z1954,(R u113 Z2921 113),(R (R Z5202 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u8 Z154 8),(R (R Z5305 u15 15) u79 79),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1382,(R (R Z7752 u44 44) u108 108),Z1382,Z1382⟩,Z2235,Z3527⟩,⟨⟨(R u78 Z497 78),Z5668,(R u78 Z497 78),(R u78 Z497 78)⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u113 Z2519 113),Z3860⟩,⟨⟨Z922,(R (R Z6867 u44 44) u108 108),Z922,Z922⟩,Z1799,Z2764,(R (R Z4921 u15 15) u79 79)⟩,⟨⟨(R Z1119 u24 24),(R (R Z7509 u24 24) u88 88),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z1999,Z2990,(R (R Z5222 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5374 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1408,(R (R Z7824 u44 44) u108 108),Z1408,Z1408⟩,(R u109 Z2315 109),Z3596⟩,⟨⟨Z558,(R Z5764 u103 103),Z558,Z558⟩,(R u93 (R u78 Z1529 78) 93),(R u113 Z2557 113),Z3883⟩,⟨⟨Z979,(R (R Z7095 u24 24) u88 88),Z979,Z979⟩,Z1830,Z2786,Z4941⟩,⟨⟨Z1186,(R (R Z7634 u24 24) u88 88),Z1186,Z1186⟩,(R u8 Z2046 8),(R (R Z3047 u124 124) u127 127),(R (R Z5240 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5264 u15 15) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1309,(R (R (R (R Z7669 u24 24) u44 44) u88 88) u108 108),Z1309,Z1309⟩,(R u109 Z2122 109),(R u128 Z3198 128)⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z5495,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,(R u60 Z1428 60),(R u109 (R u78 Z2364 78) 109),Z3708⟩,⟨⟨(R Z612 u80 80),(R (R Z6794 u24 24) u88 88),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u128 Z1639 128),(R u60 Z2645 60),(R (R Z4216 u15 15) u79 79)⟩,⟨⟨Z1018,Z7177,Z1018,Z1018⟩,(R u45 Z1873 45),(R (R Z2865 u24 24) u64 64),(R Z5032 u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5286 u15 15) u79 79) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1353,(R (R Z7698 u44 44) u108 108),Z1353,Z1353⟩,(R Z2188 u108 108),Z3318⟩,⟨⟨(R u65 Z446 65),Z5603,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1460,(R u113 Z2507 113),Z3794⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z6827 u24 24) u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1750,(R u113 Z2708 113),Z4424⟩,⟨⟨(R u93 Z1070 93),(R (R Z7379 u44 44) u108 108),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z1966,(R u113 Z2934 113),(R (R Z5208 u15 15) u79 79)⟩⟩,⟨⟨⟨Z175,Z5323,Z175,Z175⟩,⟨Z1390,(R (R Z7778 u44 44) u108 108),Z1390,Z1390⟩,(R Z2239 u108 108),Z3533⟩,⟨⟨(R u78 Z503 78),Z5694,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u93 Z1489 93),(R u49 Z2526 49),Z3866⟩,⟨⟨Z932,(R (R Z6971 u24 24) u88 88),Z932,Z932⟩,(R Z1812 u103 103),Z2773,(R (R Z4925 u15 15) u79 79)⟩,⟨⟨Z1140,(R (R Z7532 u44 44) u108 108),Z1140,Z1140⟩,Z2032,(R Z2995 u124 124),(R (R Z5226 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5391 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1412,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3620⟩,⟨⟨(R Z563 u79 79),(R Z5794 u103 103),(R Z563 u79 79),(R Z563 u79 79)⟩,(R u93 Z1533 93),(R u49 Z2588 49),(R (R Z4054 u15 15) u79 79)⟩,⟨⟨Z984,(R (R Z7112 u24 24) u88 88),Z984,Z984⟩,(R Z1844 u44 44),Z2797,(R Z4971 u103 103)⟩,⟨⟨(R Z1195 u88 88),(R (R Z7638 u24 24) u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u8 Z2050 8),(R u60 Z3054 60),(R (R Z5245 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21836 ok21836)
