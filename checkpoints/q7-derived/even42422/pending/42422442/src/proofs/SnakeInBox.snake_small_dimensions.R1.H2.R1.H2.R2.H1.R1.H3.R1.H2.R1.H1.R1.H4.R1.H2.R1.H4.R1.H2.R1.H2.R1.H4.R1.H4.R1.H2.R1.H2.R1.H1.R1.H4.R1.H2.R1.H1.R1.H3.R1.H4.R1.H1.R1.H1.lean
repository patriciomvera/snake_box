import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s34817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178809) (lf 8707800048277673082928) (lf 57349)) (node (lf 127555161342116) (lf 1144037459110920259) (lf 127555161342116) (lf 127555161342116)) (node (lf 117111478853765) (lf 7896161336625625464904) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274535) (lf 1130531063107223622) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739467) (lf 3309929) (lf 9076861042636729712710) (lf 1006739467)) (node (lf 35737416622125) (lf 138548129792076) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747527) (lf 1130531059214909452) (lf 7449747527) (lf 7449747527)) (node (lf 7449976913) (lf 140753998405750) (lf 7449976913) (lf 7449976913))) (node (node (lf 99516071190675) (lf 864774695835664408) (lf 99516071190675) (lf 99516071190675)) (node (lf 93696104730989123407855638) (lf 963865983540641820) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106587207) (lf 891797948437413910) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249001657) (lf 127550328864776) (lf 17249001657) (lf 17249001657))) (node (node (lf 516111) (lf 1135002771931029550) (lf 516111) (lf 516111)) (node (lf 8389140541) (lf 900814488574951468) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 1130504673351368752) (lf 15101321431) (lf 15101321431)) (node (lf 3293443) (lf 9076689879462610255894) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1204363) (lf 3293509) (lf 1153029269094957112) (lf 1204363)) (node (lf 24741897609229) (lf 94567664025628) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035945575395639430) (lf 137998238859272) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 1062963869524000848) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797121270128132100) (lf 3309943) (lf 1071984262045827160) (lf 9887797121270128132100)) (node (lf 1466419) (lf 1008889885857382424) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 792718756098211854) (lf 6510223437) (lf 6510223437)) (node (lf 111830139851395719213236274) (lf 936831191234035720) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3691175955) (lf 107214061027356) (lf 3691175955) (lf 3691175955)) (node (lf 11511056563710617616408) (lf 1135007169977434140) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1108007568553951430) (lf 747687708499165220) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007723) (lf 8707655913298387664908) (lf 1007723) (lf 1007723))) (node (node (lf 352291) (lf 900819991971561526) (lf 352291) (lf 352291)) (node (lf 4362592303) (lf 7379562416274619760686) (lf 4362592303) (lf 4362592303)) (node (lf 843877) (lf 1130537658700693552) (lf 843877) (lf 843877)) (node (lf 3522835) (lf 7674674287159932289060) (lf 3522835) (lf 3522835)))) (node (node (node (lf 10000375941) (lf 3539279) (lf 9002902928456405270596) (lf 10000375941)) (node (lf 97318390243469) (lf 94567664287788) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166948361) (lf 138001997414408) (lf 48933166948361) (lf 48933166948361)) (node (lf 9224444023324234301610) (lf 138005219033176) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 783705509597364358) (lf 3473791) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 64325255864357) (lf 864774696439644184) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 738675560972320788) (lf 16309215443) (lf 16309215443)) (node (lf 16980549861) (lf 882802288551657480) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910037) (lf 123156241842204) (lf 1677910037) (lf 1677910037)) (node (lf 12416622745) (lf 123151745384476) (lf 12416622745) (lf 12416622745)) (node (lf 761931) (lf 1071946881670430756) (lf 761931) (lf 761931)) (node (lf 9445872513900345000124) (lf 8781587005880947834894) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15369281669) (lf 1008913531800387648) (lf 15369281669) (lf 15369281669)) (node (lf 1581121) (lf 900818886621462580) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 1130533261190987832) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 9076861023945032040484) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3473755) (lf 9076861041537218084932) (lf 4764917767)) (node (lf 61026049810447) (lf 864791193677463606) (lf 61026049810447) (lf 61026049810447)) (node (lf 876619) (lf 17180876808) (lf 876619) (lf 876619)) (node (lf 1957999) (lf 1099008061853302892) (lf 1957999) (lf 1957999))) (node (node (lf 10109185075051545919507) (lf 10939924556) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 9002857885867424759972) (lf 810742494416699420) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762089264516544363790356) (lf 1062934734143586324) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577880247) (lf 1062957271447273480) (lf 16577880247) (lf 16577880247))) (node (node (lf 3825410057) (lf 963864889196724268) (lf 3825410057) (lf 3825410057)) (node (lf 2056381) (lf 7895990184446622285868) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 91269867700262) (lf 1663131) (lf 1663131)) (node (lf 17249067261) (lf 1044916484390453268) (lf 17249067261) (lf 17249067261))) (node (node (lf 15503515783) (lf 116553870311491) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620096901296) (lf 9298059838636526469184) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 6778560549) (lf 1062957274601717828) (lf 6778560549) (lf 6778560549)) (node (lf 3506477) (lf 828759094365454384) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 548871) (lf 3359035) (lf 1071953475720118320) (lf 548871)) (node (lf 1400875) (lf 774702708455473176) (lf 1400875) (lf 1400875)) (node (lf 8412670170696942895236) (lf 9371954905720602493000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798663) (lf 1130534361642156102) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 3408241) (lf 1062963868517204048) (lf 9597722763)) (node (lf 1369129474381430828) (lf 1135024763506229334) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 7449665551) (lf 1130534357749841932) (lf 7449665551) (lf 7449665551)) (node (lf 7449747505) (lf 76971719622664) (lf 7449747505) (lf 7449747505))) (node (node (lf 117110136316053) (lf 963859940656201752) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669463) (lf 864790088797028380) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 137998776336406) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443580601) (lf 135247849783304) (lf 16443580601) (lf 16443580601))) (node (node (lf 794653) (lf 819754099167117364) (lf 794653) (lf 794653)) (node (lf 4094009373) (lf 1008900880974053420) (lf 4094009373) (lf 4094009373)) (node (lf 1843297) (lf 1130512369932877872) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 1044917583902081046) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3293511) (lf 1153035866164822072) (lf 7158066364012550996100)) (node (lf 59926672416805) (lf 105562780467228) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259987013) (lf 137998775795720) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908967) (lf 1098992668690514000) (lf 1908967) (lf 1908967))) (node (node (lf 79174300680324) (lf 3219847) (lf 140753326932056) (lf 79174300680324)) (node (lf 12148170899) (lf 774702703892070424) (lf 12148170899) (lf 12148170899)) (node (lf 14027391120) (lf 891797947900542990) (lf 14027391120) (lf 14027391120)) (node (lf 16577880275) (lf 1071939182068416520) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615582834835) (lf 105564055535644) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719541) (lf 954868679756480540) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553853078) (lf 828752499644497956) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056427) (lf 936825694213242892) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 1008906378532118582) (lf 1466531) (lf 1466531)) (node (lf 516151) (lf 9298023799943902789678) (lf 516151) (lf 516151)) (node (lf 942183) (lf 140754334122032) (lf 942183) (lf 942183)) (node (lf 3326231) (lf 1153029267752779812) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 8560226106682844512324) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 819750799357165614) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874249) (lf 16845045768) (lf 57729796874249) (lf 57729796874249)) (node (lf 8389501005) (lf 1062977065811017832) (lf 8389501005) (lf 8389501005))) (node (node (lf 97316511015053) (lf 89620399390744) (lf 97316511015053) (lf 97316511015053)) (node (lf 93091568025198314593337364) (lf 9298023787849274884120) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369477) (lf 1130500273425743892) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443547829) (lf 1044931877552914440) (lf 16443547829) (lf 16443547829))) (node (node (lf 1677910025) (lf 138546787147804) (lf 1677910025) (lf 1677910025)) (node (lf 1581241) (lf 1135023662652096540) (lf 1581241) (lf 1581241)) (node (lf 1810643) (lf 1130538757407031332) (lf 1810643) (lf 1810643)) (node (lf 1720444884832141422) (lf 1153052356020912142) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 8412526040113556504708) (lf 1144019869408149568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568176) (lf 8265006136212335362102) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 1130538758749208632) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 8707655927592038826022) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 8560226107782356140102) (lf 13355835527)) (node (lf 91277957943850287122169870) (lf 105562780565568) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388921869) (lf 1130484879725854732) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735147) (lf 1130538762238869612) (lf 8523735147) (lf 8523735147))) (node (node (lf 7748434236364146507923) (lf 123154966773827) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 94563100622876) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 1107970730417373204) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781975) (lf 140750642249736) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094462613) (lf 1135001675037114412) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056383) (lf 7822230229749414133804) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 1062940781927301158) (lf 6510321741) (lf 6510321741)) (node (lf 17249067201) (lf 1153055654958497812) (lf 17249067201) (lf 17249067201))) (node (node (lf 11879637157) (lf 138546787221571) (lf 11879637157) (lf 11879637157)) (node (lf 680003) (lf 1008911876090331200) (lf 680003) (lf 680003)) (node (lf 15638241445) (lf 1098986071620747332) (lf 15638241445) (lf 15638241445)) (node (lf 3457327) (lf 1153022671488221232) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 1153049059767681072) (lf 1138821)) (node (lf 11611234443) (lf 864774701003046936) (lf 11611234443) (lf 11611234443)) (node (lf 6912811079) (lf 9372081019704308629600) (lf 6912811079) (lf 6912811079)) (node (lf 16577798375) (lf 1130538759688732742) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3424627) (lf 8707908152260916215888) (lf 13624500363)) (node (lf 12953460911) (lf 774702701744455704) (lf 12953460911) (lf 12953460911)) (node (lf 1504262753647902734) (lf 140747891376140) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 7047094321) (lf 828743699054886920) (lf 7047094321) (lf 7047094321))) (node (node (lf 954862087250813074) (lf 1134990677303123992) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076653869361651925142) (lf 963869282075574300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419557713690646) (lf 1130533258909286422) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 140753999134904) (lf 140753058463752) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 4362313753) (lf 954862087988478004) (lf 4362313753) (lf 4362313753)) (node (lf 12953559213) (lf 9371954890327439704108) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490641) (lf 138000521166896) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227913) (lf 1153049058022850582) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483101701) (lf 3457357) (lf 1153051259327840312) (lf 2483101701)) (node (lf 90671650296583557193433100) (lf 117657408552988) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535120453641) (lf 137999849668616) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908937) (lf 138004279394392) (lf 1908937) (lf 1908937))) (node (node (lf 94567664820356) (lf 3441021) (lf 9076861061328427384936) (lf 94567664820356)) (node (lf 8929043885775664726162) (lf 7084333434206809341976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 1044920335231418382) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 936838887815544840) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118209782161559) (lf 109955995164700) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719513) (lf 1144019866924613660) (lf 106115288719513) (lf 106115288719513)) (node (lf 48934106603545) (lf 891802896575283236) (lf 48934106603545) (lf 48934106603545)) (node (lf 14020088513050675347516) (lf 9076861010750892507148) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10773348923200854310916) (lf 900825483422752832) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1040447) (lf 8265105211006091182126) (lf 1040447) (lf 1040447)) (node (lf 1892581) (lf 1130512370469748792) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 936838888352776228) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1006706695) (lf 3490135) (lf 1062957271447437380) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 1008901983707070510) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035271) (lf 138004547862536) (lf 128107132035271) (lf 128107132035271)) (node (lf 139104127639725) (lf 1099005862830047336) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96766755192972) (lf 94567664214060) (lf 96766755192972) (lf 96766755192972)) (node (lf 134702322573477) (lf 1008889885857775640) (lf 134702322573477) (lf 134702322573477)) (node (lf 46734814781461) (lf 1130511268542185492) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298262528114529304756) (lf 936849882931986440) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 48929945346057) (lf 878297596391964716) (lf 48929945346057) (lf 48929945346057)) (node (lf 499755) (lf 1144031961552699420) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 1130500274633703462) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 1153003977911222292) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10847144912193109418018) (lf 954873085252239432) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 141300197728441) (lf 1144014369366573110) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315726437) (lf 1130512371275055172) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 8707800042780114944038) (lf 3227943) (lf 3227943)))) (node (node (node (lf 891803995751956615) (lf 3514795) (lf 1062958370959065158) (lf 891803995751956615)) (node (lf 131403384938639) (lf 1135012668878323776) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388872717) (lf 1130494775330652172) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773452463) (lf 1108016360619688046) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801122323) (lf 139647641436227) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339772698647) (lf 1135001672419213340) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 738675561106538518) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310421687) (lf 1062958370958917640) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12349284502) (lf 819750800632234030) (lf 12349284502) (lf 12349284502)) (node (lf 1400987) (lf 8264961094718503436332) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 1098969578946330662) (lf 8389369941) (lf 8389369941)) (node (lf 141304224555201) (lf 1153012774138593302) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 15637815463) (lf 1135023662652096579) (lf 15637815463) (lf 15637815463)) (node (lf 1728707) (lf 9298113881832055013440) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 140750642962500) (lf 16443547845) (lf 16443547845)) (node (lf 3244337) (lf 8560172052492199690288) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 1153052358302613552) (lf 1138823)) (node (lf 15771984011) (lf 963853892805378072) (lf 15771984011) (lf 15771984011)) (node (lf 1035945575462789314) (lf 130852286586990) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040911047) (lf 138002668650576) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143932939) (lf 3162487) (lf 9076861048134287851600) (lf 42333143932939)) (node (lf 11879686289) (lf 900803493189877784) (lf 11879686289) (lf 11879686289)) (node (lf 663629) (lf 698140415144149006) (lf 663629) (lf 663629)) (node (lf 1657385143260282928) (lf 140747420631048) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1237015) (lf 94562496643100) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 864791188308672540) (lf 1515577) (lf 1515577)) (node (lf 135804116164759) (lf 1107970730551590934) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056315) (lf 140753326931976) (lf 2056315) (lf 2056315))) (node (node (lf 1297089473536032792) (lf 1135006073083625524) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 16980091053) (lf 819750794793762862) (lf 16980091053) (lf 16980091053)) (node (lf 140752589668572) (lf 1130533260654116912) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457291) (lf 1153056754604359702) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4630618117) (lf 3408207) (lf 891820484265033796) (lf 4630618117)) (node (lf 90673421238057828838834188) (lf 783720902826508332) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933703852101) (lf 138001057775624) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726091) (lf 138004682096728) (lf 15906726091) (lf 15906726091))) (node (node (lf 96216999387275) (lf 3359103) (lf 1153052362329145452) (lf 96216999387275)) (node (lf 29140480991253) (lf 7379508360984463310872) (lf 29140480991253) (lf 29140480991253)) (node (lf 7718232147) (lf 1130534357884059662) (lf 7718232147) (lf 7718232147)) (node (lf 16443662549) (lf 891803990382395400) (lf 16443662549) (lf 16443662549))) (node (node (lf 7896026202252887867526) (lf 116559171977244) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639129) (lf 1135017065582231580) (lf 12416639129) (lf 12416639129)) (node (lf 48933972287513) (lf 1044925283906158628) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304224719085) (lf 1153022669206519822) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11611185285) (lf 963875884313002048) (lf 11611185285) (lf 11611185285)) (node (lf 12819292335) (lf 864790089602433076) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 1044936279022436408) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 9002947946860493013028) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543626759) (lf 3342681) (lf 8707908145663846449220) (lf 1543626759)) (node (lf 26941189316623) (lf 98965710798900) (lf 26941189316623) (lf 26941189316623)) (node (lf 127556839325892) (lf 138005084798984) (lf 127556839325892) (lf 127556839325892)) (node (lf 130307833233580) (lf 140753058881640) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 114361021636750) (lf 100066498052150) (lf 114361021636750) (lf 114361021636750)) (node (lf 134702591025301) (lf 9298167903037351002136) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 85222083985428) (lf 48933972254741) (lf 48933972254741)) (node (lf 13798732086116386390070) (lf 891820483057057800) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 5972893717) (lf 878307491996762156) (lf 5972893717) (lf 5972893717)) (node (lf 1564861) (lf 6715398563727063498796) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 891803996086911014) (lf 1728715) (lf 1728715)) (node (lf 9445881521099734106302) (lf 1153022669609173012) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11745419399) (lf 1135017065582231619) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595545776) (lf 900825483691229248) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315693637) (lf 107760394633284) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 9076861025044543668262) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205143286557491204) (lf 3342691) (lf 8707908146763358076998) (lf 9740205143286557491204)) (node (lf 8781505959783715651726) (lf 1144024266179592264) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100344827939109294114947140) (lf 891797947766325260) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139654017663150) (lf 1108019659154571380) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 46732801187861) (lf 783715955561054232) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258023) (lf 864786790262095900) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098995421161226388) (lf 1130500273559961622) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249001717) (lf 114355115524104) (lf 17249001717) (lf 17249001717))) (node (node (lf 1946329101) (lf 107214061273134) (lf 1946329101) (lf 1946329101)) (node (lf 1548349) (lf 7896071249239915102252) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 140748629696550) (lf 8389369885) (lf 8389369885)) (node (lf 3187075) (lf 1153022669743390742) (lf 3187075) (lf 3187075))) (node (node (lf 15637880997) (lf 1144031961552699459) (lf 15637880997) (lf 15637880997)) (node (lf 97926681079912863791333380) (lf 9371954901322555981888) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 108862053744710) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 8560181059691454447664) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3211577) (lf 8781587024572645507120) (lf 155653)) (node (lf 127555698213028) (lf 1144052854756982908) (lf 127555698213028) (lf 127555698213028)) (node (lf 1026937276696404162) (lf 9298122893429356281928) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7986864231) (lf 1062958374113345606) (lf 7986864231) (lf 7986864231))) (node (node (lf 2885804043) (lf 3342697) (lf 1153052359779008582) (lf 2885804043)) (node (lf 3288719405) (lf 139647641436236) (lf 3288719405) (lf 3288719405)) (node (lf 5436399631) (lf 1062934733606715404) (lf 5436399631) (lf 5436399631)) (node (lf 7449976881) (lf 140754334695542) (lf 7449976881) (lf 7449976881))) (node (node (lf 117108257235091) (lf 900809545872900120) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730988573316399126) (lf 1008901980485435420) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426915254343) (lf 1130512368188047382) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577798329) (lf 129749620555784) (lf 16577798329) (lf 16577798329))) (node (node (lf 157234323701774) (lf 1144009973803499566) (lf 157234323701774) (lf 157234323701774)) (node (lf 4094074925) (lf 7822320301741961707564) (lf 4094074925) (lf 4094074925)) (node (lf 17114603743) (lf 882802294390292528) (lf 17114603743) (lf 17114603743)) (node (lf 3350935) (lf 1153030366324899862) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3342661) (lf 891813887195267128) (lf 1335435)) (node (lf 59926403964965) (lf 95667175669788) (lf 59926403964965) (lf 59926403964965)) (node (lf 1646665) (lf 85222083428360) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 1130533262801600592) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95117487743115) (lf 3342711) (lf 140753058463832) (lf 95117487743115)) (node (lf 3691421747) (lf 1134990677302804504) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 828747553117241358) (lf 6510223433) (lf 6510223433)) (node (lf 16577896691) (lf 82469277843464) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832446984211) (lf 98966985670684) (lf 47832446984211) (lf 47832446984211)) (node (lf 1405154423445291032) (lf 1144014369366392860) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 999917328870719638) (lf 1130494776941264932) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2072827) (lf 1153022669072302092) (lf 2072827) (lf 2072827))) (node (node (lf 1351843) (lf 900827140072210486) (lf 1351843) (lf 1351843)) (node (lf 532543) (lf 864786791067549742) (lf 532543) (lf 532543)) (node (lf 942181) (lf 1107982275759226928) (lf 942181) (lf 942181)) (node (lf 3195157) (lf 1153022670682914852) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 9076689904751377694788) (lf 11074117765)) (node (lf 130304007577765) (lf 963864887921655852) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 114359611817992) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 17181139032) (lf 1941613) (lf 1941613))) (node (node (lf 95667176464522) (lf 3506559) (lf 95667176464522) (lf 95667176464522)) (node (lf 64325255864341) (lf 7822284261949826400280) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 747682760227078164) (lf 14430134419) (lf 14430134419)) (node (lf 16980549845) (lf 891809487940616200) (lf 16980549845) (lf 16980549845))) (node (node (lf 13745439023113) (lf 123151745310748) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515701) (lf 138546787221532) (lf 1515701) (lf 1515701)) (node (lf 680011) (lf 1130534359360454692) (lf 680011) (lf 680011)) (node (lf 9445872513899808129212) (lf 1044913185855569934) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 99517413499013) (lf 1135012667535654947) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738222010417) (lf 7896107282434980642868) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990891) (lf 1071957876786708536) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 1153051257985663012) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 1153052359644790852) (lf 4765048839)) (node (lf 34637770711055) (lf 100065222426678) (lf 34637770711055) (lf 34637770711055)) (node (lf 614411) (lf 17181925384) (lf 614411) (lf 614411)) (node (lf 1040495) (lf 1130537662727225452) (lf 1040495) (lf 1040495))) (node (node (lf 10134659219) (lf 9664299075) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 819749693805658140) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632852) (lf 1071941933398343700) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783975) (lf 1071964470836232200) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972893705) (lf 1008900885470511148) (lf 5972893705) (lf 5972893705)) (node (lf 1564851) (lf 8264925065921484406828) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 137999850078246) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304359002337) (lf 1071938082557329428) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 100617059360903) (lf 123156241842252) (lf 100617059360903) (lf 100617059360903)) (node (lf 565315) (lf 9371846814931498893376) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 1130533261996294212) (lf 15906709733) (lf 15906709733)) (node (lf 3522861) (lf 8707691961886615994416) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 155659) (lf 3391803) (lf 140749300236336) (lf 155659)) (node (lf 3154485291) (lf 783709907710230552) (lf 3154485291) (lf 3154485291)) (node (lf 1026937276495052932) (lf 1135030259721961548) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798631) (lf 1098987171132375110) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476770955) (lf 3457393) (lf 1071971067906162768) (lf 11476770955)) (node (lf 11879702701) (lf 1144031962760986710) (lf 11879702701) (lf 11879702701)) (node (lf 1504262754050588742) (lf 1098963530625744908) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 7315726417) (lf 140746883694600) (lf 7315726417) (lf 7315726417))) (node (node (lf 117110136283269) (lf 1008895936929988632) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968320663) (lf 900818886352863260) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104419557713788998) (lf 1044920335768289302) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 17248886969) (lf 17180590088) (lf 17248886969) (lf 17248886969))) (node (node (lf 532505) (lf 864790095440904244) (lf 532505) (lf 532505)) (node (lf 8389107757) (lf 1135001672419475500) (lf 8389107757) (lf 8389107757)) (node (lf 6510321753) (lf 936845489918836784) (lf 6510321753) (lf 6510321753)) (node (lf 3547567) (lf 1062931982679998486) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3342663) (lf 1071957873766629432) (lf 1089541)) (node (lf 59926672416781) (lf 109960827043868) (lf 59926672416781) (lf 59926672416781)) (node (lf 40136939708425) (lf 90170355646472) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257865) (lf 1130537660848177232) (lf 15638257865) (lf 15638257865))) (node (node (lf 774698310208405636) (lf 3375485) (lf 140753461166168) (lf 774698310208405636)) (node (lf 16308936883) (lf 8264916047727113371672) (lf 16308936883) (lf 16308936883)) (node (lf 15034097808) (lf 936833944174329870) (lf 15034097808) (lf 15034097808)) (node (lf 16577880243) (lf 140747554865160) (lf 16577880243) (lf 16577880243))) (node (node (lf 118207768879251) (lf 105557613084700) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107974297) (lf 963875879145439260) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798001593970114710) (lf 1130504672546062372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 1153035863212032012) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 1135007172595253302) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 9371810776238875213870) (lf 8523341879) (lf 8523341879)) (node (lf 843843) (lf 882806692436803640) (lf 843843) (lf 843843)) (node (lf 3375389) (lf 7674737337554715590692) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221798021) (lf 3408215) (lf 8707800059272789360708) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 864786795630952494) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57730333745161) (lf 127553751547912) (lf 57730333745161) (lf 57730333745161)) (node (lf 8389500973) (lf 1130533264412213352) (lf 8389500973) (lf 8389500973))) (node (node (lf 114908697059469) (lf 10939924508) (lf 114908697059469) (lf 114908697059469)) (node (lf 93091568025196665124454420) (lf 9371810764144247308312) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327403610195) (lf 828747553519894548) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443416757) (lf 140749299908616) (lf 16443416757) (lf 16443416757))) (node (node (lf 3825410071) (lf 139648916504604) (lf 3825410071) (lf 3825410071)) (node (lf 12953526425) (lf 1144030862041055260) (lf 12953526425) (lf 12953526425)) (node (lf 1810635) (lf 140748495478820) (lf 1810635) (lf 1810635)) (node (lf 1720444884832141374) (lf 675621313871790100) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1368103) (lf 1144019866924638272) (lf 1368103) (lf 1368103)) (node (lf 106115691389105) (lf 9298023804341949300790) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990819) (lf 140749837656120) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 1153022670817132582) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 8707800060372300988486) (lf 11208417415)) (node (lf 97318524477583) (lf 954868683783176256) (lf 97318524477583) (lf 97318524477583)) (node (lf 42336231399437) (lf 698140415009931276) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960495) (lf 140754334613612) (lf 7449960495) (lf 7449960495))) (node (node (lf 1220629) (lf 138549405024380) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 954857684640038940) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 1130538756333289492) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577781943) (lf 936857579513495560) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268885140) (lf 1135014320024813612) (lf 10268885140) (lf 10268885140)) (node (lf 1466539) (lf 8264952087519248678956) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 1130533259983028262) (lf 8389402717) (lf 8389402717)) (node (lf 141304358772929) (lf 7674584207470803320854) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 12416508069) (lf 139646433067075) (lf 12416508069) (lf 12416508069)) (node (lf 1614019) (lf 1135012667535753280) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1130537660042870852) (lf 16443613413) (lf 16443613413)) (node (lf 3506479) (lf 7305793455477668479024) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 8781713125362212110384) (lf 1204357)) (node (lf 15772000427) (lf 900803498022076440) (lf 15772000427) (lf 15772000427)) (node (lf 4899528711) (lf 90170356359204) (lf 4899528711) (lf 4899528711)) (node (lf 15638257863) (lf 140750777180230) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3195253) (lf 8781695128555888640080) (lf 7453250302387237781643)) (node (lf 11879702673) (lf 783709901133414424) (lf 11879702673) (lf 11879702673)) (node (lf 1712209) (lf 140754333827084) (lf 1712209) (lf 1712209)) (node (lf 1657385143260479568) (lf 81369766199304) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 7822230218758660702340) (lf 1144003925751349272) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076626847213796245654) (lf 1008905279020367900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104419007622332438) (lf 1071941933532561430) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 135256306679992) (lf 1071986461069115400) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 6509797401) (lf 963869287243235380) (lf 6509797401) (lf 6509797401)) (node (lf 16980123837) (lf 9372080991117006307372) (lf 16980123837) (lf 16980123837)) (node (lf 141302345474257) (lf 1044931880975925296) (lf 141302345474257) (lf 141302345474257)) (node (lf 3260681) (lf 9076861016248450646038) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 1153052358839484472) (lf 4630585349)) (node (lf 90673421238059478307651620) (lf 123154966773788) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57730333745223) (lf 96767425511432) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925227) (lf 129752774836312) (lf 1925227) (lf 1925227))) (node (node (lf 1171471) (lf 3473789) (lf 1153051262549065832) (lf 1171471)) (node (lf 1482805) (lf 8264925054926368129048) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1130531059349127182) (lf 5839167571) (lf 5839167571)) (node (lf 13724904574675183108148) (lf 90165859352584) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 819738705199775878) (lf 109964249595932) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953526455) (lf 109956263641116) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348809) (lf 1130512369127571492) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020088513050675216444) (lf 1153051256375050252) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10773348927598900822020) (lf 105564055633984) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575607) (lf 9298167915131978907694) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 936849887965347896) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 8560226089090658467876) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3178841) (lf 1071964470836396100) (lf 1543577607)) (node (lf 8707709976289488437388) (lf 1135002773273673774) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035269) (lf 130852286480392) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127590573) (lf 1130537662458789992) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114358941237388) (lf 95668451541038) (lf 114358941237388) (lf 114358941237388)) (node (lf 103916265447589) (lf 1134990677303197720) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327135158293) (lf 891797948303196180) (lf 64327135158293) (lf 64327135158293)) (node (lf 2023543) (lf 101160975794184) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846103) (lf 810742501865848876) (lf 48932092846103) (lf 48932092846103)) (node (lf 417835) (lf 1135030259721961500) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 1130504672680280102) (lf 1827019) (lf 1827019)) (node (lf 141304358887647) (lf 7674584206371291693076) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10847144907794593103878) (lf 963880282359513160) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197728433) (lf 9371909859828724056118) (lf 141300197728433) (lf 141300197728433)) (node (lf 7852597349) (lf 936856485035114564) (lf 7852597349) (lf 7852597349)) (node (lf 3260711) (lf 1153035864956862502) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1188963496369373188) (lf 3162467) (lf 1071965570348023878) (lf 1188963496369373188)) (node (lf 7010555477762724118670) (lf 1144019868133081152) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51132727140365) (lf 792718755963994124) (lf 51132727140365) (lf 51132727140365)) (node (lf 139654017663206) (lf 1130538762373087342) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 29139004497941) (lf 89620398440472) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508519) (lf 1144008871808172060) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364932) (lf 747682760361295894) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310323415) (lf 1071965570347876360) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 12349284500) (lf 864786796906020910) (lf 12349284500) (lf 12349284500)) (node (lf 2056363) (lf 7379562415175108132908) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 1130537658029604902) (lf 6241820701) (lf 6241820701)) (node (lf 17248821441) (lf 7674674279463350894614) (lf 17248821441) (lf 17248821441))) (node (node (lf 15637880999) (lf 1144030862041055299) (lf 15637880999) (lf 15637880999)) (node (lf 1613893) (lf 8265105220901695832128) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 140754334285892) (lf 16443547813) (lf 16443547813)) (node (lf 3260721) (lf 8781532981377116962864) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 7305793459875714990136) (lf 1204359)) (node (lf 8633859947400709554314) (lf 1008889889079164952) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 963880284776317062) (lf 85221546491912) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911015) (lf 1044949473161969744) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143932933) (lf 3211639) (lf 1153051260938453072) (lf 42333143932933)) (node (lf 106114751766673) (lf 83567984214040) (lf 106114751766673) (lf 106114751766673)) (node (lf 663625) (lf 738675560569667598) (lf 663625) (lf 663625)) (node (lf 1657385142991847472) (lf 747680004065902600) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 3691192343) (lf 107213926793244) (lf 3691192343) (lf 3691192343)) (node (lf 35737953558581) (lf 900819985864507420) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 1130538756467507222) (lf 135804653068487) (lf 135804653068487)) (node (lf 1024123) (lf 140753863868424) (lf 1024123) (lf 1024123))) (node (node (lf 1335331) (lf 1135006070465912884) (lf 1335331) (lf 1335331)) (node (lf 1135012671898681516) (lf 7896026214343152943150) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1153045214564942032) (lf 1071953478740197424) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195149) (lf 7674593222366639472676) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3440975) (lf 8560181070686570725444) (lf 2483200005)) (node (lf 90673421238059478307602444) (lf 819749699845537836) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874309) (lf 107762541953032) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 134150821412952) (lf 15906726059) (lf 15906726059))) (node (node (lf 96216999387271) (lf 3383707) (lf 9076897092324469669996) (lf 96216999387271)) (node (lf 64324987412517) (lf 8264952076524132401176) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430150867) (lf 1107970730014720014) (lf 14430150867) (lf 14430150867)) (node (lf 16443662517) (lf 1062940778772611080) (lf 16443662517) (lf 16443662517))) (node (node (lf 963870386017198214) (lf 116553870237724) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12953526453) (lf 1144024264971190300) (lf 12953526453) (lf 12953526453)) (node (lf 12691760790363645214744) (lf 1130531060825522212) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 139104664527069) (lf 8781532962685419290638) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15369347237) (lf 963875879145463872) (lf 15369347237) (lf 15369347237)) (node (lf 17114325175) (lf 7822284277342989189172) (lf 17114325175) (lf 17114325175)) (node (lf 1925351) (lf 1130531062167699512) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 9076734923155465437220) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 8781695121958818873412) (lf 2617368583)) (node (lf 61026184060967) (lf 954862086713409588) (lf 61026184060967) (lf 61026184060967)) (node (lf 127557309112518) (lf 135250333057032) (lf 127557309112518) (lf 127557309112518)) (node (lf 138554371817644) (lf 140754334580840) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 114361021636748) (lf 105564056191040) (lf 114361021636748) (lf 114361021636748)) (node (lf 134702859460773) (lf 9371954879332323426328) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327403610133) (lf 137998642118676) (lf 64327403610133) (lf 64327403610133)) (node (lf 13798700558169410289718) (lf 936856480001851400) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 31337759285257) (lf 900814494413422636) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548467) (lf 7084333445201925619756) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 1130512369261789222) (lf 2056403) (lf 2056403)) (node (lf 9445881521099733975230) (lf 882786896731209748) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15503581351) (lf 1135017070347386952) (lf 15503581351) (lf 15503581351)) (node (lf 1153027620231151800) (lf 7822320312737077985344) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 138001863344196) (lf 7315693605) (lf 7315693605)) (node (lf 3375405) (lf 1153051258119880742) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1188989885655097350) (lf 3178857) (lf 8781695123058330501190) (lf 1188989885655097350)) (node (lf 8781505959783715618958) (lf 116557896908876) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344237589254090412032012) (lf 936833944040112140) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139654017630382) (lf 1130538762775740532) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 83418980840616371656237074) (lf 810737553325326360) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 34638307581975) (lf 900815587817930780) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 1130504671606538262) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896681) (lf 1044949469739221000) (lf 16577896681) (lf 16577896681))) (node (node (lf 33537050976269) (lf 1008901984982138926) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362575925) (lf 8265006130714777223212) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 140754334040102) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 8707745990788493377558) (lf 3195139) (lf 3195139))) (node (node (lf 15637881009) (lf 1135030262339436640) (lf 15637881009) (lf 15637881009)) (node (lf 97926681115941660810297348) (lf 9372081002112122585152) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 108859906261062) (lf 7449944167) (lf 7449944167)) (node (lf 3408183) (lf 1153030368069730352) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 90119) (lf 3277113) (lf 1044931877553242160) (lf 90119)) (node (lf 127555698294950) (lf 1144052852273938499) (lf 127555698294950) (lf 127555698294950)) (node (lf 954873085387358340) (lf 9371909869724328706120) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449927751) (lf 1130533262130511942) (lf 7449927751) (lf 7449927751))) (node (node (lf 5033517067) (lf 3285391) (lf 1153055658313941062) (lf 5033517067)) (node (lf 4362477615) (lf 963886878154211412) (lf 4362477615) (lf 4362477615)) (node (lf 7449747471) (lf 1130533258238197772) (lf 7449747471) (lf 7449747471)) (node (lf 7449944145) (lf 882782497342062600) (lf 7449944145) (lf 7449944145))) (node (node (lf 99516071190661) (lf 954852741401444376) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107859607) (lf 1135002771930857500) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106488855) (lf 936833944711200790) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248985321) (lf 130849266401288) (lf 17248985321) (lf 17248985321))) (node (node (lf 237593) (lf 1144009971319988270) (lf 237593) (lf 237593)) (node (lf 4094074909) (lf 8265042159511796252716) (lf 4094074909) (lf 4094074909)) (node (lf 17114587351) (lf 1130511270421233712) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 936831191771381782) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3162439) (lf 1153030368606601272) (lf 1597579)) (node (lf 33538393350181) (lf 98965710602268) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535120453701) (lf 137998641561608) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 1071971070926241872) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743109) (lf 3449251) (lf 1071986461069115480) (lf 95117487743109)) (node (lf 3691405331) (lf 1143997876691763224) (lf 3691405331) (lf 3691405331)) (node (lf 123709085524113) (lf 882790748645785614) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662547) (lf 1044917583901540360) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838921751) (lf 100066497314844) (lf 5838921751) (lf 5838921751)) (node (lf 1405158271937331224) (lf 900825483422728220) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1108007568553951382) (lf 792723704772952100) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2089211) (lf 882782498684698636) (lf 2089211) (lf 2089211))) (node (node (lf 1368227) (lf 100066497495094) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 7822284274044454305838) (lf 8523358271) (lf 8523358271)) (node (lf 827459) (lf 1130538758212337712) (lf 827459) (lf 827459)) (node (lf 3277077) (lf 7305793448880598712356) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 1153030369411907652) (lf 13221601413)) (node (lf 130304812884133) (lf 1008900884195442732) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333810761) (lf 138002668584968) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742797) (lf 17180876888) (lf 7315742797) (lf 7315742797))) (node (node (lf 95667176464518) (lf 3539327) (lf 95667176464518) (lf 95667176464518)) (node (lf 64324987297813) (lf 7896071238244798824472) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 1130494775867523092) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549813) (lf 936845484885409800) (lf 16980549813) (lf 16980549813))) (node (node (lf 31337759301653) (lf 123158389325852) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416622745) (lf 139646433067036) (lf 12416622745) (lf 12416622745)) (node (lf 1558312547454173258) (lf 1098968479434702884) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 9335178535360133824700) (lf 140747018534926) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125906229502117) (lf 1135012670153392192) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575929) (lf 9298167918430513791028) (lf 4362575929) (lf 4362575929)) (node (lf 1925315) (lf 1130534360702631992) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 9076897052742051069988) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134610055) (lf 3539291) (lf 1153055658179723332) (lf 10134610055)) (node (lf 61026049777679) (lf 963870385479794742) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 698136016963354636) (lf 15772246155) (lf 15772246155)) (node (lf 8523735087) (lf 1108015261108060268) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161191059) (lf 116557896908867) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 864785690750451740) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726246480931749908) (lf 1130534358286712852) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783959) (lf 1098986069003108360) (lf 17114783959) (lf 17114783959))) (node (node (lf 5973155865) (lf 1008900880973979692) (lf 5973155865) (lf 5973155865)) (node (lf 1564843) (lf 7379508371979579588652) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 1044926383417786406) (lf 1810525) (lf 1810525)) (node (lf 141304359002305) (lf 140747421188116) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 127005875364007) (lf 123158389325900) (lf 127005875364007) (lf 127005875364007)) (node (lf 581699) (lf 954868679756578880) (lf 581699) (lf 581699)) (node (lf 16443580645) (lf 1071964473856475204) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 9002839867066505691184) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473723) (lf 8707908134668730171440) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 810731505474502680) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630279) (lf 9298167937122211463254) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 1130537660177088582) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3482023) (lf 1098992666073038928) (lf 13624254603)) (node (lf 106114751783085) (lf 1135030261064368224) (lf 106114751783085) (lf 106114751783085)) (node (lf 1504246260973486094) (lf 1130537656284774412) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7315726385) (lf 140747017928712) (lf 7315726385) (lf 7315726385))) (node (node (lf 810731505810817156) (lf 1008889885857701912) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7010591510958326464662) (lf 98961147199516) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12617969311018801217558) (lf 1130531059885998102) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 140753999134952) (lf 1062977062656868360) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 794649) (lf 900818892459933748) (lf 794649) (lf 794649)) (node (lf 8389107741) (lf 8265105209906579554348) (lf 8389107741) (lf 8389107741)) (node (lf 6510288977) (lf 1130517867491098672) (lf 6510288977) (lf 6510288977)) (node (lf 3178761) (lf 1071939182068957206) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3375437) (lf 140749837107256) (lf 872488965)) (node (lf 33538124849165) (lf 9664299036) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933703852103) (lf 137999715434504) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241481) (lf 140751448268880) (lf 15638241481) (lf 15638241481))) (node (node (lf 94567664820362) (lf 3391869) (lf 140753863868504) (lf 94567664820362)) (node (lf 12282388627) (lf 9297933715856727310360) (lf 12282388627) (lf 12282388627)) (node (lf 123159329702032) (lf 85221681332238) (lf 123159329702032) (lf 123159329702032)) (node (lf 9224480056519836713138) (lf 882795691481792520) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615582834823) (lf 107215269134364) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639157) (lf 1008911876090232860) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348821) (lf 882795697320525860) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329366109) (lf 1062926485121859596) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10773132750418740527108) (lf 1144014371850010678) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 516143) (lf 8265042160611307880494) (lf 516143) (lf 516143)) (node (lf 942187) (lf 1130511270958104632) (lf 942187) (lf 942187)) (node (lf 3391773) (lf 891802892078989348) (lf 3391773) (lf 3391773)))) (node (node (node (lf 882795696851353733) (lf 3424599) (lf 1153035866970128452) (lf 882795696851353733)) (node (lf 8707655931444491223180) (lf 95667175915566) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614661) (lf 138004279394312) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315497005) (lf 1071984265065775208) (lf 7315497005) (lf 7315497005))) (node (node (lf 114910844559503) (lf 9664225308) (lf 114910844559503) (lf 114910844559503)) (node (lf 93091568025198314593222676) (lf 7896107267041817853976) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972369429) (lf 1130504671472320532) (lf 48933972369429) (lf 48933972369429)) (node (lf 139104664461525) (lf 882806686598234120) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5972893719) (lf 139646432993308) (lf 5972893719) (lf 5972893719)) (node (lf 1515673) (lf 1008923970718318620) (lf 1515673) (lf 1515673)) (node (lf 2056413) (lf 140754334023716) (lf 2056413) (lf 2056413)) (node (lf 1720444884832075838) (lf 8707538824106122330132) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 56628540203047) (lf 109956263641123) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197744817) (lf 7896107283534492270646) (lf 141300197744817) (lf 141300197744817)) (node (lf 8929278100447367282850) (lf 140754334187576) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 1153029267886997542) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 1153035867104346182) (lf 13355901063)) (node (lf 131403519221927) (lf 963875883037933632) (lf 131403519221927) (lf 131403519221927)) (node (lf 59928551710733) (lf 738675560435449868) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523735087) (lf 1099009161364930670) (lf 8523735087) (lf 8523735087))) (node (node (lf 15944596496403) (lf 138548129792067) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339772796967) (lf 963864884028997660) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206597) (lf 140747891441684) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577650871) (lf 108857557303304) (lf 16577650871) (lf 16577650871))) (node (node (lf 101165338640532) (lf 1144008874291871788) (lf 101165338640532) (lf 101165338640532)) (node (lf 1466523) (lf 9297969755648862617644) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 1071947981182058534) (lf 6510321693) (lf 6510321693)) (node (lf 17249050849) (lf 1153011674626949142) (lf 17249050849) (lf 17249050849))) (node (node (lf 15637733541) (lf 1008922875703066708) (lf 15637733541) (lf 15637733541)) (node (lf 1630403) (lf 1144019866924712000) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1107993270875504708) (lf 15906676933) (lf 15906676933)) (node (lf 3522863) (lf 7674728336952530599984) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 9076861030542101807152) (lf 1335429)) (node (lf 11745452171) (lf 83572548010008) (lf 11745452171) (lf 11745452171)) (node (lf 98531217821732469624815622) (lf 107762542403652) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257831) (lf 140754334302278) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3277173) (lf 8781713142954398154832) (lf 1155085)) (node (lf 106114751783057) (lf 810731499300290584) (lf 106114751783057) (lf 106114751783057)) (node (lf 5436448841) (lf 698139315632504846) (lf 5436448841) (lf 5436448841)) (node (lf 1657385143260479536) (lf 1044916484389896200) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 954862087049461892) (lf 1143997876692082712) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651826838) (lf 1135006070465789980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 1130534358420930582) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753999036600) (lf 1099008059235991560) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 6510092317) (lf 1008905283517022260) (lf 6510092317) (lf 6510092317)) (node (lf 12685058221) (lf 7822230230848925761582) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 1130531061630828592) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293449) (lf 1153051257046138902) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3539277) (lf 1153055657374416952) (lf 1409392645)) (node (lf 90673421184014633310388236) (lf 138548129792028) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 48933166964745) (lf 138000520839176) (lf 48933166964745) (lf 48933166964745)) (node (lf 7449976939) (lf 138004547862616) (lf 7449976939) (lf 7449976939))) (node (node (lf 3154239499) (lf 3506557) (lf 1153052362060709992) (lf 3154239499)) (node (lf 31339638579237) (lf 9297942723055982067736) (lf 31339638579237) (lf 31339638579237)) (node (lf 7718215763) (lf 1062934733740933134) (lf 7718215763) (lf 7718215763)) (node (lf 112434676543674628493180980) (lf 1062939679260966920) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 963853893275631750) (lf 10939367452) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416639129) (lf 954873077803057180) (lf 12416639129) (lf 12416639129)) (node (lf 48934106505241) (lf 90170356072484) (lf 48934106505241) (lf 48934106505241)) (node (lf 14020088513050138345532) (lf 7674584203072756809742) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274414894044026257412) (lf 105558217089088) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575599) (lf 9371954891426951331886) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 101165472350264) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 8707800041680603316260) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3211609) (lf 1098986069003272260) (lf 2617319431)) (node (lf 1433647) (lf 864790094165835828) (lf 1433647) (lf 1433647)) (node (lf 114362699792580) (lf 138004682096648) (lf 114362699792580) (lf 114362699792580)) (node (lf 138554371817700) (lf 1108013062084804712) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 936845489248256140) (lf 107214061830190) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 101716973625493) (lf 1143997876692156440) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133264076869) (lf 936833944576983060) (lf 51133264076869) (lf 51133264076869)) (node (lf 69826975031351) (lf 1062950674377408520) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1677893641) (lf 819749701120606252) (lf 1677893641) (lf 1677893641)) (node (lf 1007659) (lf 1144037459110920220) (lf 1007659) (lf 1007659)) (node (lf 2056415) (lf 882796796832153638) (lf 2056415) (lf 2056415)) (node (lf 141304358887615) (lf 7674674278363839266836) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10847144912192639614982) (lf 963880284506996808) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197695665) (lf 9298167919530025418806) (lf 141300197695665) (lf 141300197695665)) (node (lf 7047258181) (lf 1130517868833275972) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 140748629147686) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740205143286557491204) (lf 3195235) (lf 1098987168514900038) (lf 9740205143286557491204)) (node (lf 8781505959783715651750) (lf 109960827076680) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162573) (lf 828747552983023628) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144045712696983726) (lf 140753461534830) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46731190542357) (lf 83567380234264) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508503) (lf 810743593928343580) (lf 65424767508503) (lf 65424767508503)) (node (lf 990909030104334484) (lf 1130494776001740822) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310192311) (lf 1098987168514752520) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1269907) (lf 878307492130979886) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 864785691555921964) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 1107976778201088038) (lf 8389369933) (lf 8389369933)) (node (lf 1157564759124213952) (lf 828744800714293270) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 12416589989) (lf 1135024764781297750) (lf 12416589989) (lf 12416589989)) (node (lf 46734412161093) (lf 9298122889031309770816) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 936857584546742342) (lf 15369543845) (lf 15369543845)) (node (lf 3309873) (lf 1153029268558086192) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 882806687940509752) (lf 1335431)) (node (lf 1417261) (lf 1134990678645768216) (lf 1417261) (lf 1417261)) (node (lf 1035937878814244998) (lf 137998104625160) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 1130531063778312272) (lf 16577781959) (lf 16577781959))) (node (node (lf 42334217805837) (lf 3252619) (lf 1153055658985029712) (lf 42334217805837)) (node (lf 12953460881) (lf 954846689523630104) (lf 12953460881) (lf 12953460881)) (node (lf 794705) (lf 1130493675953225742) (lf 794705) (lf 794705)) (node (lf 1657384043480219696) (lf 828744798566531080) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 5838675991) (lf 95668450738204) (lf 5838675991) (lf 5838675991)) (node (lf 31339772813337) (lf 100060658843676) (lf 31339772813337) (lf 31339772813337)) (node (lf 122609976533143) (lf 140747891458070) (lf 122609976533143) (lf 122609976533143)) (node (lf 1040507) (lf 7674584201973245181964) (lf 1040507) (lf 1040507))) (node (node (lf 303139) (lf 1144013272338382900) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 8264961095818015064110) (lf 1564735) (lf 1564735)) (node (lf 140752589668560) (lf 1130534360165761072) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244301) (lf 6789194542823244169252) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 8707755023276515573828) (lf 4630683653)) (node (lf 130303739125925) (lf 864785696119324716) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535120437257) (lf 138001863180296) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 138005084799064) (lf 16040943819) (lf 16040943819))) (node (node (lf 783705509597364358) (lf 3408255) (lf 1153056760375722092) (lf 783705509597364358)) (node (lf 64324987412501) (lf 9297978751853001097240) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309199059) (lf 140754333843470) (lf 16309199059) (lf 16309199059)) (node (lf 139104664576213) (lf 140748628738056) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963870385950048390) (lf 117658683621404) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288703129) (lf 116553870311452) (lf 106115288703129) (lf 106115288703129)) (node (lf 12691792317210438467608) (lf 1062939682415673380) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9445872513900345131228) (lf 1153029266276384782) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12148056197) (lf 1008911880586788928) (lf 12148056197) (lf 12148056197)) (node (lf 17114325167) (lf 8265006135112823734324) (lf 17114325167) (lf 17114325167)) (node (lf 1990887) (lf 1062950677531951160) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 1153035864822644772) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764852231) (lf 3391835) (lf 1153049061109858372) (lf 4764852231)) (node (lf 61026184060943) (lf 963869285968166964) (lf 61026184060943) (lf 61026184060943)) (node (lf 127557309112516) (lf 138005219033096) (lf 127557309112516) (lf 127557309112516)) (node (lf 1135037413930598572) (lf 1071986464089030764) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1543675923) (lf 105562780491840) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 9372080980121890029592) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 1044920335634071572) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783987) (lf 107758045659144) (lf 17114783987) (lf 17114783987))) (node (node (lf 48929945329673) (lf 94568939356204) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548459) (lf 783720898263105580) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 936839992360697894) (lf 1728667) (lf 1728667)) (node (lf 9445881521099197104318) (lf 1153030366190682132) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12282290311) (lf 1144024264971190339) (lf 12282290311) (lf 12282290311)) (node (lf 1153027620231151792) (lf 7896107289032050409536) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7852564549) (lf 1044942876092203076) (lf 7852564549) (lf 7852564549)) (node (lf 3391789) (lf 1153052357631524902) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1188989885655097348) (lf 3211625) (lf 1153049061244076102) (lf 1188989885655097348)) (node (lf 8781505959233624260750) (lf 117657408553036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947084) (lf 85221547114508) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144045712696983726) (lf 140753864188020) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 83418980840614172431630340) (lf 819744752580083736) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 95662612267036) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653250196) (lf 882790749182656534) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577896633) (lf 1062963868517138440) (lf 16577896633) (lf 16577896633))) (node (node (lf 10478164998020038557708) (lf 1008901980485607470) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4362575917) (lf 9298023798844391161900) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 828759098861748272) (lf 16980386013) (lf 16980386013)) (node (lf 3219847) (lf 1153029266813255702) (lf 3219847) (lf 3219847))) (node (node (lf 101166882275492) (lf 1135030259721961539) (lf 101166882275492) (lf 101166882275492)) (node (lf 97926681115943859833552900) (lf 954873077803089992) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 138001997561926) (lf 7986815079) (lf 7986815079)) (node (lf 3424567) (lf 936845485422542896) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155655) (lf 3309881) (lf 1062946276331159600) (lf 155655)) (node (lf 127555698294948) (lf 83572547616792) (lf 127555698294948) (lf 127555698294948)) (node (lf 1026930679425286276) (lf 9298167929425630068808) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 1071965573368102982) (lf 7449927719) (lf 7449927719))) (node (node (lf 9814001136676590682123) (lf 3375473) (lf 1044949469739286608) (lf 9814001136676590682123)) (node (lf 4362477613) (lf 1008923973939626070) (lf 4362477613) (lf 4362477613)) (node (lf 7449698375) (lf 1071941932861472780) (lf 7449698375) (lf 7449698375)) (node (lf 7449944113) (lf 891789696731021320) (lf 7449944113) (lf 7449944113))) (node (node (lf 117108257235077) (lf 954870333587488792) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669479) (lf 1144009971319816220) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426915254295) (lf 85222218203158) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248985273) (lf 134148203937800) (lf 17248985273) (lf 17248985273))) (node (node (lf 532509) (lf 1144021519413788718) (lf 532509) (lf 532509)) (node (lf 8389107765) (lf 954857684640301100) (lf 8389107765) (lf 8389107765)) (node (lf 139653010940118) (lf 891809493645049904) (lf 139653010940118) (lf 139653010940118)) (node (lf 3482023) (lf 1153035863883120662) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3260743) (lf 8707800052675719594040) (lf 1335443)) (node (lf 26941055082509) (lf 100065222246428) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166964805) (lf 85222217662472) (lf 48933166964805) (lf 48933166964805)) (node (lf 1621353597059760200) (lf 1130534362313244752) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 774698310208405636) (lf 3187075) (lf 1108015258624950360) (lf 774698310208405636)) (node (lf 12282405043) (lf 7084324427007554584600) (lf 12282405043) (lf 12282405043)) (node (lf 15034097864) (lf 1130511268139532302) (lf 15034097864) (lf 15034097864)) (node (lf 16443662515) (lf 1062931982679457800) (lf 16443662515) (lf 16443662515))) (node (node (lf 84023517546404981246148614) (lf 100060054863900) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1405158271937314840) (lf 105558217064476) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1108003719927611542) (lf 828752501791981604) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056435) (lf 8707745985290935238668) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 1008906383028650038) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 8265006131814288850990) (lf 4228309039) (lf 4228309039)) (node (lf 827427) (lf 140749300785200) (lf 827427) (lf 827427)) (node (lf 3277079) (lf 7674728330355460833316) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 936856480538820676) (lf 11074183301)) (node (lf 130303739076749) (lf 1135001673762045996) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933703852041) (lf 10402594824) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693645) (lf 17181925464) (lf 7315693645) (lf 7315693645))) (node (node (lf 95667109314694) (lf 138549404860483) (lf 95667109314694) (lf 95667109314694)) (node (lf 93089501971846011145191444) (lf 8265006119719660945432) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 792718756500865044) (lf 1744981) (lf 1744981)) (node (lf 16443547861) (lf 96762929217544) (lf 16443547861) (lf 16443547861))) (node (node (lf 48929945346069) (lf 138549404860444) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953526425) (lf 1008922871206674460) (lf 12953526425) (lf 12953526425)) (node (lf 1827037) (lf 1130537657895387172) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 9076861011850404134926) (lf 2089087) (lf 2089087))) (node (node (lf 125905692565637) (lf 1135012667535679552) (lf 125905692565637) (lf 125905692565637)) (node (lf 4362543153) (lf 9371954894725486215220) (lf 4362543153) (lf 4362543153)) (node (lf 1925283) (lf 1130537659237564472) (lf 1925283) (lf 1925283)) (node (lf 3260709) (lf 6789194543922755797030) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 936857580050448454) (lf 11208351879)) (node (lf 91277957943850287122169894) (lf 900825488254632000) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128656485138570) (lf 698139315498287116) (lf 128656485138570) (lf 128656485138570)) (node (lf 909359) (lf 1108015258960576620) (lf 909359) (lf 909359))) (node (node (lf 14161207443) (lf 123156242235488) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 900814488306286620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319301) (lf 1098963531162615828) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114783927) (lf 1107993268392067080) (lf 17114783927) (lf 17114783927))) (node (node (lf 48932092846089) (lf 1008913530458210348) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564827) (lf 810742496027377708) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 1130531060959739942) (lf 6510321749) (lf 6510321749)) (node (lf 17249067233) (lf 9076861015148939018260) (lf 17249067233) (lf 17249067233))) (node (node (lf 8486322024707295297670) (lf 138549404860492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 963875879145537600) (lf 614467) (lf 614467)) (node (lf 15638241477) (lf 1130534361507938372) (lf 15638241477) (lf 15638241477)) (node (lf 3408175) (lf 9076626843361478115376) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 8781695110963702595632) (lf 1106053)) (node (lf 11745468587) (lf 819738704729260056) (lf 11745468587) (lf 11745468587)) (node (lf 5839069255) (lf 9371954913417183887446) (lf 5839069255) (lf 5839069255)) (node (lf 16040927463) (lf 1107994370387132486) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624270987) (lf 3539313) (lf 140751447720016) (lf 13624270987)) (node (lf 97318524526737) (lf 1144037460319125600) (lf 97318524526737) (lf 97318524526737)) (node (lf 1504262754050588686) (lf 1107970729880502284) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7315529777) (lf 675621309442588680) (lf 7315529777) (lf 7315529777))) (node (node (lf 954846693886673028) (lf 1134996726496591896) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925158) (lf 954862082686615580) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419557713788950) (lf 1062934734277804054) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1153056760913526968) (lf 1071984262045827080) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 794689) (lf 900827139937992756) (lf 794689) (lf 794689)) (node (lf 12953559221) (lf 9298167914032467279916) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401323098192) (lf 96767425839152) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3211529) (lf 140747555405846) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 9076861034940148318264) (lf 1409359877)) (node (lf 59926403915789) (lf 116557896908828) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874311) (lf 91269867290632) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908965) (lf 127553751547992) (lf 1908965) (lf 1908965))) (node (node (lf 94567463469188) (lf 3416479) (lf 8781713156148537688168) (lf 94567463469188)) (node (lf 16308953267) (lf 9371720692151699734552) (lf 16308953267) (lf 16308953267)) (node (lf 123159329702032) (lf 137998239465486) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007157) (lf 891802890870751240) (lf 2007157) (lf 2007157))) (node (node (lf 118207768879239) (lf 109962102112284) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526455) (lf 1135012667535654940) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 1130511269615927332) (lf 48934106603593) (lf 48934106603593)) (node (lf 14020088513050675347548) (lf 8707908114877520871436) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10773348927599370608674) (lf 1144014369366499382) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8523341871) (lf 9371846805035894243374) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 891813891691561016) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 1153030367264423972) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3473751) (lf 1044942872669519940) (lf 1105927)) (node (lf 8707709976289488486540) (lf 963865987433283630) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147973) (lf 129752774836232) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792233005) (lf 1130534363923857512) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114910844559501) (lf 94568939913260) (lf 114910844559501) (lf 114910844559501)) (node (lf 101716973740197) (lf 8265042148516679974936) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135158341) (lf 882790749048438804) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461493) (lf 891813885987192840) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31337759301641) (lf 783720904101576748) (lf 31337759301641) (lf 31337759301641)) (node (lf 499763) (lf 1135024762163740700) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 792724804284579878) (lf 1810587) (lf 1810587)) (node (lf 14093884496544902529086) (lf 9002686729286012026900) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10846928735012479320070) (lf 109964249628744) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115557171377) (lf 9371846809433940754486) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876069) (lf 891820488761327684) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 1153030367398641702) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 1044943972181147718) (lf 13356032135)) (node (lf 131403519221903) (lf 1008911879311720512) (lf 131403519221903) (lf 131403519221903)) (node (lf 59928820162629) (lf 747682759690207244) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773485231) (lf 1130537662861443182) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46731190509587) (lf 139648916652158) (lf 46731190509587) (lf 46731190509587)) (node (lf 34638441930791) (lf 1008900880973791260) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330671253) (lf 140754333892628) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310421719) (lf 1044943972181000200) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 101165338640532) (lf 810743601377476654) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056371) (lf 7084369473998944649260) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 1130534359494672422) (lf 6241820749) (lf 6241820749)) (node (lf 17249050817) (lf 7305658333195195957270) (lf 17249050817) (lf 17249050817))) (node (node (lf 12416589991) (lf 1008922871206674499) (lf 12416589991) (lf 12416589991)) (node (lf 1663171) (lf 8265096213702441074752) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 1130538759554515012) (lf 15906676901) (lf 15906676901)) (node (lf 3211569) (lf 882802289893998640) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 1153051258790969392) (lf 1597573)) (node (lf 15772016811) (lf 954846693550620696) (lf 15772016811) (lf 15772016811)) (node (lf 118210990497927) (lf 129752774959212) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577847527) (lf 114359611883600) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957888523) (lf 3342709) (lf 9003074071839315427408) (lf 24740957888523)) (node (lf 12953460909) (lf 864774695634042904) (lf 12953460909) (lf 12953460909)) (node (lf 6510223437) (lf 1130484879860072462) (lf 6510223437) (lf 6510223437)) (node (lf 13577299093589848621104) (lf 1062930883167813640) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 954862087250813060) (lf 94568939094044) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076653868811560468630) (lf 1144013269854748700) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1130537656955863062) (lf 118211661586583) (lf 118211661586583)) (node (lf 140753864818872) (lf 1108015258624950280) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 6510092313) (lf 1008905279020490804) (lf 6510092313) (lf 6510092313)) (node (lf 16980091061) (lf 7379517380278345973806) (lf 16980091061) (lf 16980091061)) (node (lf 123709958095056) (lf 1062946279485440048) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326217) (lf 1153055655092715542) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 7674737355146901635140) (lf 2483134469)) (node (lf 90673421238059478307651596) (lf 139647641436188) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259986953) (lf 101165472088072) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 130852286480472) (lf 16040960235) (lf 16040960235))) (node (node (lf 385039) (lf 3539325) (lf 9076870070726705397868) (lf 385039)) (node (lf 64325255864371) (lf 7084360455804573614104) (lf 64325255864371) (lf 64325255864371)) (node (lf 5704933395) (lf 1071941932995690510) (lf 5704933395) (lf 5704933395)) (node (lf 16980549875) (lf 140748494503944) (lf 16980549875) (lf 16980549875))) (node (node (lf 963870386017198226) (lf 5100822556) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1515703) (lf 1008916274136809500) (lf 1515703) (lf 1515703)) (node (lf 53332287332425) (lf 137999715860516) (lf 53332287332425) (lf 53332287332425)) (node (lf 114852565098911132447113276) (lf 8781478919489890746382) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12148121765) (lf 954868679756505152) (lf 12148121765) (lf 12148121765)) (node (lf 17114341567) (lf 7379517383576880857140) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 138001058037816) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 8781587017975575740452) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3277145) (lf 140750642413636) (lf 4764803079)) (node (lf 26941189349391) (lf 900818891184865332) (lf 26941189349391) (lf 26941189349391)) (node (lf 1044949476249747652) (lf 134150821412872) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1135037413930598572) (lf 1130538761970434152) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 936845489248256140) (lf 98966986424372) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 134702591025317) (lf 9298122867041077215256) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 1130517865612050452) (lf 64327403610181) (lf 64327403610181)) (node (lf 13798732086116386390102) (lf 140749836845064) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 3825410069) (lf 864785697394393132) (lf 3825410069) (lf 3825410069)) (node (lf 11585104751533025017898) (lf 1144052852273938460) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826971) (lf 1130511269750145062) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106334) (lf 828743701202665492) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12282355879) (lf 1135017068199903304) (lf 12282355879) (lf 12282355879)) (node (lf 869299194305118384) (lf 9371954895824997842998) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258149) (lf 107762542116932) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 9003074048749571244070) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1188989884648439812) (lf 3309923) (lf 140750776631366) (lf 1188989884648439812)) (node (lf 8781442908838841073806) (lf 1008916277358231624) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928551661581) (lf 882790748511567884) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407344877742) (lf 140754334629998) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801155093) (lf 774708756306296856) (lf 46732801155093) (lf 46732801155093)) (node (lf 30239992635415) (lf 819750793317302300) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364884) (lf 792718756635082774) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372058511608756486326) (lf 140750776483848) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1269899) (lf 900827139535339566) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 7822284272944942678060) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 1130538757541249062) (lf 6241755165) (lf 6241755165)) (node (lf 3162371) (lf 8781478923887937257494) (lf 3162371) (lf 3162371))) (node (node (lf 15637815461) (lf 1135024762163740739) (lf 15637815461) (lf 15637815461)) (node (lf 97926090784102505085681668) (lf 9298167925027583557696) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041038983332) (lf 1130517868967493702) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424565) (lf 891809489148756016) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 8707746009480191049784) (lf 1597575)) (node (lf 26941055131685) (lf 1143997877900525592) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486466154191170060422) (lf 85221680726024) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 1062963871671484496) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652997285959254020) (lf 3277175) (lf 1062977062656868440) (lf 9887652997285959254020)) (node (lf 864788446912544912) (lf 963853888912588824) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436448841) (lf 747682759824424974) (lf 5436448841) (lf 5436448841)) (node (lf 7986913395) (lf 891795194289242120) (lf 7986913395) (lf 7986913395))) (node (node (lf 47832447000599) (lf 95662008287260) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558553) (lf 1008906378532012060) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116066455) (lf 140754333909014) (lf 135804116066455) (lf 135804116066455)) (node (lf 1007731) (lf 8707601870102859120652) (lf 1007731) (lf 1007731))) (node (node (lf 319523) (lf 864791188510081078) (lf 319523) (lf 319523)) (node (lf 4362592311) (lf 9371765740242601426990) (lf 4362592311) (lf 4362592311)) (node (lf 140752589652176) (lf 1098975076504469552) (lf 140752589652176) (lf 140752589652176)) (node (lf 3358995) (lf 7674638258362913259556) (lf 3358995) (lf 3358995)))) (node (node (node (lf 4630814725) (lf 3490127) (lf 8781541999571487998020) (lf 4630814725)) (node (lf 103915728511141) (lf 900814493138354220) (lf 103915728511141) (lf 103915728511141)) (node (lf 57730333745221) (lf 108862053597192) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040943787) (lf 135250333057112) (lf 16040943787) (lf 16040943787))) (node (node (lf 79174434898054) (lf 3441023) (lf 79174434898054) (lf 79174434898054)) (node (lf 31339638464533) (lf 7379562404179991855128) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 698140415546802196) (lf 14295916691) (lf 14295916691)) (node (lf 139104664576181) (lf 828759092217905160) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1253401) (lf 117653516083228) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 117653516156956) (lf 12953526453) (lf 12953526453)) (node (lf 12691792317210304249880) (lf 1130533259848810532) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 9445872513900345131196) (lf 8781541969884674048014) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15369412773) (lf 1008911876090257472) (lf 15369412773) (lf 15369412773)) (node (lf 1144019871287656622) (lf 9298023803242437673012) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1892547) (lf 1062950675384467512) (lf 1892547) (lf 1892547)) (node (lf 3277089) (lf 140748494929956) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2617434119) (lf 3440987) (lf 9003074065242245660740) (lf 2617434119)) (node (lf 25841409253391) (lf 1008905282241953844) (lf 25841409253391) (lf 25841409253391)) (node (lf 630859) (lf 17181138952) (lf 630859) (lf 630859)) (node (lf 138554371768492) (lf 1130534364192292972) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 5570207763) (lf 9664299043) (lf 5570207763) (lf 5570207763)) (node (lf 6936804533563976614036) (lf 783720896249823260) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400632900) (lf 1130531059751780372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577880279) (lf 1044942872669356040) (lf 16577880279) (lf 16577880279))) (node (node (lf 48932092846101) (lf 107213927055404) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548443) (lf 7822203208151649861676) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 1130517866820010022) (lf 2056395) (lf 2056395)) (node (lf 9408965512754617893054) (lf 936830092259754004) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15503646887) (lf 1144024269602144328) (lf 15503646887) (lf 15503646887)) (node (lf 1153027620231119024) (lf 8265042170506912530496) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7852564517) (lf 1130531062973005892) (lf 7852564517) (lf 7852564517)) (node (lf 3457325) (lf 7674674293757002055728) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1138699) (lf 3260777) (lf 8781713137456840015942) (lf 1138699)) (node (lf 1450033) (lf 123154966773836) (lf 1450033) (lf 1450033)) (node (lf 100344827939107644646129676) (lf 1044920335097200652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976937) (lf 140754334679156) (lf 7449976937) (lf 7449976937))) (node (node (lf 83418980840616371656237060) (lf 864780748853870616) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93694038668630720082395158) (lf 954858784151683100) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 1130511268676403222) (lf 1761367) (lf 1761367)) (node (lf 17249001705) (lf 140751447654408) (lf 17249001705) (lf 17249001705))) (node (node (lf 188431) (lf 1135002774548742190) (lf 188431) (lf 188431)) (node (lf 4362575901) (lf 9371810775139363586092) (lf 4362575901) (lf 4362575901)) (node (lf 16980353237) (lf 828759096714264624) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 891795195497594902) (lf 3285391) (lf 3285391))) (node (node (lf 1044936280432230564) (lf 1144037461594194016) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 125908377215173) (lf 1008916274136842312) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274567) (lf 1044943975603830854) (lf 7047274567) (lf 7047274567)) (node (lf 3506487) (lf 8560226095687728234544) (lf 3506487) (lf 3506487)))))))
set_option maxRecDepth 524288 in
private def p34817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e840b3807b0f2e204c4159229244f489c7dd522987ca18242818414a44f1bfc7de522582fe3cd2911c26f018548864408626a43f219c3ea521d8ba2189a90dc6170dee170c33e5219a31e21ea90bc16300f5485612d81d2a4270f8c2ee84d707f514a6318845a8a4f149c2a88528a42301bc894520f89761492906c6a30be21732905c4d907f548262258fb0a1b30fac86c520780a64816093800300f1480e17e91f09e3b00c40168f1c959b05442828acca40318242848414a3ff478c02b91fd910247ee03c831590ce1e52189c31306c60c528c0c19d230147c60cf91f0a3f3095406251f78026003c09951f5801e04d28f9c19f03a6469403c51f18c02017c0ea441987da10620a2c19f01ba051417881d5024e1f4c8f7c8850f4d47b6034841c85d31b94373813685cb0ba41ad82e4a3d715ec8f4c5810b2d226e2d786d710ea22a444d413b8a9a151c1dd875a826f04ec00d8136a2c71b9c8b151e781c6043232fc57b0b2d196e32f85b30cb5479645987df911a1f7a3f1c81b0fc5478e2ff8626a3c33ef437c8fb8a3bf082c13451dd8bea07228edc4e90ac522b613488ad115e1f9a8ecc3eb0815475e1dc830ca3ab038c09a51d38e4a0312868c2690e3a43428e8c813110506c60ce8037045e06c2801c0e3022502ae04480aa9fff4004801867f1ffd46561ab91951155473e0d291cd8c3e079a8e5c7730b3945d61da9174a3930a5c2cfc34907bd16762cf85470b39471e462881186ae206c40851c5917e1ff645287fca3871ce432a51c186920f5a8dfc755237b0ed433a51bb82ee02a225ec4bd0d59224e4548892a373022405f51b78ea219ca8dac1a7042200a28d9c2f303a946c61da83d6a35f00742e646b587ca018c20a41b58bbe06d435a87c7112b221444a51ad854e0dda8d5c35f06e209228d4c1a50c3617328d3c1d5234b19e43c651a38ea603128d0c0770f871f0c44ec8a90f1d1fc644e87f0a33f19e443d519d80ee466e41288a70f1946664588847914a211a865c71b21951aa62e687270d52158a8cbc0490811465645d8808a3270e0439851918ad61cba1fcc3e307f1463e4538824a31b06740d8518b964a062c54c47318e361cc2508c1871421462613986768e5f1c6c397518794320494507518583b219da352c7270d49460e1f185d508760fe2352c6a50ac5460615f85d7007606ca8bfc5d5087e189a8bec3230f9a229c400517b81c6043a058c45f0ad211ea056c0ad002202c28bcc7250b0a1bd43ad46cd876e1c9436e87690eb51af636686bd0b9945de1c5864f0e691ede2c187b6a2eb083c1468278a2e71c8c2bf86c30e8945c62ba864921951ede392876b0e870edc3ae43e18f0a1eda08bc7230e821d0c35185eb0b9904460888013022d0f7e1f0835907bd1df602484048ef700343be877aa2df18f4233442180da108287cc28d21f110861f6851f0c3a10828b6c3bd0ebd45ae2f38402a2d301f429d91390f25459e2eb81b0a2cb0ce438a516387761d628b0c4c7081144ee36d85a30c4d002600480012275457e1578376a2bb0fb42288613083d456e153830e85b701242788112847f17c4025823f05b607228acd1431005215e453887a8eff1dfc42b853aa2af087414f515581c604e23afc7250ebd20164428804a2a70fac0d1804b00514546263853aa29f113c89e514d8bda102a8a5c20f04911e8e45487a2a29332e465b8562a28f450c43e51458bea012c203482190ce20828a1c8a90f85450627f853aa27f114489ec61322691f2e02382dd02251e0e3c187ca812705dc049513b8baa189c88783faa273221442b513787da106a89ac3ed083944ce30c91318c4209d2894c3ed225144be0dc8028a25b123486ac7870f7120f686a883ca25720dc45551298c421072893c1a503cd44960718132a247040c0838028a2430fb4210511f87da44763108420a237069431081e6903f207c3cec89d0f3920de45d88368f4b22143d251198e461d0a88bc8a91039212645d88488f0f1e1c41e47dd915e1f72428c87110a11e163c2884c8fff214443887fea22b208443387c8a2270e448704855903a22a442a5111869218c438a47598e4a1d62887c81d115221f2886c177017d442e88086370cad442614890f6917322e434c51078fee22944585105841e09d2881c5bd0b8619ca880c5b10b6619ca45cc8b91176221a87fc71d0cc643f6874864b11661a64445c787111543a61c490e8a1f7431445547498e3a198c3a450f987220f5a87bc34707ad43d619e90c0a1e7069c0d48376a1c3083c12750dd8e3643723ecc39f21c11eb645787ac8ef3438c1e4420d8ef21f6410650f1836e0e5412450ef87de0fc42b150ed8966143a875c3ed0c3201b420e50e98af2192c39a50e787020dfc59c50e5841e0e541bb4a3f850e28fa871d0c9102d43861518300a1bf0cd40b850dd8af21cca86dc10902e543662f884088cf71f0433cc8a70f99031633c85bb0cf5030e06180190189435e40a83c8903323141e4878b8f1620623f6c78b0fd91d3638e874c90e71de443985aea1a343443a650d5911a2302869c335025a05c2868c8c10fd322343f447e591761f92867c0e30051433625d84f6a1971a6439a8889219322bc45647b391761eca863c8c30f7721c43dd50c5917622e2861c33b21830e3c1eb50bf872a092a3c4c7890f5d) (ReplayFast.packedGroup 6 0x4474313921d1f360bac2d18fb5034a18840f386d9052245b47de87390ee91e9e16d84ff1f623ac47d0889d1ea64a043ca88670faa214c5668f9f1ed61ea492f87a71f763e6c17581a500de4734135922490a73ec47588167113a0b6c27f86251f56116c1f285ff00ae10548b08829104a3e9c43388a711021e3431380790b9e496c78e42db9f622b347cf8eb1113a214c8fe92691f7617f4939816901c649fc03681ef242e3e6c175819f00aa07543eb881311060b6a93fd273113a49a47dd85fd23fa214c7d88eb10c4a3eac22d80572452140c41489d510ce0cdc440921722fe189c93b800f1f4e173c2048fb8a4e7214c5668f9f1d6207bc7cd80551d623ec49348fbb1ea622742fe885325021e5c4099272a4d347f4429830924d23d4c937c169026d49a64298fb1159a3e7c758889d0dfa07bc7dc8f9b0ba6180402a862723a24a028fecf6b1d623ec40a8885323fa3e6c03d889d0c021e5c3ca881310ce220c3ea86272406174c7dd86fd1f7147f642991e1959a07bc7cf51db87ca49fa8b0c03323fa45fa36cc1a504da18dc0f3867505d61d1c36c46a58d4a158c07384c490a72274312885304051ea628387a890a7214c88fc06f223d13be27791daa27722748f0862690a73ec47588fa102ce22743128fab08b6015c9348f6b10a63eec89d8f9b24de01ea429c057113a17fc0b392290a0620a441289d510ce229c440878d10a6189c8bf80790a76173c7d3802b22c144ee7d58acd22763e7a934ceb11f563ec40b3850524d11ea617a814f223a204c3d4511d8bfa4472941c4dd07f70f8c1fd527d833e075292fc19f0c02497a934c89d0bfe0f94758805724d21052937c19f113a17fc3cb87951026219c44187d503a6095490e8fb50cce3edc918c617246944ee89d830b80d6069418591cca27709ac1369230a23b220c451913a8f531e5c3d49206959b49f47588fb1159a13fc88e8fab113a09fc312820124de3dac28f8163113a3eec2fe844b25064a16409879700f54a0e44e9273910649ca937c89d0896054403d889d08961e5c409888324de3eec2fe92738c4e174c93a526f89fe44747d5862124e549b63ca8867100e465a3d3c05325021e9c936511d913a112c1f285ff00ae10540b1926e85b745fc3138fa70ba63ee416c82da959b2b341f6889d04fe1894100806f22394a06017815d00f149d67dc87071f7945563128206959b22747588fb104fe18947d5845b24fa080402b889d08962b347a9815d24de48a493a8fba959b22742259281159a3dac035830522a94a0602b889d0bfe0f94225813f02d249bc7b5927f8a0a105293ec89d0c4a09fc10351e18ba6478290ac19f242921362a2884d114a217a93dc601244d49e60349120a4ef174c8f152758c3e49ce44e868d0d0e3ed47de8fb7236f18dc8db52718c72158a8e1c637238547468e88796a4df227421b9269a4d22092936c0dd028e049a28dd1a500e5145628d8514a47f184c8bec42322693ece1f6806d0a3e107a0a2c05f028910262788408913b48fc0078eb11f6645f41f6889d08463ec42208fa70bce101a921c0550c16490a91fd17d113a108c89e8fb2883b0fb4037841ca40b056c16188a0a2fb3eac44e8fb1086a3ac2450c2f322fa46ca44fc021018d202645d880906ad1e9e3d388850f2522767d9889d009e2284037806d1f363dac758923f0e061c247d88fbb1f72054417e860b0a0e1a7c36d889f1146221440987930f52481291fc06f1f36067c758806d1ed6013c7d0814f05e248fc0e7926b8f9a49a6453878d00f548fe03480b71e6945a631785cc91433ecc44e9169114148ae0ae84db0a75489e0cf922a91433e847d5804f1d6222847d88167244e3e6c90f8f6b1f56183475883e5009e01ec3cb87951026219c41587d5082a48bc27f82eb026d487e282921ea44f3e840358f6b1f563ec4758923f244d499e2f1807c91433e847d5817100d622847cd52658b8619da90fc3e5243d48fe17a923ea43f183490f925985e248ba44ec89d1d61490e8d9869f0db6490c3eb44fd8dda0c4a27cc4f90a9213f2450c8a11f6148ee03192589143489c30680630a060bcc914882910ce228436d869f2475498e1f58408a43f487c20a52618b6619da2d3c5a70b42497e17881d4a4bb0fac022840aa4b70fac0228406a4b348a490f91b3833e46ca92bc16100f149562df85c10051494e12a80c0a4a30f9417e9201245e487e90f8828a49f0fb42f18045089e101a28ac5150ac549360988170a49718dc924c673248f1b742e6524580ae48a291fc1510c1248fa921c813114521d645488750b5d22664538898a483207403a523f80ae0f942828415104a209c45388850f1a1e9c902523d81120324060523b9f721c147de5239833e01548d9c60b236501f631b865880f701ec000807ca46f0f8c01983faa46b18dc33b521782d245528cbc3c7064922767d99217113a3e848b4c70b1f7922767d8861307da059c3178631083e13fc44e8001005600cc03d8fa70f2e102440984c710b214ea44ec16722d2131c7de87051f72135c26d8fa7232e3d4a40ec89d103948ce0199212a42f485c7d952319f6e122479a522f833e18340ea51a7833e053c17891a700f548ae12c81d2a42f48ac3819216a45b095406352179f563ec402b8fbb24522094453878d242d48ae7d88fab00ae)) (q (ReplayFast.packedGroup 6 0x4b4e228911aa5a34b1478b52cf9e2e07cc966d02f2597059c8535283a50642ea964cf17258f10d485352c582ba429a961c44f080d4b0638590bca5473c5c211842b25454afe0a48f16a57b05e404f52bb806e089c8c652b9807a0afc0d9475380be0bc493e45878ac61d4c2c352b78a8e1492074c12b01d14ad61da90c2a56715442cb52b1a0c206ac80a8f31049a089c2388aa8a55f00fc2f092a7057e4ab6411878303654aae113929ea553201419352a789b20fea952c4c702254a8e9009060a5231a1c94852a18a0a10b420a529f8bc2463488a83faa53b1a4484c529b87220f5c94cc365049d4a5e8e3874ea52b163429f477f8efe209a947d28f21014a4e0d98fc0a5233e6c85b528f89064262946c2f104a54a2e2eb8626a51309bc91e4eb1807e0fec0d984c71d614a1e0bf8f92a4ff1e3c3c691430cf206cc8c681d324fa0e0c15c820b074e1e643fd8300a4f7015494052098cf2494c8a280212411494601e9250a4a71834031867924a6074a93ac2710c36449a8edc06123b549ce19883d687b30ecc1ec5269854e0b7a10bc2170b9918fe36586c923b1086e2dd8654811718fc045821aa4b3183c91a481f8bb2020401c822b0142207c1fc525189b20fda8ffd2290a0647fa922d1030ded490e2be873ca45f017c92f522b85b213ca912c5d50c4d487e17581d4a41b44e429f48718c6e21c2905d11710fa45fa904c2eb027148162e98626a30700e48c145dd8bba0fea900c5e7080d47fe41391fda27214f286cc4f121b147ce6988d330ac547b63c087d4a3c311c41fc51dd80b649ea8e6c60103a5460e2389182a2f317b4203517787720c3a8b8c77307bd45be3b3859ca2d7154427b5167958e061c55050fd8e0a0f7a877c621083d43a6309841e9f3f02d43bd46a5a1de1a9245dc05523e522be21b91fe836b06740da48a98e3645c2453c71b21f91e5630087949143015445048a580c6487a448c43324ed2236028927a910b0bcc921487980aa481243bc055244d169e02f85a690e30fac906486f80c64942433c3e524012196031925890c706748b348618e3645da058c49701611cde38d8736835f06740d741ad833a06b20d9c19d03650fde1f183f687fb0f8c1fe47d986361f620e7c19f039d10561f2841483a7067c0e941d1833e07423a7c71d0e9d1d2e38e874a90bf1c6c87447338e361cca39ac71b0e69206e21f8f9e8eef206c3bb47bd90361ef23d8c81b0f611e8643887a0907f21c4437483390e220fa409c87110651e5e40987968f03219c3c0482990ce20a2043c88d010d20c644688308d43229435047f7914a1fda3cfc8af0f3d1e664578798905f22bc417480b9176202a070c8bb01c11fe645d87f88f7f22143df479b91521e6a006c8a700191a8644886a08b5f21e42d7485d90ee16ba2a2c8650a89216e42f8544901b21842a2480b90b615123d0c8630a891e7e42e854486af20341ab479990160d5a070c79f01c11dde3d080e0810f1e64043400d8eee00323c0c781001945862e18656a29b186420c514580c648ba89dc4352489446e1f691eca1f3068c8ee44bd8e4e12f20d8c5db036143761f7916e8efb0fac3be4fbd876a43e23a1c7250e8508fe0d1823e9f770fac8a64fb987d645aa074c17501d11ab639386ac8437069c10d47578e4a1d5a3adc7250eb51d76392875c88cf0fbc23341c983460722202c3eb0809190639486408e831c8c3a0473f8e461cfa39ec7230e79107e1f6841e856306a415844c587e213123a2c7230e893ede1c690dc880f0fac203440387d6100a7d9c61d1f653ed61dd91789f6301bc88d4fab87d645127d3c36b06ca0c3a3d3c2b323cd102e21f87a684a717540eac601033e102c0ea424d849a0d74129480f8a8a0d5c40788628a3b10fc28e4fa18c3a44d220dc3ed09fe106a7cfc03d0a393e6e30c91349ed718dc32a485789e247623e6c5ff0f9a215c8f14f538bda496a3d7c7af06ae203e438880e9e6b087404f4f1d8c3619ca758c2b302251f5e40987d6904b152429047cd833e0f943e6882503aa10541758acd89fe04e22d1c5a30dad22762c2916c90a7185c422c6370b991e9e01e917f221e14723cad1b30817467c31344099d62227490481e685b722bc42241e79d621e9c7cd8055113a1e9c7cd860108120fb47d88eb103ce3d4c16d8fa70816220443387950f53058c03d42db913a058c8b041e79d623ec416d81e709fe4a043cb881310b248ac93a47a7a3c2079a28ec3e30baa482a204c2db09fe3ec4758889d0c4a3eac22d83e50bfe015c20a8829104a219c45388810f1a49dc9408fb91ea6478c8bf85cf1f4e0fac024840883cf0b6c27f8fb1159a3e7c758889d1f42059c429851d009e015402980511f363dac79a81a50c42147c1358fbb03ce0bac942911c8a3b3e8442983ed1f623ac40b3889d05b614743d3851f1f7617f48b08fa71106102e024889d0c4e173c2e98fb909e2102a3d3cfa110a6227431287a700de080a3d3c2db113a3ec47d088531d623dac3d48fbb0f4e18745668f9f1e3a44ec2fd86011f6e3e6c13681e70dea031278eceb11f62059c441c88110ce1e5403d47a7913a189436cc1a5040514767d088531f623ac40b3889d05b613fc5668f9f1ea64a043cb87951026219c42c888311461f54915853d1f7216243d3851f0a3a01b47dd85fd2366) (ReplayFast.packedGroup 6 0x489c52bc1cf0c1a0bc48408f9308a24bf251fcf171ece00bc2738fd9258240bc7a3805102b601cc3c686790f1e445c99890b12526405412c9227039e183484090a7088e4a9c830844f14ce07f418d8a3f036e295a949cf1725c24b0481784e71fb23c5c7b3802f1e8e01440ad80730f1a19e43c79143266242c49a08255039e445c2419081214e4a9c830844f14ce07dc18d9292a6830a7c0fb821d231a3f02998cf171ece00bc2738fd9258240bc7a3805102b601cc18a88810c02112431352c19e2e3d9c96090b1258a40542738fd9214e112c93d8601062a220431385d703ea3f02962c4e71fb23c5c0178f4700a247743ea8315258a01ca965d2a720c14a1e2ef82c500e61f0c0d944e789ce42c494381f3205d4a1e78b92cb250d3ac62f08eb0a50f4cc47e08f4709ce4a1c858533189ce07b4858528f889e114c94746a78d4e0ac2943cf170062014403992838f1e450c8fed2f125dd465e8cb902e8f97010408a45878b0e4ae47e045878b9e17d42f9928320c1107685b861b083a3c5a273cf17266240547a390b70c360144273908100de45f42c39061006601dc3c791172286429c28e92131ece42ec8fe87cb01c64a1a3e5c5d51e2e00cc1fd84c70f963f0499f8eb100823cc28fecf471e2e4cc4273908100de42dc30d917d00a2161c830803300ee1e3c88b9341224213fc853851d1ece484c85d83ed0c4a06948fe858909564d0c7c9812b02d2081c06880470be60b7401480a303914d0e08c81710b0e418485b861b09ce4204037917d1e2e00cc7a3805100ee1e3c88b90a7217a484c38390baa3fb04fc78b805123fa01da9a0d331253a4052990c84b0a15161e27390812662161c80a5291808a10122c3c06f09db4a44348844d2131139e85385ff1e2e10dc7a3805126420c5444084e722fe4182273cf17086e3d1c0289321062a2204273902f03d63f042eb91e289cf3c5c9988f4700a210dc99083151102224485d85ff0f1a463c2419099082a13fc3c991390c4a42dc7348e650632059c10390bd267a131c27684e70a7e162425593412672161a9a0d33101a14c8678b807700f600c40b393211f814cfe2eb92baa67b17d402591d8a6770ecc87a5339811a43728fed1fd0f254cc699881f121614cc685b861b1e8e3c5c9989339083b108c21b841d21014ce678b805103d23f040188076a66f00cc03c5331a66207a47e05331a16e186c2eb92e7210201bc8be90b704da3c5c30d85d700621e3c8a181b3056607bc81792f121764b9c8408fb100de1e4c992d1391f6b42dc78b91210cee031427f85c30b663ed485381670a76131c3b086d0a5cf0c544408f17258f10dc8f150b7a16e4c9478b8881062a4b9a85bd0b7264a4b1c85893311f82175c2fd8626a66b4884999c02d00a201da998cf17216e4ccc7ec805526621e3433c92c72162199c8e65333a58e42c485b868703d24052998d325265f3c5c973d2e700f54c363c6918f26194cb60a48078a657014c016932991024c9e18a8076a6474c8c78b53259e2e4b1c85893238896429a910c31524414c860f5902ea63f09948e6531d889a496a98dc14300f14c669628078a62f13c4853889121754c4e0fa92e3205d4bae2f092a6a5cb179c229925aa58f3c5c9759081258e42dc97590810c0a3c5c02b92e5202a4c4c83085e7262e3f6412d848103a642643ea8453062a496c03b802d1e614c5e9899061216e4bac8408f1700ae4b940f693170902426298bc5e708a6496c79890151e2e3f0401880770f1e450c11392bb035a177c0f990bb205e0afc7b3931580924362989d0b725d642043028f1700ae4b9480a8e67006601dc24384810f1e1e3488b91430cf2463c90a84151fb207b47e085e125764c461fd83f90ade12cc987c47d10622032986d1db214d4c2e8a79060a6134b8478b53078bce4b0a90ac60724294bae9729015216e4bac97b868921314bae9729015216e3c5c7a392eb0cf24bd47ec848509124264840806f227d4bae975902f26023c5c028878d00ee01cc98392d1a5a23d9a983c4231e2e4c1496bd2d720c14c162f393038092101a980cf17006207e47e052eb9e2e4b9480a90b725d600ac01880331f8241842f490a702ce4c043c6807b0846101a980cf170cf24bd42448fd921024bfe037914ea5d74bac85b52f58c0e21da978c2c125e94bae242848925e24bac84c52fb9e2e4b2c03952f19e2e4b9480a8051216e122497890811f2644f40a7806f00e63f643c686070cf221da978c48925fa4202972d0b71e2e4bb49728f31005a07ec0f8902f1fb2181c978842325f63d1c13281d30faa0c540398489029e42047c992fd80da44f297dcf172592420497b92e121314bc60f88fd91e2e4b94798802d25da4bc297cc5e107f14bc685b86071e2e01dc3c6867925e14bde30992d2a5bb181c01692dca5eb177c0d952f382c601e28f0c5e123c14bc633381d2a5df42f438290baa2b3456419152ed9e2e01540f88fd8a5d7114484052e98e1213e2973cf1702c6429a972c1fb205e4b8c85b81f11fb2181c78b805503ee3f040fd902f25ce074c3a9825504ca3e4c9728f46a5cf3c5c018851aa5473c5c951842b008a4182972c0652479455e8ab81aca5c74b2c78b52e1888e429a96ac5df25a94b7e303805525bb099496dc07725b346940e952d78882429a96ac7092175))) (q (q (ReplayFast.packedGroup 6 0x8b40338fd9040209fc86c928f00f143662eb80310f1e1e348a1867910c606cc8e6838304164362947c08b00ca4afc7c9422d9e2e42c48fe9081086e015c018929d1e624b149478fd9234208b2947cf1700ae10dc962901503de40bc94785d725cd4b1601891a1267d4a760d590b1011642dc0449289202a080413880c101964a728fec1ab011642dc03491fd1e6202249448201258309c406352bd9e2e014c99651fda16242dc30c808b00d245f478b8031035647f413f933f040e08043e49275062a0c1403b80531f2547f685b8619011601a48be8f17006240548fe87c9062a01ec971902f03de3f64949c05500ed47f685b808b202a42c430c806922fa175c78b803103660acc1168fd903de40bc97890bb23fa1e4c947d0a724cb059c03d51fd83de40bc04590b700d249d4137861922fa4c92116d0b11e2e00c44318221045a175c0d990b7011602cc3308e6700aa43648fcd3270fa943663008055239a49f415183a71f3f09a43f483569e8f160c3ad4b9380d23e6a52bc03302ce49049094a3fa14e14760179281103a1472407c143261a01e22eec4dd0bb91e8e01988ae8eab049420a45bd862a2204273c6010c4d11ce8fc81d28117429c2738fd9011641842398f171e8e01440198077062a22042d290b10f1e445c90992ee8b4b18048bf458789fe1062239cf1701164b5a1e2c1210ef5022e04590a684c7175c018860100a21e3c3c691430cf2218c0d9888d239a49f4151838304be098c118c8090fb608da045c2311e620f1485892e521324c2404543c59e2e112c045c08b0f523c5a045cf17062a220404590b108960f12045c793227208c4798808b00923d1c85b8f170c1e179c97290992612120c840844f24c6131c89e841900da13fc7c981510a7508c6045804909ce3f647a38f17046242c4300847321b242ec2e990a708964cd2239cf17046242c47a3842326660c5444083c488d316f493243c589ce3f64300808b0c4e175c2e98fc105a342ec11fc4f1267908c67a3928f260a022a0bdc0492585022e2738fd91e2e3d1c0288f67005e4b04817815b00e61e3c7cf91171f26022c2d0860d0c024204858806d214e4c2c06fc02f08824a9a045c4e71fb23c5c960902f1ece00bc7a3805102b601cc3c68679244e405404590b10f1e450c0fb91fd1f81022e2738fd9258240bc78b8f4700a23d9c017815b02f601cc3c6867924fa0bb40e9826304be489c80a831511021e4c402878f228646047e0846920c2012c2fa84732132112404583270c4e0acc2d280df0391022e78b8f471ece4b0481784e71fb205ec028802f02b601cc3c6867924fa489c80a878f228646047e0846920c211cc84c84490bea012c17681d304c6097c12a8315110242dc3308e691cca399c31385a50ba642f406f90bb039208fc1688587012a022c1bb83c50eaa0d5c40487990fbe22ac45e82310e621d3c3628b928b0f3d1c7b392c1205e139c7ec8f1702f60144017815b00e61e3433c927d244e40543c7914323023f04234906101a611ce2fa804b1e2e00bc028815b00e61e4c402878f0f461e6c0678f3102f2020404f821d08e6476418d880e88d33c5c960902f1ece00bc7a3805102b601cc18a888124bd05ee7b38f17258240bc0ad84e71fb200bc7a3805102f60f042348a57213201cc3c7878d222e19e495e9227202a28fc8588203252641848c185871e6128fe78b802f00a2056c0398793100a07dc51f8fc0a57b3d1c78b80511ece00bc960902f02b6295c84c80730f1e445c2d090a7088e4af49654f9f8f1a19e43c7819f0ea60bc406e85ab1f3e073a95ed29321623c5c7b392c1205e3d1c0ad8a572132120c840844f02e6284a949cf171ece00bc960902f1e8e01440ad80730f2620143c7914308d205ec1e0918108e63f0252bd293202a3d9c234817b07823c5c960902f02b6139c7ec802f1e8e01440398793062a20144408a571f8211cc83081f72162180492fc443244911ce025847321f1295e3c988051e2e056c51fc2bf064d203e26380fe8b0f1e3c8a191171e2e00bc40785cf0bd2161c22190b0901f010c3c9880507823c5c0ad81c908e70acc1934469843a05ec1e08f671e2e4b04817815b09ce3f640178f4700a201cc3c887f108d2405412c828888d30a5c0bdcf671e2e4b04817815b09ce3f640178f4700a228fc2d085a514ae4264039878f0f1a450c33c922703a649f480a825504be098c176829f043a037c8ab8fc081bf3c5c7b3802f09ce3f64960902f1e8e01440ad80730f1e1e6c0cf8e67043a090479880810142027c3bd846908e605ec06f880e94af28fc2d08f671e2e4b04817815b09ce3f640178f4700a24a4c80a8a5700f222ec3c782550f36450c14f821d22ae3f041208f3101024af28abc2bf0359295e94990151ece3c5c960902f005e3d1c99190b1258a1e3c3c681f7228619e47e08a57057e09548ab4a3f9ece3c5c960902f02b600bc7a3805100e6139c7ec8a3f216218047b38f17258240bc0ad802f1e8e01443c683150cf2220492f8f9325c222bc84052e1a16e1864036917d0c4d28fe51f9099252640547b38f17258240bc0178f47258a1e3c3c691430cf24d0412a8a56a58b3c5c02892fa94af139c7ec8f171e8e014452b81d2a5273d9c78b92c1205e056c2738fd9005e3d1c0288259258a01cc858878d0cf2) (ReplayFast.packedGroup 6 0x491630b9244a3170ecc19983d6957f462c0c38185157d49fe0c4818717bd49b63248bd88fd3192c42f91e50465099e3f48266a3fb1c7436a82a3252d468e1d9833307b5466e1c99098a2b3187420c512d907a122a883c45f219d4356092840f225a060a7b3cf67091d0b2688382c8a19f1d3441e848ea1830dac12550bd87e642f43218478a17b0fcc7d5847b012a093285dc773067e0f7a85bc813118542c63628740a14f1b0c3a05099852a42061da83dca0c31b543a5505f8ee63f02817c5810b3140561c1856f013a3f6607c817c9f8315ec2cc4fb5868e3e7e14e83de9f270a747b7c7730b3d3d9e86a81828fdb1fb4420485190a2230a7adc81311693cc6459883108f93c5e27983f308f13ae612482130ca93a7e27b84f31d3701248bc4e6982f23d6a733c5c30ca9227e1d983292181203e1999170900f075c13946a580da44da275c3b306620f6a231c46309d6018c0308e9a89d7118c75c805f1d3d118e029805500ae3dba1abc055086a183403c919b08290bee2f092ba85ef4bc4160915885df17942f3905e84df0144039422d82b64ae4112c7c300f5048e01f92f1222a484a045c54909d61a92043d0b7011608b420e8b932102021c3068fd903e207cc80a88071e61021e4078fb5113e39a485b808b083a2e4c840826f045a02cc78b8e6705de3e4c190901505a23cc40f98fd9265a06741f2878f0f1a450c33c918f231a451420a8225043e0bec17b812306ae1dec23180869e63022c78b826f1f6a39a4407889f1f260c8480a82d11e6202240d590b703fa019c9604321a16e022c20e8b93210208b40f881fb06423f64817878d0cf22192177c80f113e39a485b808b083a2e4c840826f045a02cc3308e6700ca3f043c7878d228619e48c681b3100e0e0c80a81f103f64a247ec902f1e6245140e982b504420bbc7cf4807a16e022c20e8b9321023f043c68679100e01944078fb5113e39a41378f1705a24b2a407c80f1ece227c20e85e10bbe418498a90ba9f833ed499743219f6a39a411681fb064240ba407c89f1cd242dc045841d17264204137822d1e2e399c7da8fc1205e07cc7ec860d101e426493f9318a1333f04817889f25aa08b2407d0b7011610745c99081045a3f0481781f31fb218347da8e6904de203c78b4fc19f6a227c734826f045a3c5c0ad928300f13ed685b808b083a2e4c9649080913f3f0485b808b083a2e4c840822d03da3f6430681f9205e39a41378f17214e10d40b391fd114a22ec3c68f9304aa19e48c79145082a0bac27f889e9cd342dc045841d172642041168f17005600c4019802f005a4c047e090611ece3cc481781a303da0fac04492a31fb2429c4528f93147f0194867480784de022c85b825504e23f6431ec60d03a513b642184e4883b18c4116432184de3c5c971807885a3468495d426fa16e08b4307808b1e2e013c029805500ae4bb47c98fd921024b3c13881ed1f622e4c228844f1f824484960909902620224958422d811642dc78b90b1045a3f04137805500ae3f6484081eb04e207a420e8fb1205e405417592e324da01ea137c2d1210242c485b8619011601a48be8f1704de3d9c190901509da28fc8304321845a3f041689081216242dc30c808b00d245f478b826f1ece00bc8fe831511021e4c89c912109fe2e4c0fa81e9205e3f6497186010c4e175483090a7089a14f42c6909884df0b4484090b70c32022c034917d1e2e0c84798802d04de0c548fe426fa16209bc83085d51e2e0b4484083211e6200b485b8619011601a48be822d1f82220440386270c023f6413881eb1f6240bc17591fd25c60c8c3c982b322723ed4389426f85a242041168fc1216242dc30c808b00d239a473284ed202a42f41378677234618f4277933c864342c485b808b00d24a2480a832109da4182190c22d1f82011c0d183ed011601a4044802901c63e4c85b90b10c3245f478b80330baa4af43c78793062a445c89c8881064242ec91990a6864308b47e082dd216242dc30c808b00d245f431386011fb209c40f58fb11f6a40ba168c22d1f8242c478b8321006600bc8308f67259a42c42ff8f17086e0c840199061005e3d9c168841510f6220433c8315251e01ea168cf17216210dc2ff882911020b42966d31726790b461168fc121624814168519780ce49d2190c22d1f823c5c858843723fa1e348c785ff0cf210549478793100a022c85b83211fb2019c93a81e903d60bac8cb9014864342c42ff8f17086e47f43c6918f082a0c8433c92bf824a4512190c08b216217fc78b843723fa1e348c7841509fe3e4c33c83211fb2451417591cd1e6b095444fc065113e04f2190c08b00ca08b47e08f17216210dc8fe878d0cf217fc8c78415251e0c544408793100a1e3c3cd90b724ea09c40f481eb202a40bc95f8f67045a3f0478b90b1086e17fc90290bb0be60bac0458065078e0c841598f3525973cc404480c69e6b05e4063801100fe3cd40e452bf845a3f0478b90b1086e17fc18a8881240a42ec02382dd01c64b9c2ea9061253b13c408a528f89fe08b47e08f17251e4a747c992bf03d64b3295fc22d1f824c4c7ec8205228a0bac90b92d0a53b3c5c0a7811f205e45140f58fd8a51f022c03380651fb23e4c08f9144a3fb01dc78b422da162022c05990b70cc23c5c73381ab006247f48408057086e)) (q (ReplayFast.packedGroup 6 0x192c14390e7115622cc862888b2632124c34c8661175a199c59d8afb2733160c3b39397877a1d729cac76d0b394e4e32688b884d319b4134538d876e1dac9c353758afa4dd253bc3b72711284e509938d14ed4e461a5938f8ede0f6a884c3b522114bb63b583930afa4bb43a0538d94264af29c5c3930ee213aa9c4c34b0ee60f6a9a9c3b526a543461d890d0a6d70ec436a936aa70f0e3c19e83daa70b027411b5383841602dc1345171a2e222c29bfc66525cd4c260988310a5cf0ec43a64b85876e1d941ed4a13859a284c54c876f0ed24c245c2937f157e22f486492e70c961cd442f856b166d4e061da829507ad4dfe1c5838916714df632484a111714dee326937a970b2e140c48ae6a6f712849b64a1394264de614e8c08a6ef0eb4105866708be02dc3f6c2690fda123a9a8c3b526a14d361c490150d621ec445b934ca6eb1dc488c537384fe0f729b8c5750e694dbe1058230a24b0c140359124a6db0a0c96551c5a38a1d3a9b5c1250e9e4da68638182a6cf20243ed8232a6cb0e2c2b593638c9649b61d8926c9ecf0eb405b866708be12647b34f9f867e0f6a54cc3491f3d284e54c87730b3e0a745094a99953206140c68b36a5071b9c3ad4a13a506284a9b0c7bb0fd54d7e15c817ca6bb15ec817535b90be4d6645590c526af0eac5d653558fc21e240be535385220f7284cc3930ede42629a8c29521e94d3e1058283046d4d3632785750e6d4d2e2c187670b314d262ba8860a68f07242f98712a68b20fc9a1c49d0b1d4d0622f847ca65b0d040b9459b8b02166a858c76d216149ce1d29324a4db1cd49a288aaa2e3211c27150f783c6475a85ec3b324e530261a5917094f30e1c35887328a8706dc15482de859b29e41668542945712cc5154bdd9156299e8628abe9457138c42187b988be202a2a1cb2514ce2b3c3dc8bdd17c21c6c1c685790e6622ac41b90c5157e30245f187670a86160c7e08a2a8a8712c455f8be30b02150c372840d0a413c5e05293408a872afc5f1854309322f622a1c543091a122c05980b70cc22e84107828f077a09e25eec57d25f62f645f1857708be1c7455f88bd0f3e15f498b876d0d8640bc515cbdb09662f723dcca2b17c20e342bc926d0e361cd445588b310621ee42bd8bd917b6126422f880b099e11e23dcc735116620c4455871b21ee1ee45ec4abf87622eb23dcc6af0932117c405847907e61ee2515c6af073215f497d874517b22f8c32185770932117c38e83b10cc622e43a6827f117a20bc3cf8479217a12c43dcc4cf09e62f6a166d32d14f2061c55f8acf059a1abc5158b0b0f724c5c59c47b986f61abc3588b350f724d0c2bd871b09262ccc2ba845f0e6a22ac459880b106212c478b53438f720dec1d19319117a4324873d3470e6928ae0c38acf14561abc1d19343262e2ce487387b9268e1cd445588b3218a222c98c84930d3a1a6431286630e2e1d9c59d5319a63216729a3c57516651ee63248b32859b061c1668b0b14f22afc99687b8a68b43145d65343925e24cc13f828515f606dc107817302e207f48788105020201ac9a0c0a300511ee60c387b914552ff614c81b703f91ee6497893302e604140808299036e05c40fe806b005246d405190f0859b061c515892f126629e45678abf07464cb45fe8b35059a0c6c58d829902e605c40838103023204b4599802908be126405180d1016602e40c18afb0f72199c3c3848e859b2cd416693318d864c5a166cb350af6087459c8b330e360dec2ba845f0c92126439988ab116222cc40587f7106212c423e847907e600e427a80eb253e0b325fec4c706f60acc0c38a2b14f22afc1d1932d26620e6459c829902e605c408c80e30f9603440598bfd11561ecc0c15331a65a29e455f818714560acc2639331268205c4071811500220294023829901a2092410780c6a68329e455f932d02e54cd63d088b4a663006c007932f822a05ca3bcc7790e654c2e151930aa65b29e41a68abea64f1924871c3c921c61cd2992c66311714c8e3248730a6331d9c5d68b3aa62f0e643b6857d0e813d6e7ad8478a6271b54180874ba38a1d2a87bc71b21ee22ac9368734a61b117c23c530b8d620b2297dc5830ec6166293fc64908f10b261c382c90e6543de2588c099016117c5ec4bad8cc61d32567d27f164a063c59b4a7987222b3c53c829b175a0edc87b4bad94f22eb456792fb18120d2c14d9170a613302497dc18916754bb61db858307b61bf43ad4a79959e2eb453c52e1868e05c253cca79180f0edc3b4839117ff0d2c1ed4bada5c24bb45d6829b14ef29dc0c48a2a975b3ef45ff8bad03122bea5ffc3df0ede0e441eb8363076219943a688bd21922ffc0c486650e9a22f48648b39166615ac324873523220e1c35792ef16152ffe60392fb17fd4c061c685790c861cd297dc5750c921cd41c68b36a5df06dc17052ed86962b3a840c391051a4202973cc0703122ce2971c7f705954b86567877325af0d2c14b83dea5ab15f481752d188be123a967c10905c54b360338028a597199445c4e678b6a399a964c34b07bd4af63b992a3895216725fec7310e6619242b88bfc959f4a8c567829b14252b3e9518f6f15332b3c0c48a98a56322d441f858ea54704fc0c2818d25062afc59b829b1edd4a3e05b8182a51301b48925283830a28aa45cc8b90e99) (q (ReplayFast.packedGroup 6 0x1246a5842308a6113c16880571be9352e1158b6c99db32ac5c98df496db3ee41af87050e121b2c8b98b6d1b960afc6764b8b8e0a37c24acc22b032a00ac1af8371049e05d40bb89591a96454c02381bd03f22e2c9e684771b563554667815b00aa01cc3c6867923661bec6f653cd95d22d9c2a7855d279a03e427a8b86a79b333c3188b81088233625c5c54f06be15743a284fb279a2d9c5748b8b170e339e35880f919cd4f3623b8dab1bd2333c1618b6d8c922db26a5c1fd0e16352a8fbc70508ee37c24acc0b503da25645aec177258125668fb822b032a00ac64d8b5d010225643c7879b014211dc696845327992566015895904dd4f3606884a8a787352c3828d44a3ef07b40f98d26903f11dc40f4b5d86be0dc412780d5081211d452040b5816a1a0c6294967a2861fba2dbcc3b009630aa05ac37106ce02d413c8195005616dc4b385db0d1a1a0c3478e4d190e389497b8e0700ae0b4421a8e3692f30c148fb49678d0635024adc175027e056c0a18d2719e20c1409940b5832a0d7c1b8824f0b6e1a0c05a495982ce34d205ad3bb1a82176c643802b03621f143e4879d062a208405a804918a6338c2b085570a9e15740bb815504de24860639148816b321c0158de508ee2d741fc80b518a5246e07a8aa8816b15842ab854f0aba10ac21e84430142381c7128e4d016a4bdc8a445b7832a0d7c1b8824f02ea05dc8a980470d0637946438ce308ee08ac0bc8ae8832b05d40bb819512ce068c4ad80290b6e246c11593d292370dc41b38c831cba246c13a8d6904b625e404e8920923707b43438e488b6f0d7c1b8824f12ce05dc0ba81a3005216dc0e4836712b2246a4b3c19506be0dc4127817506ce05dc4b393bb12be4f3413a81a500524f0c9e893d38d06321a9e8c47727a54f0e64193c31a794f369dd817502ee25449e893cd1cba34f412d8d69034a4f0c01453cd92a205dc063817502ee4f140d2802907d64f329e9c3eb0d0637929e8c95102ee321c12e80c718c94eee9e893bb19054f46113822b1a794f169e2825d04b235b29e2c5610aae153c2ae8c9f04b645229dfc177018d259e1af8371049e365c4b38c72a5b7031c650419586be0dc412781951b2e31cc4ad89679a4a08bc0ba817712be11d423b8d8b1b060fac01481a50b724f54203495b98e6365c0ba81770346454c0148d8307da11dc2ec80391b0e256c1fc882318661e5c9e2495b885630ca0cac95b06be0dc412793bf02ea05dc0ca8229045631b40d18967005125ae3478c7a92cf08ac1f68c7902ee05d41148c6d22a631dc637896700c6183460d8033085625824b3c5c50b7e0dc41b3918892c305dc063825525b506561af8371049e256c0ca895e92b3430c0c38958832b05d41af854f02ee258401485bf0b8a246c339864912d644643b2876312b206544b3496186be153c2e085c7122e19cc324896922321d943b1896112ad257e0ba817712ba257c01453cfa79e11d42378c76a79f31ec23b8dd2a79b257c05b8ca508ee31929e5c6e50a4125860ca896292b70d7c1b8824f277e05d42ab836702ee320c6b493cd0052068c2e085c71a7a089c9e78de127a2380c9e9895b081e4f2c4b087cf22864cfc95d8e490bbe398433986e527af1c143ad53d386be0dc412793d312b94f562298200a7a7068c10084530932387a9e8d135089e08029e7c35f06e2093c6b481a31a7a320c11382fb0f82257433c84711c3e4f2c701913f04014f2e0bb860d00c64f2a9e6c35f06e2093c9df8c831ad20fb470180630c1a0fac6f0803902ee313c21580770f1a19e49e5d2272793074c9168cb4a77f05d40bb81a500520fac1f693bf190637847018039278634f40f68c4f1c92110c9e3c0570bfe17549108076a7870fac6f085e100720fb47018c4f08564f0a9e2c05700ed4efe9df822912be4f1c9de854f0452257c9e3835f0c924f1464853c784520fac1af854f08ee1a346ee86491be24f164b587050e894f0e02b82d0a77f0fac9df822b12be11dc69681ed27831a346ee53bf98da07b49dec68d18fd25460ba817712a2253c01453bb845231b23bfc5030efe48a29dcc1d7066a08129dbc3f107da148a9dac5ed0bd613ca9d9c1a7034a09ca9d8c2dd17c54ebe10a82788d9f15a49a046bf8d7e1b3c2e6484f88ba1154309912086a31e1c427423b8ab2154c292423584760d4411a53ad831228a29d5d0491df610ac83453a9831e242a984c71b26114e9e31c8466a74b0a4c06c536994ce20b2567c2830cca404a509c3b126d10b3650982cd159d4e8e1a6829317b54e862f586570b861b425f1c5f303912f6e0ec81fc97b30cd40ee81fc96e7129c06c4afb877a218637285850eb509ee1a6817084ef09ec1b2827689a31614372852488ff15a49588860859b284c1668afb030e2dcc5f1856517b215f45f0857b17b6193c38d809d0712217c45588b3116a20c43c4817d08be202c268847e97c7061c5b993a10aee027422f864d093211f45f1882ca743061c5ec4afb94260b3457d4be3a18a2afc9a58be2a73f12cc22f87a0a66b12cc4055309a66a1cd237ac6f526114e760eb8fa704e94e6e264880aa4e7192c1439272a72717a40e453198446021a873c2870c9a2ce624c927295f72c9457383a315f615f43b6934b0b3a2cec2498663050e4e4c5994afb964a2b9c1be83a31672) (ReplayFast.packedGroup 6 0x352e0e182489707012c0248d252302331a112cc7302ee05d41128b830052171400285e306e20d7c6a5881ea24b015c6764d4b87da361c1f58d831b1e00e421381ed03f2353c6be8c3300c62cd4676c16700f12e0e00281a306be0dc412485c70bc619625b6c18713792da60ba817724a92cd6220878f0f1a445c8c792332276367c37d8da292b31b749eb86ac923732842448d9a91a316ec32e4225844a30ca40fc2490cb1089640f860f000a178c00a80170c6e17346c782251b06110448d913f1b0e234402b84410f1e1e3488b918f246648a46cf86a31b45246e6c78d8318e6362c48d86590372013240fcd8f044a360c6398c330882207c6c584711236331c0ae841324a1246e220802b008e34948f088230f2e01ec03b813f02ce054402a8d7d19ee44946a7481f844a360c6c78c33088200141b8835f103e011c12488d10f1e445c9198d9f0cb61ce46d348d18f52363a40fc005044a360c6c78c330882366c01585e318e60dc41b38cc7009a057403d878f222e037c2d081ed0372353c13a86591176207c2dd82651b0e4b4c650481f80c605dc21592dd25b50ff66c384811b150896002837106be012c12483fd044919ee281835687fb178c229844f1b16361c240807d1b350896024854f0aba3ee40cac65b0d8613da05fc447059900160ca80051b2e31cc05f8d831866363c1128423086a112c1fe45b78f8601ca112cc330092331c6c7815d0096349411281b0817f00146398d97032a176405f822f1a4a011c6198cc71b1e11040ae80df08274a1441143fd87fa364a05fc00518e6365c23b819506be0dc412780bf008e331c1f9854f0aba207c6c7410b8882363a05fc3f3000a31cc6cb8477032a00ac1af8371049e3494619804d082602fc08582d9170e367c26b8d8e882730cc69284770bb206c43e4820710420fe4211842b07fb44f46c340bf88ee176405f813f02d2363c67b844100a649041fc40bf88ee176408884c707fa208c3c181b0800b0014627800506be0dc41278195017e3784641802b0b6e34f402384131c92110c33d88d10d0e3972468d3bf04e225646b4467b800a0d7c1b8824f032a02fc6f0802b190616dc69e8047082639242218ce1196a014428e8e32882737842098423085644f470144139bc216dc69e8ce108261e3c3c691170cf2234448d8e030cf625ae0bb860d10ee4f2248dcce11bc2153c2ae8e3309ea494426c84711c3e11445c1809d1669234602a867b83da35a22dbc2fb0f920c5433d8e490b6e380c02b842b00ed19ee17d87c9062a110c99980770d0e32d402a8e5d277e09c46b445b785f61f244108315247e4ccc8f08cb525ee387a05fc02b009601249dd8d3d189e338405f8413882638ca0a1c053028601ca209c15d00f609bc21a8447089632d47018e1f25ee392205fcc830f1e450c8c6933f22ae177c7248dbd0e12398205ac35f06da2ba45c380f9016a2d9c1a082de816b246c574400586be0dc41278195000a306c115867b016a11dc2db8c3b009225ac2a7855d1f722db427b40b5800a02d40ca835f06e2093c60d867b1f3630fc623822b005605dc46885b703621f143ce80a1183e104c05f40a181020282468c427170119ee0028c1b0cf62da423b88d096d330ec229896b8d1a312a468c00506be0dc41278c1b0cf608ac46880d1148123465748177017e12949e0467b84560d7c1b8824f188611d446844139f3630fc16680d1277e09541388413082230bc0e9867b0361207e27a84d9170d001600293bd000a207c63c913f12d5207e0028195103e10d463e481f8056015c03b878f222e450c5b48c6d0bb6207a5b4c17502ee454c0238c7718ce176406f8c7c903f4eec8c68c6c813f015c0bb80c704e231bc3068960800b02d40ca802b06be0dc4127800516d233b402b809f0d1a32c49df825504e2359430681d312c21f3c21591431bba06c40258d38813f015c1f2822b00560204346881f1bba012c0248d3919ba06740d887c10f8a1f24006879d062a027c0768072903f10ac40f4ced805633b43468dfe99db08ac0bb8619226a108c2268ced1a96031c8868271094a47dc23b93cd95d24f060c48b88a3ef37744ac8d549a971a346584ced903e4f025b4c00516d211d43468e1a96d308ac1af8371049e23424acc0550c022582468c0db1481001611580b5032a00ac1af8371049e0db44ac81ab033a176c95d87c10f920c546a591f7000a0f9402b82d100e610ac2188dd31c5201241738cd5058a2b845b3809901da0032002cd4b0bb64aec3e483150f8a1e743e0819d045600ac1af8371049e4f34211800500e6234406a8b9316d123460158a411442234423a93cf0132012400680ed19a900160028051014211d467653cd8bb64aec3e483150f8a1e7411582d1266600140508475279e32ac6fa844f172547de4ac85db25761f2418a80b5032a00ac0bb913f23ee0b44999805700aa32a49608d58a3ef352c2ed92bb0f920c540158b6900ae10ac21a80731bae012466c8e4302b61c2c6da4b6986be08ac1b8824f1c1606ac1af854f06da15746fc84411b9e01241738cd309ee0b1426d8b689a97176c95d87c9062a1f143ce822b0056352c050800501020b4403984230e0a1c24721843502ce36bc5c98ca29b97372c6fa84471bf1372e21884351c2d352e2ed802b06be0dc4127847523ee))))) (q (q (q (ReplayFast.packedGroup 6 0x25d20dacc530f8a178c615879d0cb218cc2f08227033a1cac01c83e306be0db417d87c103e630dc62f87391c16315c1708873058218140da8c3f07ea11445b24e0b8e72315c34f86ff18b51f16615822718a60dc41b38c2f04ea096c17d8adf0f8a1fc40c382888f3b17843ce92ba99cf1c2c38487408f3b178411380390f8a1f243ce882101420fe460f92f7258230fa2d1c0050c6e168c7058ce6a25f00c40168c6c9c17178c32b860f06be155c1b3854f0ce61d843a086fb0eb5339e00285a3223a08940a38c7f189637740168ce71a720bec2f087c9062a382c168933300aa32c45ae8d649c17108c2158f9b1bfd339e2f7807c931f011c9d846ef8cf221dc65845a3800a08941b8835f04924cfc2d18c7f0c6e17bc969817702ea454c01681a3131e1bbc4edc45905991bbe30b83ed224217343778672931f38bc0bb8175034639544998dff07da44ba499c057233a44ea2d1c60f000a18dc1af837104924b4c2ab8367131e168c2ae860f02ee05d41af83710492454c00285ef034618dc2a7836d0e0a13cc35685cd0ce6005c38283710ec243c4499498f8c1e001431b835f06e209242f792d302ee05d48a981a30a9e0db42ae86ff0e061bec2798741249200a449982e31c1619cc0b886e50dce04f2499c175022a18c44e889db131e339c49952498c1e068c00b9248a67f08941af837104924b4c625863105994b6e37f8c5ea5a705dc0ba915308463e6c6f88c3f18764b062138c469be337c421584411bf137c66e784351bad0896002837102ea0d7c0bb82251be248ac8a98249223948ae2118f9b245648b622584431bad48ae61f84291875488622584491c2d37c611281471be2112c73851c3813a28e28a3c6871bc944c61b8836702ee031c898911a98cf1224652422598ce051c1128e718d0e38da736c6871c0d319e002822518ce39b48a391c302ee05d48a98dd70baa068c3128df907da18647cd8029236e39c40238e3f1b6a33642fe815b244201ea8e1c6370bde068c2ab83671bf20fb430c85cd224219cc377875aa28f0894736817702ea454c6eb8c67044a31f401693c69cdb08947368c7ca23b17b403e4e6d98ce08940a38e6d1a693a0612a93be9cfb1a443438e249cdb4b14343805500a238dc6b08b5d195937c66298687028d34763438c5298cf089462345a38eb619ca112c14702ea05dc11285a3183630ec8a98c2b267e1a1c8a18c5310fa05dc0ba91531856175c8f18691187e39b462145a3828e00146338c771a3a1a1c6f28df10c6e1ea43c6918f113239f46e78619224246dc33984ff1bda1d1c2fe85a323ed39f689d88911bda1be46f44e71800a17bc0d1863706da15740e884590c3217348db87070d593476016887d1102450c18a933f00f601dc696816700aa36ac0f58d5498cf051c002837102ea0d7c0bb91530492347463685d7006239c443e888122860c540d9807b056604fc0a8815d18d6319c73cc04923cd39c60bb817522a631b42eb868723c61a446438c7918f639b62268f9a9a3b17b47388e6d1a3939c60bb817522a617b4343807d1a8139b62eb933f228e47da68ed33f258a1a1c3e4805700aa0c5432c8d1d0c6e381a112c147044a0012709ce130c36185c6ba4e139ce2187c6b64d1d9a3a186430e8e70920f015c20a4225920e1e3c18a9117110208948bf49078f52241a68ec1771a3a35d47388c8f25824ccc65d4d1d884234748db92db1a25347696d8d1c9c1705d4023810e920f241c60d8c371c16180461781eb18564cfc3e488210449382e01c85d502ea189c205887d1846445c8a183fb24260bec2638c5718560b640238114920f17540ba89070c4e102c43e8881222e450c18a92651836308c01c82fb07f6484c61584c718ae011c5c1c2dd0229241e2fc85fb0bfa382c3c7890724ca2e0a705d1170449241e9328c52844b18042ff85fd0bf617e4112890718a62e0e62d91b718bd241e91989071cda39e48db8e7c920f17ac4838e7123863a02483c5eb0d461be473a8d79108b18dc8d4422587da30fc7078e1324661be47054147800a31cc1128d931b1e051c6be8c33005a112c0b3807b0f1e0c5488b9143110221141f583ed1b06361c2ff917e908b241c6c185d5242616948bf91f71b3e353c2fc85fb1b4617ac35181a5108a366a483c17502ee454c5c18d250052175c0d286270c02353a182c1a3034a07fa0e8c3eb07da11620a3c34d1b1e08946c9800502ea051c09a813305d60c141848d4f03a24ef492081d500aa30ca0e8c55d0aae14841f68da30c0213fc0ba8177278200a40d18d250bae075488e805b0fae328491681d0828f363c0ba817719ee4b4c0a383eb279e00a40d28d4e828f05d42a7855d02ee360c9158cc709ea13640a38907120a00a2915c1750a9e1574087922b02194f3e11281cb02ea05dc9e4d15304014f06211843f277745e46c152d399ee363c1128d9325a6353c9dd93bd889630ca9ddc6012482189c440831518664b6e0a8807aa5a74b4c6c386211b2600ac67b85570aba30cc225815125b6360c9dd852522414eee03d878f222e484c37e8d9ea5b7014c22592410056012c0248d25198e4a043c78315228622040d982c51b3e47dc37e8da2a5a700ac67b8d930bfe10cc8ed806110561e5c619815100e949562dd8658a48317542eb8d83009634928fbc5fd0c4d) (ReplayFast.packedGroup 6 0x51c04c822501da025c002856106e20d7c2ab854f0aba028412491f3090239d2050c81d005a051c04c8005044a03b404b8bc103da356402a80770f1e1e343cd8679014248544e74bc180ae026440e802d028e08940768097000a01dc240878f0f3602844e7c1ed034605d40bb892124ce06e40148631139d24862b083710aae0d9c2a7855d02ee09d4490481f8902379240ec81f0f1a19e43c78147044e087404c8005044a03b404b881d178212046458e75a4ce3502705c3eb06be153c1b6855d1c1646a2645c481222e0874016856102ea155c2a7855d02ee454c9338de507f21684241914912c207b46b64bc1844e087469892671c0e48544e6c1ed1ab120760a38099044a03b440e8096903f051c1138099044a03b404b80ef103b015c02a8d5903da34c2077c02d00ed025e0ba817718fe312c70d8dff005a10c41f28057093220741138d390346454c22b8ddd166627344e780970052011c66e80ef07ef1e3c03b40efa22e1dec07783f6903b31fc6258e1b1bfe126402b8431005a05d40bb881f1a72068c8a984571bba2ccc5c089cf0052011c0e18cdd178203cc07c8075103a0fda40fc49900ae10c40168177090201dc1688e4d0f1e16843cd80a11962258406382711ac903b604c8225028e322c70d80ed0d123932076c147013208946458c4b1c3631fc0bb817507da03b40d280290056001440f8ddd16ce34e431b85ef22f938b635b874096cf10f45b3481f800a18dc0bb817506e20d7c2f69153103d322e076800506e20d7c2f18c8b0c6e07b440f4e298d6e1ab2645c0ed03e648fc6454e179c52375c21e8e169c5311042238dd29917051c04c8c8b1c5a1a2473a4c8ba252453c0bb817507da03b40d28029005638a463a8c7718fa49943c7911724261c146454e29a252453c0bb817507da03b40d28029005602649248dd31b66385c932878f222e484c3828e28a493051c894914f02ee05d41f680ed034a00a492486891bc949260a392490d1238da924c4710056051c3448dc324ca1e3c88b91e124a235040238ce2a33b36ac0b38dd6a28333640b38cca832b056c15f8ab881db03b400285e307da05d40bb81950c6e45040d1802922fb06e432c5141800a03b40ca86370bc60dc41af881e832b0654894c0991886051c740c68918a51e762f1836d0aba18dc2e687090e061ab20cac14701da184c00285e307da0dc41af819518de0154740879d036a31dc03b878f0f1a445c33c9215190e18dc32c8655049231f40d192130b9a1adc645479d9d0206546378055028e03b40ba817722a6113c3ce912f190e445603b91a524293a060ca809918f6111c63e419581da48fc0ca479d86be0dc40bb817522a6092404c814706ce2e4c06a827303fa0d243ce4e59809233525caccd502b636ca28dc0550a3648520cac147013203b430980050bc60fb41b8835f0a9e0db42ae8195172a18dc32c86550492068c2e68e0b8d6e1ab437f8740972b00b41f6817502ee2d7c0d18029008e2e5402a80770f1e1e3488b8679242a38946f28ce308e2494471b4b9596be05dc0ba83ed034600a40238d5d1aaa330c2388b690f1e445c9288d6096d301ec0ae8d6096bf00b45af8d5d1aaa34845b3c2fb222a47825afc02d00aa01dc3c7878d228619e490a8d4105f637920cad14f01db0264112814702ea05dc63f8c4b1c36359407693c91bb903b602a802d08e210f403b878f0f1a445c33c83f90b4221dc0e98e811961026611281470b46065463f8e4d189600b404c80ed16ce359402a92150f9e1f548a1831500ee108c8988cb116be2da402480471bba0bec69c4b6787da05d40bb81a50c4200a402480471bba34e417d87c9062a2d7c6589131084601ec0b18e2e96bf45f499940ed813208940ca8c4b028e31fc2d18e4d06e205d41af836702ee03b48988279196209745af9153049234e411380d114712d7e1128195189602642d180ed226231fc6588e4d1bba2d7c8948d6496bf014496e8975888238ba076ccdd0a9e157422684f5028e31fc211844d1bba38bc26c80ed1a720574016800500f61e3c3c99117227217747288975043a196c39c8e5892eb05dc0ba83ed034600a471784231c9a051c4ba93bf196209740dc8b5e92eb0dc41b382750c42450489040ed805a4aaa04cc225032a312c0a38c7f005a168c1b8817506be0d9c0bb8dff01da09d40d2897507d6454c01482490092026471784351266395437c8e5892eb37fc6258ddd0856276a076c225032a168c72681770912031c658409999ba34e4113819d00ae0f94016835f06da394417385df058a4a1c95d8b6715c203b43e08099001923566b68d5909bb122464f41958b4613740a3837106ce09e40bb817506be065412481a3037207b401493c501a223523e2c275277d13761af8371032a09242d18367277e07b413a41b5805a00cc63b41958b4600140ca81b50c620dc41b387c509ba09e24a8cb7b03122b923e2c7c506be0d9c8e047c5a77e051c068879d8f3a0a141418a3c8f3b28e41438a4a89f7178416844dda5ee37c416641958bc6153c2ae84531d36065420142c3891244fc61f41b5828e168c0028c1b0cb630ec629837106ce06d40f6827503f207b4617825b18be1ce461b81a318760d7c2a7855d18ae1d043ce8047037a308c27d84dd05862e523cec17502ee00a44a882870ede)) (q (ReplayFast.packedGroup 6 0x1ea190c2ef1ad22d9c22b804f0f1a19e48c783210d22392222bc755009e2d9c177849321b2313c3ce82cd03f2115a86cc7551c06397603285aa8eab013c5b382ef1ad20484641804302ee01a40368c4f196a343c3aa8de1006602bc1208d9704b21a4403b8e490f1a19e40e981cf0c160bc473287031b791d560368069189e013c6878b6705de35a43aa8e490c02469c6de81f50d22365a3aacd0f196a35a41b8836706da113c0fb81f91b2e09cc6de830d04b20bc45cb42ef989e0bbc0ba8177086210f47018de100de454a177c2ef00ce01bc0bdc17b196916ae2418cb485df048464181770086124c0ba9153034600a41f682cd03da115a135c4811cb9048604a8121196a2d9c177826b1ad10bbe1778c4f024232d404a85ab1c921d540fb80048eab00b402a80770f1a463c33c806900ca380c687860d0eaa45122d5cc4f005a015403b878f222e0bbc0908cb5092605d40bb8625230637848a98fab00d2116a177cc4f005a048460b8d3d05de392422485ab1ad201543428077258a43622d5c121196a0254135c067000a09ac89442ef824232d404a82ef1ad207c4033809685df34f41778de10b562d9e20e8c4e8b57313c02a802d024232d403b878d0cf2463c1668321889e380c719860d228a4a8420a81d305d6343c27f8f3485df313c016843d16ce47846cb882303e21e5c9498d688243313c04a812105de025c037817a85df0bbc6de8121005a05d420e81e903e24ccc69e8e490f1e175c88b9143036647849789181056637847308ce100924a72177c1ef024105ee2418e028243107499991a5010201446b481211a1e067c01693330f1e1e3418a911722860034440848304b2380c6cb924924fa47c42d5860b1c921dec19080dd0e0633846de817b03ee34f20bdd1e125e23784177817aa4930bc40e682fd1b7a0c843818e4903ea4a2c69e4121824235a220ec4471c65048605b8051090a39742418e0300da108430c9135083a108c30592d9266500360cf867903a6073c2d58121001945f612c8a4ca2af01a49df514f801e031a894c1771ceb019c0634e59830a28ca705cd8b1c4a48546ae4ce79c0e322e6898d6d103e38da63bc579071a1cd2636c1490a35306e6c984371b0d2f065ac895e96df2dbc49488f3032e25025b7cb6f170f061447f4b6f83224ea25b0c485190d2d662428a3b8906381a4afc5610aae153c2ae8cab2292120465447d1993e35b42428d5c8f3b35a46878e031b7a387c3068431234d08ae04b895f183e019c6178065184e2e1c3e881f9186e0bc460d8c330f3a313c115835f06e2093c1b68367061a28ec05d8b59050a0f5c5b747d1812e257c60f8067170e1e746278c1b00d230fc6178065184e30ac0fe81b10f8219e48a282fd0e06316a3cecb87012e257c60f806900ce30bc0328c3306e20d9c3ce8c5304ea096c96d8b608f3b2e1c04b895f183e1e743e84b95a36e045a3e8c6370c1e178c0338c330cee07f45ca821d00ca309c0348c3f00ce30bc61b88650fa21fc4178836d06ce0c3412a80bb0512061c5134b95803e007431b85cd001e0d7c2a7836d0aba195c0e486bf0e8246dc356479d803a007c307879c970f025c4af8c1f00ce30bc6198b9504b6314c12a8c4b00ca309c0348b870d1a313a5c3cc3f170e18dc43786770c2e316a5cacc1f00ce30bc6258069187e18340328c27009e074c3ea8829170e476c6234b87987e10cc6234b61984e30bc61f855706ce0db42ae8c5b062e14ac28482fd1735257e04b895f13cb30fc03689c0939f186491a495f988e025c4e0806b12be30ba4e0c17f184d257e059809703960d9c1b8827318660964306804f244e1f54244882918a6257c9148c5b018a1d4462f495f881a306c619837106be155c2ae8433081e312c30780c5246a093c627822b27962d8240fc1510a0a0d5a40ecd410912326a1eec76f07b91f163438c868f371bb418845a38312270227dc5610aae153c2ae8c79044e47ca112ccb104b235920d6cd2104b2326a0a3cd2123ba34e2076c7610e81027e1b883670f89026621482cc812f0dc41b38177013203b404f8df50b46389404b8275018e122465540978132027c62180ed1bea015c0d6814718f6089404b817502ee06943cd8409044e07cc6d9881f103a00a41f58dd3085613ea40ec057103a01242158dd2903f36cc66a8b950b6e455a40ec22700ee0b443c785e12286374c8ab8e588f37051c04c822501da07b404b476386e20d7c93381ed0491027e24c809e835b05d40bb912f22a606d204fc005028e089404c80ed012e027c3cd8c2b035a183c0d185e30c6e19cc32a836d0aba127462f8739236e1d8c35689e50b991e6e1af83710356092404f8147000a089404c80ed012e499c0d6cc3f0902314a05acc5f0e72315a050c35f0a9e339c0fe409f813203b46e58147013208940768097014231e40ba8177016a31b48a981b50902321c241809f18c902d602b80050bc60dc41af81ab0062092403b878f222e4be463b8481190e18dc32b8e0b18de120c306896118c902860a38225013203b404b800506e20d7c01680a103562d9c12480b51b9e499c40f40b5813220740a380a106be0dc40d5824901da2ba4520895f170203540248401170e02d4669802d02ee015c24082d100ee16843c79143035a031c4b080f91986338c0eb92748143) (q (ReplayFast.packedGroup 6 0x25c027800506e20d9c8978c1b00ee1e3c8a184fb1906076413944fb9bfe361c27d88631a61320e04b820103c2013c00282251836320c65a881d12364b143e24cb5a46a0012641c09704020784035804f225e00141128c1b00ee1e348c7878f228600746c98d3918fe32c468582fb05a212244338ddd0bbe393472a887190e2394260dd1ab1836313c6ff84431b9e44747364c4f886e10d4717491b9236361a112c09700de08941004c17889a45e24bac607242a074c1328ca0844b0d9c04b806906e201bc139806d009e001411289cf16b225d46cd8d831a9e32846c98c7308864b724bac975182e32dc3438cb0982f25143c686791706223497a8e4c970735945b3c6871ad92d662268faa92eb108c7d5922d08af25d46ee4225812e2d6411292211c36111c717422580d201b4037804f16ce31fc6858cb11aca089422b4b67809e01bc03680690d2210766558d0518f635744a2802d0102096420e494580f64ccc4a24b5986ce025c034837100de09cc03680051a9e32846c98c7319ee362c016844925be4ccc6cd878d0c6e186433c92031b4619d43a88da694230cb41a2813692d71c2c6d348278bda0fac69a844b034a15840ba85570a9e15740bb804901e200a48f9806b0bfe33c40a8850523b6209c89c915123b1120e2418c1e8f4f1e9c6e14945829231aa496c61b24691e9e2448ca28f3b1844925477b92be2d642448e248b47168c0c3818f1289168e2d1892c8b5710cc16643219422281a0fdc35f0a9e196c32c85eb0e8104860ba81770b8a171c01440c98c2e19da041c4270599001662781211bc2032421181fb0f1e445c3c6918f000a380c719808308b107ee0028e0300ae04846f083211a7a00fc064842300ea058c7194083a46644ec0fd4005824237841908d3d007e03242118e33000a4bcc2d58ce1064234f40418e1f019211447248e33024237842f0803f08461e3c18a91172286220491983fb036647dc73084c70566399408884210dfa05c23aac0cd221900162d58ce107da020c70f804f00aa01446b48cb501e2443402080cd000916ae1908d3d019238cc0908de10bc200fc211815d08264a9a190c1211bc2032421180831c3e0c840238c4f19c216ac70184511c6639240ae8413103516ae7198321189e015c0238ce100560324211815d00ea0c84064840d024211646f0804719c21364627815d00ae00ac211878f222e17743aa8e60864304846f080c90846020c70f85ab1c9211446278e331c0600cc02b81f91b7a07dc0f6816700f2365c6b4878d064219e44b547558df61dfc04345ab989e04846f085d503460324211817502ee00cc2d58e0307da00a4719804f00da14746878ce102a201e43c7911707f648cc2638b831cc116ae09086250192103422c417b84aa16aa090c0c90846020c70f837102ea0d7c0bb8453089a39247018e33189e17fc0908c8302f6011405780cb019e32d46cb824b02c6454c03d878d0cf2463c8ee91db1ad201ac68741218106387c0648c4f1c661d54670815d024234f40bb817522a600b42268e0300ae114c72485ff084601e43c68679231e241c8ed84ff1a1e01940358cb51ad247748a28d9705d607d40b981368eab048469e804b0106387c0648c4f005a113470180571c66114c724842302ea1d5403c83151102224473084f117051d560258c4f1c6605d409f8167021a0b546de4121989e00b40908ce10092020c70f80c9189e00b40908ce108a639242eb844d1c0638cc21187551cc2224443e932b115e450c687813f0f4e06ca3aac12119c2020c70f80c9189e114c72485d7089a380c0ba84f1021e04fc45741218106387c0648c4f08a639242eb844d1c0638cc0ae88ae819304841668755196a01a40644755859a04840bf8d0f00da03260648e028b5719e40e94457805a4ccc040841d801a1e32190c04f0c1a207c6878065196a47e443b42b984b2053c178826f234a073a090c1211c92313c166844b1c65060622182cc82f701148dd41218106387c89f8e03059a032662784351c65029e21582cc810704846418083008a0fac0648cb5014e34f460b8c4f006201440bd80f11ad206046de8b6700ee1e3c3c68263228619e472492f1236607ee73086fb1cc90606627841d01060fac0908c83008a05ec0788d69189e06040648cb500a2029c69e8031182e01dc13181fb1c9105ee064817a8303032405381211906124c1b8835f0496036405640f182ea05dc0d2806f0051020e0538d3d1bc2178401f83e30926032465a819d0242320c60b81770642313c21e805100ee09ac3c7821d222e450c05783fb036601041c18ce1057203c43bd808301b209fc0c08230864337840648cb5014e34f40908c83015a0874627843d00a209ae2f0803f23424632064c4570642365c0908c830192488c1358e0288af048464183211b2e0324056817700d20a2c05e4321814e0484641837106be05dc13f824b015e029c69e81211906313c02280411bc2338421e85e102aa01ec3c7911701be38ca177c00f015d029e0908c8302ea05dc0d1804305de35a45b380a722a600a46f083ed1c06018c3068321189e00cc4b043218242320c0bb804302ea029c0d1802907da05ea053c7551c06029c72e8d0e814f1d5470185ab0242320c02181770642365c0648241014d0c866278b6708ae0c8416644578292) (ReplayFast.packedGroup 6 0x140bb80a907da05ec0d6802b006600c401780f1028e02bc1fe824703cd06b60bd80a900e200140d681fb04c614740fd800507da03c45ae80450082010c6528ccf1a5a01446eb807702ba1e3c9439143124237a2131c071015206b41f6826301e201148a38d8284c701c4054817b035a07ec002826307fa38943438d8a84c7360c6aa86bd00aa098c03b43fd8bda4c72131cd83278a206a0fdc005012a05dc007804f00de01a40578873048e305c6968077182a35541318ca4835b02a4038800506e20d9c0bb81fb07fa003c027806904e6273c057821d048e01dc1358d25035a206a439cd8b10e635721fec1fb02f602a4038800507fa147627d8d5d00aa147227dc37106ce273c27d82728a3b180428e4873995647e4446451d800a0dc41b389cf12c209ca1fec1fb02f602a41f680710a3a353c02a882700820ff4663482782ea05dc01480af034608741358d248a3b1af49e2851d00a201dc40dc78d0cf247345c146bd8166147634386bc87fb14746c741fb80e202a41f680f100860104310806f0baa00141fe881b198e33043438ce30c6e2d7464a805123ee09ac674821d236e07ea40dc0a907da03c40388043104e1e3c88b91430bba206c43980051a6a38ec490c8630bd6087403e48739ce2363a413c15500f51af62b085570a9e15748a484fb1c490ff6007887d1102445c8a1831507f601dc03d8053027e0ff465f897922810ff64ad80f7036505ee0bd8071008a124c1fbc45d059905ee05483ed01e201c40028177015e091c10041479a5a333c2f7824703920b5410240a980e200140bd892107ee00ac0198031005e2514054849302ee02bc1238d2d08b63d4a054c00502ee02a405782471a5a33042f691d909e234d44138d45028e467c44843f78d220fdc002817710e6015c03b878f228602bc1fe821d10c602a21fec05700ee1e3433c878f2286445c0028637012a153c2ae8177015e0874123886307fa051c69681a50c360fac2f691d90caa209c35e84f690e700140bb8df52376032c0578ca9043a091c0288d3100ee1f0c43143f7800a18dc4398043008a003c04a85610aae153c2ae821d014a0fdc88b914310c647cc1fe8d2c87ef0fdc0bb805700aa01446ac8ca904e202f2439c0430082011404a88730f1e01dc03d805700aa014c09f8dcf19a634c46ac8d010baa08b44bc8dae90e700148a18873199e34b42eb81b30cb20b142f58de890e7445c1fe8cd3103637e21fec5d507c6015c2ff80770f1a463c20a83fd0e3e1c84609819d10e5248600281771b0e015c48d80770f1e0c548a18881124202bc92091e29243001410e824710c6349248dc177124105ee038817b16ce39b4002817700ae17fc03b878f0f1a445c8a1918f082a1a1c60c891b10c6306e10e80ae87fb175434883fd07f1306660c8095008a010c6f28d410baa4be434883fd88be4c42054c17707fa02a405780cb048e10225b3c005005600c4343891a928b15842ab854f0aba05dc3e291f2923705dc3e28d4087fb05dc3e28c9a82f705ec0388d9b07fa246a490c02b12410ff603383fd09f7032c886417b80e20dc41b3827502f6361c6cd848909f63282490c0311a4a1f1612380ae89f70ff406580c2844b0154007802b12c105ee0bd805500e202543438c19044a003c015804300ee35041318920844b1a1c60c8055012a00140bb8e7d237602bc0658247196e3504018826300ed05ee5b38d4e80e3025c038806702f608945c18d4e844b025c038806702f6001411284fb128a306c01687c518e5306e04b804f00ee1e3433c91cd0cce025c033806519cd251604b804f1b2631fc6b28e4d005a44520bdc225000a05ec27dcc1b189e25146ff417b80e2001431b809700ca019c112804f02f613ec63c8d591a0200b403b878d0cf2473490182550192383a27dc097009e0894038806700ca001431b817b190613ec30b8c91a36e3242641c0050c6e00b403b878d0cf2463c6418cf3239a09540648d191266341a641c5ff000a18dc43391db1906473412a80c91c7d320e33080051c2635d48db8d7882f737fc63f8d651a1600b4306886f00ee39543c6817b019113ee63f8c6b18de323c21b886e80e3089427d8071190637fa65dccb50ea2045a65ac55706ce0db42ae86ad0e721d6a641cca91b0e31e4002894526661e3433c91dd1ab2025c65a8e6c928b108c2218fab1b9d01c627d8225012e013c0388437197601ac4a2802d00ee1e348c78cf11942320c3438cb6990701ac64c8661190533c604b806b000a12246418cb51a25320e2ff804f039600142f7801d003e0d7c2a7886723b6384c71b8e3f0c6e320a4a2c5ff086e319463589450f1a463c8ed8c7c997717fc21b8097009e00141b8836704e632ec0168c7318ca31bc44684890faa321c4148637082a032463e8503191d32ee1b3837104e6025c21b804f000a15842ab854f0aba01dc3c6867919e2328464f9215229218dc68780c91975343e4998cac99e310dc04b804f00ee1e3433c836706e209cc002848919e2366c31b80c91b4624cc6c74cf1886e00148ee88d50c6e19dc70989331ac133862ea83f880e3025c0278d9318fe32c40168c4f00ee1e3433c80711a1601ac6b2860d10ed01c66588097044a046467080708ea318dc3a8867499c300142448e4d196b186c31b918499072e5432a44fb844a)))) (q (q (ReplayFast.packedGroup 6 0x27c0a380310066178c11684091a5a34d48ec84c702c6163403d920d0f2508b600280a902ee1f120a3c031006605dc11281b50f8a34b204fc057015201c40028177045a168c04f82252376032c057821d048e20741358876813f168c206810b0152027c3bd806702ee05d40d2802907d61034377409f80ae115c0a3809f00ca01dc3c68679231e382c20a84811ada4afc6894147881a257c5e081471ab9168e00280710bc618dc32a80710c1e001431b822d00ae02a42f1837106ce05dc0ae80770f1e1e348a186790cee095431e860504e646a40578057015208b48dd80770f221fc4085821d05120f0406c82cd094a168a302c005015209c4302821d048e34848c68d790bbe1ce46b8460582ee02ba2e4c01f235d057630786370b92172c0ae422d812e0014038822d09ba0194033801d0bc6183c00f86370b9a015c03b878d231e19e433b867304aa18f467988670dba35d226ec60f0c6e0dc41b38763231108b602b80770f1a19e404b810b00e21374116806b0d4616843028c8705a207b440e46a380ae01dc3c6918f082a1a8c68985051c6d1a8e2448c990a0a32b226ec05700ee1e348c78679012e019c0328457082a137490a8cf30a0a358226ec09700ce019464544578c0a18346b6422d881a23549e2863c83f718dc30785cd0ce6155c1b3836d0aba2562085c005045a115c6c580050152042c6c381fb00e2178c6c7845507d6137404b8c73003a00b424089331b361e746d144dd800a02a40858d8703f6015c0388177123602bc10e82471a4a01dc499878f1b46450c8c685df0df6367a22bc0050152042c6c381fb00e208946c18d8f0066361c02b8b3500ed08b6054810b1b0e07ec166422588a645e20fdc42308564eea085c0a9000a042c6c784470882362c60b8d828217363c085806919420d9c1f680a901e20dc41398d4f00aa01c43098005044a31cc96e81fa844b042c0368cf702a20d9c1f680a901e20dc403482731a9e01540388613000a246c03c878d0cf225d40fdd2351b35042e1f680a901e2353c02a8071000a025c9278d830216209a054c00f012e01140548d830216003c04b80410152331c0218d25008a360c038896b1afa4abc6c740178c26005400b85e30c6e0892054c00f012e010c0208045005601c405484dd03f61a8c40d81f3045a015c3d3887310ee115c40e487798ce3792439c00f012e010467184891929115e22b815b10e347ec3e4422d9b9e334c698822d1b5d206e0078097008a02a435191b901961bbe22a82cc8d7b062454b46a3801e025c0228df083f701c426e8615002e00142f1863703f646a226ec6bd0152005400b800500e2178c351800f1ab235b404f84dc8d7b02a40078097008a01c400281cb00aa37c435e809f278a1bbc3c68679242a074c3068e068ddf00ac03b46bd802a005c2f186a38c6e183c112c5cd03f7195431b8015002e05761af854f0ce62e5465a414780aa072c03b878d0cf2485451d8e0a8153003c04b80710152072c0f380550c26010c0208045005600540078017000a178c70b814702ba330403b826b0f1a087433c921524ce338a0aec0451c2e0154021802b000a01dc3c7878d222e19e490a815d01be34d471b826b043a499a0aec043000a16842f081d31a82095400a80170bc60d7c2a786370b9a19d465d8654828f385c02a8005199e34b46eb81472502146c943878d1bca37a433c86370b9a1a8c6f6860b10ee258465240a980e2003c89f8071001e025c02180a903f60114015822503e61af40ae807b0f1e445c8a186ef1b564bac69346ef801e025c022804300561bbc69685dd27851bbe22b92f1171637a235ecdd71a6a36d4116c5e10459115e2f092b884c7098c50680f51449098e07c80f7140d0896038800f012e02a40fd804119b208940f98cca844b003c04b8043008233040228ccf0bc233540158071000a059c03d878f2286463410e9267001e025c020868919c507ee054800f012e010c0208045005635546618d210bc22da43c79117254e35820f3c00f012e010c0ba85570aba45740fe834d0e060cdc0998524828f05746eb40a9801e48fc038c00500e202a42118f53245a02a4038800508463d4c22b40a980e202a46c981471bba00cc1318d6503f637fc0f3860d00aa01dc11286ef0f19079e05482631aca01540388d93028e3774019800503ce01dc69c878f0bde091c0e49117040a0b5416b8cdd0bba39420fdc0a904c6359402a80711b2600140bb81fb001e079c3e28d3883f70fb4054807102ea05dc0fd8d390a3b068c021802883f701c413180a91aca364c02a81471bba00cc03b878f222e17840f3804103f63372131c0a900e2364c0a38ddd0a3a0fb407880410086337469c85e1045a098c6dc80531a1625e409f807b1c5e1e3c88b80de84c702a40388d93028e377428e83ed01e2010c69c85e10082098c66e451d800a05dc6ff851d1a72091c02180ae8a3b015c0a38ddd03ce010466e85e100ae098e01980770f1e445c0fdd2a71c5d079e0a38ddd035b05dc0bdcc1b04d5051e002817502ee0fac0228f53015e46ec10e82471a7200c40a38d65034a03c40148dff009e019c03580771962342c3c7878d2286463c8c6848910ce177c7268e551c2621c20a3c03100aa01dc3c7878d228619e48c685a110ee074c65882550196455c22d40a980e2) (ReplayFast.packedGroup 6 0x4732085d11722863ac2078c04910ad03560ba81770a3903260348754816b18dc054c6190ce502860c2818d1465027e16281b280e3003c89a406785e2075200fc18717d1005e002837106ce01c400b8c1f003e310c033809f187e184c0508273090a48d462940a180e2311c00f8c4300ce08ac002809f187e493c61d843907da035204fc071003e310c00b848280cf01c400f8c4318961a44619401f802e01c4623822b000a0dc41b3801f00ce09cc13c809f1896028461f83ed01e20ff47cd802b0082010c61d922b0152308c61580ad09b2087494f40a180e2027c625801706ce019c9d9801f188e08ac2068433014201144ed40a182ea05dc01481d10599027e002801706e20d9c03382790c6e09cc00f80710456311c0ba85e303da4b9489f92670caa30ac61d8c3f043a00fc213929f098e135c26c8c5718461b143e54067803e005c038800500ce027c30a9235183e0b0c629409f80e230cc6258d1d00ce24b40024067803e01c400b8c1f188e30cc0028c2f04b2016c0338c3f0c7a1f54414809f189610cc244922918a648c462d409f80e2001400f8017183e019c61f848924b2314a033c22b186613ec629868718960fb40ba81770bc6079c09080290caa068c050401f80e208ac0028017188e30cc1b8836702ee007c007804f015e08741238c2b00ce108c7a98c3b084e10fc04f8c3f18961f040788679185e09cc90a83c518a5019e0388017183e27940388017183e0dc41b3806704e601ac4e04067800a01c46198017183e019c0278c47138201ac61784890c7a314c3ea8637105203249148c5a80cf095412e825918a624b4617401780e208ac00b800f00ce032c8dd406780e2005c0348c3f188e01946138067185e18340278005188610b424092a110de314c4158c5b0fae185c31e82550ea2317a00bc071045646e40388c47045600142ab854f0196310c2cb858d016a30ec21c82cd08aa11741f6801701ab03c40f681f3008230ac61b92af1845005e1f68c470b1a05d40bb8017005225040c2818701aa242a00bcc33002e3a0206ac1a3137a0d1c0fe40b582ea05dc1f5804522a600a40d2894103fa061c0c289bd068e242a054c0710456175400284230056010402180a5184630ac32d80b50bba0b14956409f807e17848c64071800a02a404f80d500e237c41128dca81ab027c211810b015201c400283710aae0d9c2ae83ed0c2603c40ae809700da01a413983c5278a051c20c87d10a4a035471284471c6d035606a836706e209cc1b68703061a29240bd84851a0a0bc46d9417b99320bc4651414787da02a4078800500e2027c11281471aaa11046b0414780e2042c04f83ed015203c40ae809700da01a4002836706e209cc1e28225028e184c211817b009e155c2ae81ad0e06149420c41ad835a11046f2919d0a3506b668382b91b6905ee65284411959057604f8423000a3d4c038815d25ee385a0aec00507da02a4078807106e20d9c13983c50152027c21180051ea601c40bd92fd02b905ee0028033028e374c65284851bc9057604f8423000a3d4c1f680a901e201c40858177015e091c0fe870b02ba1104721415d9aaa37946368cfc813f01c40ae809f08a20b3204fc00500e202a40ae8147044a027c08585e31b9e05ec04b801f003a013c03b878d0cf207ec2ab809f0a9e15842ae800500e202a40ae82251b9e05ec63c810b028e025c02780770f1e450c17d91f30f1a19e426e8e0712ea27320bdc00502ee46ec06580af1952091c02881ad1a61057604f810b02f637d40ae86891c0d05760bd809f000a01c40da8615034a178c31b822d1b9e0fac2e6815d0ca908b61f986ee836b027c0bd81b50152001411681ab128908b60bd809f1ab2015408581b50152001403885e31a6200c403b878d0cf2485470386370c1e06b46e7865507d605742e68df50152001403885e30aae476432f84571bf105ee0da80a900e200140ba85570a9e05dc1f680f1249e107401481a3045a18140bd8dd30b46375a0bdc3ed01e205dc0ba8029034605ec01980770f1e445c4b085a107f202bc10e826b093210220bdc17b1aa918160d185570a9e01546ae8d610b47165c22bc1630b1a242c4a081fd030e0d1c4de422d87da02a4078822d00aa014464f422d86ce0fb405480f106e209cc085817702ea107401481a3024206d40388005249e184c33b822c82f705dc0bd8d20883b06d40388005249e0fb405480f102160dc41b38177009e01a413983c50f8a08b21e2c613246908b611686891ba6382c01991f8845b05dc6a0817b1bc906d604f810b0152001403885e3012e007c11683c501e201a496181b52356499c5af8b6118c90f16054810b013e025c116804f003a007c00280710bc631e401680770f1a19e41e281fb80ce356490a81fb1c0d0f1626e8bc0836b02a4085809f012e08b4027801f000a01c42f1837106ce03c40368069258609cc06a81b500ee1e3c0fc83c518de31ac63282b918e90f161b68367061a10746aa8cf3193e0f8c238808111be0f14531441d8b46107467e84571931168e6d58ca308af11c48be441d86ce0db418c82f105720c34652847114c508b6027801f1bea03c403680690839027e0548071000a015c04f802d028e08b48978c7b03f231f463a816700f61e348c79229191e18442408c91190d08b600280710152)) (q (ReplayFast.packedGroup 6 0xff619a83fc813f15ac40d403b8076027a5b4c371002e190c1af824e8f9b018c3e641e780ca482202ccb6903cd003602c800c9a7b0e049844d3980ca47524acc5e512b134d676e843b1e01344e1c48d129a630c2c3894cf1831e33c2026c1c30099242e1a2890a85df006417740e9820203a2696d3491479349e31085cc8433086432042e785ce1012692c8170791341e2618edd1a0e3c022acc5590a9613da690c36306b20b82685c1a31a1534761c791b09a3315ac2b68a349a270e345be4cfd8b1233f2687c443208d130e261904f085641ba685c1a70495341e2148eec898710dc221903881d3130c0744d059f56100c3be85f105c934062f285e905c11d2e1d5874b06050b9e02582e699fb02840c48a068d7f0e5c35f87448db3068c36c4cf78682436a674c1a319d10aa620380150b9903a615480e891a316c44684cf38ad615b42b48b4299e306244944ced8ad615b42b38b4899d306940fe4ce7a0ce421c21b8ef899c7063c0c48b268d7b063c0c686bc98a717b42014b818bda4972378c3bb0de231ea026c10500990b4e23b8b80859f0b4c1674bc182d60b540b842e7872a011402482e6974b063c9d647f1a1e61fc41bb4ba197422e8c1fa8ba49713006c0078114918b04940c146b98d722f023c5c57f18a50e861d0871d050e0dec105937f117a23143ee8c990f162e2415a83c88d2b1a544604cdda24605ca66cc185155533569bf8cd3a1f61e9a667d0fb0e690c4e09681e3062502f62f185eb0e1d009605e802499970cdc0eb8fa704b9331e2f986d0998701ac8934cc18ca61b0439f46ab868206f40fe42b18d560ac265fc3850ae63f6265dc8bd09661e7a65bc5eb0da10ff609483fc903320642b04cb58d964b3a658c183195b04640b84c1b824a308a5afc3ab16bd08861c1822105820ad460d4cab8dda04d2654c39318d9329640a8ca3a18a2e2a650c3810e69327e7638ec908663b0a354c61d0d51326e1d483b117ad326610583830f3132561c38736992303143114c8fa1921cc415dc7dd0f320aec1194c8b84160e2c38d87dd0f320ad44394c0ba2023daa40ec81d181619345c7481d8c922072643c3991c59320e0dd824898ff0e641bb4c7d849218dc2f78654817b008c00e80bc86030c741804c7b855e0c3a63cc3ab238a0c0a363c4f509ee1b1c2034c758b82171c3394a4994923eda639c3870f4d31be376871498db15fc8534c6b8cc6199c5da4c4387ca310a633c337061d319621a860d1175317e361871098b7072c1394c578c261732629c6c30e79313e862937e9887018c8f68556986f18c41024c2f87761b9c3b4875a9857072c059827287fb0ab41fe4c27874e19948fe4c2387564c4a60fc29107bd306e40888b70e6130661568376897b0abc35c84bc982b17a41264c138d8e1ae43e24bc18d8e17325cac397067e4e3a5c5c3a517592e261be82328f8b19bc3e24b8586fa08da5c1c00f021d2da60d381a504e91a56445869496cf47943984239a3ca08e25b0c5ef0cad2d7e36a874e96bb431497340ed872e1b140764b358cca397a44ec6af113929e61dd928294931abc38b4a3b871608dc8f2873684d30ebc13449e585da20224edc20f0516092a4e7c0eb02e5209e09690f68b8b45cc5f745bf8b7e171433944c189821b7c35d8826939b10a477549c1854e0c324bcd0c50ac125ae176896a92eb0dac124496b874e0bcc12f929692c303ac0b7495f829e3c2a4adc2a70dce0c3a4acc1c503a1251614b90c29267431c9bf492da012401433f90069243108c31347e9877a1fa248dc53121d9242e365810905c9237e933871691ab19c48b647e98ce219bc3f448b98ec21b9c09d8740913b06ac170441783ae0c3a07fc12f082e149a07dc0ff000603ea446c1a90fe121de1ca81c50d920b82439c64b041608ca433c17505524392316c62d0d921c4a42bc5b124c1085e1b5835d06e2085a429c36b06ba0b82413c2ab0d5920763258b88903715d42bc8b40900f1b9444e47f1855200a23f4c39521ca43cc15585cc8f23011422e4217a1e6085c1bb40c187420e7c5ce40258b92173401280c085cf1e4417342cf859e0dda3e8c3810f4d1f1633885cc8f4f19249b8479d8c621c5a3c8c36b04a11bae37086eb0b991dee0db82068ec70ea486a4755875e4db2045c55901151d461c687e88e8700ec943415d8852057207ec03b01f90ae602a82b881930324898473980aa33b237ac43522491bbe21a893284a710fc12946cf8ba647da04fc5df013d1a8e1dd86f48d430e4c9c8463d892e1b3a0a1c02f028518161ca92ee8bbb112c93d45a380aa4c7a2d0c05b244d083638f86a0834306841064561875641820fdc39703f5155e031863c8a3b15c453c451b87262e1227dc441246500f601e85dc89bb15f497d406180c2219a0bdc5ef02f503c62f880f0890b0e4c9ba448380de43ba22bc04b21f111561db874310a61d6a20ec49d26490ff60eb91d6878b160c1dd875a86db1b9c18842f985f22022161c36506b20a64125426b8a5a43b212ec3b9100d08b61d28665050a22e2115c45f0ade15120fdc6c50e7d079e13a827901124b320e8c39521824bba0dac6e50e2106b6371924682f7010c12381c882bb00cc2ea88af0bfe17548f1803310fa21ec88b918f07f614c448341478062175c45740fd89b60b1407e412180aa) (q (ReplayFast.packedGroup 6 0x1a1c6b7426f8d5e190c39742598c3219f20d9c6851b1218646ce41b18e521c9c0d1816f0b9a377c2f9803d1ca5068630b867c82df1ca439381a307d617d42e6415f84aa19f20a1c68d1ad5049e2ff86011ab503f63438e0881f71a4471340dd9c02377c2158c4c80eb17542e98dea80e30e4c6b2405f8c9a192c54040518baa10a48f140358e4a1fa2005c3970afa42c2003c0330bb20fea001c0070846003438186ff000635d482b8d6d1e15000e37f8007009201d40288003001a1bec01a800b03e23f542208ebc809301440b78ef680171bfc37d800d000e000c0288075006a4bdc02480fd1e363b2c75b803f001501260198441028642b47ea826f03da1e3c7df914325e100d68328fcd1dd241140f692f71f523cf4018826f0f864bc2001c6ff0df61c0c0068007006a108c038804920ca000c0fb80511aea3ba47d4904500623ecc02f82f6800700d482684231fea037479e805b04b201446ba8ee9208a3ecc7be82f10572073c00187d323de049c27f915881bb4bdc028904480bf0bc47be40498dfe1bec0068007006a01c42118441084e01247d98ef680931bfc37d800d000e1c0c01a8071084e110421180dd009207dc03a8d751d563bdc76592f705e2017c7468259039e1f4c4028325078e3b2a06ec6ff0df60034003803500e2110478d40498dfe1bec0068007006a01c426b844101ba0b040248eaa81bb1bfc75b40718396108c82b90ad211e01447859077006635b47d992f71f1e050c17881b105ee07dc7df4035892601d2003c6ff000e00d406e80711fa9037606e80fb095903f60f68ebc81f7111c97f8ebc81bb3f4c038d2ff095900d600386ff006a12b2024c15300e100d637f86fb000e012401a842301ba3eac7df40dd8dfe1bec0038049006a108c06e84471f56102206ec6ff0df6001c024803508463eac75b407185e20c8c40080710cf2169a024d0ad213a111c78d4035801a1bfc00384231f660124178862f0582177c01a9263098e01c4191815312bd01c64018801112619e42d440499f0e3e3c2238eaa806b00ac024815f05ed001e2119201000e108c308807080170b0497887c7100a03f2003c0350dfe1bec317800d0016001c06e80fa81fb0f1c19340dd8a76108c2038fab00560b4497887c9062a037207dcfd5086a3f3a06ec02b00aa01ca01ac00b0dfe1bec29d862f001a001c97284230e063a2c01a81f705a20b042ef803703661f1c3d28fb9080e131c0248e9902f203ea01ac4231f5607f2005c6ff00160032003d2e5084607b40f882d10a764c0c003400b82c20594785400782be0b1406e80071d323a2c01a803b05ee1f1c00592a8800f00c400392f081bb3c2c83b8f6500ae1d0a005c39f0f8e22543d287c10bbe072c369800718c23b2c74c8e8b0786136c07e82270d66002c06e82a50b5a3aac181830b0ff609540d08798800f1f2418a87c70f4a1bd47ae80fd000e1d0a29dd0ad1e3610d484244ad895a14ec83b8431211d14ee21a844720d912b67858eff085a3bda0afc4ad1e16057c74c44ad82ce056c7b242d19d6e3efc21a8fae858b0afc1608f68836311040198fd520160ae47c7416fa08a110483b41439e8a110479e407580ea3ba478584391dfd01d603a84470882413203ad057087a423a028c0511e1610ac82b4051884e10d4774400d80ea108c6c387030df61bfc81a902d0c5e0034024804b1eb23e8c76b803b086a1f2481283151f66050c7bc400d88463b5c22384352052409498e8c1725ee3ecc97f8f2320623ce47bc8fcb005a0144040815100e61e3c3c69143001a06c412c82c480eb1c0c37f8ed70dfe1c0c6c3902d00ea3de40b7902502a21bec81a862f0c620b4429d928510b105be37f87031b0e1bec03a902d1ef20544227816f260d0b167d181f71fd105be81a804900960b940b78f591f460b1455c42d1898e136c93180491eb101d66c387030dfe01d4812844f1f6501d66c387030df61bfc81a902d0c5e01d426384db1eb20124318926280eb1bfc381902d00ea21643cb87a880eb1bfc381805705a201d47e542d19b0e1c0c37d86ff206a18c40f881ed1fd23e8c2ef803105a23c8c9728f5320521a3c81840759b0e1c0c37f902d00ea1e3c3c691430cf2463c2568f2325ca40a40b19294895b1ad427f860d0e061bfc2568fe90b4245142ab8f3905d63cd2256cd870dfe1c0c816855704aa12b479c8489206649640fb903103623e8a256c1630a7e16242c6902908a60334256407580ae058c29f858d20524b94791802d00e914ee0a885050a75361e37f8703204240b437d90351dae13ec41187970066361c03b805700a640947bc86311f65365e02a92f28d6b183435a4d878e061bfc8108d87205916a635985a90ea5362e769814d1d39361e2208ed69b073b042138ec29afb0a541ef4d798aa2165253ac4a314e92e0e00d8b829aeb35d40b38441204135d67748ed7084e054c77b8fb31d5535c629b82cc9adb10ac0a790771f663e3a6b4c57b09e615442cc4d658ee21d026b0c57b21993576008800f19b935669da86550e5249c26aac287079134665d2856d0ace28bc68c8ca98ede32a23acc3bd0eb1353e30984189a8b1c7410591c726fd350628e86b122e1344e1d8818292b70cb44ad479d869a1e72064cb9301911bd601886f499830dfc68948c58732330240dc3a91189) (ReplayFast.packedGroup 6 0xbc63444db88e61894102815f186205bc62484332476317430b84da88e705bc312820508e631042c3c61909b71f4c62a447382be1894102816f07e61f1c2398d5b1c0a01542e8867f1c12185c26d8e1088e705bc2fa83eb0e52157c1ba85550a9a068c354861908e639cc33f808688e705bc30c83f308e6397c6b785d100aa136e3ca844b0ff511ce2fa83f30cfe1a144018e2324724c743ea8c85062a00b471a832388961ce20afc15f1b5a05bc2398db10c26186410283231b7511ce0af8dad02de11cc3148dba88e7057c6d6816f1872354c02a8625086e08142fc87250f8e370433f8dc5243a21ec33c847282bf057c6d884db1b7630e40ae8db689b730e40af8db10856354c1b983690e4a068c0fb85e91b02136c315860f04ea371412d8663175d136e6c08d530e520dcc39383690e4a173420d82751b8a096c331898688371c942df41c986e60da4330825b04ea18c44bb415f8e521c9c0d183ed02be36ec2f48c5682bf354c0d18145187201540e48dc907da1894102815f0c320c8e6e2867f0f8e37020afc5d50c1630e41f18055033e1ca43938725034617342f785f31b82371c92f869f10fa21ec43a86790c6a074c0af8dc483930fb4394855f0e4e0dd42aa854d0e4a3ecc28f861d0d52108c37b85cf0c5e0bac0ea8dba828b136c0fb81451872354c6dd8cfb00aa18040e48dc90646106c6d6922511020c543d481511b6d106e61c81f71b760c8c30087290abe0dd42aa854d03460fac2fa86a91b62106c43d918f23b636da20dc55503460fac2a687290abe0dd42fa86a91b6230e40fb8dbb064618042c38dc70836090c90e8dc08b0f22446db441b8aaa068c1f5854d0e52157c1ba85f50d5236c44c78ccd005e207c6db4323888610dc6d68db10c3a05ba0e4c1451872354c02a8cfb09b607dc6dd92030faa19e418a887b03920c8c2258db686471b3c6e3898f199a00bc98d41c989b607dc0a28dbb1872090c6e08323086e07246d843238da616840e4c0a90cfe37120a2c4db03ee0c8c3a188011ace343402a860b2472053c3ea831510b2377c01980790846037445082b3028a20145f181c91ca616c42c38884828b003c0238cdf0836051242cc1f71ace48e43ea8315029e201422b82b3114120160fb8d6700aa09044028c809003136c19188010f8e216433f8d6a90b31f1c3a1805524721f5418a867f1a22053c45082b310b21ea46f148598f8e115c1208c85100b00b403948039abe355c5ac8d5a90030c8c26d87430bfa1f1c4008d6b19ea35bc2e888050c4e21ec8c780611005201621b88038152356a400c7c70bfa01548d9867910f6200468a8d11243a10dc0548d028f8f1ca439187c6900301548d987d5062a053c03d814f00aa46cc3ea83150f52112c21b87fa81531ca439280a88ff737f46ed8e390c3205ba3a1c1f7189a30c461487430fa6315430c8c4110de1fa62198c488fa71ca4391867f18a21f1e1218b608e87480c33c887b0e521c9c39281a302de30f40288c4107da17342f78c510cfe118e3398c548647136c0fb832308c631346188c2918ba1804917861d0cf205bc43d8c3d22fe3122231c3ed0e52157c1ba85550a9a068c2318d6719ea35dc029814f0c3a1aa40b785f31aae35cc3d48d630e861e3a231c4630c3a395c68d922f029e1f5418a807b089639023d4c443266d118e02a83ed0e521c9c0d1816f0b9a173c2f984630f52180402a80670c4e33fc68b8d090e8621f23d4c4631a1a377c729814f006601e43d1c78f1c621d0e88b84fa88c7118c397cddf0b53110471844638896110c6ed432389b607dc1b78369061a0c8c0b7853b08c61d0c2d48c4d18624a3461e45a98e861cbc2d447438e4e1c946868d1b1a0633fc09386f709fe105490c80508e5f0bc40a7872f10ca48bc700472f8e4e1c943e987d523de0c54903807909fe00cc37b8dee8b53359c67a8d5b1aae053c282c5d50f450c8e26d81f70bf20c8c6b38c3119ea356c21b85a90a0a1e322d4c14f086e01ea282d18f23b6358a191c4db03ee0c8c30b8e5718ba346c7088437245e053c93543238bf2118c26d81f706de0da4186862306460bc46818d150b5221ec33c86670aad0c8e2aa855b0a4617e493e867910f61f4c40285b103ee1ca439187a90b52141412a828b0cae0c8c3a18c4d18aa19fc62843238bf20c8c626921d18a10c8e2d885f9029e22ec39783228f5317e470087a9240a385437c8e0c8f5331043d2c44b1bf914162fc927d0cf221ec0fb85050b511d0e0a784370646037415984568e5f0acc01581c88b5330a46868437240a347c37c8d168a0b1c942828423114a16a45cf86631c7116a63338e388a0b16a42828c551c9e16b621b82cc8a0b1c943328bd30a0a2f3a2d4cb971736141628285a79c6210dc62444db840a18a426d458d9be610ac63144db83460dbc1b4830d040a17a426d87290e4e05bc2c685cc8b43354c67d8db110de37222c6c3ed0a7618c42aa855b07da14ac1b78369061a1c944d189d513be1b546e48d7705e2346a29dc53b189237f42158dda8a7714ec61e84351ba114ee21384411881136e39487270aaa1c9430886f7276e1732256cba514de061c51943c38d7a459c193c18b030a2cb2192c6871c4d0bde17b84290866376a17bcdfd087e3742168c6871ced0b160af8e4e8573187428f86f6854b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37e0b78b590c4501fe0b7812104aa012e3928c9080731ca41b983690e4a18645c982730cf900b600381f91ace31340fa802d1a1a012c03f8ddf007202ae0938e0080ff16a4626404b83f2313402a81f51b2a1ca439381a30096377c01980770f1e1e3488b8679242a393c03f8e0107da18642e685cf0be648dc72984d71c6101fe40f8e30809700e4700886f0096395a016c007066e0d0c1a681f91ace31340fa8d95005a377c019807f0b524a4c1f68c4d00aa1ca439381a30f1e1e3488b8679242a393c30c85cd0362173c0e08cdf246e038c952407f989a377c0198d671c02037403f860d0066015439292930f1a19e48c781d30d6a095427f921b1cae44ec718407f9ace01546ca91151c9d00b6016804b8e02396a016cd670072380472b804b190200b43778e30809700e470085f500aa496c7188423267a131c0b1877e807305bc30c8e4f1b2a2d643448e1c800f0da41b7814502be00e403f80ab040a359c003830f1cae037c700820d009608fc0f381cf19bd08fe72b92390faa0c5402a8241190200b4718816700e508361f680071cae0bcc39487270e4a068c6ef820d0376090c120828b0b9a392c640861908ee2e64727866517a108360198e5724721f5418a805503ce337c0ad85a900f1079e4c78712839f056c43c88a11ca60acc5f140df82be00e40558d6700fe051410280071cae48e43ea831500aa103406f8ddf01ba00cc92b40df815600e403f814502be08146b38007081a1c940b7862301be0a2c06240df9cae115c15981611141001e2aa800703461534394855f06ea037c6ef83eb0d52380409380df1bbe05bc30b8e4f0aaa001c0d1854d0e52157c1ba83eb0d52380437486eb039e1224659806501c6454c09c8089027e3204718802d0cce31920e7ce31091232cc02a8cdf25021e342408e1d02e603340f340df800e0fcc019823f039e38c439c878f222e096c72585d9041a037c4c78cde84b71ca439182430cb9073e1f981cf047f108c7d980dc839f394c01981cf09f638c20e7c055039d083601980550482320423b83f9039f208c3cb9256800f015439387250b6217bc2f981c10bea06fc7258e531bbe00cc0e78e0101ba1834003927d05d61bdc27f8e3102ce0d5a0e7cddf1ca6015439487270e4a3ecc28f84230dee0bac003927d039e181c162400780661f3c3ea9117062a00f4003807919be131c09f90028393380403b8127886a38c2055c629034617a402d81f700fe057c394872702de17340558dd1006614ec09386ff1c29049e6ad8e1124721f5418a87391bf902ae2aa83690e4a0dbc2ad80ab0856049c18781c90c62277c4d186d50a4227520e4cd771b4a0dcc1b48631083609d4739825b12ed049e055842b0a9a156c37f86fb0c6213cc4e88e4709ae39fa055c0ab1bde1bfc6f940ab9aae48e43ea88292276376a03fc039034631340fb85e90c5205bc61e805b0e521c9c2e68c3518621ca4392807f0392118a03fc3f30a75016e394872707da315a01cc15f028a189410280ab024e30c461e85d50072310403f800100b630842108c5d05e6083427384230fa62e4c62a420d98ba175430087270e4621f443d91171132083427f86db18921a7c21f840b18b20fec61285f309b508360368587224101fe01c8c410c021c9c392807f10f619e48d9927d18ba0bac15c407f8b4a312201cc0510baa10a4031879518ba0f8c300819f02321c64392887d10f6220488b8679231e074c93e841504aa0bac17684ff243631542448487090219ac6108c4510ea019491e80cd24a612e460e807f00721e041fd83f90ade08ac42d8777007a0832093c0ab0c4a08140af8127047e00cc2ea8161115d08fe21b85ff064610dc440831502c201ea093c0ab0c4a08140af81450346049c6ab8055047e48e433c887b08e6112c6ed44738c020c8e90e87c71bc508fe6e887270e4a37bc11f851f0c3a3ecc2e786f70846487a093c15f028a175422183230b4211cc88b887d0c4e139c09384211aed11ce0af8323088617542e883151102139c23945d182be0c8c239805502c21ea22d0c4430baa17f4313887d10f6445c33c923908e735cc27d8d628647110c2ea87270e4617cc19185fd0c4e21f443d8881222e19e418a92372472131c36882dd198a056c03d43238be6110c2ea87290abe1c9c1ba85550a9a1c8c0d1832307da173435485f90c4e21f44409117062a48dc23984db898e0b743684323888617540198d5b09ce220418a83231bf911ce6bb8ceb00aa056c3d4423f8e52157c1ba85550a9a37bc6e883ed0d5102ae0af8625040a11cc26d823f028a02ac07185a10c561d0c2e885d30f8e398a3a1c02d086e139c4578881027e059c18a87cd26660194657423f847e02aa315c15f0c4a081426d874302c218aa3a1c16f0e4617442e98c8d1cc60904468462b82be1894102847309b602ac2d084371106139a2d0c4371ac6059c2d0802d18e209044c78d73110622422d0cd6302ce18ac45782430ba6263c6b940ab8156331401787c70c5502ae31a843702de17e439280ab0e8610dc0178cdb19ae48ec675861709023392055c635086e05bc2fc804b100200bc2d08cdb019e090491d80ab19d6325c30b848919c9200621b87250e8722bc45d85d10cce095406287c71cbd18d60b3815b19b518ae6b18d6b02ce174445745a1805a) (ReplayFast.packedGroup 6 0x73e0d8804883930fb41f581c91dba3bb42128ef883930fb41f581c9086210f481c41c987da0fac823842b20cd06fe1f683eb1be2311a0d8c3ef07e216442c985628287050c1f683eb036106ce22189cc836306c476c842d1db506c621c84271dd5050e2208142833f15e47ad8c7682df222c349415f853206dc126415d87da0fac3188458828b1ec4115414387da0fac2238435206d049e31b863b04f104862d8925481fb014c018814f00f103ee1c5864b0ad61cd2077c03f07f501c62be807081bf165c3ba40aba416484a03fcdd50d22377a030c69b16ba221a028c0ab1899012e3f48c40807b10dc3d2402f99fa396450d402d833e310a004c4391c61001e003802d084648440168009000e07b462087a51c0100b600381ed001200bc70081e91b1200b407e402f8346001c01c85ef0c4207a40f6802f1b2a366439487250cfe19cc6ce402f8346001c01c85ef0c421ca43928061000e07b40f5802f034600e42f785f3007a012c31081c1037e01440198e531a1a014c3d1807680eb1a3471140518e521534392855b09e60144030c68d0d0e19cc72f4051806636ec7298e3100a2104c9094051827e400c31a404b807a002400381e903da068c6e88ddf1b0a00e42f7868d1bc500f6004800703d207b4394872703460fac2fa91a90072382470086871b1100e6394872707da349a004c009005f001c0f68c4d03d230d439487250d0e3c7462a4009800e07b40048127000e07b400481eb1b76015c017816f0c3e395c71881670efe131c99e402f881a015c004800703da377c019802f0f1a463c3c791171c6213ec89d8e531cae1be472d402f800e07b40e4402d8e521c9478e4009800e07a439487270bfe10dc00483eb0bea46a401687290e46487401786870caa397a017c7290e4619546cc402d805a001c004816f0c3e07840ef84370bfe21ec8c7890709fe220418a9265005e01ec09f813901c618d2017cd0900c23902016c00700121ca439385f507d646a40f581e91b021a1c6e24009886e015c00381eb001236b402880332651002600484370bfe1c64016803302ba14140ad805110fa21ec88b918f01be3384483856f145500b60048deb0be6001c0f48d850e4e1c943468de30d0e379c2df8844801310dc2ff800703d600249028881062a01ec0b08dac801310dc02b8033265249da003c00703ea00b40048d51186200bc6ab80391ab605746b140399ac60fb4394855f06ea15542a681a3007235dc35485ef028500e622185d500661c9c39185fd23ee102c43e8cc5222e0b5406f9213098e331c6b9402f8012001c0fa8d51005a00bc6ad816f0c320a92017c009000e00b46188d63086e05bc2fc8039005e33140788d73112221ec8c789072276476c27f8d7719ea0c2493740398012001c01681f51aa230c46b1816f0dde35dc30b82a4801300f401c887b0cf2001c0fa8c3500123104031921518aa05142ab4009807a00b401c887b0cf21804394872703460fb40258c4900ea1864106816f0b9a095461e85f303a6002426b8c5880eb00f462a800703ea30d4343802c809700f40168c49084610fc7d58c3c807300f401c8c3d0bea00b430087290e46012c90e865518a1012e01e8039187a108c7d54039800e07d401e8c35005a18042ea80510c4e310421186870072315201ec02d000e00f43e7911700fe03ec016807f00ea00b401e867910f64b1c025407f805a012c21b803d0cf221ec3ea8315000e07d403f80ef24ee3682077c007005a00f43ea83150cf221ec025843700fe0154077868d02422244646815f02f6398a090c02d23c6174c71e407f8bea1c9c39182d70da213c438381b11c8d012e01e867910f61f5418a87cf222e00b400381f500fe012c09041b18bba33ba025c04b02dd01fe03f812181f604846c28d9109f63682090c07509ce112c22186870ff503ee393872305ae17cc36884c70e0e37cc06fc5d5088648da03fc493024201fc07d870701bd048630089211f55012e02586910365012e6c68df70c320c9201ec055005a001c0fa803d0896110c21b804a81bf0b440548e1480ff174c7158b591c19012e6c892150ff500f60168007009600f43838df3006601fa01ec02d0096037c0d88055000e07d4016804b007a220418a887b231e48548ee860124fa0bac09082551bce329c0e7920319fe01941068dd10d6a13fc90b8077005e3342106c7290e4a09620e7cde70e521c940d08dee836300b402580df11020c54019929281bf01d4273403d8c0201546c280330baa01fc6d086270baa21f44409117062a48dc01e87a9098e332409f804705aa044c071814919f101fe2ea87270e460b5c2f986d1098e0fec88784e6809700b400381f903ea1ca42af83750aaa15340d183eb0bea01fc06f804b0d5236943678da10e0e36a2025c0df02de048412a8d8924ee368437e804a81f717d4393872305ae1b442788cc90bba364206fc881062a01ec0b18d9080ff0154016921500fe037c07d415f8bea1ca439182d7036e197473140df82be00b203fc02d0c02477402a921500fe21ec440831501de037c0afc121028b09548e940dfa31e17d465c8c89263a032c0448e391c12494c8ed80651a2901fe02a921502de17d41f5802d000e07e4394855f06ea15542a681a300fe185c3548e091c72224437e8e6e80ff05bc06f861900fd)) (q (ReplayFast.packedGroup 6 0x13c004803f00c638743478e4a80c700fc3488074807f09fc01f87290e4617b432b403f800e0dcc1b082491ea60bda004c04f007e377c70e8009059900fe03186911baa1c8c622803f043a196a01fc007081200fc394872310c61f2432a88210bd638ac27d8e1880c7013c03f804f0076018c346868f1c39018e7118e4b08761c1c0a18e4b000e1ca439385f71cc6018c2fc86010b9a06946b54063800e34fc01f80ab1c69013e385803b80ce385401d8e47086a318a01dc03b1cb6019c70a804f00c61c0c74185031c8d018e01d8e5b00ce385402780071a9a07cc6bd8c630d6a00c44158797252500ee0338e150aaa1c942ad8e470866018c73b803b1d0614842818663180900ee0318e7700ce3854723804f086617fc0038d4d0bae1bf43138e7f10fa21ec8a1918f0076476c2448cef1a3e32f40b480e30612019409c84ff120e318a031c0671c2a391c21985ff009e1c9c39280631af6186c07783070dfa1bdc6318e7f09fe241c90c889081df050c393872900ce385472380631af646a430d81a50866189402783190aaa1c8c2ad8e830a42140c601870d0d921abc35c85f1178630046f984d509b20b2415183371799018e21980071a9a175c03180ef1d0647dc90c922881df018c0038d4d086617fc2eb84e703aa21ec175918f05a5019e72380671d0615541b4836f0ab605446f980ef1a3e149428384831af60c5c17e8bcd0882318a077c15100ce3a0c07792fd1cb503be0038d4d1be6178401f804f0e4e1c8c2fe843f0156102c8bf8e7f19de21f416c80e302d2445c08580ef0082131c65b825082a305443098e5b02b6019c0a886210c2635ec0ee8c6282a3019c74181511cb6001c6a685d7034247dc43e9143009e318c018886303ba35ec0d2803903de17b41fd41dd800e35347418e5b0bae47dc0188881062a365a0d0c1511cb6056e2258c6282a31ca439385e701fb172489a4067859a019c72d8e470c3a3e8439487270b92318c2f384411be5019e6318e471f66347c0a880071a9a00c4225805300f20c5444085d709ce48446bd404f800e35346e68c63009e06840f08e5b0bae056c0ee8e151f66391c68f844b00a603f403383151af622048e78627040e17ec1368e7683bb001c0ee8d4c82b7001c6a681e11cb6175c0d0804f1b9a318c74185fd04a6484470a8437028e478c09f814f02b621ec68f8cef231e038c566890684a70784114c007040507860f08711028607847418c631b9a391c0b380071a9a00c439487270bca08a42e6805b0c2a385433d8d7a845307847418c631b9a391c0b381a1000e35340d28d7b05e622844d082bf088233bc98a8df283c3050c6e680071a9a1ca4393836106de184431786fb0006173473f82e1058226320d0c2290342078470a848306d20dbc3cd8fb30e2908a60d081a503c2385401c8dcd000e353463180310bca179c73f8df325e21f2441084fb1c8d07860a181a1034a37340038d4d0e520dcc393836106de078472d86150b9a17942f385e31a0207c473f858d1cd636a412582c104522d920f0c0071a9a318c6e681dd82c2051a0d0c2eb1b9a001c6a68c6306d20dbc6bd830f061a3ecc0ee404f9b9a001c6a68c6306d20dbc02782eb034235ec186806d03bb38548a2853b0fa906860ee804f9b9a318c39487270aaa156c027806f00d6385468f814f03423a0c29582f50a122f340f0858d086e17242f38e5a834301bc70a8c63000e353439487270c3e172431781471cb5013e0a1804f003a3734394855f06ea15542a68d7b09e23a0c0d08e1500da1aa468f8e470c5e1c5c2f882f11cb6094c6f941a189e23a0c6bd8dcd0e521c9430685870faa155c3a982551a3e019465e8265034239da2c3cdcd000e3534631853b862a1bd472344f19af6013c6e691b30faa20a429d806d09e2385229dcdcd000e353463180311af6013c8d987d5062a347c0a7807289e3318c89d8e4685a7185c39387250dee13fc20a84330006396a128cdf31cd6001c6a6837306c2324c128822f05a511de2788951030e2bba23ac1430bde211206ac14301aa025a238c01323e911be23884751e5211bc792447588ea11dc8234471a1123cb42389050803f338c00f8b408a0b193457744f18312063c57244db8312063454844c3a68a230a25cc20f051e09e2243c5830ead12061c6817c88ff1dbc96443298652456a239c3912211118e3b781fa88570ebc6a2442988563bf220dc0a71df9104e84a90910d0e40021fdce6b045236a217bc37305ed0fe6296858e85af0e3c16b43f1999e4b9a17bc0070495037617b80dc87df1dbc8d143ed8c9242221f5c4a114e90f6621b8eda86db103c24543258932117c7984323812a0bee24c934085c7082c141875085af0ca41ec42d18d8a0b161cb82e285730a9c1dd836c854b0d2c0b9425b87021de212cc3b30619090624b847e847f0d0c0db82e4844f432428e420d8776256a0fac4b31c8a1ee20f5c0b71e9107a633a8b3482bb0a34889414382ba050c16641cf844e0bec4b3828883633fbc2158ff6828706c421184a70285072626184350896110481d41bf884e10cc76f4143828607220d8c3eb07da14ec0df81430362109c21a8c3b039d077e21f8eee836306fc0a183eb07da14ec0d88c3f039d06c60df814307d60fb429d8df1088206c482241bf87d60fb429d81bf0392) (q (ReplayFast.packedGroup 6 0x15f4817934b069a05b2116c22d094a0dd620782cc86c30c641b0837482db170400a801d004e172c09e86f702da317c08a43758eda0054013859d0d4208b425281ad265d0d8618c876d002a009c1ac8c6d265d08b646d8187119504c609884fc844b08b418c876d0afa0054817859d06c21e2c3618d69044a1c5a1b7c45f261d0d861b08015003a009c491811502da04f49c5818713150da64618bac845b08b41b0c8fb030a248a1abc76d25a908b69ca876d0afa170400e80270b9640bc9a58993045a267419c912113121bdc09e86d5024a3e042078360845b1db41ab8c6d13224e544c9822d0a5e0d864c684a511ad08b64c9876d0afa0d5c88c8643272a124c39181a7003a009c0d48db506ee0d84116813c86c3069c3918357035236d41bb876d0afa4464321939509263dd40928989045b0ee41dd938b12de2674116898a86af0e4c4c5818712450c5e0c58928861b005401381a903460b8416f86cb021d0c263258998860f32ac18743018c96243a17ec2a306010bde24c92d084f306e40fe405f80be29043248a46815309e4054827285eb06fc76c41ad8af61b0c3b6873d035a3a6c6b442f18e3615c43cf42eb8eda1662169c4b30f710b261da829121850b0610784b9051e09cc870847504910afe207850c8553160c3b583b70eb50a7e27b8e7909e50916252859c847b08f4122837684fb4bc434f87c111321b6a136c5830189094e24c88a884a31d042a3854f0eb643cc05542298baa01542de87a8811302240208142842f0e6464388c52232194402741ef8dce0f120f0c069226d077631b8619009d0756373916483a70e4c1ee41ada2d63f020d0c5f10e89065631c8169811a119a0a1c143147d056e0a18d5c82a3050c154412382861afa08bc1431119042e0a18cdc81fb050c3f840ef82861f1206fc143182500d60a1803481bb050c10b405982860162055c143035902a60a1884480ff050c37540798286115203ac1432245019e0a18f1680b7050c8da40538286045a027c1430b9900a60a18028809744d42dd8466807b16143728756807712cc2b88d408063313c4554009859a00c4004803b242218942d38dfc8077112c2199211188100260188625001208a201cc43f059900c601c803b009e002401881f1007a1c1462c403d9862001c6168c390e521c9c1b0836906de1abc16082e1007a1bfc62e403d82861b4c179830f131200f2018c039009e00ec00481f1000e00c469b805300ce012c6a34053800e348c695837306d20dbc2238441086a10246978d3325ee02a42f386ff00b6327413e8d43061e352413282f312e1012e0038d2300aa34ac2af85550a9a156c52b8d2f0bce012c8f9923b0dfe3522025c0071a4634ac1b4836f0dfe016c1878d4905e62682018c039009e00ec00481f10062014c03386ff0156012c7208dc900f235da025c03100ea1bfc055836f06d20c3c003836105c2012c6db8d6305820bcc5db404b8c26001c1b7836105c2012c0b3807f05822282055cdc71c7a35cc73d8739234a48e203fcd730582048c4c68d570bce016a025c0311b8e354c02a804b0f1e4bca025c1430bbe1ca43938723222e450c909918d1b5a08742f3804b0b9a370432589d680eb00c403a8db71c7a37f4978805702c221c203ac03100ea36c46a9816306ae140c37f8dc880eb00c403a8e0d1ab601e697887c30e7101d601880570dea1e3c3c69143231e4bc491486ff1cf5019e01c87050075014e01c804f007600240f880530e0a00c40338db71c7a37f4978805702c216da033c031086a38346d88d5b25e2059c02a85b680a700e431787270c261ca407e405188820b32027c0390e4e0024394814319d200f2025c5e30cad00f631491688073001c004803b04060b34626803d00a21cbc0d280391b7634340a78053000e34ec01885f11ca616dc978403d834a313401e8fb3007238c416684411bbe17c4389403d800e34ec62680311b76380402b8051007a04fc03c878f0f1a450c8c792f11ca638c437c92291cad00f60288c4d007a001c69d8dbb06c20dbc025931505c2394c16081611571012e0038d3b1b760d841b782df032a337a01ec0dd0599002601d804f001200f462680071a761c8c3928031009636541ea87751c621c1c38085891ca6395c0b185df00ce38040548e4f0c0607bc6b3805500e61e3c3c691430cf246340e9821d04aa099414f80cd1965019e02b843523fd012e02587011cae48447008e31000e34ec01886ee80c710d4166403f89b63364577403d807e00f4027804b84fe001c100403d8012124c01d80070e02484401e8c2d18ba31040ce85d70bfa0f94025870723c63164624887d10f61a7c281918f113221d436d86d7082a0eac02e866908c2433a01ed211007a0b3201fc04f0076018c0338d51186a1c0401f8da51b22112c8fb887b231e44ec9088d8880cf001c0e5820080c700ec0048063007e019c1668075089610dc0188dfd015238e403f85a3195e0334254407f8e461f3c8a1918d0cfe087432d8e3480eb1ca43918c49086610fc6208c3d0152315433f8c510bda1952033c2cd00ce07bc6b14067889607bc6184063800e34dc1668007089630b201fc70700c50026166803b009e0024033803f1b29019e01d8009007e36342228d9080c7001c2eb85d31a8d00fe2aa854d0e461c941ea80de8013) (ReplayFast.packedGroup 6 0x24ba0d7c3c720420fd449a419b928e00544928381127215c43578733115616e42e586d1068a0e7c111825a8263251c49c8015124a04c40c88923068a1c420c8c31b0d620d3481a4131869a04c41e08191062e1dd20c8c9470262252c49c85710352068c170839503362f746504131928e24e41e081310d5e1ac449183450e221d9c0c84131928e24e42b885b90b9606bc3688345035e0054492839f128e0e0439988ab041a04c41a28223802a24941cf894707021c6c2e385b9034a232c67482930532247448b86570336082c4f28fda841b1c1436c41af869a0054492839f128e0e0438d85c70b7206940d48733115604c418d89230c0a245c0d7865703363f5a0d7c5c70b72068c17682f31f8a202432b93188263096c13f8ce8802b251c1c083c103460e8c0c78941062e04c44858015127104c60d28339026224f40d481a3062e0e54106890b05be0b844a5893901d61abc2b884b30e6622ac45887b3218a211c3a484e30da6141c1168183016e247200ac9470ae20054013c18f1281003613f800c802b069419c83c1062e08344a58015115643143a486d3045a4dfc48e4015928e066c650400d86c20c24006831702da4ea2006c343060a00342e385b9061a0e5c32b837906b20acc0d28015004e068c1e887050dfe0b948ad810f0746131c1808fe51fc60f247ce8fc71afe3f9c2ef88150d3e1acc44b8783035e102c11182f88603171c2dc8657061206941809007010e3f240b282f311f90f462e385b9061a0e5c32b83590612069400e80271fd2405c18089c11956456a180c41f08160c7c180400d8b8e0c341ac83090b8206940d383d104ea19cc1e183c70ece160c006875a883f255c47b831f12a90f461e8894f050e25ca1e8c283050a255a184c1a903460f441ac8309067e0b8487e841e885719b405b936a86130f441da83b3076e11541848969140626644d5897f070610aa184c46107a20edc1848483259206344894483861211841e8848325920ed40c688f889074dfc184846109064b240c688fa890722f4864871b07a20ecc241895526922692241c8bd07a20e741518c992592063447b430987a20ed41db830912da254c4a7838726fe22f486484758f4e2572184c5c70b72115432b85c107a246fc23083b5076e11d44ce896f06122b3a23ac3d1076a0ecc1db839d08ea120a215c2a30855120e1c5871b135a260c15180fb0416465223ac5c70b72195c2e083d1237e0ed41d9847508162b3c4b84475a6b203ea230c45502a20f441da83b3076e258c4ff89a712f626544fd82a3070e10aa22ac15107a20ed41d983b7073a32a422a896313fe269c4bd8995128227b44f1871d0546082c1c187af202911563b7818925920634479441f86760c1220ac64b0c9a279a205c64b13550f462cf91c107a233a20cbccf116da25020c9c31b0546308a0c8ccf1128105b60b68197032624a20b6c941032226f20a8c16d062e1dcc0a88a99119105460b6831702a2005401381130692055e0ab815902c60594748415788163b4c0ab8e92881705840aa8f5682670ccc0994259881609640a481551e9509662058e9302823a8a0a8c3170ee605b42e085cb0af64d749a581510692444412c86f682a305b4013831720be15442bd85c70b8216e400a85cb021a054427a440b82b2058c0a68e8e881305840a48f7487bb12948e5431787ba061418b43dd82da23fc0b6818711e50f5602482cc878b1954685422d834a06a48bb419b928e192c48b416d82da171c2e085b903360e841a68173078a4d2c11688ef11b61dcc60492d70522233c32b88d30cea192c33290b8845b066c1a68173078a4d2c0b683a107aa472c4c58ce913922afc13f829905260ec411688bd12ae322c4b943d5892605b40cd83a102e60f149a58ce9053a0a6414989b31392255c4b986490ea90f1600a802707890e864e2937911d5066e0b683a1033623aa0e6c34d02e5066e0b689990b8e17042dc81a5002a0074013834d19d205c40b986d904fe0a64149863112d2195c4bf89d70416066c09889f5083e07341e2c57b022907364bf85c70b820074011934b140619d40638665081e02dc79f419b82320e8c1bd88c7003a009c4d5813d063613fc86b831b05460e8c1bd819b03461fe440487d905fe1c7438f87211b7e34a40e685db11350e861c08187078a0f541d088ef11ae0c6c46c83dd117a43241fdc7a711c10f760d281a90e924dfc36988d30772319a1d0c18707aa0c64491894b19d20a4c14c891d122e192c1d043d58ece07bc491831b12490f160c383a307020f141e4881721921e9c49a43c584fe0d861a68ce8860f15ec9a54259834a007401381a907660c1c0d281a904b10bf636a82fc844b15ec2ca416d844a0054013816d021a0d841ea83c5030a24121e2c3c5030a23221e2c76d0afa0f141ee85390a6240bc2ce84a513a50f761e2876d0afa40bc2ce8909094a14bc48143c581f215f40c2934b078a244a1eac027002a05b40868361044a1db42be801d11e6232c49c80f707aa40bc49e8135023a3d2a1eac5390a6224bc49e84a50b350f1663a86631ec50d863b685c70b7231b43c583990cb108b64e485c70b82007401189730cfa031c33680b71e6d05b62be876d06c205b419c938b078a007481785c1224216741169024878b1db42be902f127a061c4dc416d8eda)))) (q (q (ReplayFast.packedGroup 6 0x160c82f435187d20f941f3848b06a2142a1e9c3e907ca0f721e5c36913e64bb44f8871b2396124c1e589e086d30da41e7821707a626c21b4c7730b3a124c1f283e706d112e63c388c1157d120e38e830887a70f941f3849b06d10f261e784dd138e1c6c10b89b107c60fa41f3934b0aca26d424f83c8874316041d083cf042e0f8c1f483e709060f4c4d889b51396127c26e89c70e360f221e9c58109060be44f5894d07a6124450243d3842e0f4c4ee44838b02120a248c57d0ee21662241c3a1042e120a1d0c56507421662241c6630e3a0f941f381e91072122c23ac49b05990e861e783a10ee224ac2bb89b487430e844a4857713d10c261f483e506110f861f0850c88c300242b143fb883244dc2d8800f080d0f760f4932087a719241e943cf87ba0fec0c38949079e13744a643fb830e24da1eec3a10702085c1f183e7030e24c449b87a70c92127c7ad43d387c60f9c24f819e87a31e9c65188aa879b0a141c084990cce22a2195c2a706561a8a1b0c499219d0c260f4884b0a190b16252916e801b0a3c0064217842e0b1426e83091396061c4a64309858a085c26e87710b3a12944784217858a1db410b859d094a238a10bc3cd0b3a0b1439584230b120f8c1f38493094a0c242428361042e190c41c856f105e11e21e6c76d05890c261f283e711ba0f341848b8a879f0f941f3849906d32afc184c66322590b1616283090e360fa41f38369094a45bc1ee89b5139615d416f436986d20f3624c88e286d30f341b489b4879b1c6c1e5c3e307d20f9c2ba83c9901620b493f4309858a0c242ce84a507d20f9c47185750c9234f2184c1870ece25340c382c507022e2c45e90c90f4e24da162c2c50b0628141e488ed061202cc05b80d905262602184cabf11821e1c1f283e70cc61242162c3e907ce0f2c1e4859d0612271c1d18767140a1c7416243cb8aca165c1e4c4a511d90c261f483e70ed60c221b4c369074315e42ba893686d31c6c1f483e7101a1e1c1b0c3e507ce122c33087b70cc623c218bc64918ed0c26502871d05bf0ec4162c7a106d109a60f4871b030a252212dc6af00e108b605b83e507ce20e424682238926167210bc3c107ba085c65488e4842f23b44fe89d907ba271a106c3970d8a22e20f5c2a7058907a61f383e90f3d078e1dc939c83bb01a487441af851609720d4c629036e42fc18b81d104261aec012419786fa35520b7c3bd051e44120b6c16f1165056e3b38486801b00340f14151801a0f42044c00d0111050e00681dc8247003410b410b801a050a077c00d02b5037e0068122818f003408540ab801a03ba03fc00d01bd01e600680aa80eb003403f4067801a01e2029c00d00e9013e0068066805300340294025801a013a011c00d005100765348015830e28b2006c00d045a003400e836100290076006825b06110036012829d0352065c0f4800d0b8e170400e802302da19dc4b980c70ece05420d4c1af032d05b60f48025051e255c13f89c502da198449488a7093226ca0b6c00d2732065a013c64b004d054633381ea804f12742b590ca801b0544013800d16dd054601381a911fe2afc45e90c902da06bc4e28929071a1e9c4d94027835207a455f88bd19e226f40d7815107420d14494838d004d07a60068196835327240d4800d835e00320d4c18f13fd069e05b820b04d106962b592b10a39068e1de820c804b00940d288db07960f3c0d141a5804a0c64111827f074623ac1c083c9102e4324475838107f5009611181a9004a0f4c1e681a3844623ac2e385c10b720a4414b88d30cae233c3258005034e43cc0f488ee804b088c475871b0b8e17042dc81a50b96068c1c783db05be0ecc1db83b511b223bc01288d30cca3f747a4903304ca0e2c14b88ce8347088c475871b0b8e16e40d188d7070e0a4414b88d30cae233c105864b02a2239c07d90311f8622ac15a83ad1011115602384f883871db492141178386045a21dc09501a1107e9088204882b15cc07c84e2881715d422f854480071c4400187168273004c007813887a305d40338b68864b03ac0be42c18aea1924192873483c70ee4107827303c61c8c1cc82c100ce05d460c42c187321c8c1dc820f16d2457c16043738b0a1b943b083bd0eb50b461a282d0847b001c11e41bf886a06fa0d9c43b03650ca614183728117154404542bb87660ca215cc32d057103761b280dc819301a406441ef8ece07ba117c38305750886117822084cb09944b543c58506322a173cc5305cd0dce1c588728117157404543178bc62562167c007059d0c361a28cb4860b0ce463740dd86e60372180c76118d90be61db876910c106a600688da834f069c0d48725076e0dda176c72318fd096e1c8825a85bf171c2e083b72379096e2e385b9078908b611681af06c22dba00ac25b030e005212dcb87125108b63b78a990447232c0d7818911cd08362c1875c835f002c0a8419b816e199c24c8f4083231a5497341318416199c456885e804f15e40d481a321921ccc63b86af05c20e5420a8474801b061c0068015831623ca006c00d002a24944a380270006088a013c6d9004e24e41a286fd0e020644491400d801a009e0d1890b07820c5c013400d8b72172c09886d1068a083449c81310b72172c3688345034e068c38a819b04fe00341ca90bf04922e040d782238c62) (ReplayFast.packedGroup 6 0x5cc2dfc0f108b116f637486fd09b61cfa2dcd2fd0a41086e2d8821a8b6f16dc7ff42b18d4e0ac438945b78b5e424434390948b5f1a0c34690928b533ae412645a7836e169642990f08b4715ac2b48ad28b4315242aa92890a41166e7d886ff0c2a330c293443f889610fc76d42e7880617c4173449789761484036920e891b117c24b848c8b1b15b42b38b288b0f1494290812f1f350fae2c483ea87930e6436083c884c7098c5178a1701e6296a2afc649194112be127824d008e016a1f5c4af07d6423a2aec08f08cd155e101933d08b115562a492b68a9b190401243d9841e0a2c12442d98e1a0b6438a41b3a75606cc1ec90368a8b48445c991048a170d0414581b717b50bb6097850a855b0ab4176453b97d62f9428e8bb888c7162425682f90b1212b401784730a75090e19e8b950d8a118c23f82431a4114ee0c4853b146a162401784ad0ede4b5a29dc589095a00bc0c4853b144a0cf45118a371a324dfc45e90c9052e430c0db83651a4209bc85f453b8312288c51b838726fe22f486487a7145914ae09792e088f3117c9cd84788a1704ac01145078d5e348227ec18d142909a61d680b704d10f8e3c183e289eb472c278d111095113b633190ce89d7075c19a8c7a89cf0e6463644e5918a01e2271c761118a048c64380ab0dc61d62270c6dd0155137e33391de89b7194c328802489ab199c17b44838b6a45821e9c3f508f507a61e981e887d3190c2b88ca087cf19849cc43e58e4e457a0f4c1e910b90f8e0f485ae87a707a43c043cf871e4d4a1d0c5710d623252117d0c90e3608bc8c940278716009a1b4c56d169d0abe1db87691f3d069e1d08369052e290c1e983930ede468c53282af07a60f3c1a5851b15161c7435083b5149e0ea41b4827f001629741518c990fce069a1e9c3a107c62a241e98a8b079e0e4453b82ae87c70e845448a4307a62a2c1db83cf0ed228c49c3818914ba2a1c2c1905f150a4d3453e43d39462061c5368369052e28c40c38a6d03122a1c8e5849306d209fc87f8a42879f28640c28a308767196c7f1436986d20e86536818714610da67b782ae86a31da496442af950e062451842698cda125c883425b851a4ad210bc3990806314c2f8873e83d307a40c48216845b0abc7144217842e0ecc10b822d13de0d4410b83691402096c38e81e907d20f9c2bc82690f4222ac461937f26ae217c4be89a912ca0a541c8918a86a332a44fe422d83d2085c11683ce84d3085c1b484d5140108b60f48217045a265c07c857306d2280438e83e907ce09a43d086b10fd627f43b78350845b085c1a581e90ae60da4500871d07d20f9c1c787a111d2230c9c0822c86d3085c1d089bf076e07a41b489fd0d420f3e0c2890c87970a4c9dc43c98ca61d121b4c21706d20ece4df83a1830e07a21b4c1e90af21c6c1f483e70ed21e843f5835183d2085c0c2890d11d24b2413f8295053625f44b2832d8cce0eb49c1426987c60fa426a84ec83d3085c0f48942845b4dfc4be4223994a065a0f4c1e90b16088a0f4c49d045a09a441c81e9129a0cb448f8351031e24aa1a8c3b707d20f9c1d680b70f3e1c6c1aa89490fda1d941c99372865b08b4134883903d225341f483e7031e24ac3cf88cd0e3625243b2919a83d31c740f4422d8cc2198c333894d123e063c495832d12921c6c24e83e907ce1e7c3d08839116a08b407d80b322ea2462196c18f12561d948cd88cc86231dbc54c4309a3321392111c22307620c24111426987ca0f9c1344309842e250c1f283e70cc61d34460878704d312742454223844624fc4a6826905f224aa116c3e507ce1232111c269125608b41118309129a1c7426a848307a60d2c4558119024a1b4c49383b306220d6c1d9821712861a8485e88cd12920a6c07d8918861309a449583b7045a088c1848119024a249c198851b12921c6c1e986d306220d6c3b484ea861309a4495822d06121c6c4a487651c8908b6116892b04d3085c0c78942845b085c4a18567045a24ea12dc21711d1088e11188f4845b15ac654894883d70cb40f54223842e06344a1421784d2096c1b4894d042e088c1a883c8842f096c116821704d214bc498425b84b609a61d083c906d227e497689f70f6e1984111822d07d20f941f382f11072122a12dc36909b609a412d83cb023a24521e5c3c906d2136c134825b024a26bc1d98119045a15cc1e7833109d64e2c1ad8a0507960c4212dc22d0ae60f241f183e907ca1434184884b0e360b6c502825b09bd09a6116857307920f8c1f483e525da0aa4369850b07a6212c38d82db04d22444270938d01f2266a26dc22d042e136629782cc86a31edc1a882a8879f1dcc1e4422387921dcc11143cb8e361b4c1e943c9879e136448083a113760f244e5822d042e26c429783e307d20f2c24184d509b50f2e11683cf0795136e08c81251086267c270833912c10d4633086d306a113661e783a1137624ac116857301ea0f8c10b89b10a5e0fa4270884307ce13644e3871b101513661e783a1137624ac116857301ea0f8c10b89b10a5e0fa4270884309aa13744e544d587d20f9c38e880a879715bc4da422d845a0f3c1b489cb060e26da116c36907960f744a684d5122a1dcc6548c09140a1c6c2bc81e9045a261414a88f089ab085c4ee83a113f214d46548a050e3615e408e830887bb)) (q (ReplayFast.packedGroup 6 0x193414384990ec20dcc05e8b4d163e098c589831b02ba02542008b470d860a4c1a6879d094e3f7a200c45f0ade12cc23e836f106a0d543f18b8484c71d8407686c5068a07ec2a388df272d05763b080bd163e0dcc5a683a30932117c1318b470afe1b0c1f380b3017602e43b18053166e13e427b840102b9098e18d8125050e12cc149834d07ce35fc059826304550f9e14980d087bb061c57785e916050d86080810500450b9e2718547272e1d6c33784e4845b142c2ec40bd94f21b9c8b183390aa2151c338866f045a009436080bd0e790a062a4865109b61cec27286ac82bb12fc011414596f60274596406782ba05141408a1500ce0d841738a1d0c9215d4503838d24d90d8603382f9143d019e50a806706c20f9c1ee8a1e80cf0d8403383e78ee6287432483e72102281c2f28a0a80cf0d843b98a1f142e28742c182a9185e1b34157864905d2019a131c7bd0305019e088918704c612440338f4c892304448c38a0d04c63d3435885eb1e9d0f9e32d80ad0c6e3cca1b0ca150ee247241c983ef00e21adc97684850ee2048405686370dee12642788f2a85cf1604248428d870e0e3454a4281828a3e4c0ae424984160a04146414582ba09240a242c188be198c1b0424984920c82137c38105810926124826f15822a5c2ba8649071a0b9c9368aca85cf09241378a97071a2b0432485750e36160c3b381ef1f822b0c22f849922de129416683f5261a20b441a883110161ec445984b326462b1426986b109961b94817817d156e16841738e6884df092413783810f4e22ac86283e7030e2e2c55243e78b061d9c7e086490aea061c54e845f079a0f9c69e8afb09662a7a124c24915822b2426e8acb076215f454b845f0932198c86780b302fe02dc558800d0eda002c81784e7156e044409b8ac301f23d42124c24904de13742be876d205e139c0c38aa5153e2a7438e845f171615bc65d43e7830e2a4a1e9c0af01a505160a283d2838f19941f84145828a15d439581c707ce2a9c33a8a9687cf05140ae84950aea157c45590c50702061c5498a91050e12645c588a907ce2a9224ac5750e56071c1e68aa7071619ac54b4145828a0f4e560826f830e2a6a0a2c15d04de05145648aad038e0db61438b38864b15bc22f849507a505160ae857d04de1c741b68aa70c9a117c24c876d001640bc55b8a97158a0e0c2bb809d028a4c3c23e8ac3096220d436187b1064a13da1b6c1871522439c137c26f06da196c56e8ab5038e1d9c0f78afb026e2af456b81251f290db61b684dd15950db60c384dd154909be1b6826f15522b4c10584dd051a2b52137c33b04dd0db61428283154d0cee1d782c78cca117c24c8676857b082c146c66d0be509be13785e9155d09be26e8ac90493061c5514231857a08c211ec1b706762514161826f1a4105e622f849506d9051680a84b30289057650d83c30cd20e44568829b0cf20ed41078fbd06322a842bb85cb15b219241c68317002e22c445987f710620bec04a817902ba0a341248abb03560b1c11e45cb876a172a33cc3c30cd22b4455986670932117c14d839123820e741db8adb0cef02dc8674669943619a45688aab0c9a0f0c55085770712027417d8831116642643d38ad88ceb0274339c2fb106222cc63b466b813a4d3c3f0881305f519a65688ab3155617a624c85e88cbb15ec27b440b8f7a102a12ec29304b9195e824908708823bea320d11b01b10ab610783b905590bd668381c905e918ee54b8ac301f22ada31bca07013a282231ac76715f5056e372815a87a30e041e845d78bae2afa315cb430c962ba2313d0fb01f5188e1c791a28c3f1ffc48d41c1838202aa128c3950e4a1d8436281fb118a194412845ff842a17fa0f5c6c503d5186e1c983ee85e312cc17846178c9242a201fc6bd05f21af401f8cfc8a0f02542f7403f8a0e0ed401f829503a500fe35e8507031a00fa308cbdd269116f65ee87a6807f06242c485bd154618449b2803e8c230d247de460d94ce21a2303cd2d14e117fe1dc91ac8bfb02e405d8022858f0a8416345fb866e0a4c0eb8c368bf30fd498645078d7a0be428345f7907e1faa013c667004d141e0c6850703122a6a2fac20b0cca0a0c2f9c0b721a1141e28385f1831a062454945ef957e42dc31e45e985064dda283c6bd19fa0c440c685890b7a0ebc0c48aa3094219249bf866526fa33543aa88bd04fe0e1c01f90c9152a06dc8c8833b0a0e430a2f2c38d19a9172e14d81d28b7b062455245a987220a6c8c5424f836e013c0af85a90b4d084e17780d0838f19243268aac80b7013c26d824f049a084c02d81c7004916be2e585208ab7470c5114543873216f20d4c3430351102e38d840a89d71a3c2d744e58ec213921d5c3b909d50bf61ca8542859f0eac17e422d8dc208b2157c38f055d06be10781ae8117156c045428d9f7a083c1da828d16d20e441674131850604c2128c76104a1088638d822084cb1c7413242fd823e0bf22f0c761007911567d584548bbb027451e45db81ea2eea2ecc04f21e1009e14180268baf0e34669445789821b24012421988ca0862221c45708b108a622182288ba707e412545d180b609222e7c34704090b3e1678248829f053c7c245cd8bc630522e5c30b0a4517261278c830ca916f636f85bc8b8f3ff47f684411d8916a62f585a88b83) (q (ReplayFast.packedGroup 6 0x6fc0ef41fb8ec207ea0edc1db0c5208122a0c43120dd14de7848ea30a123bb2282c4a11429136e49684db0d061a1c84f44dba14a1a34850440b851e083c1ca8d4a858f086435e8cfd06220624157818d154a4dfc45e90c90b462a8c07d823d1521090e205843e807f18c41034027807e093c10c818d0312069c013829b153e43d41db8b5126fe22f48648243058e08f45a740278312136c5768027169d136e18881a6807f093c10c8537007e0cf41c7855f0a0a0bc414d854109b514160c482f90afe14141348af28aff0c442afc189075a118c17c854f94424dec51b454197fa166c3bd44db89b6118a29bc24f0432062417c8b45145a4dfc45e90c9062233cc5a180fb047a2ba2285ccad087d14160c485f509f3009c5ab44db85360f7a1b4c08902e10c367d885ae849f093c128c18f04a10b1e2b5836884a30624595424f831e086401f80e9068a09445d28189165e136c1ca829917fa0c9c1274251831200fc1a283ad0b121b14128801f058e2cc20e3c64b0716071a128c761036908660e2818915e907162f88219071e0abc0c484f704a216a414d8b0715ee43d41b1830d15fe071458084b58ac21b5409284b4838b13dc128818904320abc58383b115fa0abc583829b068a05cc0828143038a0342128c219055e0624128856b15be2c1c1c59362850314dc251425184a20624582425184320c4427b40798d8a1d84076825103f623142a383630ca20a0403c870f0c1e1d5a251c56b01f6128c95844f78312288a278c36102e508660c7818915f1009610c802489cb0a1c56f44cb8f0e132a271ca91004e2a8a26fcb2f09b7009c57244d3946a009c51043af875e2b949bd8b2689a328d407d8a208997140424544bf962214b458744bd8a821fb21fcc49d07f112d6428826a892b1b8425e4491808203420f1c1d7066e1b9c37881e3015618bc1024469824a1b543a542398af21c6c1c1809d04724d2445588b510121e249af443f875a4a3a06ec0dd04e910ce0b9898f0e2d08e6327809d04724d2215bc2b7070e1c6c64742b78fce08ca15ac187162508ce05b84de8443082c325871b04660ad411082d084671c6c9b382b716ce08ca1f2c42507c910a6009800f0279003614e800c884b109421f8656884b10e422284471dbd100677d8ce708663baa1f2cd351df10f76036813487b311a442b86d0875700448a7436d8532196a1b5c13923cd04b6007810c825304b4094804e86ab1094166432780d605c2191c29b08fd0bc614d90bc83d312d40f442cf81724eba08fc2cf0daa047c30f42e786220032133c33924990036133813f0019099e1338327158d0b46141936e85570a748c5429f89760a7a13cc4210e25099e0c583c1001908be5ec821106c105ee41e817881530d8c1b582ab015102f61c0831b045e3492006c01f001a02f40bd8bf70b7a0e34596417b801a02f40bd4101868204020bdc3d10459040602d810105f90516324926c8287028c1768170824f0ebc09286d516be31e4460835304cd02f6093800d00ce05141cc8299165a09e41568bc9028602f45f986d5024a2ef4151834d0e921d2c45e88c303961eb43dd81fd103602cc1f3809502f632fc2e24279824e003419d8ba683530e9440c4127801a019c09381a9055a0e640a180bd030e2c7c5898b4d047f0a8c18d8c1a817b0d34149817102e604bc095804f07b202f40dc8114824f049c0064235846a1a740d59154824f061c09341c581660b020d4c3a5030e0b1c58141438d8a142c02d823f00420d82093c50506da2bba085c665050a406206fc7b102f902f606880b9018d003605e849908be00345fb86490aea019c0a28bf90532050c5e481c5165a0d3406f812703522ef413c81d90216025405182fb018e20d45f787b1197d042e1a6829901a2093405c81b9039a042c0b8427985320d3406f83bd041e05bc1398c3704f22e4c2538bdf080e41ac214904a824f0ef45fb86550cde049c40380b3017602e45f980c710362fbc17887b4838b050c5e4834d05cd06ee26a912b18e5050e1568335174e02dc1d682d109a9037e31781bb040d003603380bd028a2fe41cc800d1792117c24c8761118a0ea40f28ba70cce02dc24788410f7a206c0c18bf302321784372805988d2050a01ac399041e092c87083bd0e4a219c0e280590ce219bc01a854f01bd0b9e5d38667074e126422f80b7091e0b4642087bd196104ee19183e6801b003409d414596f6193459681450aee0e2417d88350f6205f407581cc817b019c05e82e705a106a61a2829903510b9e324822c855b0a3c0eb83fd035e0cd415642d185a20e8c11683810aea1e9c45588b30f6620c41a682fb012a0f9c0598cb0835306a43bd42d1845a061c1e68b02845b061c5a941c181660f9a060c3390dce0c4c1498ccb03ae0ff40fe83ab03c602e40e08022817b02f4060822c855b02ec05c8279004508b60c38b54818303040f2c3bd0ec20b9a02dc28f041e08b2006c3bd051e083c1cc800d0176054415683e500b60794338816e8183019c09d80c1030e2c0a131c0eb05a1050e2938555028644620eac631094d030614280c10ec2139c0c38b47163e15bc22f84990cce02dc26a87ed10821e1c1aa87bd101a060c40d84b1023213445a6413b8ec20e6437391630276446492c81d482bb02dc26a40bd80ce061c57783dd16aa) (ReplayFast.packedGroup 6 0x2be43248667016e135441b888705321dec312869280b71c941de886700b502a61c09326806b1c9414783bd03f6219c01a85fd0c86194c054801721c901e61a280788163063c59883b10e3a338c25085690076072419e88bd1182117c33182c1067620bc3c3848b0f3e02cc57c840d0a020a3c1078b2b01a2025405180b10bde0fcc21386430c9202941768b25165e11640b883990ba50bc6051820f051e07ec1768bc1217d0b1e1f3834d028702940a1425d8ae24c2a0f1c29303c5093e1a08bfc84831c042a142338a0a019a106c3a304b907ee052840a83bf0e4417841c58b46019a09dc2b3058d009e159802681df151c2d0403b80760da4120813b007606245748af10c9203bc57981b58ed22a62081c233087d03be1d882c10bde1074059809506e500ee0c4813b02061da4964813b007603bc65484d30522288a081c03b027632a40ef80ef827612d4077820d0c222f740fd40ef841a00ec09d8ca9069605cc08180ef038a2c5c5a2824f0c9622cc41881b5052a17f421d863c841b00ec09d8ca9069605cc08180ef041a12d45ab420d968619341d8820d160a0a542fe850701a10e5e0f681e6870706fc1664241827632a401dc03b048206245754145870e0512120c18902760ebc17c803b070609041a58af1072e2bb21d7c03b070609040c48af315e22f7428e438380760ebc1b4c189144109060e2818915c100ee120803b031228ba120c3eb007604ec0e2824107060be43b481a70a5a062451a86b10c960da21c1c1c500760fac12083830ace12740c4864b24da28da1f5c3eb027607143b7834b07261a841f783b5222218c40b9843304062e248e743eb9ae20faa24ec18914690fae1f5803b0312128c51a43eb807604ec3b783ea86d342b49d090a88483062451240fb86d205ca01dc03b01f609041c1813b05f20c44676818916964d8c5a4403b807603ec09d81c5069635c40b9817102560454023829d007d03ee120803b027607141d784bd03120d2c26180fb115612748628abf097e2d2a261c34b0a5a1474455849d218a0e7425fc7690dce4b248b18711052a0f6225ec189169214b45a742418276071412084bd05f206241c5856b26c62c5a25ec1c50076062425f4241838a0ebc25e403b807604ec0e2858906960a7413d81cd02560454020804701b60754103403b827600ec1d7865b048219343b490a8848306242b484a10482163c3068b5680770ebc09d84c309a2062459e834b02e603ac01d8b3e89a306245a144a389460b32261c1c503122c3225ec189162912d63b48fb4893b0d2c1fec173171205c41fcc0e302790ebe188813a872f273c01d437384fe034212ec3b1075a2eaa09dc189027509460b881a581c6045209dcba50276063c1cb8b2715ca17a457c845f0ad202cc0d2825d165e22ac38d8241106e202c24682f70a0219844038250834b04ec0c78b2715ca17a457c80bb01720e5c25081c5161215a41a68373018e0944594852d03490e5e59380b316620ec4160426b876213b2119c11904f507d631283ca82772e940c7858908ee06241358233031e06242c4847719c607d412e88b3106219342c5813a83eb0e5c11981f5075e0b3436187610f390ebe299837304a10e5e2c48477031e06246718397166108ce0c781890b1211dc6718233094215a42c7886b105e193431e809507cd08ce57c820b075a0a0c24e8667046602dc25e439d957e2d420fac18903ea162423b818f073a17d457c439d83ea162423b8ce3072f19341fe433d898607220fac58908ee063c0c481f504d72be42f48ce284670eb414193430bee08ca0fac18f03122cc459481c504d6162423b858d19c6193425081a50a5a09441b9825d116620c409d41a5834a163c597886906e61d840fa8250865b025419242ab85060cb2140cbad162d09ae0c781891611093e63981fb81f62ba20dac1b5160d06a61bd831b035100ee296803a83d70a1427241c5806215b42b481c5031a2a6a0e2c0311a32063c67b803119da0c442c640ed894e4e92018c189031a063c0f58a97031e06240f58cf716520d140768b2f0b1211dc01880fb050222d4166883f038a0bd41fc8b2a838b063c0c481eb01da137c0e241eb855e00c60c781890062162423b80ed165e0e2c9b18b3080630e3c159833f00620b1c9c08cfc806303b40c481fb26a233dc0e2803115d62d2c0e38b4880630acc0fd9351038a009c07681eb006108369bd937f0c4e2d0a0f5c38f055506d627c8af2806306240da820d03d600c4591420d8a5a062425a8b5704822d120fdc0ed0312077e51b8bdd09a106d657984b515c503b60ef824f072e063c0c4858907861b1407683010ec208340fd83450a8e2ca40da8ce316322cac25081250a5a163c434884904d61b4c38792670ead093e159851b0eca0cf4163919b19f9077e0c78189073a16241e18cf7165211dc598824f0a5a338c1d784a1038a163c0ef886912f22c62127c18f03120acc1278b2b0b120f0c1a28ba519c619340b88173025e0d8405c83fd8a0e0f9a1cec18906222e541ce83b5145a153c0e2425d81f62cba10ac125144d008e1498341054e075c1fe88270d56008c05c821504b9157e5fa8125179507ae07d8b2083bf0d141cb872303be07aa17ac4c10dca201c31680aa83bf0a9c413836102ee17fa0e4cabf166106fe68382f50392))))) (q (q (q (ReplayFast.packedGroup 6 0x32fc0be8ba9177e0de414782f121c1034e0138bf7094a2fac22f84990b3a025406980b304d6088a116c02717ee12942ce871d044508ae0138bf7094a085c2b28b2f0af62fc40f48bf501be2fac22f822b101a1ec43c3815d17520a3c06d809505e232fc5df40df97d612645be8cc104ae196c04e8e2105f642241b78835099a037a0f4c02717ee12942ce81e9044506ce24d81b284471d9c5fd4217804e2fdc25291e917ea165c2c18bfb03d3198c9738217118503d60138bf70af64cf4211929118a603d414c824c81eb2cbc5f58b7d04ae0274796409b804e2fdc2c9857b17e22fac1fa90568103095c32d905080bb2b2438e8bf117c220cc40989c301ea124c5f5856f07ea0c9422f8663261a122c17b86470c8a01742088081165e026c0f487a081eb2f845f8853917d62cbc1fa849f01ea411c3be8f5e842f1eec27f82170446046486f855e8447009c5fb84a5087e344c5d480b32749085e5648185165d06a63b381a903eb0ef47a341a989c24e620cbc1b7072a43c4117926883230d6494c4189896614bc15f41238182009c5d380b705ce2fdc5de81bb17d1040e2bc871b03110306013810305ce08b405ec02702060ad401380c1020605140068191077a061c01383a3169a2c7c18d82a3017a11dc107818f1156048a0c7c125031d02f609282a306360a1c32580bd032e082440a818f8f661fe40c74191804e040c06083a30702061c5a68b1f160602dc18d881b050a08ca060c1450182009c081818716060f345a04145804e040c173822d0206009c0c38b55171622f486481238fa22d02081c075269615ec0f7810280eb01d40c8857d0eda16742cc8493094a154409181a5030e06a45a88b3b168a2d2c207864d0ade14bc6fd8144835306a48738b3e8353439c59982c11679064603a818703ea06a45a79273092606420facb1716ae192c143837d07462d143e883cd093215d44598b0721c6222c18d869d03ea2c8a0c8cb8b117a43241d282230632198c143837d0c9649cc0c887310936189435782cd0e2609040b841a9850e0a040d4821721ce2d0c58e92730bf611d210bc24921ce2bf20d2c6a5226e2e240b54075830e01d20bdc57924d9048e3618e9f0f15040e0e681a504f501d603a8aed167e2d441ce833b117a2c04864828f0fa22d3c2be8123069a076a03ac1030afa1db42ce8493094a0ab403a8af3168a2cec1cc84e72232085c5a586430ade14bc1fa8dd9028901d63b6859d094a08fc03a8ae915ce05ec5c540758eda167425284930afa0e6409183c9223216ec3218b8b0cc623043c3888b0d26189403a8b1d02f22c6a156cb17161a2c2c55f817b8cc605ea081c28102060c241808ae9168a08fc1568b1c86132bc45ab823f055a2c82180c5750fa2192445588b3218a20c45c58af3051e0bec0e6827b055a025421480e30bfa0342081c301168a2bf49bf88c30f76040a180c30116ae0cec5824301879a0f44583428187462c5458687d11156431414042fd8bfa03620c4c0f90966147445588b510161e240c48cbe83370f94212819b0cae10f4827419b8892343a061c0c3018a12ac0138a51033629fa160c40f0a5e41da14dcc730a7509a65f0852f17e1095e5be864d17d508ce3d990d6831f206c61582fe82471db4091418d804e297a0c4c5710d6211ac2368309074104ee325864916e902c60138a8c8077009c5284031951e009e0c78189004e00c467e4027827600ec239802709ee009c5168027016209a451b413b804e28a2058c0b10b120f0c01384ac81631da454c80b10ed2420401d8cfc816302c41a4851a8163063414d80311416095c0188463034e0a6c09d8391143a08cc27e86490e3628341c38c73115622cc3b4888b234602c4507429b980e095a146c3b70ed22ffa12bc03b0312095a03ac33900ea1c52130c8ab0741095e2718a92834b10a40d242418842116a07bc63b0bb603ce07980f7165108662598414838b44dc034c06901a1051622f9335105a17e2018c219036a0624013818d0482071410c8aa3154a2a6c12b8145152a096c018425782762a4c1468cd484830c4410cc6bd004f062401341e9896e07a202cc02100b1079637d8554839302dc5d5405b8dca161c01e405986820d8417e40278432009c0e481e500b600ec02c829b06a2072419d8b56839300ec02c829b06a215a401381c900b62c140a28b06843300ec02c81df163a00ec02c802706960a6c10c82570ad60e1c130866504820fc4321929b014a028c59f82ed25c1098614d83511689095e02d8b42848319941518c2708d2097c9b5421983922bf2013c03b00b20a6c1a8802703920864120833b162d090601d805905360e441a583d706c64b2430287050ef5009e0e4803b00b2077c14d8351004d072601d847300b1016e01d832300b1009e10c8b0d163a2d14215802680b3063c0e48af900b6338c02c8b2f03cb31cc03cc079115502c63d983ad0546206c404825704c21a6202cc18f03922be467184a1016215a401d83990ec20c044628b2902ba21043c387bd10da10fc2c781190a5a142c595824100b200f20e4cce3031e02c401d845f051e016c250856903ca2cbc38d864918e622ac45988b5106e202c418883f0c7a163c04a80d10166123c24686610a02201c5954079906e057202dc03b031e2c2467184a101620d1403c8b2f00b6) (ReplayFast.packedGroup 6 0x129406d442f888a10bc7804445880210d4222842d1ddd10d622484470a8110062008ce7089610d48344463830a199c0c58af88883034c24c818b164d10ee21d816502963e3221dd02b029a3dda21bc54925650f8e34f83e28867062c0c28b26884f062c03344258c9219ca0c1c3ad016e24cc0c1441d8322061c0f44415a27a4bf400d800f02e205ac1a2811488230e8c1d68190881f198c3338baa881b198c59843a1841a060a108c55523d1024e10880a3012611942e441898966117c426818886771db463642418482254414283c88217406412083c901be042c4a8424185060a1c0c840738cc608ba02bc05700e508fe83f868d20f507ae1f2865b094e126c84d41b18362360c76341b18362110421a8fea83b7327c0ed8ff708963fe20edc435086e4012038c7671f81012612082e704d1000e001823f0ee61d9c3b68ae515e62bc45c588bd21921f445744003944208fc2068a9100e22b94574800315be0cec1e68af309ba2bc2001c23f0b3a12945738ae500920d3414981cd1d96000c8058441262a3fd2024c23f04fe07ac510834d0b3a07340ed84a515ce000c4c79315274644d40244071881a2a4411f8ae900e2160c15492ed271a1b4c5788ae10e3615d4324840f0af62bac8e582f9185e0e842498aed15c622ac45981250966212441884790a1d01c6574840d152208fc57983b108222bc43248c09239609fc24992cb00e11046579823f090a190c60491cb0d4209fc24983b525962b7a207d34b047d103611f818b15ca1dcc54c8a20846f0e249aa823685e7009c1f8429780e20a74148803a80e30bcc14e829114a60a7414b87710726468c24280710bd619642e181210afa4bb481786f709e90bce148829d052e28e43b9829d052e0a44325872b0cb602b4799855b1499017e02f8485073a193413441298252065a08bc187045503f61ca837701fa045c05282f288170bb41f7c18707490136052804c870313ac2db86890d2242ba179c35b12e909f61c090e280030bcc34f827d0db6000445187d72365009e0138c6a801b009c00642e7804e0b9a033c02700cd0fae0138c9a87cb009c40e43d1804e2aaa1e4c02716c50ebe0138bb2874b009c5a9439d804e29fa1b9c0270a790dbe013853e86d3009c5ce4361804e2c7a19ec02717910cb60138bd4864b009c5eb4323804e2fba188c02717190c260138b4c8603009c5f942fd804e303217bc027181d0bc60138ac685db009c5fb42c1804e2fa215fc02716d50ad60138bbc855b009c5e2428f804e2f1a0ccc02703310a060138aa084d7009c56c4269804e291212bc02716e109060138b8e847f009c5774233804e2cb2117c02716a908b60138b408457009c5894223804e2d1a10bc027146507a60138b028383009c5d84191804e2e9a0bcc02717f105760138c1081eb009c5da40df804e2e4206bc3430ef5034e013818500cd033e0c5805c8137083c63e90e081030a6406d405d804e2fdc02e8bf501a6026c134857b269602045fd40cd8d4a106410d86190c263e2c7c6867f1f11026e013805d17ea034c5f0840f17ee02045fd8beb019a033c0bc883b0f0a026c28840cf804e2fdc330866727322ea2066c02717ee02045fd85830da60334330866722da2ea2066c02717ee02045fd805d17ea0334259830717e10336013805d17ea2fdc0408bfb17d6034c5f0817910761e14207850d013707bc2af408181a62f8402e8bf50cc612e40bc8bea80bb034c10b809b159201743be81cc80bb009c0698bf70b0201742cc854901362b242ce8081019a033c5f08beb042e2fc41fa8b2f00b62fec33180d7051e2df412b865b013a3c9a06bcba9018a02dc79d409b804e2fdc02e859d0b02166410b8bf101a62f8429c80f5013502060138bf700ba16042cc80d317c22fac10b8bf107ea0204564853901ea415a040c02717ee16045f5805d0b3a117c2cc85490926034c5f0821717e20fd459780d71752057406f809525220c944168835106e1ec42458cbf081a2efc29180e9025e013c12b865b010210d477040df804e01745fb859d01a62f842c08beb042e2fc42cc854901ae2ea40ae849307ea2cbc2bb8191107220bc98683e70172037a0c8c1c105ed05760138bf70cc2198c0d18bfa81bf009c5fb85810c86095c0c8824d0a8a148c0dc82ec81af057441c8841105e1ef4192843f012a046429185250c3a446c068405d804e2fdc02e821717e22cbc3b38bfb01ae088c5d440d797f62fac0698be1093e117c0f48abf04d60a3c45e80b301ae20bc196405d842e2cbc5f580d30926117c06f8bfb03d2088c5d48abf04d6230c05982c700b9088e19d8bea842f009c5fb935d17d61d9c5fd821706762ea210bc02717ee1604597865f09264d743b38bfb03d22fac22f826b016606141638ac883d32fac22f857716fa095c04e936908f9079637988d481bf009c3b38bf681a72cbc06981851591034e0138bf7042e15ec5f88b2f17d6159425281e917ea126422f80df045a034c11782fb08f6190c1f982230456117423784cf014a028c84682ed03c908be01380d317ee129410b8565165e15ec5f881e917ea037c5f5882d106a20dc3d8815d197e2ea45df828f01d207ec17e4223804e034c1168bf7094a085c2b28b2f0af62fc40f48bf501be2fac22f849904561324266847b105a20d441b87b102ba)) (q (ReplayFast.packedGroup 6 0x1cd445587e5055509ae1c6838b00050976534825d14d60a6c018845f0b0629cc38e8581034e198c24c8abf04d622f446084cb0f3d0a6e2bb8a2884d7160c13590ab22020a6c998807d0f150a6e0dd8f6b0c2d09ae2c185910eda422c0dd91011ed60fb212ec0310b02069c51485730966160c539871d14d2117c16f42538af61b1a061c54b0185093e7f88ff901064012120cfef0b563faa0a9c29902a501de2118076846f108c1b9423188460dba03dc42300f5089e21e82cc844314d416641eb88620b320f2c42d0599076e22582cc832f44cc11b405f8c86017a060c341032d02f61e080bc81030f040604059814a020200dc01b00b106ee02e8a7082a30a640a8400b801606220d8c38b0441067e6a7819a825b006c096415b88e2479a074c2cd03623ee40ed403d81d218d40ad8767007a1b949ae902f22de089c2aa806d227e1c341ab83d8822f10e4166410588920e92074c03105f20f0c13382f90786041440385850dca03a403f84bb0b0e18c41a6871281d306ec04f82f9007a0ddc08288070cc2095417380e9056a0cf4160832304660a6c151849908be094c32486b101f2067c21288b1039e4b8a074c03d022e03a40c38360822f0d340dd803d022e061c1118361139e09720e1d347040d06ee17382f90815041617382f9020a102a098c5710af2088a082c10505f204c417c801e82630f3420e410585f2064401e82f9056a02dc0dd82c081ff062c13540e98636045a02dd361087d00f61a1805b007a109a02dc05b05f208cc17c805b007a0614178403da65a016c0c482f90dca00f417a84ad020a03a407f841102620fbc0c381e9079a007a098c18905da064411980b70262142c4a887b5072a0a6402790c9260212ba082c05b020900f601e858503ca201c3378457098202ac372862f0e2504263be819a807b016c01e810585f20f0a077d20f097616e201ec2f900b612b40778105021200f437281c30e0a0cac2cd805b059a06242c282f90dca18bc1279263048207ac3af8d2103ee126c2e341eb859a13fc92c849b08da0f9484b80871fa2221477e41c38e264c540cd40ef80b6129a01ec861007a0b3402d8189006208c40f5405b8b0a1b943b381ef05420b64318829f0b2a070c02d80ee853f1b943b382a105b218c414f84a885430d0c0ef429f82b61d9c372902f044e0b148758554851b14e41664279945e061c5354277946e061c5394275894a05c40b9809d08ba03c413c41338c6209d42df877301c610840368715069604ca13ac7730e2e0d2c199833f02220dac2bd829e844f16041134269870216dc23785b70d0a1a2c80942598c4201bc2c0912084a302240ab42398316061451441a187320b9c19d81a0837f17f413b41a183420b9c1cc81df037e002c128842e83bf05cc0ab806683430b9c0d0931681cb0394073819483430b9c1cc833b034106fe14c8047047212420d0c41705ce077c2528399034209642c082cd00161c240df91370d4a069407ecb8301f9098e3b682e684b30b9c20b82ea832b05ac07e408f832a119c04780d082cf059c0b1814d1d51059e7c681491e09054e02785d0829f054c0b3814e84730a64052914b0755066e0cd83f683bf4e5417341539df2054c750418985ce00c2038c071000505ee05983b880e305c408c807109ba1db41ab859d094a0b340d681df16ea2dfc5bb8b790aee1c740c4407182e204640b980e302f6160c0f78767058a4d2c03882cd0a92159402d813d17124e3402e8b7516ee2de438d818882f74de4660805d027605ec5bf4237a23e49e41394231836e0d8c16188771ed503ce09f80f2843f01ac187409d88b602720d9c1b30599085e1fa82cc83e31bb416b871503e20aea0fdc4bb1ab1077e3b68c09053a4a8a0e1c5491af106362be81c322321adc1ae854c81fb096403340c38aa61662058c185165502b60c38a34814742240b18efc813b1004166403b80620d2c1c8938103be0a6401d85cf1f62028c04e84a681470a6406d80d9014639d204ec5c11a6205c201dc2990c62129c19780da8063085c01781fb095a08c405682310062030c1ce857704d20274326803b031a0e241a583b104aa0ed414b80fd07ae02c432d835d04723c841f8821f0cc21a1c78f827503da3cba01dc34b00760e241d8871d0416071c14182d1046e02c4150826284630d2c7de80c283f707ec1d68217073a15dc01784ad055e0a341a58769031a0de41c9839107be02c4134827f0e360274327820b046e08c451d41fb805e12b41a58769052e0f7a07ec29708fd00ee01d82971a39024e252835a806b0e54392829903f60ef4107803510ce17f4139809303b203f21bfc18700b90dee205809f084a007a07ec15101f90dde1bb82b506fe08aa1bbc37b070a08ca048c09106ed03761de80ab01b910be2238066852b1dcc14a44018802111421a842f1dd911ee0c28002852b0a542cf44798c9a18aa239c1491d2d111e088815686b7111c197c0fb01b1075e0eb832f1af9075e19781d706b60a5437f820488df4034340900e882f15f4173435b86660d6a1dcca13157d0d6e1dc938106b6105a236c65b07ca409a07bc1411eb103ce07b80f3161106862018c53034100063058000844f20942cc410b844e0c8a013c775004e0314085446b8aea1092232c579013a10920b6c16d18ed11263e8822c888f) (q (ReplayFast.packedGroup 6 0x46419a81df04ce0a4c14e8299020e1a941c19179000e0062012d0df02320cd40ef826721a60a4c02d8053018a00340d686290c5e12541b6802480b743a40ef82930c5218bc032836d0156016a032d0e9001a077c9828625053a0a6413f876d0b3a030c062840f00e2124c0c686430d2e221c444888f0f6643143ee82db0206085c10683a103921c743a786d30e221abc0328353053e2f9c5f28bb909b20862081d053207e018c7714065842e0e24408820b1741006600c80650b5616b478140659de2076c83840199e1a427c0319078800308dc00680670532000408184a502e605c40718429027a006403283d282070004033810302e2077c03683f88207019c0ef80010526040c080c2990cb60a7408080c50236016c67b8081081e429483f80631e25040614c865b001a0c1c080805a80030004033409181223c0c77080391e190246048905103b64162048c18100a2427a02dc77d0261001e0038ba300b62dd2003c64d1ece2d6a000c00d05320d5c0808000800b04247788f030b563c32000c299001a0d5c32d800500021294149829d007a0efc0b8812b025e1604094857b19ee031c9ae84bb07360c3408282030562001c04885628253077c3be8129026304247788f0301063b82094c4151f6210840f382028213042482880632079042602880a720e1000614c800d06ae196c0ef858109fe0a4c8f5859d086e0c3413a877d021207dc37f87050236021c0008efd211201448254001825204c475d8eb500023c52098c227017e4142094ced5044e407a08dc2990201042608481de820b44fc37f8520820700343b6800b048a06b41fe4101815602f60c380bc813f0a6432d809f0183062c05540bd88f2000a055c29d0532028609d805c813f027c0aa81411d4d027e2398f4c80f306140c58b2880e70aac7f78ffd044e3b1a01fc2e705da01e418b4035878600bc256803503c6064415c833902320034094805b12a100d601e802f060206241768023056a00d41918103058100d601786e7078612b401e812306720c4c006818905da0eec0118495003e11942358951012a00d416780c6806b01fc05585cd0e2500be0c38023805e00c4011800300e600d4006803f01820f0a039c02f046600c4173822b014200f41178abf117a4324082403f80620b9c1d2802f04660254137822c806b00d408c802f0466062c13d8280806b0d8401a822f007e060c0f4403f86c200d4117817b005e08cc018836103160a0401f830900460b1c001403f806a08bc017823300620b9c1d2818b0502008c00184ff085602f408081e8806b00bc119803105ce0e940c58281001a008c001803d061202f401a834503d202dc0db890b007e0b341114023806201cc115809f06c2063c011802f026208bc08d8232831f00bc1e14131805e0f0c01780730456027c1b084ad0262008c0f4413180e608ac04f83610572046402d411b849207a2039c031005e08cc143821d05ce00341d2864b014200f403940a1856600bc119808103160a02039c02f0eea01cc80b910b2031027e04f81890749027e01784ad005e08cc04f831b04560c7c14083190c960a1c1be800d19ee04c439a88b30fbe222c05081e9023602ec05c84f082374e940688493012a08d2050c64b06fa33dc098829a813f192c0178233050e0e7c04f827c805f00bc14e8030805f00c40da811b06320f7c117818f03d21dbc1d2937f117a431486480a10456430c1b181d3007600bc302823d0d9604c2050c0a106c2063c0f483a7063a0f14140803b0005046e117818f03d2046c1a78189074a3354116411b836208ac0c781e9023600ec23f8330823706c4115822f01420d840c781e9050200bc08d82e7074a0e1c9bf871d074e22f445f88c30f321ff43dd82ff04be344a0d8c1b106c608bc0508361031e07a41d38189074a0cfc1ef937f117e43143fe81d300760a0408d82ff039606dc302870503fd074e1ac8363000609ac19441b18362430c11541b1836200bc17383a50502028418783608363063c0f4803b21ea000c115834707ae0e4c15b418f831e0cac117418f84b602841b082c904560a8c0e981b1116e1c6c1d48811041222ac12a8297076a1da401e83df06120c640c7432b84b6074c5ee81b084b7074c1c3826b04b608aa0e9c255052e0ed40e983a483631e9c11640a1831206c419581e903ae0282195c031001a0cac1978331856e000a197c391006200348c542b784160a0c1d2864b075a0ada0d8c3a5050200ec19880030c9600c400681d7267607a411583ad050606c41d943298c961f6c4558329113a1cc2195c89f0455046e08d8360861f0f0c38d8387030a0c3c0da822e861f0ea408d831d054600345d683b9117a22fc05980b70f321ff40f4820905fe0ed462d42f99d8e029c7f742f580c6020c760424f849e0906120809900723fda175c79d069a1c540b884210b810b7e1a68206842f2ca410b8b2685b33c4401c8ee885a33a1474380831d110aae15580bf022e3b02155cec500a23fb211bc34d00cd07860f087928453058c11441e1a27208da0a9c4d709f62154118404d83c2036200dc299072a06dc1a0801b01263414026815284eb18c413a405b80b60aaa093c665024d0b3626c84b3024a0dd41f0881a858716042bd85991ac21c1c0ef42bb844214da150c49722690a7e1c493848537) (ReplayFast.packedGroup 6 0x3ce011804301da05040c380430062000400680d70af20d34180895110be22ac45a87b30f12206c05983e7012a273c24040ed8046061c19e404380620004006834d040a072c1a8803b26a24e041bc80f30af2010c12b93630649010e0188001001a0d3410281cb06a24d44079803b00860c449ad82f6808700c4000800d069a08140e5835126a203cc9c0835d076a00ec10380ed01be0a3c1f5812510be0a8c45587b30ff2206c18180b30da60f9c02181c281e70624196815d05fa0ab4151846881db00c400081890ac222f446190c90f76217c07f82bf0212206a017c06701e600f4017834b0062000401d800d054a14ac13d80ed040e011c1cb91cf0a3e4d44221800681e700f4017803b03120f92076c00d006200042e740a9833a177c1f192f0801b03cc033800d067202a43188031000203ec0c1407980f205e417a8fea815300c4318800116e500360068615006202a41a5827b0c6201ac893812b01f603b2095c0310c6200040c140ff84ae049418840a9801a02a40ec817b01fe04f407181cc81ff00340f98170815300340f980a881bb11ac16040a98c2a0c9c893403f831200d43ba400d831e003200fc18900920a0c1d7400d801a00c40c4801f00ba0d3407f401f801a037418c8023007e0e8c00f812b050a02a201fc0230062064401f82c081bb00340188001031203740fc816f049a276c04a802307220dea0b7c00d01ba00c4000818902de01240c7805d050e1c2c1f29016831f0d24006416f801a05bc1a6834907a2062c4a8416f801a037401880010c9605bc80b8f19050e0d341a490a902c60bc20b7c70b001903762f180310312063c06e8f6b02dd037601880010312234424180dc831f0d240174183894e036a006c031000207f40068183048e075406d4183830600320c6c47705c604aa0c1c1890cb500360188001001a07f20bdc03d005d01ce12b828306d100363188fab00620004318862903aa036488d800d00e61a3c04f417980f20bd40288ec281ff062407f402f805e05e40a080230bae0b02054c57501510506011818906fe00c209dcabf02f1047e000813a822f076c7fc410981660e141518c230daa15843a588bd039609948648273075e217c1e440f982123a8a070c1fd040a011c9c940d382c6102205fc1db00a24172042c2d91e15018605f81e5022e3b6201bc3330ee60e3c36582a705ae1c5c0fb82e0805b034c0188773003a18c4175401da57a00c200ac01d14b20054534802d055e2a0a016c01d14b200545348a2d071e00c419f800b0ee62a0485d83db04fe0ed48e58a4d09264dfc33288bd00c243243128a48803b00c40168a81003a4bb46548393150629ec01b8a6306ae069c08f806727120ed42158a4c806f00b4540861b003900b60a08067003a00b454180310ee64b2496b8a2d0af229040e38296805b0e1c38d80310b0607bc01e8a63034e28b415183a9024a15e40c38a69076e0aa49c4905f0da60e4453d8a4100be1ac425980f90e6e22ac45888b50ff22124070880910161fdc3c483030a26021410582cb197e00dc0164141830a28b209dc04501b502de05b8a23030e292a095c187032104a67fd80991fe9046e00081be8213052c76941059fde0fec7fb406581b62e040cd400d801a0192080c1011fc2058c75f410182c2059476340f3830a008a066c00101b502c67fa8ffb0106402a055c0b101550306769901d014e408a058c0b11dca020c77a40b180c6014482040aba0aa41d40538f06813f027c8238edb00c640da04fc09f00a2029c833409f9dd6020c77c406580ca412a03cc2f91fed01c62c9846080cb106c8354025890e07d442b400d801a0d540f58ee0801b40f41138ef0800300340128001053a016e0c580b0801b000409f829d0532003402d807100ca164c32d811b0882028a032c00d0b02165c038803d00c901d6219864d08f5016e006805b00ea15f4006859d00020a7400684a5013e0a3403c409f8532196c08d90a880eb40bc006407186ae003202dd35d0019009614c805b0016196c000811d09fe003401284a500e2062c0b180ab1d4e04fc2388a110a5201b41ee91d501ce01d40cd863f05ca197499e4075889e213a038c4ff00b6000408e80250532002c32d800100e201d40608f8a80eb04fc508806d23aa055a038c00d094a14a2012c05b0002047427f813f001a088403a8025013a01c409b8a11054e07dc2ce81570e0a1bfc8ea8d21043d009602d8025001601962498001053a0a6413f80cf0866019413588a880eb002c06640719efe3e140f58ea280cb00040c58070804b016c27f8001027e00340f78137004a002c08e829d0532196c03280ab058a061404f82170efa3dea02dc00109fe016c0c5829301e6000414e829904fe01d2079c001027e00340f78025026e044404f4075830a000c57c82bd166101c6000829d030a103202dc00d0eda01c43c5824500b501c603280710e8e0a4c14e800101e604fc08880750a62103c0628f6280eb000414e807880e300342be934b00ca000414e8185166101960c5800080b7003414c81ad0cb50096183800c800f0e0c8bc801880030004003800d00ce0cd413a90df265a099c14986a500160402003c00d000207bc0338001000e00341338074800f0cd400382750019001e19a81df04ce437c01280070efa1a941c14007a1be)))) (q (q (ReplayFast.packedGroup 6 0x5e00b80450082035c01a800701e6000403c81310d061c1407980070156000403c870b03be00ec13186ff01ca032c02b80c522060954665804900ce09ec02c814301790166024806701d6025400084c5027a33dc03580e1028a087402e82890e5a1fcc3df819909021eac86292e70c922fb202bc1e90206020c05340498866192406740418092019c0228017000e03cc0008091003600c402086a5229a013e3418166808303cc00380312422039403380010976145c0ca8041022600bc0ca82d50401012607981c8806f00dc04c85ad1dd10116079800901ad005e07980010042005c32180f300420dc41b380070196000406b8035009200c49088273018a013c1778044809f0004065836706e203cc908827300760544036827b013d012606b80f3004205d40bb800700021c2c38281df09e601043e580af036e0742022c0d5039600c2010c07101ad001e97280f325220004027925b0b6605a42d880450092001c34680f325ca0004027929124b616cc0b4802b00ce032c02b8eef1e02312c6268159029a3a5475284ef01c603fc0398137026a008416b812c80af058c7178f4320de38c40aa8f6109de122407c91012141013e92d85b302d216c47a98fab252244d41fd80ff025612ec038835f06e2092c177404981f601246ca8d931d924014031804f1ff1012607d83f3009230d47638c330b563b0c027d13507f601b407f8515241d012607d81db0b5a363c6c881051fee03fc28a82a0805703cc0e3402186ea016a00dc0491fe240140288ec8801303b410d801b03be3a6c004819b00c21bfc20c92fd0321002600484a88037002438584a9013a066c0cf8c52801303b4321800900b2023c0b580d30036008438581c708e2001a010c0ed1cce01643218001002e01cc01f807101a6008400d84c509620464004808f02d6037c60584930cb600ec0ef84e9011600c4312802b03da11540db811b00ae0432015c0310c4a077c08c800103fa01ac02780d10b4e00ac69c85fd00af020402e840f02da070c1218b268057041c238401b80b2190c000801700e600fc03880d300420024076808f02d6037c605865b043a075c28c8c5301d200c42f1870b0e0a19540ef80ab0c66029409f812f0286006c0688115075600ac0dc825500ae03040f480e700a2410c80d8fa50c0602a2073c2d11db23b3c75783c7039d030603180831dce3ab476686090151015e06083c705121fbc3fa9143062a4bc47d680571d6502960ef8001021e10bc05281bd0b490086039802101ce4e9c03840d3801203b402c808f02d601cc3218001002e399c01f807101ca0694262819501a613a42f1803081a7065498180310dfe00ec018870b02e2019c06982bb00b5069600480ed00b2023c0b586430002005c0eb852718a61bfc018416b8c86000400b821b083244d401f81d7001e01b428a80fd02e205ac1a281a4813f019c231816680b303b4000821b0c82027c02c81b2813f047c8bc405981da196c2f18059080e018604f8061013e079c76e83551dd9077600081dd01b1067e09083fb033d02860c580a083d708e419040a7814e3c120f4d0730206014477941e7813e07ac113903883cb08fc343868320f1078e01d871483b3126400a41d781fe03ec0fd41d5877209da0e9c70b01b9072e90882008393071c1a68001083d06960d2811501fe039429241c7800200c47d582de836b10a409e840501ca06d200cc01909b61a34341907b00c63c3a05ec0bd0141070e57c847502d90706002868d20fa00de851808320b9003601b800c80e301c40064025804a00320dfc2c3001906d6129800c8037006c00641b184b20032099c133001906b632e800c8187030c00641ab9f2600320d4c1ad0019068e14a800c8127024c006419d901e00320c8c2110019063e112800c831b4cc40064189860e00320c1c437001905ee0d4800c82f34e64006416fa2de00320aec1a3001905060f7800c827709b4006412ba6ba0032093cfc10019048e26e800c824347ac006410ba3960032084c7b7001903fe2c0800c81f715ec00640f98b06003207ac76b001903ce252800c81db1db400640df8ece003206ec59d0019035e2cc800c818f165c006408f8b260032039c591001901a62be800c809301247f781811d8d01260ed80391d81010e09081a1043500fe31c808e80771dcc0064035a6960032018c459070500be01780d301f100be0b2802781a6362a011c619003f44d40008068801b008c0c2800d006200040c4802f00ce0ce400f803f006a0c1401d83cb004d00ee0a08023001a00c401d8081027622f48648a48807700c4006800101ad007e19c8023001a00c4000818903ae0d4401d801f02ba03d406f82e30356081a00fc0310076075c0c480430092007c15e83ae808715e40188001217a0de401d835103ae010c1e4864b05e5010e0e38cd5279900be0178067004600340188001069a081410381cb0356010c063835100760374076807301e60a0c06f842b062103ce1e4935b01e903b606e80ed03820f241b480f508d20d4c3a840ed85c6095c06f8127062103760c4832d02ba0bf400f8127075d031e021803100020d3400682070356048c06b8141031a008a021c023008603b40a0803101e6020415a830101ba00c4000800d069a08140ec83e7016602e440d80c702161ed206ec09501b9) (ReplayFast.packedGroup 6 0x8409b8007069210ea004c001000600ec00380ff004a00841998623002610ec0ad8156800f04ec001800705220672003c00101fe03e49228003027600ec8409101000e00b402f807d002e021a003c00101fe069a001c001000e097400180ff034e03e405b81d5030e0022001c00101f209dc00080ff000e069c07c825d030e000c0ea80098232437c10a40038002001c0bf80b301fe09745c588bd2192061c0d380090006439c00a400980020a2c10781af144e064c5128cf7001606dc85f827907d202b2003c0670002062c12e4005823a0062000c01f00ce00140b781ab0002007c00284410082002405a80a28003007c0028001000e019c06e870b020200440b380270d12053a013c01f00ce004401340078356000400280db000e007c03380290242066c3c8844100823eec20940298002001406c809d24f216c42dd82690052001400080648023001400080d904a2036a004c011001200d40194009800a002201ac0051df205947684011800a0044004c0090139004600f806702c2001401a8f73000a000406c80db0112004201ac1490067007c033402f8032052c07b40258042019a00cceab032a00bc7c880191f0e00947c18f8f00663db40b18146806700bc7c880191f0e009401880f11f2e3e0c7c78891005e3e4400c8f87004a00c499e84c71f1e00cc43f913902c608c2019c019001e3e1a017c0191f0e00142548eab1f1e058c00c8f8708a23e0c00280331f2e1bec7cc8527005e069a019c0191f0e114c7be81531f1d009675580351d56189422680331f1e3e6430e8163006e13fc0129120806f078403d403583b63e3a019c4511f2211347be8eab1f1e1b4c01982291ee100ce88f81b10aaa035a012cf911efa1754019806f004a3dc2017c5090a063e3a009c66103d604240338663002500ae19f81f0805319540c68658804b180402a892123a201da00fc34d003d008e0928a60803b001c00e4021869605c40b9801f021604cc254401f8002024c003401b8bba28a200cc49301b9005e51b86d5144d004e0c28a36802305540b08f54801f00142544007801e001408f80cd0022001c900809c802303ec948400f800a000400780dd0306018406c80cd03ba03fc37f870b0a4a02240ef400f800a066a004c00503a5001e0028001018e03fc0264005800e03cc00080d1002e003c002807907aa002401a4005800a001c0798001003e071406485bb0aba0082007c01701e6000400785b10bce17b400f8018801f005c000800501e64c0c2038011001e004c02593a7018615643828019803200bc26d4013800e00040798407001e025c98180050042077c0ca8013067206d2009c0f3260600140038001080e003c04b8013004204d40ca4017800a03cc00d80230c5e07340ef801725d1008e01180070002034407980250046001c00080d101e6215c01883ab080d006e01180f3003600a442b9303006100a6011801b000e000406880f3004b09c41008fab0061006e01180070002034400280f3260a18bc01c8189035206ac09880c5017202ec024805300cd001600380f300020094201801b000a09ec1a681cd0046038c06883d50052037c0fe80c5008e17f2014d19704e20504062400580ce03cc00d80250072001c00281111706057c0058f9b01e6006c0128039080604c40d580a0800b006c01180f3000a009420181df0e160f5200dc01b0086007c0798009004a100c1ea401b800a006c0798025080600d407980250806000403c401b800e000497b80d0800b03cc01284030002006c0028037005603cc01284030002008c26d80910d06416c0288f0e800b00dc07980250806000400281c7049e019c0e08029007e010602481a100e900fe07a81a3018900de021801f01e600942018009006d00ae0798025080600040158009008600e400f81290d0e010201ccf6b034201f2015c0f30056024434680f30002008c120402b81e60004015867f0d1a3fcc01c84da805703cc048402580020094880802b0c5e00fc2d880f3008a42cc629801f006d01160008025220200ac317803f0b6203cc0228687202e314c00f8128808b00040129101005618bc01f85b101e642e4629801f0083418c04c9082807f00fc33f868d203100fe85a8683202100ae01291010b6203cc0008009003e00fc317802989b6001412786830d1a0794041905a804b16cc2d880f90056037c012875d06b201040348028808300ac06f8007000203e43ae836506b2320c02280f30c5e196c02040458b6203cc000911b042644d2020c03f038202c201fcfb9003203a2015c023005618bc018402b81f2001c07980011f721df42028011001e437404b8f9b007e01c4012802b05d2065201fc0f3080a004c2da803d0989008e00380f3004500be0178063022d00be76185ab1d91007e00380f3003d008607f80fb0976008200bc4032606101c0ca81df037e0cdc09c400781e6001c00b80ff00e600bc6a783d4805f005c039802e802f005c04780fb000e03cc01f83d5227a4bf420a80fc807f023c017c00701e6021405f90a30302415a00bc02f002d00de01b907d208a060477b402fa672000401f800701e600bc03c803582621a0c02b402f818605a42dd9339000200fc046800701e6012c20c806d04761bfc048801b009e0724033401781e6010406b870b002e4bf40b8802f00cd)) (q (ReplayFast.packedGroup 3 0x1e0028001002a002c51e864d1452001c2bb82fb1062048c45986068017000c005800d80d203b406b400b800200540c38a350e361f442ba88b5001600f40d38189273e28ba005c001002a061c51a87d1115643145c58a36801301fc0bc40078002006c00a40058692000c01d81270076307c00381e3000a0c2c00e84210aad001601280090076001c0f18717000a00840888b8305ba0f3c8e78202800f18c400e40058042019c001803b000a1bb40f1911101de008401d80050056111a002c001000e009401d8005034d002601d802e800f00940ab802108e2056c006917a800700040018021002603fc00180250012) (q (ReplayFast.packedGroup 2 0x3d9a003c00100060054002800b037619245148007007a069c06f83bd02ba05ec107862f00120254008809b032e0e5452a801314d6063c00783ff0061004e38d857705a60982008c28b000d0026000803d034e0014005801508be07641c686490e3615dc17d930f106a12c425987b114d605f400480eb0359) (ReplayFast.packedGroup 1 0x50016000c0dd8001001628a400080070bae0052001c0030019001e000800b000a29cc0918001000a002c0038a4b007a069c0a080150046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34817 : (runProg 6 (evenMask 217) (s34817,get4 s34817 0) p34817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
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
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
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
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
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
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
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
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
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
  have Z6611 := (m.poolC false [39, 53] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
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
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h39 h56 h64 h68 h78 h79 h80 h84 h102 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s34817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3581,Z7662,(R u1 Z3 1)⟩,⟨(R u84 (R Z1038 u68 68) 84),Z4707,(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨Z1753,Z5768,Z1753,Z1753⟩,⟨(R u49 Z2579 49),Z6580,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3799,Z7789,(R u1 Z195 1)⟩,⟨Z1203,(R (R Z4874 u8 8) u102 102),Z1203,Z1203⟩,⟨(R u39 Z1983 39),Z6080,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2843 56),(R Z6710 u64 64),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z488,Z4079,Z488,Z488⟩,⟨Z1383,(R Z5109 u78 78),Z1383,Z1383⟩,⟨Z2191,Z6258,Z2191,Z2191⟩,⟨(R u124 Z3085 124),(R (R Z6863 u68 68) u108 108),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u16 (R u15 Z732 15) 16),Z4415,(R u16 (R u15 Z732 15) 16),(R u16 (R u15 Z732 15) 16)⟩,⟨(R u29 Z1504 29),(R Z5464 u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),Z6452,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3325,Z7368,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R Z7696 u64 64),(R u65 Z28 65)⟩,⟨Z1101,(R (R Z4753 u8 8) u78 78),Z1101,Z1101⟩,⟨(R Z1817 u103 103),(R Z5960 u68 68),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),Z6611,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3856,(R Z7819 u108 108),(R Z270 u8 8)⟩,⟨Z1254,(R Z4916 u78 78),Z1254,Z1254⟩,⟨(R u56 Z2044 56),Z6122,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2916,(R Z6771 u68 68),Z2916,Z2916⟩⟩,⟨⟨(R u15 Z524 15),(R Z4136 u78 78),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1434 u20 20),(R Z5136 u78 78),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R Z2236 u108 108),Z6350,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6977,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4474,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1555 29),Z5532,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2490 49),Z6484,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3410,Z7514,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3688,Z7738,(R u65 Z66 65)⟩,⟨Z1133,(R (R Z4804 u8 8) u102 102),Z1133,Z1133⟩,⟨Z1833,(R Z5996 u68 68),Z1833,Z1833⟩,⟨Z2731,(R Z6648 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R Z349 u103 103),Z3884,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1322,(R Z5003 u102 102),Z1322,Z1322⟩,⟨(R u109 Z2121 109),Z6178,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2983 124),(R Z6819 u68 68),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4170 u78 78),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u84 Z1453 84),(R (R Z5160 u78 78) u102 102),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2299 45),Z6386,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3207,Z7148,Z3207,Z3207⟩⟩,⟨⟨(R u84 Z925 84),Z4536,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1606,(R Z5608 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2514 113),Z6516,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,Z7559,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3738,Z7761,(R u1 Z103 1)⟩,⟨Z1164,(R Z4838 u8 8),Z1164,Z1164⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6027 u64 64) u68 68),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2787,Z6678,Z2787,Z2787⟩⟩,⟨⟨(R Z429 u13 13),(R (R Z4014 u8 8) u102 102),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1355,(R Z5089 u78 78),Z1355,Z1355⟩,⟨Z2158,Z6214,Z2158,Z2158⟩,⟨(R u124 Z3029 124),(R Z6843 u68 68),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u16 Z582 16),Z4346,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1488 93),Z5425,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),(R Z6422 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3291 124),(R Z7272 u108 108),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u84 Z972 84),(R Z4595 u102 102),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1658 u80 80),Z5715,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2532 49),Z6550,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3533,(R Z7636 u108 108),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3589,(R Z7669 u108 108),(R u1 Z11 1)⟩,⟨Z1042,(R Z4736 u8 8),Z1042,Z1042⟩,⟨Z1762,Z5782,Z1762,Z1762⟩,⟨(R u49 Z2589 49),Z6588,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R Z7798 u108 108),(R u65 Z221 65)⟩,⟨(R (R Z1222 u8 8) u20 20),(R Z4892 u8 8),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u39 Z1996 39),Z6088,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u56 Z2850 56),(R (R Z6724 u68 68) u108 108),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z501,Z4098,Z501,Z501⟩,⟨Z1396,(R Z5116 u78 78),Z1396,Z1396⟩,⟨Z2209,(R Z6268 u108 108),Z2209,Z2209⟩,⟨(R u124 Z3093 124),(R (R Z6867 u68 68) u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z4422,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u29 Z1508 29),(R Z5476 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2435,Z6460,Z2435,Z2435⟩,⟨Z3337,(R Z7377 u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3649,(R Z7711 u64 64),(R u65 Z34 65)⟩,⟨Z1108,(R (R Z4757 u8 8) u78 78),Z1108,Z1108⟩,⟨Z1821,(R Z5968 u68 68),Z1821,Z1821⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6618,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3868,(R (R Z7826 u64 64) u108 108),(R (R Z295 u78 78) u102 102)⟩,⟨(R u93 Z1286 93),(R Z4957 u102 102),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),Z6134,(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u113 Z2933 113),(R Z6775 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z541,(R Z4146 u78 78),Z541,Z541⟩,⟨Z1440,(R Z5141 u78 78),Z1440,Z1440⟩,⟨(R Z2240 u108 108),Z6359,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7009 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4495,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5540,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2496 49),(R Z6492 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3430,(R Z7530 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,Z7742,(R u65 Z70 65)⟩,⟨Z1142,(R Z4814 u8 8),Z1142,Z1142⟩,⟨Z1837,(R (R Z6004 u68 68) u108 108),Z1837,Z1837⟩,⟨(R u56 Z2748 56),Z6654,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z382,(R Z3974 u8 8),Z382,Z382⟩,⟨Z1330,Z5010,Z1330,Z1330⟩,⟨Z2138,Z6188,Z2138,Z2138⟩,⟨(R u124 Z2987 124),(R Z6823 u68 68),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4183 u78 78),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z5176 u78 78),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u109 Z2314 109),Z6396,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7169 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z934,Z4550,Z934,Z934⟩,⟨(R Z1628 u64 64),Z5658,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2518 113),Z6528,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3495,Z7573,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,Z7770,(R u65 Z127 65)⟩,⟨Z1172,(R (R Z4850 u8 8) u102 102),Z1172,Z1172⟩,⟨Z1928,Z6036,Z1928,Z1928⟩,⟨(R u39 Z2801 39),Z6684,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z455,(R Z4031 u8 8),Z455,Z455⟩,⟨Z1359,(R (R Z5093 u78 78) u102 102),Z1359,Z1359⟩,⟨Z2171,Z6226,Z2171,Z2171⟩,⟨(R u124 Z3033 124),(R (R Z6847 u64 64) u68 68),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z594,Z4362,Z594,Z594⟩,⟨(R u93 Z1492 93),Z5436,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z6430,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u124 Z3297 124),(R Z7291 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u84 Z1016 84),(R Z4615 u102 102),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5720 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2552 113),Z6558,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3540,(R Z7642 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,(R Z7677 u64 64),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),(R Z4740 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1771 39),Z5868,(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u113 Z2603 113),Z6596,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3837,Z7803,(R u65 Z239 65)⟩,⟨(R u84 Z1232 84),(R Z4906 u78 78),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R u39 Z2003 39) u47 47),(R Z6098 u64 64),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u56 Z2859 56),(R Z6753 u68 68),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R Z508 u78 78),Z4115,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1409,(R Z5121 u78 78),Z1409,Z1409⟩,⟨(R Z2214 u47 47),Z6276,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R (R Z6873 u64 64) u68 68),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R u16 Z789 16),Z4442,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1528 93),Z5502,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2469,(R Z6468 u108 108),Z2469,Z2469⟩,⟨Z3353,(R Z7387 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3675,(R Z7726 u64 64),(R u1 Z38 1)⟩,⟨Z1116,(R (R Z4762 u8 8) u78 78),Z1116,Z1116⟩,⟨Z1825,(R Z5980 u68 68),Z1825,Z1825⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z6632 u108 108),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3876,Z7835,(R (R Z299 u78 78) u102 102)⟩,⟨Z1304,Z4968,Z1304,Z1304⟩,⟨Z2083,Z6146,Z2083,Z2083⟩,⟨Z2965,(R Z6798 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z548,(R Z4151 u78 78),Z548,Z548⟩,⟨Z1445,(R Z5147 u78 78),Z1445,Z1445⟩,⟨Z2246,Z6366,Z2246,Z2246⟩,⟨(R Z3180 u64 64),Z7029,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z906 u20 20),Z4515,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5572,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2506 113),Z6500,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3458,(R Z7539 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3722,(R Z7749 u108 108),(R u1 Z89 1)⟩,⟨Z1146,(R Z4821 u8 8),Z1146,Z1146⟩,⟨Z1850,(R Z6012 u68 68),Z1850,Z1850⟩,⟨Z2769,Z6662,Z2769,Z2769⟩⟩,⟨⟨(R (R Z400 u68 68) u80 80),(R Z3991 u8 8),(R (R Z400 u68 68) u80 80),(R (R Z400 u68 68) u80 80)⟩,⟨Z1342,(R Z5024 u102 102),Z1342,Z1342⟩,⟨Z2145,Z6196,Z2145,Z2145⟩,⟨Z2997,(R Z6831 u68 68),Z2997,Z2997⟩⟩,⟨⟨Z574,Z4316,Z574,Z574⟩,⟨(R u29 Z1470 29),(R Z5182 u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),Z6404,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,(R Z7187 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R Z958 u20 20),Z4564,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1645,(R Z5679 u102 102),Z1645,Z1645⟩,⟨(R u49 Z2523 49),Z6536,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3501,Z7607,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3763,(R Z7777 u108 108),(R Z139 u68 68)⟩,⟨Z1193,(R Z4857 u8 8),Z1193,Z1193⟩,⟨Z1937,Z6052,Z1937,Z1937⟩,⟨Z2831,Z6694,Z2831,Z2831⟩⟩,⟨⟨Z469,(R Z4047 u8 8),Z469,Z469⟩,⟨Z1368,(R Z5100 u78 78),Z1368,Z1368⟩,⟨Z2182,Z6238,Z2182,Z2182⟩,⟨Z3038,(R Z6851 u68 68),Z3038,Z3038⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4374,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1496 93),Z5449,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),Z6438,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3306,(R Z7331 u64 64),Z3306,Z3306⟩⟩,⟨⟨(R u84 Z1022 84),Z4667,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5736,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2556 113),(R Z6566 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3547,Z7646,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,(R Z7684 u64 64),(R u65 Z24 65)⟩,⟨(R u93 Z1088 93),(R Z4745 u8 8),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1812 u103 103),Z5939,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2613 113),(R Z6604 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z256,Z3850,Z7810,Z256⟩,⟨(R u84 Z1239 84),(R Z4911 u78 78),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6106,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z6763 u64 64) u68 68),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z512,(R Z4131 u78 78),Z512,Z512⟩,⟨Z1413,(R Z5127 u78 78),Z1413,Z1413⟩,⟨Z2231,Z6286,Z2231,Z2231⟩,⟨Z3105,(R (R Z6877 u64 64) u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4462,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u93 Z1535 93),(R Z5523 u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6476,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3366,(R Z7397 u64 64),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3682,(R Z7734 u108 108),(R u1 Z42 1)⟩,⟨Z1120,(R Z4799 u8 8),Z1120,Z1120⟩,⟨Z1829,(R Z5988 u68 68),Z1829,Z1829⟩,⟨(R u113 Z2713 113),(R Z6640 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z329,Z3880,(R Z7845 u64 64),Z329⟩,⟨Z1315,Z4981,Z1315,Z1315⟩,⟨(R u45 Z2095 45),Z6156,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z2975 124),(R Z6809 u68 68),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z562,(R Z4162 u78 78),Z562,Z562⟩,⟨(R u124 Z1449 124),(R Z5155 u78 78),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2257,Z6378,Z2257,Z2257⟩,⟨Z3195,(R Z7127 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u84 Z921 84),Z4530,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1590 93),(R Z5599 u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),Z6510,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3464,Z7543,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3732,Z7754,(R u1 Z99 1)⟩,⟨Z1154,(R (R Z4829 u8 8) u102 102),Z1154,Z1154⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z6020 u68 68),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6670 u64 64),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z404 u68 68) u80 80),(R Z4002 u8 8),(R (R Z404 u68 68) u80 80),(R (R Z404 u68 68) u80 80)⟩,⟨Z1349,Z5049,Z1349,Z1349⟩,⟨Z2151,(R Z6206 u108 108),Z2151,Z2151⟩,⟨(R Z3021 u60 60),(R Z6839 u68 68),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u16 Z578 16),Z4328,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1484 93),Z5419,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z6414,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3259,(R Z7247 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u84 Z968 84),Z4583,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1654,(R Z5708 u102 102),Z1654,Z1654⟩,⟨(R u49 Z2528 49),(R Z6543 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3517,Z7625,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3774,Z7782,(R Z165 u20 20)⟩,⟨Z1198,(R Z4867 u8 8),Z1198,Z1198⟩,⟨Z1945,Z6066,Z1945,Z1945⟩,⟨(R (R Z2837 u103 103) u120 120),Z6702,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z478,Z4066,Z478,Z478⟩,⟨Z1375,(R Z5104 u78 78),Z1375,Z1375⟩,⟨(R Z2186 u108 108),Z6248,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3079 124),(R (R Z6856 u68 68) u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4388 u102 102),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1500,Z5458,Z1500,Z1500⟩,⟨(R u45 Z2339 45),(R Z6446 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3318,(R Z7352 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u84 Z1030 84),Z4691,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1735,Z5746,Z1735,Z1735⟩,⟨Z2575,(R Z6574 u108 108),Z2575,Z2575⟩,⟨Z3572,Z7654,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3582,Z7663,(R u1 Z5 1)⟩,⟨(R u84 (R Z1039 u68 68) 84),Z4730,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨(R Z1759 u102 102),Z5777,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2586 49),Z6582,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3800,(R Z7793 u64 64),(R u1 Z206 1)⟩,⟨(R u56 Z1205 56),(R (R Z4875 u8 8) u102 102),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u39 Z1984 39),Z6082,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2844 56),(R Z6712 u64 64),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z489,Z4082,Z489,Z489⟩,⟨Z1386,(R Z5110 u78 78),Z1386,Z1386⟩,⟨Z2197,Z6260,Z2197,Z2197⟩,⟨(R u124 Z3087 124),(R (R Z6864 u68 68) u108 108),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4418,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u29 Z1505 29),Z5466,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2411 109),Z6454,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3328,(R Z7369 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R Z7698 u108 108),(R u65 Z29 65)⟩,⟨Z1102,(R (R Z4754 u8 8) u78 78),Z1102,Z1102⟩,⟨Z1818,(R Z5962 u68 68),Z1818,Z1818⟩,⟨Z2626,Z6612,Z2626,Z2626⟩⟩,⟨⟨Z276,Z3857,(R (R Z7822 u64 64) u108 108),Z276⟩,⟨(R u29 Z1255 29),(R Z4919 u78 78),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2047 56),Z6126,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u113 Z2921 113),(R (R Z6772 u68 68) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z528,(R Z4138 u78 78),Z528,Z528⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5137 u78 78),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R Z2237 u108 108),Z6352,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6991 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4476,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5533 u102 102),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2492 49),Z6486,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3413,(R Z7521 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,Z7739,(R u65 Z67 65)⟩,⟨Z1134,(R Z4807 u8 8),Z1134,Z1134⟩,⟨Z1834,(R Z5998 u68 68),Z1834,Z1834⟩,⟨Z2734,(R (R Z6650 u64 64) u108 108),Z2734,Z2734⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3885,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1323,Z5005,Z1323,Z1323⟩,⟨(R u109 Z2122 109),Z6182,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2984 124),(R Z6820 u68 68),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z567,(R Z4171 u78 78),Z567,Z567⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5163 u78 78) u102 102),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u45 Z2306 45),Z6388,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3208,(R Z7152 u108 108),Z3208,Z3208⟩⟩,⟨⟨Z926,Z4545,Z926,Z926⟩,⟨Z1617,Z5611,Z1617,Z1617⟩,⟨(R u113 Z2515 113),Z6518,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,(R Z7560 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R Z7765 u64 64),(R u1 Z104 1)⟩,⟨Z1165,(R (R Z4840 u8 8) u102 102),Z1165,Z1165⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6028 u64 64) u68 68),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6680,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4015 u8 8) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1356,(R Z5090 u78 78),Z1356,Z1356⟩,⟨Z2159,Z6218,Z2159,Z2159⟩,⟨(R u124 Z3030 124),(R Z6844 u68 68),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u16 Z583 16),Z4350,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1489 93),Z5426,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),(R Z6424 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3293,(R Z7274 u108 108),Z3293,Z3293⟩⟩,⟨⟨Z979,(R Z4602 u102 102),Z979,Z979⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5716,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2549 113),Z6552,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3534,Z7638,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3591,(R (R Z7672 u64 64) u108 108),(R u1 Z12 1)⟩,⟨(R u29 Z1044 29),(R Z4737 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1763 u102 102),(R Z5809 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2590 49),Z6590,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R Z7799 u108 108),(R u65 Z226 65)⟩,⟨(R u84 Z1228 84),(R Z4893 u8 8),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6090,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u56 Z2852 56),(R (R Z6730 u64 64) u68 68),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z505,Z4102,Z505,Z505⟩,⟨Z1406,(R Z5117 u78 78),Z1406,Z1406⟩,⟨(R Z2210 u47 47),Z6270,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3096 124),(R (R (R Z6868 u64 64) u68 68) u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z4426,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u29 Z1509 29),(R Z5479 u102 102),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u16 Z2448 16),Z6462,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3339,(R Z7378 u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3651,(R Z7714 u108 108),Z35⟩,⟨Z1111,(R (R Z4758 u8 8) u78 78),Z1111,Z1111⟩,⟨Z1822,(R Z5974 u68 68),Z1822,Z1822⟩,⟨(R u84 Z2664 84),Z6620,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z296 u102 102),Z3873,(R (R Z7829 u64 64) u108 108),(R Z296 u102 102)⟩,⟨(R u93 Z1287 93),Z4961,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z6138,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u113 Z2934 113),(R (R Z6778 u64 64) u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z542,(R Z4147 u78 78),Z542,Z542⟩,⟨Z1442,(R Z5142 u78 78),Z1442,Z1442⟩,⟨Z2241,Z6360,Z2241,Z2241⟩,⟨Z3158,(R Z7015 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z883,Z4506,Z883,Z883⟩,⟨(R u29 Z1566 29),Z5541,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2497 49),Z6494,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3451,Z7531,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,Z7743,(R u65 Z71 65)⟩,⟨Z1143,(R Z4815 u8 8),Z1143,Z1143⟩,⟨Z1838,(R Z6006 u68 68),Z1838,Z1838⟩,⟨(R u56 Z2749 56),Z6656,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z383,(R (R Z3978 u8 8) u78 78),Z383,Z383⟩,⟨Z1332,Z5011,Z1332,Z1332⟩,⟨Z2139,Z6190,Z2139,Z2139⟩,⟨(R u124 Z2988 124),(R (R Z6828 u64 64) u68 68),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u16 Z571 16),(R Z4186 u78 78),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u124 Z1458 124),(R Z5177 u78 78),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2315 109),(R Z6398 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7181 u108 108),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z936,Z4551,Z936,Z936⟩,⟨Z1637,Z5661,Z1637,Z1637⟩,⟨(R u113 Z2519 113),(R Z6530 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3496,(R Z7587 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,Z7771,(R u65 Z128 65)⟩,⟨Z1180,(R Z4852 u8 8),Z1180,Z1180⟩,⟨Z1931,Z6038,Z1931,Z1931⟩,⟨(R u39 Z2803 39),(R Z6688 u64 64),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z459,(R Z4042 u8 8),Z459,Z459⟩,⟨Z1360,(R Z5095 u78 78),Z1360,Z1360⟩,⟨Z2172,Z6228,Z2172,Z2172⟩,⟨(R u124 Z3034 124),(R Z6848 u68 68),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),Z4364,(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1493 93),Z5438,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),Z6432,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3300,Z7312,Z3300,Z3300⟩⟩,⟨⟨(R u84 Z1017 84),(R Z4619 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5723 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2553 113),Z6560,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3542,Z7643,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,Z7678,(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),(R Z4741 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1772 39),Z5899,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2604 113),(R Z6598 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z3843,Z7804,Z244⟩,⟨(R u84 Z1233 84),(R Z4907 u78 78),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2030,(R Z6100 u64 64),Z2030,Z2030⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z6757 u68 68) u108 108),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z509,Z4118,Z509,Z509⟩,⟨Z1410,(R Z5122 u78 78),Z1410,Z1410⟩,⟨(R Z2215 u47 47),Z6278,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6874 u68 68),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u16 Z790 16),Z4446,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1530 93),Z5508,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2475,Z6470,Z2475,Z2475⟩,⟨Z3355,Z7390,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,(R Z7729 u64 64),(R u1 Z39 1)⟩,⟨Z1117,(R (R Z4763 u8 8) u78 78),Z1117,Z1117⟩,⟨Z1826,(R Z5982 u68 68),Z1826,Z1826⟩,⟨Z2681,(R Z6634 u108 108),Z2681,Z2681⟩⟩,⟨⟨Z300,Z3877,(R Z7836 u64 64),Z300⟩,⟨Z1307,Z4974,Z1307,Z1307⟩,⟨(R u45 Z2084 45),Z6148,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2970 u60 60),(R (R Z6799 u68 68) u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4152 u78 78),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u124 Z1446 124),(R (R Z5148 u78 78) u102 102),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2247,Z6368,Z2247,Z2247⟩,⟨(R Z3181 u64 64),(R Z7030 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4518 u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1580 93),Z5579,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z6502,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3460,Z7540,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3725,(R Z7750 u108 108),(R u1 Z90 1)⟩,⟨Z1147,(R Z4824 u8 8),Z1147,Z1147⟩,⟨Z1856,(R Z6014 u68 68),Z1856,Z1856⟩,⟨Z2778,Z6664,Z2778,Z2778⟩⟩,⟨⟨(R (R Z401 u68 68) u80 80),(R Z3994 u8 8),(R (R Z401 u68 68) u80 80),(R (R Z401 u68 68) u80 80)⟩,⟨Z1344,(R Z5027 u102 102),Z1344,Z1344⟩,⟨Z2146,Z6198,Z2146,Z2146⟩,⟨Z2999,(R (R Z6832 u68 68) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z575,Z4318,Z575,Z575⟩,⟨(R u29 Z1477 29),(R Z5185 u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),Z6408,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3245,Z7207,Z3245,Z3245⟩⟩,⟨⟨(R Z959 u20 20),Z4566,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1647,Z5697,Z1647,Z1647⟩,⟨(R u49 Z2524 49),Z6538,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3503,(R Z7611 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3765,(R Z7778 u108 108),(R (R Z162 u8 8) u20 20)⟩,⟨Z1195,(R Z4858 u8 8),Z1195,Z1195⟩,⟨Z1939,Z6054,Z1939,Z1939⟩,⟨(R (R Z2834 u103 103) u120 120),Z6696,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z471,(R Z4050 u78 78),Z471,Z471⟩,⟨Z1369,(R Z5101 u78 78),Z1369,Z1369⟩,⟨(R Z2183 u108 108),Z6242,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3042,(R Z6852 u68 68),Z3042,Z3042⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4378,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u93 Z1497 93),Z5454,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),Z6440,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3309 124),Z7345,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u84 Z1024 84),Z4671,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1712,Z5738,Z1712,Z1712⟩,⟨(R u113 Z2557 113),(R Z6568 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3548,Z7648,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7688,(R u65 Z25 65)⟩,⟨Z1091,(R Z4746 u8 8),Z1091,Z1091⟩,⟨(R Z1813 u103 103),(R Z5954 u68 68),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2614 113),Z6606,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z265,Z3852,(R Z7811 u64 64),Z265⟩,⟨Z1241,(R (R Z4912 u78 78) u102 102),Z1241,Z1241⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6114,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z6766 u68 68),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4132 u78 78),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1414,(R Z5128 u78 78),Z1414,Z1414⟩,⟨Z2232,Z6288,Z2232,Z2232⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6882 u64 64) u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z830,Z4463,Z830,Z830⟩,⟨(R Z1552 u78 78),Z5526,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R Z2485 u80 80),Z6478,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3373,Z7493,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,Z7735,(R u1 Z43 1)⟩,⟨Z1121,(R Z4801 u8 8),Z1121,Z1121⟩,⟨Z1830,(R Z5990 u68 68),Z1830,Z1830⟩,⟨(R u113 Z2714 113),(R Z6642 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z332,Z3881,Z7846,Z332⟩,⟨Z1316,Z4986,Z1316,Z1316⟩,⟨(R u109 Z2110 109),Z6162,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2976 124),(R Z6813 u68 68),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4163 u78 78),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u84 Z1450 84),(R Z5156 u78 78),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2266 u60 60),Z6380,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3201,Z7133,Z3201,Z3201⟩⟩,⟨⟨(R u84 Z922 84),Z4531,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1592 93),Z5601,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2511 113),Z6512,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3465,Z7544,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,Z7755,(R u1 Z100 1)⟩,⟨Z1155,(R Z4831 u8 8),Z1155,Z1155⟩,⟨(R (R Z1869 u68 68) u108 108),(R Z6022 u68 68),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z6672 u64 64),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩⟩,⟨⟨(R (R Z405 u68 68) u80 80),(R Z4006 u8 8),(R (R Z405 u68 68) u80 80),(R (R Z405 u68 68) u80 80)⟩,⟨Z1351,Z5050,Z1351,Z1351⟩,⟨Z2152,(R Z6208 u108 108),Z2152,Z2152⟩,⟨(R Z3023 u60 60),(R Z6840 u68 68),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z579,Z4330,Z579,Z579⟩,⟨(R u93 Z1485 93),Z5420,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z6416,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3260,(R Z7250 u108 108),Z3260,Z3260⟩⟩,⟨⟨(R u84 Z969 84),Z4584,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R Z1655 u80 80),Z5710,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2529 49),(R Z6544 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3527,(R Z7626 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3793,Z7783,(R (R Z166 u8 8) u20 20)⟩,⟨Z1199,(R (R Z4869 u8 8) u102 102),Z1199,Z1199⟩,⟨Z1946,Z6070,Z1946,Z1946⟩,⟨(R (R Z2838 u103 103) u120 120),Z6704,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z482,Z4070,Z482,Z482⟩,⟨Z1377,(R Z5105 u78 78),Z1377,Z1377⟩,⟨Z2187,Z6252,Z2187,Z2187⟩,⟨(R u124 Z3080 124),(R Z6857 u68 68),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z688,Z4402,Z688,Z688⟩,⟨(R u29 Z1501 29),Z5459,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),(R Z6448 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3319,Z7357,Z3319,Z3319⟩⟩,⟨⟨(R u84 Z1033 84),Z4702,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1736,Z5752,Z1736,Z1736⟩,⟨(R u49 Z2576 49),(R Z6575 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3574,(R Z7659 u64 64),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3585,(R Z7667 u108 108),(R u1 Z8 1)⟩,⟨(R u84 (R Z1040 u68 68) 84),Z4731,(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨(R Z1760 u102 102),Z5778,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2587 49),Z6584,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3823,(R Z7795 u64 64),(R u1 Z213 1)⟩,⟨(R u56 Z1210 56),(R Z4883 u8 8),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u39 Z1987 39),Z6084,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2846 56),(R Z6721 u68 68),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z499,Z4094,Z499,Z499⟩,⟨Z1394,(R Z5113 u78 78),Z1394,Z1394⟩,⟨Z2198,Z6262,Z2198,Z2198⟩,⟨(R u124 Z3089 124),(R (R Z6865 u68 68) u108 108),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z4419,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u29 Z1506 29),Z5468,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2420 109),Z6456,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3333,(R Z7370 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,(R Z7704 u64 64),(R u65 Z30 65)⟩,⟨Z1106,(R (R Z4755 u8 8) u78 78),Z1106,Z1106⟩,⟨Z1819,(R Z5964 u68 68),Z1819,Z1819⟩,⟨Z2628,Z6614,Z2628,Z2628⟩⟩,⟨⟨Z285,Z3861,(R Z7823 u108 108),Z285⟩,⟨(R u29 Z1266 29),(R Z4920 u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2074,Z6130,Z2074,Z2074⟩,⟨(R u113 Z2927 113),(R Z6773 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4142 u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5138 u78 78),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R Z2238 u108 108),Z6354,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6994 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4478 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),Z5535,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2493 49),Z6488,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3417,Z7522,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R Z7740 u64 64),(R u65 Z68 65)⟩,⟨Z1139,(R Z4808 u8 8),Z1139,Z1139⟩,⟨Z1835,(R Z6000 u68 68),Z1835,Z1835⟩,⟨(R u56 Z2737 56),(R (R Z6651 u64 64) u108 108),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3886,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1327,Z5006,Z1327,Z1327⟩,⟨Z2133,Z6184,Z2133,Z2133⟩,⟨(R u124 Z2985 124),(R Z6821 u68 68),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z568,(R Z4172 u78 78),Z568,Z568⟩,⟨(R u124 Z1455 124),(R (R Z5164 u78 78) u102 102),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6390,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3209,(R (R Z7157 u64 64) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z927,Z4546,Z927,Z927⟩,⟨(R u16 Z1618 16),Z5645,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u113 Z2516 113),Z6520,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3491,Z7564,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3741,(R Z7767 u64 64),(R u65 Z125 65)⟩,⟨Z1167,(R Z4843 u8 8),Z1167,Z1167⟩,⟨(R u109 Z1917 109),Z6030,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2796 56),Z6682,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4023 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1357,(R Z5091 u78 78),Z1357,Z1357⟩,⟨Z2161,Z6220,Z2161,Z2161⟩,⟨(R u124 Z3031 124),(R Z6845 u68 68),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u16 Z584 16),Z4351,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1490 93),Z5433,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z6426,Z2329,Z2329⟩,⟨Z3294,(R (R Z7277 u64 64) u108 108),Z3294,Z3294⟩⟩,⟨⟨Z980,(R Z4604 u102 102),Z980,Z980⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5718 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2550 113),Z6554,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3536,Z7640,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3594,Z7673,(R u1 Z18 1)⟩,⟨Z1065,(R Z4738 u8 8),Z1065,Z1065⟩,⟨Z1765,Z5855,Z1765,Z1765⟩,⟨(R u49 Z2591 49),Z6592,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R Z7800 u108 108),(R u65 Z227 65)⟩,⟨Z1229,(R Z4896 u8 8),Z1229,Z1229⟩,⟨(R (R u39 Z1999 39) u47 47),Z6092,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u56 Z2853 56),(R (R Z6747 u64 64) u68 68),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z506 u78 78),Z4103,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1407,(R (R Z5118 u78 78) u102 102),Z1407,Z1407⟩,⟨(R Z2211 u47 47),Z6272,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z6869 u68 68),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z4430,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u29 Z1510 29),Z5494,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u16 Z2453 16),Z6464,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3351,(R Z7379 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,(R (R Z7717 u64 64) u108 108),(R u1 Z36 1)⟩,⟨Z1112,(R (R (R Z4759 u8 8) u78 78) u102 102),Z1112,Z1112⟩,⟨Z1823,(R Z5976 u68 68),Z1823,Z1823⟩,⟨(R u124 Z2668 124),(R Z6626 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3874,(R (R Z7831 u64 64) u108 108),(R (R Z297 u78 78) u102 102)⟩,⟨(R u93 Z1292 93),Z4964,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6142 u108 108),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z2942,(R Z6796 u68 68),Z2942,Z2942⟩⟩,⟨⟨Z546,(R Z4148 u78 78),Z546,Z546⟩,⟨(R u124 Z1443 124),(R Z5143 u78 78),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2243,Z6362,Z2243,Z2243⟩,⟨Z3175,(R Z7017 u108 108),Z3175,Z3175⟩⟩,⟨⟨(R Z904 u20 20),Z4510,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5546,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2499 49),Z6496,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3452,(R Z7532 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3719,(R Z7747 u64 64),(R Z87 u68 68)⟩,⟨Z1144,(R (R Z4817 u8 8) u102 102),Z1144,Z1144⟩,⟨Z1845,(R Z6008 u68 68),Z1845,Z1845⟩,⟨(R u56 Z2750 56),Z6658,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z389,(R (R Z3979 u8 8) u78 78),Z389,Z389⟩,⟨Z1333,Z5015,Z1333,Z1333⟩,⟨Z2140,Z6192,Z2140,Z2140⟩,⟨Z2989,(R Z6829 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z572 16),(R Z4187 u78 78),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z5178 u78 78),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u109 Z2316 109),(R Z6400 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7183,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z954,(R Z4553 u102 102),Z954,Z954⟩,⟨Z1641,Z5666,Z1641,Z1641⟩,⟨(R u113 Z2521 113),(R Z6532 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3498,(R Z7596 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R Z7775 u64 64),(R u65 Z129 65)⟩,⟨Z1181,(R Z4853 u8 8),Z1181,Z1181⟩,⟨Z1934,Z6046,Z1934,Z1934⟩,⟨(R u39 Z2807 39),Z6690,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z460,(R Z4043 u8 8),Z460,Z460⟩,⟨Z1362,(R Z5096 u78 78),Z1362,Z1362⟩,⟨Z2179,(R Z6230 u64 64),Z2179,Z2179⟩,⟨(R u124 Z3035 124),(R (R Z6849 u68 68) u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4366,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1494 93),Z5441,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),Z6434,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3302 124),(R Z7319 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u84 Z1019 84),Z4654,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5724 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2554 113),Z6562,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3543,Z7644,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,Z7680,(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),(R (R Z4742 u8 8) u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1789,Z5915,Z1789,Z1789⟩,⟨(R u113 Z2605 113),(R Z6600 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z3847,Z7808,Z247⟩,⟨Z1235,(R Z4908 u78 78),Z1235,Z1235⟩,⟨(R u39 Z2031 39),Z6102,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z6758 u68 68),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4119,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1411,(R Z5125 u78 78),Z1411,Z1411⟩,⟨Z2229,Z6280,Z2229,Z2229⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z6875 u68 68),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R u16 Z793 16),Z4450,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1531 93),Z5514,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2482 u108 108),Z6472,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3357,(R Z7391 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3679,(R Z7731 u64 64),(R u1 Z40 1)⟩,⟨Z1118,(R (R Z4766 u8 8) u78 78),Z1118,Z1118⟩,⟨Z1827,(R Z5984 u68 68),Z1827,Z1827⟩,⟨(R u49 Z2682 49),(R Z6636 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3878,(R Z7839 u64 64),(R u15 Z314 15)⟩,⟨Z1309,Z4977,Z1309,Z1309⟩,⟨(R u45 Z2089 45),Z6150,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2971,(R Z6801 u68 68),Z2971,Z2971⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4154 u78 78) u102 102),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u84 Z1447 84),(R Z5150 u78 78),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2251,(R Z6374 u108 108),Z2251,Z2251⟩,⟨(R Z3182 u64 64),Z7087,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z908,(R Z4519 u102 102),Z908,Z908⟩,⟨(R u93 Z1581 93),Z5580,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),(R Z6506 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3462,Z7541,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3726,(R Z7751 u108 108),(R u1 Z91 1)⟩,⟨Z1148,(R Z4827 u8 8),Z1148,Z1148⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z6016 u68 68),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R (R Z2781 u102 102) u120 120),Z6666,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩⟩,⟨⟨(R Z402 u68 68),(R Z3996 u8 8),(R Z402 u68 68),(R Z402 u68 68)⟩,⟨Z1347,(R Z5028 u102 102),Z1347,Z1347⟩,⟨Z2147,Z6202,Z2147,Z2147⟩,⟨Z3018,(R Z6834 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u16 Z576 16),Z4322,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1481 29),(R Z5186 u78 78),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2320 109),Z6410,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3246,Z7240,Z3246,Z3246⟩⟩,⟨⟨(R Z960 u20 20),Z4568,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1650,Z5700,Z1650,Z1650⟩,⟨(R u49 Z2525 49),Z6540,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3505,(R (R Z7617 u64 64) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3767,(R Z7779 u108 108),(R Z163 u8 8)⟩,⟨Z1196,(R (R Z4859 u8 8) u102 102),Z1196,Z1196⟩,⟨Z1940,Z6058,Z1940,Z1940⟩,⟨(R Z2835 u120 120),(R Z6698 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z472,(R Z4051 u78 78),Z472,Z472⟩,⟨Z1370,(R Z5102 u78 78),Z1370,Z1370⟩,⟨(R Z2184 u108 108),Z6244,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3044,(R Z6853 u68 68),Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4380,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),(R Z5455 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),Z6442,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3314 u120 120),(R Z7346 u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u84 Z1026 84),Z4686,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1723,Z5741,Z1723,Z1723⟩,⟨(R u113 Z2558 113),Z6570,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3550,(R Z7651 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R Z7690 u108 108),(R u65 Z26 65)⟩,⟨Z1095,(R Z4749 u8 8),Z1095,Z1095⟩,⟨(R Z1814 u103 103),(R Z5956 u68 68),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),Z6608,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z267,Z3854,(R Z7816 u64 64),Z267⟩,⟨(R u84 Z1244 84),(R Z4914 u78 78),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6116,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6768 u68 68),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4134 u78 78),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1416,(R (R Z5129 u78 78) u102 102),Z1416,Z1416⟩,⟨Z2233,(R Z6290 u64 64),Z2233,Z2233⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6951,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4466,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1553,Z5527,Z1553,Z1553⟩,⟨(R (R Z2486 u80 80) u108 108),Z6480,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3375,Z7501,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,Z7736,(R u1 Z44 1)⟩,⟨Z1128,(R Z4802 u8 8),Z1128,Z1128⟩,⟨Z1831,(R Z5992 u68 68),Z1831,Z1831⟩,⟨(R u113 Z2719 113),(R Z6644 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3882,(R Z7848 u64 64),(R Z347 u79 79)⟩,⟨Z1317,Z5000,Z1317,Z1317⟩,⟨(R u109 Z2115 109),(R Z6168 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2978,(R (R Z6817 u64 64) u68 68),Z2978,Z2978⟩⟩,⟨⟨(R Z564 u79 79),(R Z4166 u78 78),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1451,(R (R Z5158 u78 78) u102 102),Z1451,Z1451⟩,⟨(R Z2267 u60 60),Z6382,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3205,(R Z7136 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u84 Z923 84),Z4534,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1594 93),Z5603,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2512 113),Z6514,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3467,(R Z7545 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3735,(R Z7758 u64 64),(R u1 Z101 1)⟩,⟨Z1158,(R Z4832 u8 8),Z1158,Z1158⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z6024 u68 68),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R Z2785 u102 102),Z6674,(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4007 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1353,Z5056,Z1353,Z1353⟩,⟨Z2156,Z6210,Z2156,Z2156⟩,⟨(R u124 Z3026 124),(R (R Z6841 u68 68) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z580,(R Z4334 u102 102),Z580,Z580⟩,⟨(R u93 Z1486 93),(R Z5422 u102 102),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z6418,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3261,(R Z7264 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u84 Z970 84),Z4587,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1656 u80 80),Z5711,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2530 49),Z6546,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3528,(R Z7629 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),Z3794,(R Z7786 u64 64),(R (R Z167 u8 8) u20 20)⟩,⟨Z1200,(R (R Z4870 u8 8) u102 102),Z1200,Z1200⟩,⟨Z1948,(R Z6074 u108 108),Z1948,Z1948⟩,⟨(R Z2839 u103 103),(R Z6706 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z483,Z4074,Z483,Z483⟩,⟨Z1380,(R (R Z5106 u78 78) u102 102),Z1380,Z1380⟩,⟨(R Z2188 u108 108),Z6254,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3082 124),(R Z6858 u68 68),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z696 u13 13),Z4403,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1502 29),Z5462,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),Z6450,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3320,(R Z7361 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u84 (R Z1036 u68 68) 84),Z4703,(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨Z1737,(R Z5754 u102 102),Z1737,Z1737⟩,⟨(R u49 Z2577 49),(R Z6576 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3575,(R Z7660 u108 108),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3586,(R Z7668 u108 108),(R u1 Z9 1)⟩,⟨(R u84 (R Z1041 u68 68) 84),(R (R Z4733 u8 8) u78 78),(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨(R Z1761 u102 102),Z5781,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2588 49),Z6586,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z218 u13 13),Z3826,(R Z7797 u108 108),(R Z218 u13 13)⟩,⟨(R u56 Z1216 56),(R Z4889 u8 8),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u39 Z1989 39),Z6086,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2847 56),(R Z6722 u68 68),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z500,Z4096,Z500,Z500⟩,⟨Z1395,(R Z5114 u78 78),Z1395,Z1395⟩,⟨Z2199,(R Z6266 u108 108),Z2199,Z2199⟩,⟨(R u124 Z3091 124),(R (R Z6866 u68 68) u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z4420,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u29 Z1507 29),(R Z5474 u102 102),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6458,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3335,(R Z7376 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,Z7707,(R u65 Z31 65)⟩,⟨Z1107,(R (R Z4756 u8 8) u78 78),Z1107,Z1107⟩,⟨Z1820,(R Z5966 u68 68),Z1820,Z1820⟩,⟨(R (R Z2652 u20 20) u60 60),Z6616,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z294 u78 78),Z3866,(R Z7825 u108 108),(R Z294 u78 78)⟩,⟨(R u93 Z1281 93),Z4955,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z6132,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u113 Z2928 113),(R Z6774 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z536,(R Z4143 u78 78),Z536,Z536⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5139 u78 78) u102 102),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R Z2239 u108 108),Z6358,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6996,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4494,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),Z5537,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2494 49),(R Z6490 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3427,Z7523,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R Z7741 u108 108),(R u65 Z69 65)⟩,⟨Z1140,(R Z4811 u8 8),Z1140,Z1140⟩,⟨Z1836,(R (R Z6002 u68 68) u108 108),Z1836,Z1836⟩,⟨(R u56 Z2746 56),(R (R Z6652 u64 64) u108 108),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3967,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1328,Z5007,Z1328,Z1328⟩,⟨Z2136,Z6186,Z2136,Z2136⟩,⟨(R u124 Z2986 124),(R (R Z6822 u68 68) u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z569,(R Z4182 u78 78),Z569,Z569⟩,⟨(R u84 Z1456 84),(R Z5173 u78 78),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2313 109),Z6392,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,Z7165,Z3211,Z3211⟩⟩,⟨⟨Z928,Z4547,Z928,Z928⟩,⟨(R u16 Z1623 16),Z5646,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2517 113),Z6524,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3493,Z7567,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,(R Z7769 u108 108),(R u65 Z126 65)⟩,⟨Z1170,(R Z4849 u8 8),Z1170,Z1170⟩,⟨(R (R Z1920 u102 102) u103 103),Z6034,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6683,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4030 u8 8),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1358,(R Z5092 u78 78),Z1358,Z1358⟩,⟨Z2170,Z6222,Z2170,Z2170⟩,⟨(R u124 Z3032 124),(R Z6846 u68 68),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z585,Z4352,Z585,Z585⟩,⟨(R u93 Z1491 93),(R Z5434 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z6428,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 Z3296 124),Z7285,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z988,(R Z4614 u102 102),Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5719 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2551 113),Z6556,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3538,Z7641,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,Z7674,(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),(R Z4739 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z1770 39),Z5856,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2602 113),Z6594,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3832,(R (R Z7802 u64 64) u108 108),(R u65 Z233 65)⟩,⟨Z1230,(R Z4897 u8 8),Z1230,Z1230⟩,⟨(R (R u39 Z2001 39) u47 47),Z6094,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u56 Z2856 56),(R Z6748 u68 68),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z507 u78 78),Z4114,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1408,(R Z5120 u78 78),Z1408,Z1408⟩,⟨(R Z2212 u47 47),Z6274,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u124 Z3100 124),(R Z6870 u68 68),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z4432,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1527 93),Z5501,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6466 u108 108),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3352,(R (R Z7382 u64 64) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,Z7725,(R u1 Z37 1)⟩,⟨Z1114,(R (R Z4761 u8 8) u78 78),Z1114,Z1114⟩,⟨Z1824,(R Z5978 u68 68),Z1824,Z1824⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z6630 u108 108),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3875,Z7833,(R (R Z298 u78 78) u102 102)⟩,⟨(R u93 Z1293 93),Z4965,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z6144 u108 108),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z2946,(R Z6797 u68 68),Z2946,Z2946⟩⟩,⟨⟨Z547,(R Z4150 u78 78),Z547,Z547⟩,⟨(R u84 Z1444 84),(R Z5146 u78 78),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2244,Z6364,Z2244,Z2244⟩,⟨(R Z3179 u64 64),Z7022,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z905 u20 20),Z4511,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1568 29),Z5550,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),Z6498,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3456,(R Z7538 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3721,(R Z7748 u108 108),Z88⟩,⟨Z1145,(R Z4820 u8 8),Z1145,Z1145⟩,⟨Z1847,(R Z6010 u68 68),Z1847,Z1847⟩,⟨Z2754,Z6660,Z2754,Z2754⟩⟩,⟨⟨Z395,(R Z3990 u8 8),Z395,Z395⟩,⟨Z1335,Z5016,Z1335,Z1335⟩,⟨Z2144,Z6194,Z2144,Z2144⟩,⟨Z2990,(R Z6830 u68 68),Z2990,Z2990⟩⟩,⟨⟨Z573,Z4314,Z573,Z573⟩,⟨(R u29 Z1469 29),(R Z5181 u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),Z6402,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3237 u47 47),Z7185,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4556 u102 102),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1643,Z5671,Z1643,Z1643⟩,⟨Z2522,Z6534,Z2522,Z2522⟩,⟨Z3500,(R Z7604 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R Z7776 u108 108),(R u65 Z130 65)⟩,⟨Z1184,(R Z4854 u8 8),Z1184,Z1184⟩,⟨Z1936,Z6050,Z1936,Z1936⟩,⟨Z2828,Z6692,Z2828,Z2828⟩⟩,⟨⟨Z466,(R Z4046 u8 8),Z466,Z466⟩,⟨Z1365,(R Z5097 u78 78),Z1365,Z1365⟩,⟨Z2180,(R Z6232 u64 64),Z2180,Z2180⟩,⟨Z3037,(R Z6850 u68 68),Z3037,Z3037⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4370,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u93 Z1495 93),Z5443,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),Z6436,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 Z3303 124),Z7323,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u84 Z1020 84),Z4655,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5733,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2555 113),Z6564,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3546,(R Z7645 u108 108),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R Z7681 u64 64),(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),(R Z4744 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1800,Z5935,Z1800,Z1800⟩,⟨(R u113 Z2612 113),(R Z6602 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z255,Z3849,Z7809,Z255⟩,⟨(R u84 Z1238 84),(R Z4910 u78 78),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u39 Z2032 39),Z6104,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u56 Z2863 56),(R Z6759 u68 68),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4130 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1412,(R Z5126 u78 78),Z1412,Z1412⟩,⟨Z2230,Z6284,Z2230,Z2230⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z6876 u68 68),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R u16 Z796 16),Z4451,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1533 93),Z5522,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6474,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3359,(R Z7396 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,Z7733,(R u1 Z41 1)⟩,⟨Z1119,(R (R Z4767 u8 8) u78 78),Z1119,Z1119⟩,⟨Z1828,(R Z5986 u68 68),Z1828,Z1828⟩,⟨(R u113 Z2708 113),(R Z6638 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3879,Z7844,(R u39 (R u15 Z320 15) 39)⟩,⟨Z1311,Z4980,Z1311,Z1311⟩,⟨(R u45 Z2090 45),Z6154,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z2973 124),(R (R Z6805 u64 64) u68 68),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4155 u78 78) u102 102),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z5152 u78 78),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨Z2253,(R Z6376 u108 108),Z2253,Z2253⟩,⟨Z3183,Z7124,Z3183,Z3183⟩⟩,⟨⟨(R u84 Z920 84),Z4527,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1583 93),Z5588,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2509 113),(R Z6508 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3463,Z7542,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3729,(R (R Z7753 u64 64) u108 108),(R u1 Z92 1)⟩,⟨Z1151,(R Z4828 u8 8),Z1151,Z1151⟩,⟨(R Z1867 u68 68),(R Z6018 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2782 u120 120),Z6668,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R Z403 u80 80),(R Z3998 u8 8),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1348,Z5045,Z1348,Z1348⟩,⟨Z2150,Z6204,Z2150,Z2150⟩,⟨(R Z3020 u60 60),(R (R Z6838 u64 64) u68 68),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u16 Z577 16),Z4326,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5192 u78 78),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2321 109),Z6412,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3258,(R Z7241 u108 108),Z3258,Z3258⟩⟩,⟨⟨(R u84 Z967 84),Z4582,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1653 u80 80),Z5701,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2526 49),(R Z6542 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3506,Z7624,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3773,(R (R Z7781 u64 64) u108 108),(R (R Z164 u8 8) u20 20)⟩,⟨Z1197,(R Z4863 u8 8),Z1197,Z1197⟩,⟨Z1943,Z6062,Z1943,Z1943⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6700 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z475,Z4062,Z475,Z475⟩,⟨Z1374,(R Z5103 u78 78),Z1374,Z1374⟩,⟨(R Z2185 u108 108),Z6246,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3051,(R (R Z6855 u64 64) u68 68),Z3051,Z3051⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4384,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),Z5457,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),Z6444,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3317,Z7349,Z3317,Z3317⟩⟩,⟨⟨(R u84 Z1028 84),Z4687,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1734,Z5745,Z1734,Z1734⟩,⟨Z2574,Z6572,Z2574,Z2574⟩,⟨Z3566,(R Z7653 u108 108),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,Z7692,(R u65 Z27 65)⟩,⟨Z1096,(R Z4750 u8 8),Z1096,Z1096⟩,⟨Z1815,(R Z5958 u68 68),Z1815,Z1815⟩,⟨(R u113 Z2616 113),Z6610,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3855,(R Z7818 u108 108),(R Z268 u8 8)⟩,⟨(R Z1251 u120 120),(R Z4915 u78 78),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u56 Z2042 56),Z6118,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u49 Z2895 49),(R Z6770 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z522,(R Z4135 u78 78),Z522,Z522⟩,⟨Z1419,(R Z5133 u78 78),Z1419,Z1419⟩,⟨Z2235,(R Z6292 u64 64),Z2235,Z2235⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6954,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4471,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1554 29),Z5531,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6482,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3401,Z7504,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3686,Z7737,(R u1 Z45 1)⟩,⟨Z1132,(R Z4803 u8 8),Z1132,Z1132⟩,⟨Z1832,(R Z5994 u68 68),Z1832,Z1832⟩,⟨(R u113 Z2720 113),(R Z6646 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3883,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1321,Z5002,Z1321,Z1321⟩,⟨(R u109 Z2116 109),Z6170,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2979,(R Z6818 u68 68),Z2979,Z2979⟩⟩,⟨⟨Z565,(R Z4167 u78 78),Z565,Z565⟩,⟨(R u124 Z1452 124),(R (R Z5159 u78 78) u102 102),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R Z2268 u60 60),Z6384,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3206,Z7141,Z3206,Z3206⟩⟩,⟨⟨(R u84 Z924 84),Z4535,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1604 u79 79),Z5606,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2513 113),Z6515,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3472,(R (R Z7551 u64 64) u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3737,Z7760,(R u1 Z102 1)⟩,⟨Z1160,(R Z4833 u8 8),Z1160,Z1160⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6026 u64 64) u68 68),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2786 u102 102) u120 120),Z6676,(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4013 u8 8) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1354,(R Z5088 u78 78),Z1354,Z1354⟩,⟨Z2157,Z6212,Z2157,Z2157⟩,⟨(R u124 Z3028 124),(R Z6842 u68 68),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z581,(R Z4336 u102 102),Z581,Z581⟩,⟨(R u93 Z1487 93),Z5424,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z6420,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3263,(R Z7265 u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u84 Z971 84),Z4588,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1657 u80 80),Z5712,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2531 49),Z6548,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3531,Z7635,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z194,Z3797,Z7787,Z194⟩,⟨Z1201,(R (R Z4871 u8 8) u102 102),Z1201,Z1201⟩,⟨Z1949,Z6078,Z1949,Z1949⟩,⟨(R u56 Z2841 56),(R Z6708 u64 64),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z485,Z4078,Z485,Z485⟩,⟨Z1381,(R Z5108 u78 78),Z1381,Z1381⟩,⟨Z2189,Z6256,Z2189,Z2189⟩,⟨(R u124 Z3083 124),(R (R Z6862 u64 64) u68 68),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z4414,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u29 Z1503 29),Z5463,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2361 109),Z6451,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3324,(R Z7363 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u84 Z1037 84),Z4706,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1752,(R Z5756 u102 102),Z1752,Z1752⟩,⟨(R u49 Z2578 49),Z6578,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3578,Z7661,Z3578,Z3578⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34817 ok34817)
