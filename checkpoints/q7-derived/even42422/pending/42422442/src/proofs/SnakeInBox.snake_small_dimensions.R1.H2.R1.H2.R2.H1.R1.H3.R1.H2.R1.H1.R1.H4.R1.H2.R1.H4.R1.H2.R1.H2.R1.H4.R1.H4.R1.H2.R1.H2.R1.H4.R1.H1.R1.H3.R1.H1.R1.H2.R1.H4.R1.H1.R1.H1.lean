import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s28936 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3342663) (lf 286727) (lf 286727)) (node (lf 11068316684945203691532) (lf 112161729380396) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8117504253868195217548) (lf 7969876220142187741192) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507057823949)) (node (node (lf 4899086345) (lf 3506557) (lf 4899086345) (lf 4899086345)) (node (lf 11363716799950764785684) (lf 139652339056726) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804250415255) (lf 118757322850326) (lf 135804250415255) (lf 135804250415255)) (lf 7986913395)) (node (node (lf 1220629) (lf 786467) (lf 1220629) (lf 1220629)) (node (lf 137451705614506) (lf 1130537656418992142) (lf 137451705614506) (lf 137451705614506)) (node (lf 12986944728738600517712) (lf 13289062470) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204310192311)) (node (node (lf 8412526040113556504708) (lf 900819985864507408) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333745221) (lf 1130534361507938372) (lf 57730333745221) (lf 57730333745221)) (lf 16577781927) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907620) (lf 131953073193006) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 114362766901390) (lf 8560027917512914272268) (lf 114362766901390) (lf 114362766901390)) (lf 62129856929839)) (node (node (lf 11476787339) (lf 6442999824) (lf 11476787339) (lf 11476787339)) (node (lf 1098979476296204436) (lf 9150548940839411433544) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 6510288983) (lf 134151425392676) (lf 6510288983) (lf 6510288983)) (lf 68727597867061)) (node (node (lf 14429905047) (lf 17046683683) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 138001058545686) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 114362363281476) (lf 1990891) (lf 1990891)) (lf 136905775554793)) (node (node (lf 6715398561535624495238) (lf 1080976068271767568) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 119310502125705) (lf 1130537660848177232) (lf 119310502125705) (lf 119310502125705)) (lf 128108608430249) (lf 3408145))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 96218744414351) (lf 109963377180726) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948557) (lf 101166882078734) (lf 16174948557) (lf 16174948557)) (lf 16175194287)) (node (node (lf 13758472325) (lf 1116985074618228776) (lf 13758472325) (lf 13758472325)) (node (lf 135801968418967) (lf 1130485978969063432) (lf 135801968418967) (lf 135801968418967)) (node (lf 136354006221000) (lf 108864000622662) (lf 136354006221000) (lf 136354006221000)) (lf 1117027414004498612)) (node (node (lf 14765162636) (lf 1144026468625399884) (lf 14765162636) (lf 14765162636)) (node (lf 918844288368394372) (lf 1130533259983028262) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852564517) (lf 134154378182736) (lf 7852564517) (lf 7852564517)) (lf 2056315)) (node (node (lf 101716705222823) (lf 7379517376979811090472) (lf 101716705222823) (lf 101716705222823)) (node (lf 8560262142083443769480) (lf 16846258284) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9150666052578913616040) (lf 3162407))) (node (node (node (lf 9597689991) (lf 3277175) (lf 9597689991) (lf 9597689991)) (node (lf 131953275011240) (lf 117661166649416) (lf 131953275011240) (lf 131953275011240)) (node (lf 12544200349672228290580) (lf 12349243412) (lf 12544200349672228290580) (lf 12544200349672228290580)) (lf 1657386792527921232)) (node (node (lf 44531361898509) (lf 13087703092) (lf 44531361898509) (lf 44531361898509)) (node (lf 136351858475176) (lf 16845438984) (lf 136351858475176) (lf 136351858475176)) (node (lf 2056395) (lf 1098997068146311256) (lf 2056395) (lf 2056395)) (lf 113039213253971786519593046)) (node (node (lf 88255274378863047984037892) (lf 1144050653250650179) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044231) (lf 1441819) (lf 127008023044231) (lf 127008023044231)) (lf 7047274567) (lf 2089087)) (node (node (lf 8560118009301034123428) (lf 9371846801737359360040) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 51132727140421) (lf 91268592222216) (lf 51132727140421) (lf 51132727140421)) (lf 68727060930637) (lf 3424567)))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (node (lf 11068532865973856010252) (lf 136350985551916) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707854109071898083468) (lf 7969930263337716285448) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507057627309)) (node (node (lf 110512261111943) (lf 3441023) (lf 110512261111943) (lf 110512261111943)) (node (lf 134702591025331) (lf 17046683744) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116066455) (lf 792724804888477732) (lf 135804116066455) (lf 135804116066455)) (lf 16443662515)) (node (node (lf 12147925125) (lf 16107044899) (lf 12147925125) (lf 12147925125)) (node (lf 1564735) (lf 1130494775867523092) (lf 1564735) (lf 1564735)) (node (lf 1585320401323098192) (lf 1071971072872398928) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 9372063017957968232630)) (node (node (lf 88859811084653856798556166) (lf 13690830864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852041) (lf 13154345028) (lf 48933703852041) (lf 48933703852041)) (lf 66528037642341) (lf 3514795))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 1135002771931267118) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 936845488912203788) (lf 1712209) (lf 1712209)) (lf 69826438324271)) (node (node (lf 24740152582155) (lf 139646432993296) (lf 24740152582155) (lf 24740152582155)) (node (lf 11437512784544503578646) (lf 9298239987019668127816) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288969) (lf 972874287676063782) (lf 6510288969) (lf 6510288969)) (lf 7852564533)) (node (node (lf 5972877321) (lf 918844288233209928) (lf 5972877321) (lf 5972877321)) (node (lf 1663171) (lf 1130533258909286422) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 127556503011396) (lf 1990819) (lf 1990819)) (lf 136905775456441)) (node (node (lf 8486322024707295297670) (lf 1117024657037197328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 1130533263338471512) (lf 114912455598217) (lf 114912455598217)) (lf 136904835899593) (lf 3522833))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8781505959783715651750) (lf 131953610063926) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 712787) (lf 936849887092932622) (lf 712787) (lf 712787)) (lf 17114718439)) (node (node (lf 25839664226315) (lf 11543273516) (lf 25839664226315) (lf 25839664226315)) (node (lf 9076653869361651925158) (lf 882780298318929928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 129754721550444) (lf 761939) (lf 761939)) (lf 69827109511283)) (node (node (lf 12751913102) (lf 1135024766928781398) (lf 12751913102) (lf 12751913102)) (node (lf 1630279) (lf 138001864065092) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 134154915053656) (lf 15638241477) (lf 15638241477)) (lf 2089211)) (node (node (lf 128105521160359) (lf 117659019165736) (lf 128105521160359) (lf 128105521160359)) (node (lf 5167996939) (lf 1130538762775740532) (lf 5167996939) (lf 5167996939)) (lf 15906726091) (lf 3375401))) (node (node (node (lf 10134610055) (lf 3424633) (lf 10134610055) (lf 10134610055)) (node (lf 3691405331) (lf 138551887888456) (lf 3691405331) (lf 3691405331)) (node (lf 65426915254343) (lf 129752305074196) (lf 65426915254343) (lf 65426915254343)) (lf 132507192074449)) (node (node (lf 10035389073414974177288) (lf 12214362166) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 499755) (lf 138001058463756) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 15839133804) (lf 6510321741) (lf 6510321741)) (lf 136905775538359)) (node (node (lf 95119098552453) (lf 11274616848) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933166964805) (lf 138003206307928) (lf 48933166964805) (lf 48933166964805)) (lf 7449927719) (lf 14093884496544902398014)) (node (node (lf 8560118009301034107016) (lf 9298077839840896450600) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 59928551661581) (lf 936845488643768328) (lf 59928551661581) (lf 59928551661581)) (lf 68726792429613) (lf 3473723)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 900814489917128748) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730823) (lf 9076770936559321677832) (lf 16040730823) (lf 16040730823)) (lf 139104127393965)) (node (node (lf 900812293645844612) (lf 107214061027344) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 101716973625493) (lf 138555109113976) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270018969750) (lf 1044931881579905060) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 9224480056519836713138)) (node (node (lf 5838659603) (lf 16643981347) (lf 5838659603) (lf 5838659603)) (node (lf 12819292335) (lf 1130512368053829652) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 15570763880) (lf 1925349) (lf 1925349)) (lf 2039929)) (node (node (lf 96218610196615) (lf 16643981328) (lf 96218610196615) (lf 96218610196615)) (node (lf 99135754527527676485861384) (lf 1130534361642156102) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 108807751488355205487820840) (lf 3293449))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (node (lf 97318524510375) (lf 117659824472116) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750395921) (lf 972878683977744396) (lf 53331750395921) (lf 53331750395921)) (lf 140203907735787)) (node (node (lf 42334217707533) (lf 900812295390167080) (lf 42334217707533) (lf 42334217707533)) (node (lf 101717107957911) (lf 1080981565830070358) (lf 101717107957911) (lf 101717107957911)) (node (lf 991321) (lf 972878685722574886) (lf 991321) (lf 991321)) (lf 139104664576181)) (node (node (lf 153937533648916) (lf 963882483530252364) (lf 153937533648916) (lf 153937533648916)) (node (lf 6778626117) (lf 1130531060825522212) (lf 6778626117) (lf 6778626117)) (node (lf 7315726437) (lf 127556637229126) (lf 7315726437) (lf 7315726437)) (lf 136905641107641)) (node (node (lf 57727112241161) (lf 7379472340983537303592) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668971721) (lf 16846094424) (lf 128107668971721) (lf 128107668971721)) (lf 136905372803241) (lf 3424537))) (node (node (node (lf 2617319431) (lf 3375473) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 7896107283534492270646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089988771729391762) (lf 114358739402766) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 9372026984762366017710)) (node (node (lf 1215997189164187654) (lf 107213927219244) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9076653868811560468630) (lf 1130517864806744072) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 972885283463430212) (lf 680011) (lf 680011)) (lf 69827109511255)) (node (node (lf 1368227) (lf 138546787385411) (lf 1368227) (lf 1368227)) (node (lf 12027736550504384708614) (lf 118759067967576) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676901) (lf 135255768875116) (lf 15906676901) (lf 15906676901)) (lf 14020088513050675347548)) (node (node (lf 101716168319113) (lf 138549740404776) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925323) (lf 76974940848136) (lf 1925323) (lf 1925323)) (lf 9224444023324234301610) (lf 3440941))) (node (node (node (lf 13355901063) (lf 3539321) (lf 13355901063) (lf 13355901063)) (node (lf 16308936883) (lf 131955086458956) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038939215151174) (lf 9076545764274534137878) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 132507057856689)) (node (node (lf 82814444134824463330082835) (lf 13423370312) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 417835) (lf 1130531059214909452) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 891820490707484740) (lf 8389369933) (lf 8389369933)) (lf 136905775440087)) (node (node (lf 99517413499013) (lf 819750793317302288) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 138005085356148) (lf 57729796874311) (lf 57729796874311)) (lf 16040927463) (lf 1148555360443678910)) (node (node (lf 11745468587) (lf 1134999473396383784) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 11812274184) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 110016382146554406048989228) (lf 3195205)))) (node (node (node (node (lf 1335435) (lf 3473749) (lf 1335435) (lf 1335435)) (node (lf 130304007577765) (lf 109962840309806) (lf 130304007577765) (lf 130304007577765)) (node (lf 13624729743) (lf 130851011411976) (lf 13624729743) (lf 13624729743)) (lf 9298240007368015970476)) (node (node (lf 1138699) (lf 1597456) (lf 1138699) (lf 1138699)) (node (lf 828761849185206420) (lf 9298077857433082495048) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 5973401673) (lf 114360215797796) (lf 5973401673) (lf 5973401673)) (lf 8389566579)) (node (node (lf 14429642899) (lf 16912449571) (lf 14429642899) (lf 14429642899)) (node (lf 17114325167) (lf 1130534358286712852) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 16510287990) (lf 1925351) (lf 1925351)) (lf 1693419988264583272)) (node (node (lf 127004935774343) (lf 1080973869248479248) (lf 127004935774343) (lf 127004935774343)) (node (lf 119311039013063) (lf 972891874627551259) (lf 119311039013063) (lf 119311039013063)) (lf 132506789404873) (lf 3326221))) (node (node (node (lf 11074084997) (lf 3195235) (lf 11074084997) (lf 11074084997)) (node (lf 97318524477583) (lf 138550545711156) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843385361) (lf 114358605185036) (lf 62127843385361) (lf 62127843385361)) (lf 16175194343)) (node (node (lf 9887797121270128132100) (lf 918841537642201128) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 101717107859607) (lf 2056219) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 127554489745446) (lf 8120901705) (lf 8120901705)) (lf 139104664461493)) (node (node (lf 221203) (lf 1080976071694614604) (lf 221203) (lf 221203)) (node (lf 112713432342661) (lf 1130511269750145062) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 8707836094666878156880) (lf 7852630117) (lf 7852630117)) (lf 1121531563521802424)) (node (node (lf 1333122667058069512) (lf 7379481348182792060968) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 8560262142083443769540) (lf 1130538761970434152) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9150666052579048063144) (lf 3195173))) (node (node (node (lf 4764852231) (lf 3482023) (lf 4764852231) (lf 4764852231)) (node (lf 132503030833321) (lf 9150548930943806783542) (lf 132503030833321) (lf 132503030833321)) (node (lf 5973254165) (lf 792724803814735892) (lf 5973254165) (lf 5973254165)) (lf 62129856913489)) (node (node (lf 11745222791) (lf 13087653934) (lf 11745222791) (lf 11745222791)) (node (lf 136901614280873) (lf 1130533257969762312) (lf 136901614280873) (lf 136901614280873)) (node (lf 1810635) (lf 13288996934) (lf 1810635) (lf 1810635)) (lf 69826975260727)) (node (node (lf 29140078370853) (lf 1117024659922944112) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 130853695766555) (lf 127008023060679) (lf 127008023060679)) (lf 9003074085041038983332) (lf 139105000128748)) (node (node (lf 128105521225897) (lf 900812290893873192) (lf 128105521225897) (lf 128105521225897)) (node (lf 44535388921925) (lf 82472499068936) (lf 44535388921925) (lf 44535388921925)) (lf 68726792478797) (lf 3457327))) (node (node (node (lf 1140924423) (lf 3391869) (lf 1140924423) (lf 1140924423)) (node (lf 8929043885775664726162) (lf 14362083414) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804250415315) (lf 11812388886) (lf 135804250415315) (lf 135804250415315)) (lf 1085498367919587504)) (node (node (lf 12013723795) (lf 13691805772) (lf 12013723795) (lf 12013723795)) (node (lf 2056383) (lf 1130494775464869902) (lf 2056383) (lf 2056383)) (node (lf 6510338135) (lf 13154844740) (lf 6510338135) (lf 6510338135)) (lf 140204310421687)) (node (node (lf 6641602578041397330052) (lf 1116991671687872528) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259986953) (lf 972885277557686299) (lf 57729259986953) (lf 57729259986953)) (lf 16577847527) (lf 3162371)) (node (node (lf 15772016811) (lf 98967589650476) (lf 15772016811) (lf 15772016811)) (node (lf 114912724033677) (lf 972878683709308936) (lf 114912724033677) (lf 114912724033677)) (lf 139104127639757) (lf 3211591))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532865973856059428) (lf 117659287601196) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8707800064226900869260) (lf 8560172030501967134728) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507057823917)) (node (node (lf 40134926016521) (lf 3359103) (lf 40134926016521) (lf 40134926016521)) (node (lf 11363716799950764670996) (lf 16107044960) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804116164807) (lf 127553416003606) (lf 135804116164807) (lf 135804116164807)) (lf 7986896979)) (node (node (lf 172051) (lf 1335392) (lf 172051) (lf 172051)) (node (lf 4094074925) (lf 1130538755930636302) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 972891881070067792) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 135805189939383)) (node (node (lf 1368103) (lf 918834384642424848) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 1130537660042870852) (lf 48933166948361) (lf 48933166948361)) (lf 15503777959) (lf 3416479))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 1062946280693907596) (lf 136351119769646) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 130855844003982) (lf 792724803277864972) (lf 130855844003982) (lf 130855844003982)) (lf 69826572574823)) (node (node (lf 13624270987) (lf 131954482479120) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 9298122893429356281928) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 101166882275366) (lf 66526426882121) (lf 66526426882121)) (lf 8121131061)) (node (node (lf 963870385950048390) (lf 17046986878) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 680003) (lf 1130511268676403222) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 8560262135479863541828) (lf 1925315) (lf 1925315)) (lf 136905775554777)) (node (node (lf 8486322024707362447522) (lf 1117004865827602448) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128106595147913) (lf 1130538760359821392) (lf 128106595147913) (lf 128106595147913)) (lf 136905372803301) (lf 3440913))) (node (node (node (lf 11074183301) (lf 3211625) (lf 11074183301) (lf 11074183301)) (node (lf 131403384971407) (lf 112162400469046) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948553) (lf 936845489046421518) (lf 16174948553) (lf 16174948553)) (lf 17114718443)) (node (node (lf 13758734477) (lf 1135014319756378152) (lf 13758734477) (lf 13758734477)) (node (lf 105015642742935) (lf 1130494775062216712) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354006221000) (lf 114361558761552) (lf 136354006221000) (lf 136354006221000)) (lf 1135041812513980596)) (node (node (lf 1237135) (lf 117654187327555) (lf 1237135) (lf 1237135)) (node (lf 8412634141899923931268) (lf 1130537658029604902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778560549) (lf 127557845188696) (lf 6778560549) (lf 6778560549)) (lf 1024123)) (node (node (lf 97318121824393) (lf 7896026211044618059816) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443753096) (lf 1130537662861443182) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1925227) (lf 3211559))) (node (node (node (lf 10134560903) (lf 3342711) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 13422559304) (lf 1466419) (lf 1466419)) (node (lf 12544308438262711205908) (lf 8560226080294565445652) (lf 12544308438262711205908) (lf 12544308438262711205908)) (lf 132507192107241)) (node (node (lf 44531361898505) (lf 1144013269854871604) (lf 44531361898505) (lf 44531361898505)) (node (lf 136351858458792) (lf 1130481581190922252) (lf 136351858458792) (lf 136351858458792)) (node (lf 137453719142602) (lf 1108004267401068632) (lf 137453719142602) (lf 137453719142602)) (lf 113038991888536552793096246)) (node (node (lf 88255274414891845003001860) (lf 1144052852273938499) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 2056368) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7047274535) (lf 69826975227999)) (node (node (lf 8560081976655523119240) (lf 918826689403387944) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 59928820162629) (lf 101166882029576) (lf 59928820162629) (lf 59928820162629)) (lf 68727060930605) (lf 3506487)))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 138550008840236) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027415751) (lf 8560226073697495678984) (lf 14027415751) (lf 14027415751)) (lf 139104127590605)) (node (node (lf 110512261111941) (lf 3473791) (lf 110512261111941) (lf 110512261111941)) (node (lf 99517816152213) (lf 136355548954736) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270019068102) (lf 91270471270436) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 16577880275)) (node (node (lf 98966046916740) (lf 16107462768) (lf 98966046916740) (lf 98966046916740)) (node (lf 4228309039) (lf 138000521658388) (lf 4228309039) (lf 4228309039)) (node (lf 843877) (lf 13960151120) (lf 843877) (lf 843877)) (lf 9150697582724241866934)) (node (node (lf 88859811120682653817520134) (lf 14362001424) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874249) (lf 16845930564) (lf 57729796874249) (lf 57729796874249)) (lf 66528037642313) (lf 3178761))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 100067638165556) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 972874285931233292) (lf 53331750395977) (lf 53331750395977)) (lf 69826438291503)) (node (node (lf 42332338626571) (lf 783718705078321192) (lf 42332338626571) (lf 42332338626571)) (node (lf 11437512780695877238806) (lf 9372026963314640552008) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120967257) (lf 1044931881714122790) (lf 8120967257) (lf 8120967257)) (lf 112434676557187077582389300)) (node (node (lf 5972860937) (lf 1080973874818842696) (lf 5972860937) (lf 5972860937)) (node (lf 1728707) (lf 1130537656955863062) (lf 1728707) (lf 1728707)) (node (lf 1597603) (lf 129755526299716) (lf 1597603) (lf 1597603)) (lf 136905775325369)) (node (node (lf 1384489) (lf 1135043453861691408) (lf 1384489) (lf 1384489)) (node (lf 128107668906181) (lf 1130534362850115672) (lf 128107668906181) (lf 128107668906181)) (lf 136904835899561) (lf 3391763))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (node (lf 8781442908838841073806) (lf 136351656640566) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 679955) (lf 972878684111962126) (lf 679955) (lf 679955)) (lf 140203773452463)) (node (node (lf 25839664226311) (lf 13087637548) (lf 25839664226311) (lf 25839664226311)) (node (lf 9076653869361651925142) (lf 1130511267736879112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761931) (lf 135252279689334) (lf 761931) (lf 761931)) (lf 66528440377431)) (node (node (lf 303139) (lf 1144031961552699459) (lf 303139) (lf 303139)) (node (lf 12027736550504451858498) (lf 138001998282822) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241445) (lf 135254426697816) (lf 15638241445) (lf 15638241445)) (lf 2056435)) (node (node (lf 101716705222821) (lf 11275075624) (lf 101716705222821) (lf 101716705222821)) (node (lf 1679563) (lf 16846323828) (lf 1679563) (lf 1679563)) (lf 15906726059) (lf 3457321))) (node (node (node (lf 11208351879) (lf 3449251) (lf 11208351879) (lf 11208351879)) (node (lf 7717937171) (lf 139651399532616) (lf 7717937171) (lf 7717937171)) (node (lf 48934106488855) (lf 134150351650836) (lf 48934106488855) (lf 48934106488855)) (lf 132507192074417)) (node (node (lf 1225023080250851340) (lf 13087719478) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 499739) (lf 1130512367516958732) (lf 499739) (lf 499739)) (node (lf 8389402717) (lf 15973351534) (lf 8389402717) (lf 8389402717)) (lf 140204444672231)) (node (node (lf 125905692598437) (lf 1116985074618007568) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259987013) (lf 138004280049768) (lf 57729259987013) (lf 57729259987013)) (lf 7986798663) (lf 14093884496544365527102)) (node (node (lf 1400875) (lf 9371864816135868874792) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947140) (lf 972874285662797832) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 59930162339885) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3244369) (lf 1335431) (lf 1335431)) (node (lf 130303739125925) (lf 918828888426643500) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027382927) (lf 118756383326216) (lf 14027382927) (lf 14027382927)) (lf 9298240007368016167116)) (node (node (lf 900812293645844612) (lf 286736) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702591025317) (lf 139654620758136) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108003719927611542) (lf 11812503588) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2007157)) (node (node (lf 5838659591) (lf 16644333688) (lf 5838659591) (lf 5838659591)) (node (lf 1564855) (lf 1130522263658627092) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 15839199340) (lf 1990885) (lf 1990885)) (lf 66528440393833)) (node (node (lf 127005338443943) (lf 16912449552) (lf 127005338443943) (lf 127005338443943)) (node (lf 119310502125765) (lf 1130537660177088582) (lf 119310502125765) (lf 119310502125765)) (lf 108807456308923179341512744) (lf 3178765))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 97318524510351) (lf 12080382004) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843418129) (lf 12349177868) (lf 62127843418129) (lf 62127843418129)) (lf 16175194347)) (node (node (lf 9887652990688889487364) (lf 900812289283219496) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 135802102669491) (lf 1117010363385905238) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769417) (lf 12349390886) (lf 66526963769417) (lf 66526963769417)) (lf 139104933028069)) (node (node (lf 1261056275651919880) (lf 112161125564492) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 5167947781) (lf 16845668388) (lf 5167947781) (lf 5167947781)) (node (lf 7852597349) (lf 129755660517446) (lf 7852597349) (lf 7852597349)) (lf 136904835801273)) (node (node (lf 57727112224777) (lf 774711501327269928) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013001) (lf 1130533264412213352) (lf 119311039013001) (lf 119311039013001)) (lf 132506789159081) (lf 3490073))) (node (node (node (lf 4764803079) (lf 3408241) (lf 4764803079) (lf 4764803079)) (node (lf 97318524526761) (lf 9298059833138968330294) (lf 97318524526761) (lf 97318524526761)) (node (lf 7852417093) (lf 118756785979406) (lf 7852417093) (lf 7852417093)) (lf 1974385)) (node (node (lf 11745222795) (lf 1080971124496269356) (lf 11745222795) (lf 11745222795)) (node (lf 101717107974313) (lf 972852292208517128) (lf 101717107974313) (lf 101717107974313)) (node (lf 614427) (lf 1044942877501489220) (lf 614427) (lf 614427)) (lf 69827109511223)) (node (node (lf 1400995) (lf 138551552344160) (lf 1400995) (lf 1400995)) (node (lf 14430052551) (lf 138003206242392) (lf 14430052551) (lf 14430052551)) (node (lf 16443547845) (lf 134156391448686) (lf 16443547845) (lf 16443547845)) (lf 14020088513050675216444)) (node (node (lf 128105521160357) (lf 139649252048936) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663115) (lf 792711608869699592) (lf 1663115) (lf 1663115)) (lf 1941613) (lf 3457325))) (node (node (node (lf 13356032135) (lf 3187075) (lf 13356032135) (lf 13356032135)) (node (lf 12282388627) (lf 136353133035596) (lf 12282388627) (lf 12282388627)) (node (lf 103366625961301253300994070) (lf 91269531746326) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 132507057660081)) (node (node (lf 10134659219) (lf 13690830883) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558540946620442) (lf 1130533258238197772) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353229) (lf 936856486981271620) (lf 16980353229) (lf 16980353229)) (lf 136905775440055)) (node (node (lf 125906229502117) (lf 11677319184) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120453641) (lf 2056376) (lf 44535120453641) (lf 44535120453641)) (lf 16577798375) (lf 140204511772862)) (node (node (lf 11611234443) (lf 9372026945722454507560) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114897932) (lf 882806691161735176) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104396091627) (lf 3227973)))) (node (node (node (node (lf 1597579) (lf 3539285) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 112161863598126) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040681615) (lf 134149546344456) (lf 16040681615) (lf 16040681615)) (lf 9298226494919463764140)) (node (node (lf 1006739467) (lf 109964249595920) (lf 1006739467) (lf 1006739467)) (node (lf 1098979476296319140) (lf 9371864833728054919240) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120901719) (lf 118758262374436) (lf 8120901719) (lf 8120901719)) (lf 68727329415221)) (node (node (lf 118209782145171) (lf 16912769148) (lf 118209782145171) (lf 118209782145171)) (node (lf 2089151) (lf 1130537656821645332) (lf 2089151) (lf 2089151)) (node (lf 1990887) (lf 108864805060676) (lf 1990887) (lf 1990887)) (lf 1693419988264583256)) (node (node (lf 100617059360903) (lf 1117002666804314128) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035271) (lf 1044949469739221019) (lf 128107132035271) (lf 128107132035271)) (lf 132506789404841) (lf 3211535))) (node (node (node (lf 13221568645) (lf 3260771) (lf 13221568645) (lf 13221568645)) (node (lf 131403519221927) (lf 139650057355316) (lf 131403519221927) (lf 131403519221927)) (node (lf 62128917192721) (lf 118756651761676) (lf 62128917192721) (lf 62128917192721)) (lf 132507192058031)) (node (node (lf 11610988683) (lf 92369916264488) (lf 11610988683) (lf 11610988683)) (node (lf 135802102669479) (lf 1130480481410842632) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043081) (lf 129753513033766) (lf 136903762043081) (lf 136903762043081)) (lf 1135043461982863588)) (node (node (lf 1220749) (lf 1080976073842098252) (lf 1220749) (lf 1220749)) (node (lf 125907571875973) (lf 1130512369261789222) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 118761215164496) (lf 7315693637) (lf 7315693637)) (lf 9187586568371679461560)) (node (node (lf 101716168335525) (lf 98967321215016) (lf 101716168335525) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 16846225512) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8855486620552901755048) (lf 3227941))) (node (node (node (lf 2617434119) (lf 3539313) (lf 2617434119) (lf 2617434119)) (node (lf 97318457409704) (lf 1080963973644025910) (lf 97318457409704) (lf 97318457409704)) (node (lf 7852466197) (lf 972874286468104212) (lf 7852466197) (lf 7852466197)) (lf 62129722695761)) (node (node (lf 1171591) (lf 12080021539) (lf 1171591) (lf 1171591)) (node (lf 101717040857256) (lf 1130534357481406472) (lf 101717040857256) (lf 101717040857256)) (node (lf 2056413) (lf 972891880533196880) (lf 2056413) (lf 2056413)) (lf 69826975162455)) (node (node (lf 29140078338053) (lf 1117024662070427760) (lf 29140078338053) (lf 29140078338053)) (node (lf 118210990497927) (lf 138004682637422) (lf 118210990497927) (lf 118210990497927)) (lf 1892455) (lf 139105000128732)) (node (node (lf 128104984289417) (lf 8855337967672552390696) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551710789) (lf 792723703497785352) (lf 59928551710789) (lf 59928551710789)) (lf 68726792478765) (lf 3391797))) (node (node (node (lf 1140924421) (lf 3416479) (lf 1140924421) (lf 1140924421)) (node (lf 1482805) (lf 131955757547606) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 936849887629803542) (lf 119311441748119) (lf 119311441748119)) (lf 8892402629997261095088)) (node (node (lf 14161207443) (lf 14362001443) (lf 14161207443) (lf 14161207443)) (node (lf 1466539) (lf 1130511268139532302) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 936857586492899398) (lf 8523620447) (lf 8523620447)) (lf 135805995245751)) (node (node (lf 8412526040113757855906) (lf 1135006070465789968) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 48933703852101) (lf 1130522266879852612) (lf 48933703852101) (lf 48933703852101)) (lf 16040911047) (lf 3187075)) (node (node (lf 8633859947400709554314) (lf 100067101294636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323533) (lf 1044936277747367944) (lf 130306155323533) (lf 130306155323533)) (lf 139104127639725) (lf 3227975))))) (node (node (node (node (node (lf 1106053) (lf 3457353) (lf 1106053) (lf 1106053)) (node (lf 11068532857727317475340) (lf 11543511084) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132620) (lf 107761266884616) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104396091597)) (node (node (lf 4899282953) (lf 3383707) (lf 4899282953) (lf 4899282953)) (node (lf 101716973740197) (lf 16643981408) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 134150485868566) (lf 118211661586583) (lf 118211661586583)) (lf 16577896691)) (node (node (lf 434197) (lf 786499) (lf 434197) (lf 434197)) (node (lf 8389107765) (lf 16845488142) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 1044949475108126800) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 9372063017957968363734)) (node (node (lf 30239724216359) (lf 1144014369366392848) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 1130538759554515012) (lf 57729259970569) (lf 57729259970569)) (lf 9076870068535266164902) (lf 3449251))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 1062944631225090188) (lf 138550143057966) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130855843971214) (lf 91268860657676) (lf 130855843971214) (lf 130855843971214)) (lf 62129856897071)) (node (node (lf 909820592747806859) (lf 136350381572112) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 65424633159703) (lf 1080973869248675912) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401673) (lf 882802295128490022) (lf 5973401673) (lf 5973401673)) (lf 8389566565)) (node (node (lf 1543675913) (lf 17046683715) (lf 1543675913) (lf 1543675913)) (node (lf 1614019) (lf 1130522263792844822) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 9076770969544670511172) (lf 1925283) (lf 1925283)) (lf 136905775554745)) (node (node (lf 8486285992611741450374) (lf 1135019264605519888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 119311039013061) (lf 16846028880) (lf 119311039013061) (lf 119311039013061)) (lf 132506789388489) (lf 3457297))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 117659958689846) (lf 131403384938639) (lf 131403384938639)) (node (lf 131955422757064) (lf 972874286065451022) (lf 131955422757064) (lf 131955422757064)) (lf 140203773485231)) (node (node (lf 918828891447050372) (lf 11543085091) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135801968320663) (lf 138000521560072) (lf 135801968320663) (lf 135801968320663)) (node (lf 16644776136) (lf 118759605272664) (lf 16644776136) (lf 16644776136)) (lf 1135043461982748852)) (node (node (lf 1564823) (lf 1080981571400237142) (lf 1564823) (lf 1564823)) (node (lf 1026930679425286276) (lf 16845684774) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906709733) (lf 129756868477016) (lf 15906709733) (lf 15906709733)) (lf 1040507)) (node (node (lf 128104984289447) (lf 109962437656616) (lf 128104984289447) (lf 128104984289447)) (node (lf 1663051) (lf 1130538762373087342) (lf 1663051) (lf 1663051)) (lf 7449976939) (lf 3309863))) (node (node (node (lf 11208302727) (lf 3375481) (lf 11208302727) (lf 11208302727)) (node (lf 3691421747) (lf 131954818023496) (lf 3691421747) (lf 3691421747)) (node (lf 12544308438262711091220) (lf 114359142055956) (lf 12544308438262711091220) (lf 12544308438262711091220)) (lf 132507192107217)) (node (node (lf 44531361882121) (lf 12214255651) (lf 44531361882121) (lf 44531361882121)) (node (lf 516157) (lf 1130494775330652172) (lf 516157) (lf 516157)) (node (lf 1810525) (lf 14496956504) (lf 1810525) (lf 1810525)) (lf 140204444672243)) (node (node (lf 88255274414894044026257412) (lf 1144052856904466556) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 138001864130628) (lf 1646665) (lf 1646665)) (lf 7986864231) (lf 14093884496544902529118)) (node (node (lf 8560118005452542083208) (lf 8855355982071061905448) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535388872717) (lf 882802293115224072) (lf 44535388872717) (lf 44535388872717)) (lf 62129722466349) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3539277) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 139649520484396) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040730827) (lf 114358336749576) (lf 16040730827) (lf 16040730827)) (lf 139104127590573)) (node (node (lf 92368171745412) (lf 3506559) (lf 92368171745412) (lf 92368171745412)) (node (lf 134702322573477) (lf 138554572243056) (lf 134702322573477) (lf 134702322573477)) (node (lf 972895731106496662) (lf 101166882258980) (lf 972895731106496662) (lf 972895731106496662)) (lf 16577880243)) (node (node (lf 1237015) (lf 16107044931) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 138001058529300) (lf 8523341879) (lf 8523341879)) (node (lf 106994141370981130044981282) (lf 1108004267937939544) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 9372063017957162926262)) (node (node (lf 88859811120685952352403462) (lf 786448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57730333745161) (lf 972886377069330459) (lf 57730333745161) (lf 57730333745161)) (lf 66528037642281) (lf 3211529))) (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 11142112669538808283150) (lf 109963242962996) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535388905489) (lf 11812306956) (lf 44535388905489) (lf 44535388905489)) (lf 110621361578709332567834670)) (node (node (lf 24740152582149) (lf 11275624488) (lf 24740152582149) (lf 24740152582149)) (node (lf 11437512784544503480342) (lf 9372081006510169096264) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 794713) (lf 1062946280223637542) (lf 794713) (lf 794713)) (lf 139104933028083)) (node (node (lf 153933104447496) (lf 1144024264971190339) (lf 153933104447496) (lf 153933104447496)) (node (lf 1613893) (lf 16845553686) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 114362497499206) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 136905641238745)) (node (node (lf 22542605918217) (lf 1144052852273938448) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 1130537661385048152) (lf 119310502109321) (lf 119310502109321)) (lf 128108474212521) (lf 3522835))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651726) (lf 138550679928886) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16309215443) (lf 12349194254) (lf 16309215443) (lf 16309215443)) (lf 16040911023)) (node (node (lf 1215980696489771014) (lf 918841537910636588) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 9076626847213796245654) (lf 891787497707888648) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 1507504) (lf 778323) (lf 778323)) (lf 66528440377399)) (node (node (lf 319523) (lf 131952334995552) (lf 319523) (lf 319523)) (node (lf 12027736542807803314182) (lf 138002669371472) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443613413) (lf 129757942218856) (lf 16443613413) (lf 16443613413)) (lf 2056427)) (node (node (lf 97318121808009) (lf 131952670539816) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772262603) (lf 16846340214) (lf 15772262603) (lf 15772262603)) (lf 16040943819) (lf 3375405))) (node (node (node (lf 13355835527) (lf 3473785) (lf 13355835527) (lf 13355835527)) (node (lf 12282405043) (lf 117661435084876) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254295) (lf 90170020102166) (lf 65426915254295) (lf 65426915254295)) (lf 132507191877809)) (node (node (lf 1225023080250851336) (lf 1144014369366499382) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 516147) (lf 1130517865075179532) (lf 516147) (lf 516147)) (node (lf 761933) (lf 16376004724) (lf 761933) (lf 761933)) (lf 140204444672215)) (node (node (lf 99517145063557) (lf 1134999473395925008) (lf 99517145063557) (lf 99517145063557)) (node (lf 40136939708425) (lf 138004548485228) (lf 40136939708425) (lf 40136939708425)) (lf 7986798631) (lf 115457101795695841518534718)) (node (node (lf 3154485291) (lf 9150548923247225389096) (lf 3154485291) (lf 3154485291)) (node (lf 100344237589254090412032012) (lf 1044931879700856840) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68726792233005) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 130303739125901) (lf 98967723868206) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730767) (lf 127552476479496) (lf 16040730767) (lf 16040730767)) (lf 9298240007368016167084)) (node (node (lf 109962438189190) (lf 1335312) (lf 109962438189190) (lf 109962438189190)) (node (lf 134702591025301) (lf 139654889193596) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 972878685588357156) (lf 1777753) (lf 1777753)) (lf 68727597867123)) (node (node (lf 5838921751) (lf 16643981379) (lf 5838921751) (lf 5838921751)) (node (lf 17114325175) (lf 1130531059751780372) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 15973417070) (lf 1876163) (lf 1876163)) (lf 66528440295513)) (node (node (lf 100616656707719) (lf 17046683664) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595147973) (lf 1130538759688732742) (lf 128106595147973) (lf 128106595147973)) (lf 108807751456828358694338600) (lf 3195149))) (node (node (node (lf 9463472261) (lf 3539297) (lf 9463472261) (lf 9463472261)) (node (lf 131403519221931) (lf 131953475846196) (lf 131403519221931) (lf 131403519221931)) (node (lf 62128917192777) (lf 108861046964236) (lf 62128917192777) (lf 62128917192777)) (lf 132507192090799)) (node (node (lf 9887797105876965343236) (lf 900827139132686376) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015777091751) (lf 1144031961552781398) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 114360350015526) (lf 6510288969) (lf 6510288969)) (lf 139104933028021)) (node (node (lf 153937533648904) (lf 112156629106755) (lf 153937533648904) (lf 153937533648904)) (node (lf 97926681079912863791333380) (lf 138000521805862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 134153707094086) (lf 7047258181) (lf 7047258181)) (lf 1121531563521933528)) (node (node (lf 1333088032240467976) (lf 6715398561528040243240) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 128107132035209) (lf 1130534363923857512) (lf 128107132035209) (lf 128107132035209)) (lf 136904835670185) (lf 3522841))) (node (node (node (lf 1543626759) (lf 3441009) (lf 1543626759) (lf 1543626759)) (node (lf 132503030849709) (lf 9371846809433940754486) (lf 132503030849709) (lf 132503030849709)) (node (lf 6241853509) (lf 129751902421006) (lf 6241853509) (lf 6241853509)) (lf 62129856946281)) (node (node (lf 1171595) (lf 819750800632234030) (lf 1171595) (lf 1171595)) (node (lf 136901614297269) (lf 1130522262853320712) (lf 136901614297269) (lf 136901614297269)) (node (lf 104576584825608356753915930) (lf 13154779204) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 66528440148023)) (node (node (lf 1466531) (lf 139646433230915) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 138004279984232) (lf 15503794375) (lf 15503794375)) (lf 16443547813) (lf 14020088513050138345532)) (node (node (lf 128104447385737) (lf 7527172394363048755240) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772246155) (lf 81372987424776) (lf 15772246155) (lf 15772246155)) (lf 68727060930667) (lf 3506477))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308953267) (lf 138552156323916) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151126) (lf 101166882144278) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 132506789224625)) (node (node (lf 12013707411) (lf 13691543628) (lf 12013707411) (lf 12013707411)) (node (lf 1564851) (lf 1130537656284774412) (lf 1564851) (lf 1564851)) (node (lf 1810637) (lf 972885284000301124) (lf 1810637) (lf 1810637)) (lf 136905775308983)) (node (node (lf 125905692565637) (lf 12080021520) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745223) (lf 891820483057057819) (lf 57730333745223) (lf 57730333745223)) (lf 15638257863) (lf 140204511707326)) (node (node (lf 15772000427) (lf 9372062974519473537064) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082885) (lf 891813890416492552) (lf 114912724082885) (lf 114912724082885)) (lf 132507057873101) (lf 3293509)))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 117659421818926) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040648847) (lf 135249057988616) (lf 16040648847) (lf 16040648847)) (lf 9298240007367613317292)) (node (node (lf 9597722763) (lf 112163272884240) (lf 9597722763) (lf 9597722763)) (node (lf 1098979476296319124) (lf 963880277863219272) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 729175) (lf 127554355527716) (lf 729175) (lf 729175)) (lf 7852679221)) (node (node (lf 12282159239) (lf 16912449603) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 1130538756333289492) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 7969930296323065118788) (lf 1892547) (lf 1892547)) (lf 1693419988264484952)) (node (node (lf 127005875364007) (lf 1135017065582231568) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614601) (lf 1130531063778312272) (lf 114912455614601) (lf 114912455614601)) (lf 136904835915977) (lf 3244303))) (node (node (node (lf 10000375941) (lf 3309923) (lf 10000375941) (lf 10000375941)) (node (lf 131404458762415) (lf 7896107282434980642868) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396716465226405969936) (lf 129751768203276) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 17114734831)) (node (node (lf 13758472331) (lf 107213658783784) (lf 13758472331) (lf 13758472331)) (node (lf 135802102669463) (lf 1130481580922486792) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564376776) (lf 134151559610406) (lf 14564376776) (lf 14564376776)) (lf 9298276040563618513076)) (node (node (lf 1810581) (lf 1135019269370642508) (lf 1810581) (lf 1810581)) (node (lf 125907840311429) (lf 1130522264866586662) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693605) (lf 127557308317776) (lf 7315693605) (lf 7315693605)) (lf 1121531562716496056)) (node (node (lf 92919941079177) (lf 7379508369780556333096) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560226109437932765320) (lf 1130534364192292972) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9150634525732254580904) (lf 3309861))) (node (node (node (lf 4764917767) (lf 3195253) (lf 4764917767) (lf 4764917767)) (node (lf 131953275027628) (lf 1135007169977778230) (lf 131953275027628) (lf 131953275027628)) (node (lf 7852302357) (lf 11812372500) (lf 7852302357) (lf 7852302357)) (lf 1657386792662171728)) (node (node (lf 1433743) (lf 12080930868) (lf 1433743) (lf 1433743)) (node (lf 136351858475188) (lf 1130537656016338952) (lf 136351858475188) (lf 136351858475188)) (node (lf 1728715) (lf 13960085584) (lf 1728715) (lf 1728715)) (lf 69826975031351)) (node (node (lf 88253503491431971867082756) (lf 1144046255204073539) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15503909063) (lf 138005085290612) (lf 15503909063) (lf 15503909063)) (lf 7449944167) (lf 139105000063196)) (node (node (lf 128105521160329) (lf 9150485872852442087464) (lf 128105521160329) (lf 128105521160329)) (node (lf 42336231399437) (lf 90169080578056) (lf 42336231399437) (lf 42336231399437)) (lf 59930564993069) (lf 3424565))) (node (node (node (lf 22541129293829) (lf 3441021) (lf 22541129293829) (lf 22541129293829)) (node (lf 64324987297813) (lf 136353804124246) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415303) (lf 12349259798) (lf 135804250415303) (lf 135804250415303)) (lf 1085498367650955440)) (node (node (lf 14161436819) (lf 14362001475) (lf 14161436819) (lf 14161436819)) (node (lf 2056371) (lf 1130531059349127182) (lf 2056371) (lf 2056371)) (node (lf 8523604055) (lf 972886383511928902) (lf 8523604055) (lf 8523604055)) (lf 140204310323415)) (node (node (lf 8412490009117514285188) (lf 1144013269854748688) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 1130531062973005892) (lf 57729796874309) (lf 57729796874309)) (lf 16040911015) (lf 3293443)) (node (node (lf 1417261) (lf 819749696624312364) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 12349145096) (lf 130305886822541) (lf 130305886822541)) (lf 130307900154029) (lf 3260743))))) (node (node (node (node (node (lf 1138821) (lf 3391821) (lf 1138821) (lf 1138821)) (node (lf 11068532865973856059404) (lf 131952938975276) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707854107422429315212) (lf 108860778528776) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104396091565)) (node (node (lf 79791760605864921497911300) (lf 3408255) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716973740181) (lf 16912449632) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164759) (lf 135249997512726) (lf 135804116164759) (lf 135804116164759)) (lf 16443662547)) (node (node (lf 12147925139) (lf 1597536) (lf 12147925139) (lf 12147925139)) (node (lf 8389107757) (lf 1130485979774369812) (lf 8389107757) (lf 8389107757)) (node (lf 1585320401457315920) (lf 1062963873617641552) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 9372063017957968363702)) (node (node (lf 56628540203047) (lf 13422362640) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333810761) (lf 13153894427) (lf 57730333810761) (lf 57730333810761)) (lf 1908841) (lf 3482023))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693858444) (lf 139649654702126) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130855441318030) (lf 101166882062348) (lf 130855441318030) (lf 130855441318030)) (lf 69826572574767)) (node (node (lf 1155085) (lf 138551552344080) (lf 1155085) (lf 1155085)) (node (lf 11437260579116744491030) (lf 1117002666804510792) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901719) (lf 936845490657034278) (lf 8120901719) (lf 8120901719)) (lf 8389566517)) (node (node (lf 5972877333) (lf 17047249022) (lf 5972877333) (lf 5972877333)) (node (lf 1630403) (lf 1130531059885998102) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 118760409858116) (lf 1990851) (lf 1990851)) (lf 136905775456473)) (node (node (lf 8486322021408760414342) (lf 1144026463994478608) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035269) (lf 1130531064315183192) (lf 128107132035269) (lf 128107132035269)) (lf 132506789388457) (lf 3490065))) (node (node (node (lf 13221798021) (lf 3244397) (lf 13221798021) (lf 13221798021)) (node (lf 7010555477762724118670) (lf 12214599734) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728595) (lf 11812323342) (lf 1728595) (lf 1728595)) (lf 16040943791)) (node (node (lf 1171471) (lf 11544059948) (lf 1171471) (lf 1171471)) (node (lf 7010591510958326464662) (lf 138001058430984) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 127555698294888) (lf 778333) (lf 778333)) (lf 2023543)) (node (node (lf 1564815) (lf 1117010368419266646) (lf 1564815) (lf 1564815)) (node (lf 1026932878448541828) (lf 16845832368) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443580645) (lf 130856380121176) (lf 16443580645) (lf 16443580645)) (lf 2072827)) (node (node (lf 101716168335497) (lf 112161460944936) (lf 101716168335497) (lf 101716168335497)) (node (lf 7181279307) (lf 16846274670) (lf 7181279307) (lf 7181279307)) (lf 16040960235) (lf 3326247))) (node (node (node (lf 13355786375) (lf 3408249) (lf 13355786375) (lf 13355786375)) (node (lf 3557187603) (lf 136352864600136) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 118757188632596) (lf 1761367) (lf 1761367)) (lf 132507192107185)) (node (node (lf 1224988445433233416) (lf 12215148598) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 499763) (lf 138000521592844) (lf 499763) (lf 499763)) (node (lf 794717) (lf 15570698344) (lf 794717) (lf 794717)) (lf 136905775538391)) (node (node (lf 99517413531813) (lf 810740295393411088) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453701) (lf 138001998348358) (lf 44535120453701) (lf 44535120453701)) (lf 7449927751) (lf 14093884496544902529086)) (node (node (lf 8560118009301034123400) (lf 9150503887250951602216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928820162573) (lf 891809492369981448) (lf 59928820162573) (lf 59928820162573)) (lf 68726792429645) (lf 3391803)))) (node (node (node (node (lf 1138823) (lf 3178833) (lf 1138823) (lf 1138823)) (node (lf 130304007577771) (lf 7527172396562072010796) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027415695) (lf 8560262102494514708488) (lf 14027415695) (lf 14027415695)) (lf 130307497500845)) (node (node (lf 109960357789828) (lf 131954482479139) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702322573461) (lf 139654083887216) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108004270019068054) (lf 972874287541846052) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 16309182643)) (node (node (lf 3691175955) (lf 16107724912) (lf 3691175955) (lf 3691175955)) (node (lf 8523341871) (lf 1130511268542185492) (lf 8523341871) (lf 8523341871)) (node (lf 1892581) (lf 14497022040) (lf 1892581) (lf 1892581)) (lf 9372058511608756486326)) (node (node (lf 100617059377319) (lf 16107044880) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135164195684672269221896) (lf 1130533262130511942) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 108807751488355205487820872) (lf 3227913))) (node (node (node (lf 2483200005) (lf 3473761) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 112162266251316) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62128917192781) (lf 936849886958714892) (lf 62128917192781) (lf 62128917192781)) (lf 13503521126143666995246)) (node (node (lf 42332338626565) (lf 13087604776) (lf 42332338626565) (lf 42332338626565)) (node (lf 101717107957927) (lf 8855401037858544992332) (lf 101717107957927) (lf 101717107957927)) (node (lf 729161) (lf 11812519974) (lf 729161) (lf 729161)) (lf 136905641320629)) (node (node (lf 1261056275651919880) (lf 1144024269602144328) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 5167980613) (lf 1044925280483049499) (lf 5167980613) (lf 5167980613)) (node (lf 1876069) (lf 118760544075846) (lf 1876069) (lf 1876069)) (lf 136905641238713)) (node (node (lf 57727112241189) (lf 94569274638376) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 1130538760896692312) (lf 128106595131529) (lf 128106595131529)) (lf 136905372803273) (lf 3408153))) (node (node (node (lf 1543577607) (lf 3342703) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959783715618958) (lf 139650191573046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 7969930266636251168782) (lf 14430134419) (lf 14430134419)) (lf 17114718383)) (node (node (lf 9961448974183116652550) (lf 94568939520044) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9076653869361651826838) (lf 1130512367248523272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778315) (lf 891820490170613828) (lf 778315) (lf 778315)) (lf 69827109511271)) (node (node (lf 1351843) (lf 131954482479200) (lf 1351843) (lf 1351843)) (node (lf 98531217821732469624815622) (lf 118759067680795) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 134155988795496) (lf 15906676933) (lf 15906676933)) (lf 2072701)) (node (node (lf 128104984289445) (lf 136350717116456) (lf 128104984289445) (lf 128104984289445)) (node (lf 13758980235) (lf 792710509358055432) (lf 13758980235) (lf 13758980235)) (lf 16040943787) (lf 3391789))) (node (node (node (lf 11208417415) (lf 3506553) (lf 11208417415) (lf 11208417415)) (node (lf 12148170899) (lf 13690994764) (lf 12148170899) (lf 12148170899)) (node (lf 65426780905495) (lf 7969741119849947774998) (lf 65426780905495) (lf 65426780905495)) (lf 132507057856721)) (node (node (lf 1225023080250834952) (lf 13422362691) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 516139) (lf 1130522263121756172) (lf 516139) (lf 516139)) (node (lf 1024093) (lf 16510222454) (lf 1024093) (lf 1024093)) (lf 140204444672183)) (node (node (lf 125906229469349) (lf 11543085072) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933703852103) (lf 138004682702958) (lf 48933703852103) (lf 48933703852103)) (lf 6912794663) (lf 140204511772910)) (node (node (lf 3020251147) (lf 9371909852132142661672) (lf 3020251147) (lf 3020251147)) (node (lf 100344827885064449117683724) (lf 1062946278210371592) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 110016824881924623630630988) (lf 3178821)))) (node (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 100067235512366) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040681671) (lf 129751499767816) (lf 16040681671) (lf 16040681671)) (lf 8855504637150434525356)) (node (node (lf 109962438189188) (lf 548880) (lf 109962438189188) (lf 109962438189188)) (node (lf 134702322458773) (lf 8855355999663247949896) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 12349374500) (lf 6510288983) (lf 6510288983)) (lf 8121131123)) (node (node (lf 12282159251) (lf 16644595832) (lf 12282159251) (lf 12282159251)) (node (lf 1564847) (lf 1130533258775068692) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 16376070260) (lf 1876131) (lf 1876131)) (lf 66528306077785)) (node (node (lf 127005875314855) (lf 918844280247222288) (lf 127005875314855) (lf 127005875314855)) (node (lf 110514274869385) (lf 16845946950) (lf 110514274869385) (lf 110514274869385)) (lf 136905372803303) (lf 3244301))) (node (node (node (lf 10000343173) (lf 3162467) (lf 10000343173) (lf 10000343173)) (node (lf 105015240155303) (lf 136351522422836) (lf 105015240155303) (lf 105015240155303)) (node (lf 53331750363153) (lf 7969930265536739541004) (lf 53331750363153) (lf 53331750363153)) (lf 140203907735783)) (node (node (lf 81000834017446539126980612) (lf 918826688060915747) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802505339063) (lf 9298276037806919712880) (lf 135802505339063) (lf 135802505339063)) (node (lf 8120967257) (lf 118758396592166) (lf 8120967257) (lf 8120967257)) (lf 136905641205941)) (node (node (lf 153937533632520) (lf 112163273048140) (lf 153937533632520) (lf 153937533632520)) (node (lf 125907840344261) (lf 138001058676774) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 8560262142076933308496) (lf 7047258149) (lf 7047258149)) (lf 1121531563521933496)) (node (node (lf 1333122667058085896) (lf 95668786282536) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 128107668906121) (lf 1130537662458789992) (lf 128107668906121) (lf 128107668906121)) (lf 9150666052579048063176) (lf 3178789))) (node (node (node (lf 2617368583) (lf 3457393) (lf 2617368583) (lf 2617368583)) (node (lf 132503030849705) (lf 918834385984782390) (lf 132503030849705) (lf 132503030849705)) (node (lf 7852466245) (lf 8560027921910960783380) (lf 7852466245) (lf 7852466245)) (lf 62129856946257)) (node (node (lf 11745222795) (lf 11678277678) (lf 11745222795) (lf 11745222795)) (node (lf 136901614297257) (lf 1130531058946473992) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810643) (lf 1044943977013116998) (lf 1810643) (lf 1810643)) (lf 69826975260759)) (node (node (lf 1351717) (lf 1117024657037197347) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 138004548419692) (lf 13490512007) (lf 13490512007)) (lf 15369543845) (lf 114852565098911132447113276)) (node (node (lf 101716705222793) (lf 7896107275837910876200) (lf 101716705222793) (lf 101716705222793)) (node (lf 1679437) (lf 9076473698983914684424) (lf 1679437) (lf 1679437)) (lf 62129722712141) (lf 3359023))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 16308920467) (lf 139651667968076) (lf 16308920467) (lf 16308920467)) (node (lf 119311441748167) (lf 972874286602321942) (lf 119311441748167) (lf 119311441748167)) (lf 1085498367919587536)) (node (node (lf 14161191059) (lf 13690830915) (lf 14161191059) (lf 14161191059)) (node (lf 1564843) (lf 16845471756) (lf 1564843) (lf 1564843)) (node (lf 2072797) (lf 1044942878038360132) (lf 2072797) (lf 2072797)) (lf 140204310421719)) (node (node (lf 125906229436549) (lf 900818886352863248) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166964745) (lf 1130512371275055172) (lf 48933166964745) (lf 48933166964745)) (lf 15638257831) (lf 1148555360443678910)) (node (node (lf 11745452171) (lf 95669054717996) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 936849886690279432) (lf 130306155323589) (lf 130306155323589)) (lf 132507057873069) (lf 3162439)))) (node (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 11677728814) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130855844004038) (lf 792711609138135052) (lf 130855844004038) (lf 130855844004038)) (lf 1957999)) (node (node (lf 11476770955) (lf 10939531280) (lf 11476770955) (lf 11476770955)) (node (lf 1098977826827436180) (lf 8855401035659521736776) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769431) (lf 129753378816036) (lf 66526963769431) (lf 66526963769431)) (lf 8389599349)) (node (node (lf 14429642887) (lf 16913031292) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 16845537300) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 8560226106682844512324) (lf 1892515) (lf 1892515)) (lf 1693419988130267224)) (node (node (lf 127005338427527) (lf 1144024264971190288) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107668906183) (lf 1130534362313244752) (lf 128107668906183) (lf 128107668906183)) (lf 136904835915945) (lf 3326223))) (node (node (node (lf 11074117765) (lf 3342691) (lf 11074117765) (lf 11074117765)) (node (lf 131403519221903) (lf 900818887963639860) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027432137) (lf 134149814779916) (lf 14027432137) (lf 14027432137)) (lf 140203907735727)) (node (node (lf 11610988677) (lf 1080971124227833896) (lf 11610988677) (lf 11610988677)) (node (lf 100617327796375) (lf 1130484879457419272) (lf 100617327796375) (lf 100617327796375)) (node (lf 16644776150) (lf 107764488994884) (lf 16644776150) (lf 16644776150)) (lf 1135043461982863540)) (node (node (lf 1810573) (lf 1144026463994478659) (lf 1810573) (lf 1810573)) (node (lf 1026932878649893058) (lf 1130531060959739942) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852564549) (lf 129756331606096) (lf 7852564549) (lf 7852564549)) (lf 1121530463204868280)) (node (node (lf 128104447402149) (lf 100066832859176) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262138234951729288) (lf 1130537662727225452) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9150666052579047833768) (lf 3326245))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 131953275027624) (lf 112163608428616) (lf 131953275027624) (lf 131953275027624)) (node (lf 12544308438262711205956) (lf 936849887495585812) (lf 12544308438262711205956) (lf 12544308438262711205956)) (lf 1657386792662138960)) (node (node (lf 9346855575561) (lf 12080144436) (lf 9346855575561) (lf 9346855575561)) (node (lf 1116994424628740264) (lf 1130538755527983112) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 2056403) (lf 1044953872617767000) (lf 2056403) (lf 2056403)) (lf 65427854778423)) (node (node (lf 88255274414894044227608610) (lf 1144046259834699888) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14430036103) (lf 138005219508342) (lf 14430036103) (lf 14430036103)) (lf 7986815079) (lf 1139548161054703836)) (node (node (lf 6789194545579406164104) (lf 9298059825442386935848) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59928551710733) (lf 792724803009429512) (lf 59928551710733) (lf 59928551710733)) (lf 68727060930661) (lf 3359031))) (node (node (node (lf 2751602697) (lf 3473789) (lf 2751602697) (lf 2751602697)) (node (lf 11363464594523139899412) (lf 138552827412566) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 119311441649815) (lf 114359276273686) (lf 119311441649815) (lf 119311441649815)) (lf 1085497268139327664)) (node (node (lf 945853788350218387) (lf 14362894422) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 2056363) (lf 1130533258372415502) (lf 2056363) (lf 2056363)) (node (lf 12986944728738600517712) (lf 1044943977549987910) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 140204310323383)) (node (node (lf 8412526037914533249156) (lf 12214255632) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 1130533261996294212) (lf 44535120437257) (lf 44535120437257)) (lf 16577781959) (lf 3326211)) (node (node (lf 59926403915789) (lf 109962706092076) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854109071898132676) (lf 7674728314962298044424) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104396091621) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p28936 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x107a73bc1511ced3b16415881590f62052758c31f1d613b0e1e886129d831a1c27180fb08a13afe07b84e29d7b1cc42604ebb829a062a742c5cb1d0939a60a68e87045639a275cc0df010d06a60378151058a06a275bc56106993ad629987171c6136560a88d949d67035c0104eb188d60d3a6cac2b91b2939be73788149cb3158472c4e778b0239da757c21506013ab66c68e309d57193c6eb439f80e20e7a754c32700e212241b14ddd89f63772753c3cb09c53a9601b8092909f18bc3e387eb109d3a8e01d808e8fcb22143f282f29d4308d4180450b8a160d3274fc1511b293a7601b808e9d371bd41664e998dea12423fdc1dd01290d1619283448f3b00dc04640cf869a033c3ce87fa9cf315cc2dc47f18fe221d402f8e789d2f00d40464e95806a023a73dc3af1cf53a4e26e848a9d230af41704e8f845218ba746c28706013a2e1e584229c8b17142f842b785660adc106439f8aea0c9c1cf8e449b9b08e46e64e89863e0a947268e711cc339843ff4e878ace0d32742c233041e02840fd4e838dca14b2740c0531ccd39fe3448300907321d441c850c9be337c430b41a782a2069a73ec575072a39ee2a485bc9cf31fe470c4e6d8a9239b273bc2bb034d39d623382a3024539b61928e6c9cab39543094e7383f20c02707ce0f0fe139b60228e6c9ce305342b7818a9bab15dc6ea4e6f90f620ac2804e6d87560d12735c31f029a15bc0c5834f0546119c3854e698ffe39840c44e67863e15ac234834e9ccb075c04a420d841a0c02731c3bd0989398641387c49cbf1484328447b88f6138a72ece570b29396e2ca8e59869a395e6fd88409cab148435d4e538e0e19142964e05864e0e5c7024e518d0a154c2964e4f898a0d4c25f4d67864a359a721c2a51c8539362b5846f069d1e464138790859f018c04942cd859a0bd41674e4b806a1c32724c5470e5e16f2721c14d1c85391e01c806701251e7642f879c9c8b11fc1b14e438ac6016c0c54e4183ba0edc04a4e3f86a6122a6cac0731b2938f631e876e9b470c646d14e3b874e15242db4e3994720c1c4fc4e37806a023400780c49b9f1bbc6e746c5829e00fc0bc46bf8796108230ec6c50a261afa30cc61d0a22186271ac74309e202c41f985ed040e38ce43f87d390b21f4a718c5610b2938be2a986bc9c5b0c441634e2b8a1e14443284e299a0a342432a8d06901b1ea41f787ed101905860a5802b03fe0582713c0f302151c3604e80c48e131c2428d870c9c4b05440d4c5810351388e15488890fc321ac3f04e21864a155c1a34e1f8e0e1c14162848c90bb21d442e4e1d82a607cc0104e0b80a6382a70dc0130a5938662b7834d863e0d3270bc31f00be0d3a70ac26d0601384e0a8857d0a59384641b878a92f71a8c34f897a8f73021c3dc8e0f90ea1e32706c8371081382e18f834d010e1fdc439878a9c13117c703c87d102f21ac40b4d618e863582702c03b0689380e296874b0d16138a43cc5710b711e0e43c87831056140a434c87d0e361e163c288689c0313ac3a84335863a0cd26ffc31f069537f63db8dfb90e61fda6fcc14b02c137de031808e8ea31d0c3a846878e961a1a6fac31d0a6a0df419a4df38f2e1eea6f8c20f06011a1e34384e29bdf14d41c085949bdb0c6c3ba4deb8e921c043b944cb8e8a1b443b243f3860e17b43aa43ef87de132c1f94de989ce12a427f4de789e217846b0475d89e61d726f2c7470eb61d74342854d0a59025e0a780390aaa0a4c0e8817e812b025c00280949bc7018c04a4de1808a0d02243c48709c5377e3a486e50ee53776282876b1bb7356c4144dd9905a1ec643587b09baf0c643b841bf8a9606fc2dd4dd582a20ae40e481a69ba714dc0b04dd182a2070415c81a69b9f0c543b84dcd82a215dc0e281a49b9709d41804dc984da0b226e3c0450215371643988409b8703cc0914dc1864a0d1c21f8344909321cc424440b881612142714dbf9b7a210a3fac8270fe935a633a8d689b7b21d43dc4dbb81ea0c023dfc043052e042a3c0c7810f7d08de11b8231060136e614685550d121b0a6dbc169004136d630f824c9b67154430b47778e9206a42be85810eed36c62c081a69b5f05440d44dad83e2094c1264dab81ba09326d4c5210d79369e06e81f10499367e1e58d9e9b4b36442824da38e92193c3ba4da182a2160c0d44d9f887e10023cbc85f0f2d367629a853b0cc1211e42f88469b371a1435d4d998e8e1d726cbc8750fe136562c181a69b2720a440ec88510391f3e43d87ce9b233574415481f9066207a6c7c7f5104e1ef23b8c7490ee136363f888751085362e1878a189b131a8418287529b0f171c30a485790ae19726c2c7dd10d621f26c1c1f10491170628787068b7f16fc28785c0910715e438348579106221442847878f0e215a6c0c15302aa0c026bfc1f1044535f63a386110ebd1e9e2c6865e8f131e243d34d7b82ce087a3edc87b0fb535e6194832b09c535de22484749abf357c3304d7584da35ce0f883009ae304040984d6f844a35b6111816704bd35ae13282a89ad3076412f4d678aa60d126b2c7b7106f21cc3e0477b8ef620dc28647d990b21f626b1c22f10a21f5e44287d69ac319743aa8d5f90a6357643d88789ab722144414d598a1a210443988369aaf0bbc1034509879a0ffa283c509098e141a6aac3d1083d) (q (ReplayFast.packedGroup 6 0x3ece405886e9f63189c3b54faf84da0a727d6c54f06893eae0ca82c69f0313bc38d8f810ea536161828d850ea53ea62be81a29f4f20e43fc4fa59ab61daa655c1ad19553e8e36887689f4316343304f9f82ce0a6a7cec35d0a593e6e3138f909f3310cc4304f978c0e36627cac881101613fa7c9c2950c393e4642b876a9f1f201c1f84f8d8d0e1b026c2cd8505013e2e4438d5d0fd93e2614f82fb04413e1e277869f0ea5349619784991a493e1636e87689f071b4c3b44f818f0a21f240fc81f11193dfe43e87850e3d3df643f880907e13dee02181789ef3063c1234f778a9600e40be4ec187463b027bac4d710e93dce2b781889ee338543604f6f81ea09e2122c06b04893db611787d905e53d9e2198f669ed719a42dd4df180d637c23f2c5210d811f363f287cd040d3da601f817c9ecf1fc419a41d38086074a73ac5431ce93d9634482789ec701bc15c81a69ec31e4475c4f5f8086155414b817e9ebb01041a04f5b87260d127acc553068d3d5e0fd83009eab148428886c09d7300940268eb89ea703cc148810a9ea311fc1c98de69e9f155c02383449e9b11dc2714f4b845610221d3c549074e20fa6b3c0451acd20fe020883e9e9310642714f478e6613120e9c1d30a963d16148817e9c23150c19a45698ad2009406f8e109e870db41a64e6b8a8639aa7a0c675074e16ea79fc3cd0ba13cf62ba85ba9e7709b4165478b9de61e2a79cc56900a2038c708c22b010e38440c445bf8e660ec42df4f378b06069279ac20b06013cce23384c29e630cd46c685929e5f15540bf4f2d80660dac0b18dbf1c613cae287817c9e53152c0be4f279de61eda792c0391df53c8e72b834e9e43155c0bf4f1f8766025278ec6750b753c6e2ab817c9e33085c0be4f178072023278ac0330a6e164c4218d971b7a0cd46fc83d703fa392a73ac0331cea058a204c56303620622201c40309b21022756c5351d5a3932122c2450afa36ba6f8c2451be13c4e18982ca9d6301747584f118d5a14b2408c215101f172c783450b805a0f9428547ad8a061eb4415450b887a20444078d971bf6142a1fec3fd068d3c3e1a484249e1b07e42964f0b89ba108a72dc5610a6a396a784c5cf1e0f027c0fd4f058ae2151433185b89e07019c0464f0187c637d277fc3cb07fd3bf618a83009df7018c0464ef98a9e184a77bc5310cb6163a76dc5351db53bd64208ef39bf63862778c68b08a13bbe42185949c9b00b47264eed8c821092775c5730e5216f2774c26f01fd3b9e13980fe9dcb0f2c2004ee39082163a76fc54f1da13b060338dd29d6b0c4c0a44e89879e02923e2c77d0f8939ae1f283348a17142c19a4e698a6a164a730c7130b21394e70c8e519cc239c2726c3e51be938867108e189c6b13742104e2190021f1c0c44e1f847637c62be81a49bcf160c1b14dd38aea0d8a6c4c4d90841221602f8e6a90f715346f848759af23b02439c5791ca521ae2c08e1e90c31d0c6f3485f8ace39a242cc3071c6921360238e208eef05443bb483f864a3b7a41ec0611da520ee1ba8eb490670c94728483180be3a22413c31f1c9920960a58dd287e71d0c1f944cb89fa132a3abc7430ead057e0a5815e82cb052c0b2415d829605720b1c14b02c506360a6818c869f0c7c1a74189829a06223b3c7450ecd1db63a2876c8ed31d143b447658e8a1d923f6c7431b111d4e3a1875286a30c7c1a847558e861d523b5c7450ed503c63f680f08f6b1fb43da47a98fda1ea23f3c8330fcd202e41988308fd720cc40547b390661eca3bfc7eb0efd1e7e3f5879e8f331fac3cc477d904e1df23ffc8270ffd202642c8808900b216440247cb90b21f2a3d2c8590f49200e43588028fbb21ac3ee47ad90f61eb23d5c87b0f551de643d8778900f21ec40344d5910a13523efc8850fbd208e42688609027217c409479590ea1e52001c8730005143641f850c904320f428647e99076143226ac82109a91f9e41284d48f5b208c26a42f38fd20bca3d5c7e705e503c63d680f08ef31eac07840038ef2000a3bec77d00051dfe3bf80029dc3148430a4e8780b23a1a740c0631d2d39c602f8e708a7b0ddc74041618a7a058271ec7491c79386602f8e188ebb1d1c3ae4de1864a37826e8c06f1ba106fe2bb81be8d231d2c34841fb82a607ea3b7c7490edd1dce3a487728eeb1d243ba41a582a206920d1c151034506060a7818082ff053c0bf417b829e05ea0bec14f02f906860a881a086830c941a04347864a0d1a2e8c74d0ba11d6e3a3875a8eb31d1c3ac4363864e0d8a13cc15504f11146195845082f3053c0bc475f8e8e1d7a1a1c32506850cfe192833e9b6301bc6d84ea98afe3aa26eac06f1ba93a160a98e849b9b01ac6e64deb862a37aa6f6c7491bd936860398da09afb13cc6be4edf87f20d0a706c2fb05ee0b221a5c561063e39741a54de383ae378a6cac1c71b29062e2b1814d1c1a062a76ec6550b1d3b6e2af8e0d1c853b562e386129b8b019476a47c18ac21f046e28e309db3097c6b982609aeb0c446ba4e7781f2048a73ac27b02151fde03281c71ced1f1e3f587c68f83053418f87c10fee062c73a834e9daf00dc6fb4ed583860232769c1d701193b461e584049d9f00ec1d682ce9d9b048c004808c9c1b38342ca4db182a20b146d84ecb89ba124a764c151057616040d14ec78796) (ReplayFast.packedGroup 6 0x272c5238da3143e097c8654bef80c2419a3d0c1fd06ca1e845428da3217a2fba656c185195d2fbe5418a6f0bc210cc6748d3f04be07040ec81cb035632ec6a68c9f0b12057c6f687b708223bcc69947a195060b6416a89cb148e01fc3d0825f143e06145f785e1219a29ba3d0c74906321e848638a6e8f4307c418c82d9139601fc5418903120e1d2427885e1086635cc1448285044a029c07787a10f52201c42d83ef07e2198432e832d078a161c30f85590ba243025f7cbef195a435e03281a0a1ab0424834428782820a1c6b950d3814207ea868c221219f0a1418050cb830a432a558c1151561433627a80c302820a4411350cb995e3b2484150c982760a7a863c1f1018635cc1428224a18b1be429650c39b460972860ce831d55429e2f690a6a17f1bbc8414f3f83ea3cfa85ec4f5018642ee21f8ed0a173030c11150b786260c0283ec25902ce41f414c4f19807e3c626afc5e10866357c7f050b589ba0ffa7f0c5e11fc142ce0538ed0a16314b4854819d059142be2f18d12a15b0bec11250ab844e08940f8825ea1531ba4379852ca14f02c410350a582760a62851c6330c7214b2789c26d1e2542860ab81e8a13f110c33e509d82ce07a284dc25502e607c41105099888619da84bc0b11ff942561a984908c6b18d431d852c9f370c3c7cd4f6788723d9a7bac4dd1ee9142e1b3850a9bbb1d146ee42ed86d60bb2821c56320853f462738fd09e5b150c7964ead86e23ab22b4c0570ad1396e1b58e5aa01b154c8064fb1861e3ec276fc3cb1dbd421627c90849dbb157476e505b8a66416a82cc54120b13d0e0298f429fff0c147ff43ab8a920eaa7a0c5491e813d2e0288f4a9cd700ac73540f1827203c23bcc1390ef13e161868f849c2300cc7084795838a1e527b9c05f1ee53ed62778fb49f9b0c1c7e64f5b808a3d6a7a8c0711ea1209e02e8826a0cb15448325061851e418282fc55320bd3c6e0238f1a9eef13dc3ad41d583aa3dda6f3c0731bcd424e3a3875f0c1617e4271844d0a594246274842f0a0938b60c78e2c9f0b13f47c245dd8bca1772806c33f09ea4032847c31701ba0522241c41f09c615fc24183629dbf3b7c200508d89b60502577caef09c5422e0908eb4a113140c843cddb0ed1421624b8d769ef30c447bc508386361dca840c6b50eb141fe31e8deca0fb0bec0b38220a0f71924375876ea0f310cc075507780d6389283ac0451f5941ce308875ca0e3190c296506f88823b42741c6eb1d0541b618d8ded0ee618dc741506b853241a60838e1ca0cf0c6c0a45065807e08740c050638a9a40da176c5610a6a0bb42588e3085db21046fd82ad893a40e2155c2ad05da0aaa316c5c50c59418607a8f64881301442044e759b7a39d282fc045068d3b762988edca0bb15247024dc380c6370a72ac54d1ca9416e2af87130b29416613e8162a0af072c14e5055887e1afa6c7c5431b1d414e03084209c43017c7104d8f8066363a42fc05f10bd414601985431bf1386e00a8e1a9b1f0cd46c78df89c4315bc71043fd8a9e01041fe504f9b7e2092826c535066936966d28754a09700fc825439b8736108a820c0470f1d1e563388577208102ce3ca80b2a097154410e817c9cf715cc73d4e798e5239e2824c6710a8a185a79ec6710a8a3cf23c7c2191fc502d605a87970f1d40ee2a9903a8b7f19d40ec85be8f73150c01987b91bf1411e0638420a08b06b404350438a6206c42c94f3780e63cda820c5450b7540fe376848aa067153c01d83a920653ffe0828ffea07b187c20f503b874a0cfa6d4cda90c29033e02c80cea073014c1a750378b8e384a81ac55f0e2a1652819c3f7068540c61d78344a05f146430d45bd8f0214321d5c3ab0e6616f2816c5770349213e42781889c170db4705502b895212ac4cd45f58bea1804296502989ee1d6c6cc86ad203d409e2d786f106b218ec0c985849ddb110c1a980dd1dd917363a685cd09c5409608c811f0041408e2628490a04307dc126501f8bfe17cc296501d8d621ae4296501b89f63e0c6ed85029ffb01fc07745dd8bd617747fe501989f213ec54050178a36143c3604f83861a3e0a80ac3cb201a0ffa809c50701d640463d48834a01f16641ac83b8a01b154c6b38345201703040a0420989ba123a102c20905d20812800c257200140267658426a00f110474550058796101a801c49508c540060c7824a9fff13bc35387571c0e3fea7fecd590b253fee224849d08c53fe627b8d98849f1bb43b9424b849e0bdc1254e3d8dda38f27cac6ed1d550fce2748f9507e53fde30283fe9feb063c1664ff18c7e3fc27f9c6d11f913fc618c87749fdf16040d14fed89d61fb27f5c1ed10b13fa622780fe9fcf01ac0d04fbf9f7e21f27f2c3d301493f8e2a8817c8fcb15343f286169cbf146c72f4fe189e21d527efc68d1edd36d60638db49fbb324c674817b8aa205ea7edc0b107e13f6631387669faf15e43284fd589ce12ac27f4fd38aaa15443af4f8389f63e0a7e8c4ab08c53f3e0f682069f9b17b427887569f9713c41f94fc78f9e1f6c7e34fc98892126c23a4fc7840e3f1617882809f871ad43ad4fc1899a118a7dfc81708c53ef60cd8e2c9f771df44104fb98c3a35222fbc6030bee14b27d1c4fd1f453ede2a686129f6b0c143538752903f207c23a4f8f9f2219742678f8f10a5))) (q (q (ReplayFast.packedGroup 6 0x240c4838167094a09b48d282c71f560a645428117024229e425f84a71762465c18044a582ce1624542885b17fa09642528a83143e189c2c48a8503b61ea439e90db1a2a2a0c481890702ce1c2c52e8063110a46a425d8e9d215a431c76a470b8292105468584330e1629bc08390c68f532a0c50f86271a2a2a0c50f86270ec2240c48381670af219440fa91290b8e09bc6b787a92352018c0a444a58b12129242dc077010207942da8a628f532a0c481890702ce031c030870b01da1ea442d865d0ba635bc8d4c0bf23511c2e48189070872298c04590fc894b2a2450f8a8521061bb453c8a4704b22a0c0b381150e16079425285b523730204531470b82ce06ac0fe827b03b61c2c699ca5d11091c2e63981870e15221603181228e1737b48338c8318da14dc0af8dbd1086165421c84151a1512960f285b50e4e298c2528c128b13287c523825915061c442c487610da6189c68c8d150af216b672f87068b131c4448189071512420c6f6870b0b122a243a4890712061c448418ded0e160c04138816700ee07942bc87111206241c0d581fd04f6020403d8a631966325c0ae85ad0f6e14b441b8dfb0b8e22146998d008e1715e40b382fb03e607d487682990d0a1c2c296854703ca00dc8129067020e43f22c4c711151237b484185790e920c04138870b15121d2418082711bda420c2bc871104b22a0c0b381ab03fa09ec6598c9717fa076c688858b0b12298c0af87b7106e37ec44283531a0146de01a821ea36b03741234a2993e201fc51451b380de387a8d8cffb102a1eba8d7c06323013b360318ecca35b002409151ab833a092286cc74b21b146a609d80bb21ba0a628d3cd7b01764432615cc2b17d6037c62248718e3621c409b51a584da3e7c89386af234744a429690a9032e0b227d5c11d1f55466e1298ccc9ecf150c0198f66945328a48cd51a188ae33e28cfc32d08c1467603f818523372fc486b8caea333097c6665197821238728cac08117e1464e86380c30522087a84dc6032135464612a81f11b570c5c6d5518f817e087a6bbc49d1aed463608781030ef1462e37a918982420b2a8c3c0bf006e35ec8c2c2fb0531460e04084af026d46060308148a2ff0c5489c4ee38ef63b8a8bec0c309ea3b428bdc5af0976110c1a983c1077200ec046806301b645e671a848ca2ef3fbc6d081a100de12428bac07f010227628b9c101218d45c65ee81af182945be03f8bfca2db02045fe515784da449c6ba874b22ad45ae08a86dd055545a601b8298a2cf297409151658636091252ec26f01e60a62514ca2914b9458e2218094a2c31c043b8515f8d6a3dda884d109060136ae3208daaa24b1f542169124a2bb181c84050b3888242ca8adcc2d01be311a7ecc6d31fb1456622183c2a2af09b46ba83110e9a42c28aac07703d1454e0c98248a2a315e438750ada15a0a628a7c0df17f9375e2d783c08c97192c6eb514d8ba6081a8a5c6b702de0a828a4c609044d41b66f6863120d942ee1e5840721763d3a8a3c6c70ee145161a983baa2870c0483391418b9e434a89fcd791bc944f60b682988eef05b415042458eee09143b7513b85ee089289cc63d0ee944de302875c945327c40c28a28a26b0d4c2125133884a3a7c128512f8c8244ba898c4d709ba101a897c0dd200d44b60aa90dca2570fa467943198c9e0c62894c74d03ea0c02893c1730d6e0a6a892c32f0fd60fba891d0fd200d448630f867aa23f018404850c78186431a88ec1670449446e0b986b705411e2607587890fa943f606d90fca23316c412c816703c1120e80383cb01b6120a88bc26f1ae544562d486b70e753ace06c8eb2a22741fc5444f818d3e12c47c0500b8212402a888c1e100ca07a2887c1710119443605f8020a217096c666510984224292883c60302e60892882c06f0349440e35d829ca203041c0848020a1ff114427150fd81aa00823bbc1a90eee01ac83350fb89764252122c2450eee43e60378148a1ef045409850f584ba3332879c185194543c617d8f0ca1df064404481e4a1db0bec14d50eb81b2064412850e984e21a42873c29b053a010c0be48cf919e234429650e5929a253c296431986321dbc871c1f101ba423c6d68db104a143863768dd6a1bf0f442e850dd84de008286dc6b70e6d43666b98d8104e214b2866c69f219712c438d50c789ea0502862c0a70281430637f90c4a17b064406c824a88132a24519907f08113cd626e841e9e5309b479443cf879a0f3c0fd4f2986321d2437f86f91e1b360478683009cf300fc79448718f6a21c2656ccad1395359613883009a9b42b414f4d338afe3604180822504e209bc05f80bb0e160d6c0104cbb860236040fa852c993f35e470e4285850a3cd23d0c0170245102654187a1140a178c2048c9f150a368c12e8ded0b8e18542a6869f19d9327e16c82d5139609845238da32196287a204ca831a662a14674826104ba075c0e081d9039606ac1148c171976353464f807b081216246b281629a670b641308ce88f43240c48387490f4234cc73c85fd0c1e0f2c27a90831bda138c2bc868b8d1614b273cca831b46287c2e98a6f086639e41698a4706160c6c8418ded0d8e187c430865d05d20b9c42887d70fbe3c1611782a9018e04340a44e79950a2a0c4e5825f0b1a339c2a28f051cf21dba699c2d905aa) (ReplayFast.packedGroup 6 0x32b450f47d981060c4c52382f705ea1f640b390a51af51f668798a1e850f113437386af21d1061e2fb90df0a59020e42a8287030e240c483808303e2321c2be8bd50fb2423c28981731ec601bc110821f194e418c8644c8781060a1c6d34bd78dba04545eb4855999a0a1e0418855030e08e414382b902910a1e0418855030e08e411d82531206241c74f908f084e01bc26c84e107a60a1c88b910c90ab020c0c38a8710aa2dcc6ba485584a63a7c12a8a83047208ec847806f084e3b0c0d383d114de143c2f086131a25061e04181f1236a020c6d1808304a6061c5448c870c3e08fc42a830d148e0b540a48e912119215604182551506094c4e58a87211e043403f885514de431c06184f502120a1c480cefb15c1215627885e1086619747c8885310aa133c4038d5d0f620fac3a8845d0259061e04181871cd624040418da3148e020c12982551512432c54286d316e6346476c857921a309c438350cb8106095412989cb1206241c03f8b7317fa3b64138908f0c8e1934031852d0f3a446a735c083190f07c462cc0dd04a12f563a685c721a1297609d821e8fb343647094285883a12420cac26d058d061e0f891b481070a140ca8083030e0b641698a85148e459454486d30fb2321c7128cee8fb306a467741879e6e3b240c38a5d05721f6454491470edd1f664e5807f150a33bc5f886d100ca29e43ce8e9709261ef626b8140830f0b5452e4083943e06541428a8704f6061c0d587bd150a1f642048a8914c6020c1708095097237ac2618bea8fb306ac6578185148e09b403f8bf1211a1b1c15e8c7923020254542830f0f3a3a5c04690c718ba05c40938227053e339434f8e551c8241a23dec1ab03fa09ec16a8a4700fe31645ea910f0f79061e50f8195050a2a1c13d89cb05b20b4c52381870fb210245448a6317de46523ecca8502ce1f6454191af2195061e4e5819505b2059c50f8903120e0a14543827b194e061c2048a8914c61d248418ded01020c042bc8bf1011e39ac01a90c7053e089c34285f71ca9061e4e582d3148e0b6454281670fb22a0c0c390cb83c616cc8ca8a62830f272c1698a4705b22a140b381dd030d41a683487670c3e427a834c8890f0a432a735c03720d1061e0fe827b195e339c64981870a6e057c6de88430b260d9425c84c519c92fbe0318bee994f0bec13791a6994b2fc40308c4698b301fc8d78bd49887049458f4c2397e2307e62e812518f12fa60938c788f7b06145ea8c890f3a025474b808d18b20d946118023007632942a181650f7a1fd422c8e6b19520ecc6534bd5830a2f7a42dc129024e2f52252d15b17e1065614289071206444c42d8167094a09b40ca82990212310a252c2852226216c0b384a5183d216e52e8be904da240c48381a50b02216c1655113a226291c480c26d058e240c4838900a2270a14889816703be12962528903120e46bc621c1671885444e50f828521e743cc4e5506ba1fa0522621d1a91af60bec8354c1f83d215dc5f48dae97a72f4c60f80e5188543e60a0909989b2109a5f4c06b21f12f3e5e98bcf01c22fa2761c3cb084d35a627084268b4b01942d24c6f88421afc7614c1d8da63e02445c353083d16963ce8e97011a05c414c82fb043d12960b39186850b12942d281c11d923cdc12f8a5d04da0b5415c82851116272c03f8ae1180e2f6460e830108de083c53c8149204637346f890989117070403281a50f3a146c28786bb053d1696252888b04da0b4c12f89cb00fe16946378d690ce22b846068c17041a2f441f3917d14dd31be14282d3139601fc37dd17117c11696445826d094a44a416a8a8505a6097c4818907150e0254889908d18de39042cc85a50a5a1a1437d8a79094e1a7c6a4508d950a09b4168812114f2129c3688f05897e352a637c2d505a609b415e81490d8e287c1878095050a2a1412f80610f3a0a7c34986850d76110c25886030e3619dc432861f1ab61d9a445c4a511160b8444589cb18de3b3603f8a1f148e06145f04c6f894a222c4e58a1f148e061412f911318de02548bd8ecd02910a16142821705224232637c09504be050c8bd8a79022a1b7424e8c710e5631ba445c4a5150e09ec12c81d903ae0b6450f8a4715062a143ec840914c602042c58c148fb30c2c3138fd90da6221c444888b1aba1f843ec8f8705d20b9c782516786021384052514f8b0201ac0d251479be2419a86dd14f186543562b98770a0ef15cc38350718c3e451a76ad07b20e21dd26e2c30f1f45306603f8ae093c70a2c180470b887e278a252c4a51206241c3858a5d04da30641658581034a321e0358148983309b44804bdd9b8a05c48b44a5d83423f9c87c470b9206241c385826d058e240608e885b822e1ea470e8021060202ec270814301491ea60b8810905311c2e2528a1f1396170e5238185196516f68bd8a78894b12940e181c504b22a0c50f890702ce06ac3858a890c4e16f41368195032e0a648948651178e435418045bd9506287c5448627120a24040fe827b148e36842d687a90e7a16f40408a63097629e436e8115190e01bc8b345bd982a30645ee8c07183a14dc2be86510ac21b640af85c30b791ea60d49077029116b65238a83143e2a243138a850da6345468c857d0b591c2e481890722ca46945428deb14f212fc2538d0e8b1309b437782c8894b)) (q (ReplayFast.packedGroup 6 0x3b7e6bc84f5126d38ae6868f690531361e27b8ff9063637b46c085c717a90576041815d21e9343614c85550539203605885ed085a0cbc40680ee82bb41fc544815d010643d40418f770d623fe42a68907120644dc851901f0d6a2a1427b84b11b0e166c71586731c66109405181470286036c136826f051a0a3c8358a47028200d402086d303ca0ef471284c51a1938ce7278d0e8147109420f8147014538ae662867d088613126c3ca0514de02c412d89cb184e01fc71b8be29a2b0f4c213415d9512020c0ae90f48fab189c3ea8e2b19d5057650f808302ba28140f68a87060e3454542885914de361c1368c1d148d361e22084f51206241c14d829d0086041c09d869f096243f48378ee51b0e352268ac903120e020c5028e331a2a442a719ca871fd629ba68ac44109ea16c439f8d150212041c09d90fd20de3b946c3c6bf07263eb268ac2a1053a452c0b6827104de428c8914c9f80e2048a0aec15d15111d5e2628d0e82bb2a1c0418a1f140a1d5c87a869303da327c483890314de13d422083cb0d0e057468a8edf0d75345627a83cb0d0e04ec06090fd04de0a642aa86ba82bb0f2c22084230c6605723abc083143e281435b875704ba2a0c3eac5e30c4e33a46c38cea8eaf1a4c0f68c9f0eae241c4818a6f09ea050408481071a291d5e053813f0d2607b464f8907120629bc27787570ba61f523abc307040e38cc3ab4fab86263eaa7f3c26d216d3f6614d855121cd32b605885ed040927c603f89f08fd712bc197845f09a20faa1e7c3cf06011f5665684410cee16bc80a44d3840e1f343ea84d30fd60fc27e6c5b322b13e3e2a88d869d9b01840464eaf860e3e1a735c6ef0595375e1e588749a2b43f468a4da784da46226b9c43901dd35be070865c9a2b401c656c6b70d5e428a64fc3071f9a38cc853486d824205223ecc57f0e0d0aae0c1822c8147138405183d11ead0a2e2218dd682bb110421186390a5a17d42a983fe8107020c0ae8f76848b043409841c78176086c888802082bb020c0ae81c7062e1f620e3c28b233605760419073010613dc0ae82950282029c144828b05a6327c35c86b10d6a1a4c0b38747120e240c5428a1f14de2a0c25884ed08660aac18d82452252083429681c70d8e15cc38d81e310da01dc655c7a501dd0aae5418a891ff2174c643415d810632ac64f828b02ce06ac0fe827b199a325c10d82ab1866051c0158c4d02ba038406f87b71a162ff46fd844503860e741b28cb31c3234020e3c1c70edd32ae7fc8082994f15c486a4c9f810632463038ff8991307c41298220990f10cc18786271f1d071e32181c698e3161c0f24bdf9d3e109a2e1c5c3192232ac5f64bdd818e03aa2e1c5c3036206cc6444bdb823a045c64f485b9df63a5c03282d085170a2c041915f05c20c4c3ec428b8516020c42d8bdb04aa0aaa52ecfe50c9a00840cf8250852f110c42a428b97b6020c3a3885b1ae6360427b828b051e0a340a08d790e8e13dc14b85fb03e2169488b8eb3235240740cf824690b70c5c5ed4297852e442417d828d04410a5e113829702810a2e27b87470ebe2f7417d828b14ba0a82145c28b10b52f76180821305352f6e0418bd79ff2181c8cc4bd58e8e420c6f68579227d222606f8be290fb0a5c42dc21d02811f8e2bc84928fc30c2c7ec47d98e8e13dc7bb8ff9052a0a2475781408f930a540a047679df64604046471997e232bc0d68c928b872f6c0d78bde8b7b043484745a582e2463a1cdc171236d0aae839874705550ad60a18426855713dc7bb8ff90bf6086c43d828f02810aa62be8650838f192480e41a18aee16e2096c39b084d020e04183170259061605d80a4825b020c18d808305ee0bd45438a89025a060c15482b5148e06840b381c105b2071c54286d30442174c10f9193027629bc14f84f10d261d4443b887d0fbe1e140c282aa834336845238a8913963b247d48fe70342435c037807f0b4916b63698cee855304b404182f705ea0aa40b382990b7a0c4c09d85ad04b235ea2dec2f502ce0a647cf8a89143e241c17b91270d5e04ec6bd822504b240dc54186271a290aa60968a8901060aa479b89cb05ea2f7403f8313028e05145238fa91fde16965eb900914f10aa609689cb0b4a01fc5f1412d8fb22a2450f808306120bdc17a8a870b860c4c523812d02ce09640eb82d915062a143698fd9110e22246ae87e10f0a3e1c17382a9030a0a7c09d8d6f0ba613bc34f8750830b1a4c14a885b0e3504b604185c3062605143ec8a89143e097c4e5812d012a3b32096c08306260b844e5807f148e061417a87190b7a1b7408a916b18e21f8c39287b3053e04040964719939601fc0c28157036a1f243ef916b0b79170e3ec8a89143e020c18482f705ea2a1c2e1816704b23e7c14c8a830d260c4c523876703ca161c5ea8a850da63f6444487850e312f562e18167150e020c17b830915121f6417a82991f3e1a4c1898a470ece07942da91b917f91d9e50f82591506189c08081db027635bc2e984ef0ea221dc43e8d5b102e3f643b3876b150a1b1c26690030e79170e50f808313960c4c2e1485586aa10923ecca89143e020c18482f705ea2a1c1898a470fb221540b382d91af60884542813b2326174c369829f14de1a4c278875110ee21f46ad87851fb21c6c38c8a830972161c8348a6290ab) (ReplayFast.packedGroup 6 0x20c0518063090a067c3a383171b023ddc7fc84f70d621ae40bbc0dd211e35e432381770c2e172421188750497109c1a98444833f3ddc35c86b11ff2095c89b819f003600344688937018a02c4616419f84ae1d1c18b8d8109ee407c31a81930b36067c12581411c961c340b681e2890b018c7bb86b91ff21d1c051831709ee020c3cd826d17aa121430b80dd211e422c6eb448580c63fe47bb86b10e8e028c18b8d81010644dc35c86b50f363dc40fb84f7090a0a540a080c5001a407c0208e3709722a245378a8501ba423c845816f1d2229e425f8a630da234923cdc0631eee1ad404182e10f360984666479b80c63ddc35a82e10106028c89b8f770d623fe43a383171b0213dc06e908f0c8235e480f879b02820a3c0848107033e39cc339807108491e6e3208237032a1e6a242c0631eee1ad435c86b11ff21d1c05183171b02241c54286350962037471984250ce6110c24247d38b92109a3cdc2fb05ea44cc339880e8dd7313c61b80df1811191614e80430535121626280d1198908de09d8e2a832b003c00280c482ef423c1e5842709c6121443a416f888616641aa83bc81a312bc2588aa680f72f7c1284063950e028c03d831104da018c041816f05a609840bb80d10e9218fc180876f04660af40a4417786220ae432240d181a201ec0b780a3062205dc15e908d151105de84780a282df018c03d80d1014609b41888b73046e065409084bf094e343a068c07b0146018c041817704ae0b54188826d031e0b2437486f317aa034414d829d183e053c0b78c29027a14b44678d790bc62f02068c2d5062209b416486e90de62f546b286b701a242bc467417781460c4416a826d1b0e1bac0bb800d117a02348b746eb8016360445d808d00fe2b1a322c239029105de051826d05aa361c188808317aa30448738177053a041c09d8e7281a30c444a7894d216101ee54380a31b4627c45238063101a1bac0518257035608a4041827b140a2a0c03d807901a2191453740d1860e3f846af885910fe07bc3d287d320d232b4068853702c636f43cd46eb948e018c375880c8c9f037484783cb0c9e3aac2118ec3087e3aa2375c0a304ae020c655864585b2028c18b89071206335454487491bbe093c8418ded0dd608ec11f82350c8a419c180852d04de16ac0b7888503c933560518903120e402c06e908f14ae40948014cab940a2a0c537830701623f842198cab10fd20363e4808300c620341304a5783ee02f4744480d8146020c06e908f225e190452b907914de20345314a57a2f6110c211842509b20f4c64f8009020e03140a04a1386a645e2031cccd00c60b4c3e48ccd00c6020c16980a306222fc406e908f1b561d9c86c8e81007200ec30c8c2d1926335467481ff07d2284a031ca870146368c03189f18106295c502440981ba3ef2031c083199a0b64051806313e2102418b80dd179e07ac42c8c4701c61c2e66e917500fe1c2a031cccd01462fc484782d9012a0c5c0a180631df63a04623880f0f3a002401c8c2d01c20bec0a08123053e337426b84bb0e4a0e742454daba25e36ac06e908f0c8207e41258dd51ec619e4287861a9f7b19041254e7380423acc0fb91669b0f04747de4183830604341534d658a9a18520bbc10902ee0a8252bc307148e295c544419f849204240838eb32042092c0cf80208493054c0a882489993332464681ff184d334614c8d0d02f930a62a88614983f2f5414d816f21c930760c9824a8edb1b743b64c1184da1adc35790b097ab1d3473946478c8e19342964bd3823a045c0104bcf81ba423c514c80f00de091a0dec1bd21d926ce3a58d64901f0934123857d034d1f2603f89ca881301fc4d9428984c61f32051c4090e8e361c051415d9b0212e2051c40901061d1c0ae80a304da0c4c1448300852f2f3c5e980df01c630a2144c4f71ff23ddc40787c88147102427b80830e8e0574051829704ba3fe47bb8295051205044078301028a307a14bc0a3081213dc041874702ba3fe47bb854d0d620a541448141101e0c0448389032372051c80f90a3052d028e50f8a29081213dc041815d1ff23ddc2a686b1052a0a240a08907150a291c54480a30da609745418cef0c4e220c67540a3a26e0b844818a85148e2a24537901f0da612c42cd90a317aa075c33980a30afe393c6084bd58cfa110c41f8a63098a0cbc6684a29a2be102225cc4f71ff22f542e38dec88132a1c041815d08120b4c12d831304da2d8c18081eb04b628144e5885900fe29bc5f8900b0ecd10265438083183a102483f825c881330743b0815d04f610245148a1f20f207b45428a6323722164537900b21aa12e42628beaa1ab2fbc047500b89ea402a241c76f0e92120a60ecc1d150d427e2d9909e983b2a245238a2920f20c1c52bcc1d150928a6041815d05b2096c514815d05b2272c50f808302ba0b6486a81ed04b6435c03f885917e2295c27a90d901b6437e3ce8e970281436604a843f19ba311c35f80e106ae3a5c61650d78106057416c8a1f04b6467286ac25b13fa46744d945c18d0a170435d44a7950a129c53c50cb889e138a864c109227942de7a68ec2a14b16d4047507981062812834c0b120f1418e34981011ff53e76211842507a23e7280ac313231524ce49989370041400e53c84fd0dba3e1424e8449022a207a7b4c4410d7d)))) (q (q (q (ReplayFast.packedGroup 6 0x343a643cc15181a196c60b468b9af21a2c2714c4f883a10541dc4c418c1a309e3598758917b03e43464889917a2222346c68d04f122f63a482b3057a0c04121906691131d2415982bd22851f260ac89ca8d13135c71f42f38a9a1b0a158c59d077d05de0318a33184e018c158874709ee3ddc7fc854d0bf605dc0f88317060236043448317211e03746bc80f90a5a191c620827882ef0ac40bb8c2709ee018c12f8c2d06260bcc6274767836232ba179c767117a0bca385c2e319990ac60bb8c2700c61c2c3e4831703e2423c15882db16e62ff41808767117a03e401c8c611eca321a158d08f062e07c44448ae106020ac45fe4889a11e047406e831703e21d9c45e8e81001a002c01c8141044a136c180827505620afc12886470a9a2224643cc9704fa345a385c177184e018c12f870b062630b616d8ccc8e17097c3858c2d189f1f245f84c2d8ece22f405f803918ba089c649821f04fa172c7db8cec8e170f5c06190c7185a22f45f880e50e15312661980e11a15309e0318c271465131e263879c984f05dc03189cb04c22a0c50281591fba174c2f18ff9150d306e1158cae96c30b7466641ef83de02a41034b598872394a553c0c3218e0f2c271840701ee371a439c043043d21be6ae8fb4894f09cc253486d8242423a432c21b04b9215e08f835f00e9214e373844d0915214637386f10bed06560ca8e949037113c07f82fd09c51f862bf8e028813063c12b84088fab1b1c38d47cd94662a1454386a10c3a345a3dac42d01dd1ece0828ffa8503041414047ab83da0c0c3d5476d8c1242e2263c0110215129e16b8e2c8497092c211422f8fb60a0210ac007002e042a0bbc7d51ff2174c7bb806315122a0c0bb907314de10cc1178a47042a2a1436984a7062e07c41298c4f05ba3462253ca83143e189c42b87e0842b3fe42fd8903120e3ddc2a684f71e5214b42cf8215062e07c41298193236908565418a89143e189c4838ff91eee15342fd890309ee3ca42968a33148e09948398a6f08661db453c86f1094e131c1ae8491028a13dc3a38214898f1cc425d8dd6842b046408f81431eca0c0470e82150282417c01b819f052e1cc41df8444894f241c7fc8f770a9a17ec48184f71e5214b483987470436083c0a09061060205140a386f106ba124c2488e35051312ec222422f8faa05dc8398a6f00c628cc7fc85d31eee153434984f70e8e0c4c144822f03e20c0413a86c085e702fc0a0422f86262a0c219806314662a2450f8aa70c4e3e4432e84c709fa21444298c8714f21f5c3ed80a710da05040638101045e0ba47e24289a0e629bc2fd8903120e3ca416b90a90a5a13b42cf81970e7a0b3424a810d024229e40828ffb10361ed4097807703ce08640f241778faa240c483806314662a247fc85d31eee153450283030512291c186826505e6423c06e8177126e2a1416e8a790da634646248685091221cc28c8ec30c2d0bce50287451506287c12e81ed0c4e2d843e682f31eda1e1c6b74289940a2a247fc85d31eee1a4c27b806305122d64542806314660c0c847810d024229e42538dab10ca219c4378d5b0f9e1ecc7d1813105de0404862820696b32a0c544854d143e09743138ceb1cbe1b020bbc9030e8e3fe47bb854d09ee1ab40bb428992061d1c7fc8f770a9a13dc3568063062605dc5198a0506062a243a28a831206241c2e98747143e09740f68aa70c4e306c613852d14de171c2e580b116b20a241804c1b85ae167c0cb81e703c200e40c047d580c628cc3ea8c1b04a607c454380dd1ef23dca60dca8714660c145418a89143e189c7cc8a6f018613d41e58cab150a1a846a98e5f18361af42a98e22983733b461f8d1703ae306c8dc80e5087e35026a9c61d1aa532ae5438a331ee60f2c86384f501862a0c5448a1f0c4e240c483831305ae3cbc72f8cab05fa09cc2718dc708a23b9420a886c9e5f0f2c86384f501862a1c5198bc709c603dc6e386a7080e354c30786870d8536ae6d58a848fab1f54543806314663cbc7b9ce2b148d3cbe8478a87150628142f18063146604847ff8a788fab28145438a831512287c12e87d49e531ab43ad4f218aa2184a24dc6d509361c6a3b8c6ef0ee13c4625f848119d138ae1328e2a9d5714b486086490ee1388e2a684068d1f1a3c227827884ff040413f42c984ea0b226c1c253031e0c446c1476d861a1db436e81151c453a4685281de9ce72d8c6c04e338a4e007c13c4e2b8d4e13bc0828d849bbf11142104dd7888a330a3b6c4fd0ed936ae2538a791b531b4438d46798cfe105433c4d5f860a3f82692c14f02a20782674c415029132ae72f9129195533562878650926f045449b4cad84e60b2a655c6510a1e468a3e2c31f0f8931c603b815718e1313e34287071106454a624c6850e0d31060ce8250986f0c548b04c2789e61d743ad85f90c163c4260fc19705992f7e2ba852c979f13cc302906e954f0c3c54449f18d0a405c38347c580be1f147b9494f9ef20bec716494d8486450249bc30d0dba388c7c248d18a9a36a2467c54b02fd08c61188e0c917b00dc3b3488997fa1e746304859862e2f3a407c0471e412036004801101191e6e01f8f2e8c9730bc5fb80df1891121682b829e833f309c4448c40814706548d680c481071d1c27b8d79062e09b45ea8d810d724074794864a80c7) (ReplayFast.packedGroup 6 0x112427c8fd5105220ac40a8d5d08be1d4c3a882eb07b61352827c6b50ebd40be32e8787105d400e6ed8506893f13e424f85029f7f3ed43538fbe9d6b453c75a4fff861e388a2c4c2d50b113fbe18b90ea9fbb0b6488c4fc7862e438a7e2c02f20b11f0602f87c09f7b13dc8494fb786063f1a6d2c4eb1b493ece880912d053d398e7278e629f4b0c3450b4f2f8dea122a669c4fb1e5e140a607c47f19a53006600837d181d3e66183875299ff20a46ad8f8299ef3f2c4b74cd789c2108a669c07106c5333e2c1852c97cb2f946698379070a333a5facbf306d62fd2669ccd306da335a636ccf706da33fa5f6cedd1cae3d0a5f3c6b717cd0d06636834097cf05cc2ac41878a5a07d40c34be597da2f941b58be69ee7143c1b14f6da10e141279ac14520113cbe7d288289d6b36c475a8fee9e4f0bd414d4efd9f520694189811d02913bd66d0908b1bcd3bce00b80090189354e1878ddc934f138420f499f810204d24cdc3550b09260e4cd8d531306269a4cdc99b133e406c4c04edf870a347244dc89d0856226a259c9f50966278276ac4fb0a093a165338a41203629aa741c5510c35269e4d3842b133d305e880912d182d3a0679a8492930710ac80d89829cbf151c2a5829a9aa7354c4cd4e538da61b7453e4e339b221d4a636c04718d9388e27d90889c1b323c65481ad17d5380e27983fe9baf09bc17e827121fd36ae896829d0536053c8804d6f89ea0ffa676c14f19d9354e21589a286870d0c005852c9a7b143c81749a589d613a44d24d2d930e34662188a5e9a0f44ac6834d0d85c20a82676c15103bd32d62a7833e994b0c5437c82c8941f0fa45074c878072447a641c74904da3bf263bc14301fd31ce25b84b513b931b602080451a9931862ae859298ab12fc1e14c4f89d613a453a4c4b9b0243741804c499016141261ec609088245f261ac4d9083d30c625584a914cd30b60589012984b14840fd4c178282008426b80fe97df13742134bd9853a1a1454e4b6198ee2fac0928c5a96b3202c2834ab1896e1c72553c4b5010210dc1c74a9d9a1a440a52dc4f908e122f625084b714f922266258bf901be30c23d0c71b1f66141a35ec9f7060e2892007c00f0f41100e2a6861682f73c6c0bd86c50805173e349875a887313dc89f43a98aaa1af21b8c3cb087e0ffa162c13b20090b0616b818f1c1a3de20e8c5550d85070e06f8c3882ef0b648a540fd82ee070c03180fd0e1642fc61640fd80c6070c07e8b6103560742159c169231d07461518177038637b48418ccd05760af46579067082a10745418cdd16b2336207ec1c302ee37b4160906718f2333418d890701fa420c3958ce50e52031c37287491b020acc0948c5d194a2fc409d803703a2089c0478c4f0a9e3b52160c1770636093c85f80fd00c6070c8418ded0af21d241609129060207c40d48907187a05ac2d581e103c61c946e18c9319da317413e8a3281fb018c0bb81c31bda0c6c84180fd199a222416e42b7897e3392159c127199a082e3958ce481fb05dc85f8ded0416419c4a690830636093c3a481c300c60c0434680fd18f2296c20a841b19ba138c21984f514dd057618d874902b9082e0bb820b0636018c84182c11bda1d2418085cf1b4607ea105c00f002e082a0e1c177063637b484187490386097c13081f1047e0c040a480630581082e18d90bf049e048a0e1c1770e920c6c62a825303fa06ac6f6908300c60dc40e182dd22ca32cc1059067117a30cc0d58415083a342c68080e517fa07340ed8c9717de3442105c14305820c04106820f041631246198d13192e10441d481611a0211143db83651de5070e0bb87490636315403181ab1bda420c15182c520ce070c0e081d903ae0adc15983011d0a105420e8a83190e2a740728439184a394c61a4a9d996a34f469683791ca5070e0bb8749210637b418d81ab18aa018c1b882c520ce37ac54e8c33054606ac0e18cb3082a10746858d011ca60d941b784c31a1d070e0e18bfd082a03946854a9d82ee1d2418d8d81017e04fc1068d7904e643f2162c2a302860b1416082bd060208346248cb3041e10441d48d01088a0d94729437182ee0c6c62a825303fa06ac8418ded0e2242fc127916506e2072c0ec81d70e561c94553906717b2296c5238415083a0f045588439022a2a72558cc0d025234ea52dcab114b52f666428c8117b2320c6398c6d0a66009c1c68563209e1652553c1770636018c3a48d810972420c0a182c1060208341078a8307522a1c60b85e114dd0ea627a8aa686e305dc62a8253217e459403183a906e231840f285ab02ee419c84186e50e920c6c6c08ded0af2190c20a8ed521ca3b7c2198d0a98c3420c37290bf0e920c6c6c0816b04160c047198ed4917b106c45e437182ee0ea48338c5504a642fc8b28711035637b40e681db082a10746598d11192e340468585630a6e0dc477a859497df00ac1b88f27104922f609f820d09c603f434643a982ee315412990bf22ca420c372831b049e018c3a48d811bda15e416083012252082c1d481e50b563a0c70d801f02450ea60bb908318aa0c6c03182c10e9208340a190bf049e2fbc6e188850012023c62483a907663182160c2c1117931568618176987b1b947418e1b003a048a60bcc17187a037c62a4caba1b63132624cc491899318667c8c6108b2)) (q (ReplayFast.packedGroup 6 0x6c2aa85b90aa214bc2b5808500022ecc2c788411bf6209c7438b2902862bfa000c01b0aaa16e4297856b063e02140e585c500022df45c1858f0d02210c42088391bf605344138e8716722c8c57d8f63220a08e45a340018b8a006c0d085550b7214bc2b586c708520d2418f80850396137c0008493021a1b1c3a387490bbe12ec39b8aab1552276c5528f630ec613bc27f8b4517762f2c41681b108ba1ec409945df8e8e255c55b8bbb17961a6477145b9977606fe3898bca8003155429781a1003602140e58bbb0b8a15ac18f87490b1e21046fd8849104e3a1c000877b0d022cac5808069037e1b5c555862d13e60ecc1148add034a10560d88b42837f2a7c81c83b315b900062b5858f108237ec0008eb6834315ac363801b06920c7c04281cb09be2e9c5bd848b0a6a06842a8855517522eb432a85c50d021c4c2c78843108220e46fd814d12ae209c59e873b1ec62c920d0c535010a1d343a58749029e14b40678ba918522d4a067c6550b8a223c4af89450da21b5c771401b837e0ec400d81cb16922d4c22c845716163d7c5ae401b837e0ec42a58c29003604b40678bbf16fe115c5d440cf837e0ec42a5812d190e072c33a88790b7215cc067855b03420c7c2e290d917062dec59c8b850a72053429e86811f4d04b63a587470d75033e0e58b811756115c22c8bc31ebe2c6200dcbdf0cea30a40df83b1190e152c04281cb0e9a1d2c3a3814f0b3a14b470d800d02fa085c09685df0036033c20a872100fe22e2390c7470bc201fc4614415914e178444e40cf8e9a1d245de8af31c3e10543288b4115fe08a42b7809b01be033a2efc1cb0e8e1d244a089650bc22dfc5d4845908ae2c5c7af8bbe825b228c03f88be8037159c30f83b100a6189c1a687f91b2e006c390807da1b22e2a00dc3b10692137c24583b109c21d1c0968dcd003625244a984971761006e00f800d003626645e085df0bc224c444e8933092e01f419a8b7a933335a445c41bf990e02140e587470e922d6c5b18c290cea2f7c0df899913c2277c4ed89d50c4e35a62f08e21168126663a3807f133a26644cb85e1178126e64f089db0c4e26e25adc1cb0a9639e45ad867517be1112643c1cb15c20ed464383490396152c73c8d689e8316742964e798ae23daa5efce470396138426d8c291cf2101a042cbdf010a0d947a74e478396138426d840120960ffa5efc365039602523e2c14d0f892b460e584e109b641047a08404810b02141b290a48c5f1c443a5874916f617c48748b848be31c443898b6521c62e0a1bec5c50caa17c2042c14f0e961d341938bdf0a5a15ec2ad84db09c21f84667808506fa0e041c28535063a0d947238ad515a22b0c56f8adb08262af41158ac5029a424c6148ad90b8a18bc42588390d022b741498ac69c8f072c7234bdf810a0df41c0838506ca072c0258e4715a1012e2aa85510a6a0c7417c82fd08262f7c025807100e6019c5608ac315aa2b6456e8abd0ac6104456d85c50456063456f90eb058e41e20c6c14d0d020a9428687c703192f7e2aa8bdf0072010c56e845d157d2f7e5708afd8396024a042c1cb136a021456b83651c8d26d60a7854b17bd02161c1837f06ca072c5ce8ba716d644348878b2721d62ee474f8b3f054a0bfc17c841108262ed41288afd045602144da510fa1d6072c17c82fd05a2423c79b510d88fe12f283cc74b0e9215fc83c510b88262c02884cb4916ba1174585510380523c02667c74d0e960c9c6674dff88d237fa87fc74b0e92160438250f380863d4a875c74b0e921cac87447d98e961d243ec50e38e961d1c87150e98afe11f43824b9597061c5c5bd43a997261c4c5ca42938e961d1c1498731075143963a5874703a30a4c0e841cb96e6072c5b150e385260ea286ec74b0e921c1438384670546394286dc6d117993d3e7a79045172d43665d890d788ae2f2a728ce511c2d2f7e3a6874b064e2f7a861c03f042e1c32858c37900a63962614c673185142be1f48334a14b3d3c5c54c298e9a1d1c61450938e9a1d1c329865515b230a610c8c28a0f311f4387505d8a6219542c8504597160db457050318976122a78ec57b16b5369629a8533170531f621785e11b49313629a836b1c611e6e234856b0dc51e662b185948f170a4436243958c4e37720edc3070bc636920e7c2930f3507160e28c071a360e0c69741c5838a304c1b68d26838b0da41bb8c04816f421c39485730e4e343c83c80b7038a2ff482e8d0106de342c0ed8ccc838b0d941bb8d011d5231f205bd0790e52421c05b8bfd007640c205bc7270e52343c63e90790e5202dc68083951d5102de39481c5016e32ca0e2c7291b62071466640b7a0f21ca42b9878b016e200470c40b780a61e640a18c4d199a3c7468580e3016e30cc8228c97039e39e2822c02720893d0610b8f1a816f038c0128eb9013606ac0d68c971e3641040fe8d1307ce02da78ec3a71e8230cc0d58eb898fb04a463e4e79842e39e20edc3b503b5385e2b78e1683b7076c78e508d865e1182633cd271a92117463350898066059283cc7290e4241e2843c7210e52152483cc7271a1e468468b49a1a0f2266421589a0a0f310dc2188a969edb13ec7b65069886a10ec4cb50618bc2351282cc4b70a0d39be27384f91cde3fea6a6c1671a9924de1328936a0af12ac34f84f10e86) (ReplayFast.packedGroup 6 0x86430d429380c23c5a0e9c039107900c66f8842080372e2c0008e47063e02140e5874d0e961d1c3a4814f003600c40e9853b0526152c15683e313aa27a445c88b713d60cd429687ef0ab616742b885730b32279c4f286570baa2f14364877a855b00045d2429383a6006c0188001010a0ab42aa82c7052611745d042939e02363414942c788ba2eda156c1d30a76006c01880011c8e0c7c04281cb0e9a1d2c3a38749029e0b1c1568b9d07c627a445c88b713d60cd44f285d50a5a1fbc32b855b106e2ed43bd8e130af22cfc5dc86d91ce10ab616381d30002391c0e582ad07c6196c4f242ad8ac2074c29d801b00620004723831f010a072c3a6874b0e8e1d240a782ed1e320ab4576865507d2025c5cf89e9117222dc4f587ef1b2e175429688430ef615e462686c917450bb60008b4c858f074c2e9801b0062000404281cb0ca60b1c1568f190cfd0b1e32981d30a76006c01880011c8e0d2404281cb0e96053c5ce83e313aa22e419a83bd0fe600e4423817d03fa39148518bb4855b14ec2b085931086365c780809715d9074e0008ba50036000472380850396053c15681d30aaa04b438882c708b21d343a5874717522e9c30985970b5e22d429642c78396138426d84df08b23ab45d4904b15dd074e0e9801a855b006c15681d383a6040426d90c483a711740e942ad8e961d1c2aa86bb0e221cb45dd8ead1782072c8258af68527158432d8e6883a7072c5df904b15e9006e000801b1749074610b8e36812f00b4857401b963e006c1f183e5012e010c0e5854b03a2412c78c8b5683a3072c579878f15cd025e1f1809707ca04ec57440cf9d2e2bca04bc1cb1ebe00041a480850e8e06841488551177e025c2b5401b963e00047238349010a072c4ea801b03a6025e26383bc80372c7c0008e47039622e43a389e9010a275402183490e9a1d2c0a7801b0d3e279c04b83bd0a963d0204bc4e120a6023200dcb1f03963d7c5b84001810a072c000801b019e158404b8f5f025a1c440e88def08b221046fd8eb1160e0a4c58e8db11c322c22149c5611bfd074604b800103963d7c58781d1024e2c8a0e8c0970002072c7af8b0f1e4a04ac5654097819e158400d8001092a02146d28097172a16544208dfb1d622c8c3cd82ad1595025e00080cf00360bb404b845708b22b7422d8b1a812f177c000401b80362eec04b8001092a0d243a5874909be074438887170e2a04b456e8bc9036221ac5a1412d8aaa04b20e8c561012e000404281cb03a22b2c0d88b3916920a4c6148b8116fe3b744208dfb0a7a3ac45c28db116450746000874b0e8e0b1c0e88001012e0b1c0e584150ba6154461481a1111e04ac585441596c6000420a862d88ae2efa20ac001012e18b422b841515b918b6000829315c21584042845717da2f0a163c2c70bbf115c5b842c783963d7c22c8b0c812f0b1c04b8b72858f000400d82c716d6116c58a879b024e2c9a163c001058e2e0c22c8b1b16e2116e0e584c6858f18b422d87fd058e072c2638720858f000404285611d621ffc42284df06921254086848d0e2e1d2c17c874905fa0b1c387857916de2d1c76e85de8ffb00e40e587fd1df62c823fec0390002072c3fe879b098e1164583479b8072072c77d445b8c5a00043cd845708b62c8c58790f316c91ff677d8b228f37000438b8561010a3ac43fe882308ae2e1459c8681054a1e6a316c0650072072c046400180022dca149c66d04750006000829317990b7e3a587490b020aec383429397620b7c5d882930e410b7e395801b010a072c3a5874903420a447bd852f0a1e154416f87050576119c78f862d16fa2b5c5d98b3f0052385c3fc8b551b2e085c19a83e915e118b65708b45036243722f8c8a70b2515ae4ef86a71379131e01c8291098d000600d83490002194c5b985f10ad62e9c46183be8ad717c45b980010ca615ac00d808505260ecc5c5862d15ae2b7429a87130b1e21046fd845d104e2afc8798ac08c5b00045c5801b1776014c2b580850a6a396431645f196e60004329856b003602140e58bb1052624045be85f11b4a163c4208dfb104e2c8c43c893115952406149856b003602140e5890110f224ac29a90f312662b7431688411bf62512316c653010a18b42c749458ad624c2499c5350ca615ac389845d0b1e21046fd8abf126340e423384bc9257006c4808293176e11748798b1492031b1c26f8349092612f2461c03916f614d42b58085012e2eb4389858f108237ec22e882716263d4c592423b8e9a1d2411d82a8911f2b646148ac490f300e41d982ce8003000400d8bbb17622f1c5c5862d16c621e45e0808503961d343a4888f0a1e1944114823b168a38840d88f1f15c1223e29a80850396223c78c8af707d241343f78d971bf6210c4138e31165a230c48091b3168924060d8890091871d343a5800d0072384c453cae103622d12447c1cb004600b40be821715ed18b631685b890f330a45b1413382662d8a000c0010a1e2ec431681cb16e60684390cbcb1716117458f41a180863d12067c01b177500060d08001019e18b61498b728bbf30a45b640cf8396053c3a5874d0a5a00340bf801b17761d24042831f0ad6006c2dc8da5019e177c1488bc118524422067c655019e256c25d892a8bbf2d1c099cc291781000600d855100022f0432a8bba8003))) (q (q (ReplayFast.packedGroup 6 0x2b4442640018396012c21481bf012e3cdc039823b037e26d45aa814f037e025c66785550a5e072c74f80310002012c042865b1692440c6cb884316ba2d1c15d8b5f0abe1c4c2c74097837e26d45dd8b8b010a0004018804b0cb6440c6cb884320862d12018c1bf064e012c0e5874d0e96053c018809716fe0f94579803f019e2ef42bd852d0aaa2efc5ab821702f2117458b829116d9033e04b8b57012e012c0df80cf1682072c79b861f085208da067c097009600c45bf83e515e606fc4da8bb3000200a42148e47010a06c479c8aff21862d5a04bc031009610a472381cb2096086404b83e515cd025e02584291c8e033a018c04b0852391c09681bf136a012c2148e47039e00040148077037e26d40258429012e0f0c723808503961d2429a8df50fde365c41b8843006227ac0a6843d058e194c630414d8a6a00c40df8001010a05345a0856300a21e6475d82a30da641e46a8414d8a6a00c40df8085029e333c2aa8bbf20b635448758b6c806306fc000804b0852391c04281cb006206c410c8b6d1682439487580731c3e2efc6a88bbd0abe1c4c32c858e812f06fc4da8001009610a47238085039613844ea803104322ecc0d88b411e6e01cc70f8239084500c60df89b50002053c5aa8b57036215446678b348003000401889b5169600c400089b5159e07540fe8b770a96012c2148e47010a072c3a684e10e92053c10c8f19171e2bac29d83e3012e1fcc423814d0ca6195c11f8b90829b1d343a58e45172215c4335893b0a5900c600081cb00622b3c01c808d009610a427090528063012c2148e47029a0a4c0188ad904322b12018c031055a074c1638ba9029e1d2c3a68327177a15ec29685550c590b1e193804b0852391c3a6874b029e154410c8f1d0a590ab6193874d0e96053c5bf8b810aa215ec2964031809610a47238031025b2dfc067c219169100c6042855d0096196429a81d30062163c4218d971c9a019c2148e470396033c825821915cd00c6193804b0852391c3a5814f0e2204b415687170e2a2efc5e4843d006215fc2fb42ad864e1d3427084db029e2ea45d685510e261f845d741d380ce00e40e581d28527053402584291c8e073e5d9821916a905360e581cf029908ee70f82378472335a0e9c3a1012505360a68327009602140e5874d0e96053c56b8adb159615ec296855515ba074c11b8abb08ba2afc56282170d8a0a4456342378cb614c47268d971086163c2b18ac300e6387c56241d38e261c5c56f8ad521d62b1a0a6c04b010a072c2e2865703a62b5c56585310aba0f8c5628237157639343f787f31b2e211c40988430bde3bdc11d8abd029a2b0c11c8f36829b2b2c18e814d0ef62b1c34a90e515b908ee32b82c6846f012c30f84291c8e430c66b41d38396073e01c8f02809706fc02589b51775012e02581bf80022e5a025c04b174a04ce2088bc680972e940258133168d01f6349807c82672e9409981cf009608ec57081bf1b2e04cc298808503960bf45b28097046e2ba20dfc55d0caa171404281cb1086212c8218293166d012e0e7823b0aba04cc32a85c50a6202140e5804b108621046cb883710922d8c87282ad037e2b2c56e809708ba2aec0e98abe855b072c149ce8f1e6d06fe8728d97026614c404281cb037e3d2c59c8b43012e11745728b0903a7085c3c541bf826643942ae85c5010a072c88581d3029a06c40288ebb054606fc2ae85c50d260a4c875807c85271a4c298858705261a0441c88b311820e6439a429388262c0a0dfc1330a621c440df90e30fb22e145e4831d0d2e20e2025c1330a6202142c7871121c60c9c09980850e9a138426d814f037e0a4c38b8bcd0fc243ac16f8b3d2086012c317429395ba2f2482182df168506fe38890e3037d073e11d855d026619542988001010a2ddc5a58acf16ce073c6cb88432086163c59d871105be438c1d441cf810a072c04b8aeb042e073c3628b93052211745884237842e08dc362423b80022e5c01c8067073a2bf2025cad50732012a0e9c41315f100c63a687471d05006e032808c80030ab400083490e9a13843a48415003615c4018865103a3037421040318cd62d8a00dcb8b0396006c1f183e500622ecc8258af0806307445c5801b07c60f940008e470396086457982171e321b142aa8b6d05221c8200dc41517160004723803100362d5421e8bb30a76021411d8b3f05da430c2858af0803700c40008e47069202140e5801b152e0ef401c8ecd07cd006e20a803103a208ec0008e47087a006c1a484e10cb62d040d88ad916da074c21041d180020a4c20a4031882a000472381cb08b600c4825821915e214f40e88ae285270d24270842103a3072c6f88b350036072c0d882928063116c20a801b0002391c1a481cb09c219fc01884c70a7a07448618ae503622aec0e98ae883a3072c57c8ae30362074455e453d8692138482344c786921384578803f042e1c34210445b8ca610545c58001069202140e584e1098e19fc018845b17662cfc29d850b8fe2025a22dc4e103960d24000841500622e2c22d8e4d1b2e210c5b98b8b0a6a15840428b0503a617c2263c0011c8e08645b1429385262b1222dc05901c2142a21ec74d0e8e3c8211fc5710ca208fc2104415869200044d343e780020bb61a484e108410b1e1f380e1087908663a687470aa2) (ReplayFast.packedGroup 6 0x23fa00ac01f001a11ac48f84eb20fe1a5c4158d5d002a23e4194882d0f0a249c80d88eb0e220c9c1959057219a1a7c47f86c71a9205fc24940158786069c7c3400d8cd22264487843b0a0e20ac6ae88291ab6007c0268015001a249c27d8fb11f062364475846b123e13ac04287ed119623846c18d75011a3064457401f802a003419289171132093c49384fb08d6247c34b88291056356c6ae8329003e136c0bc84f511f23ed41f988e11196155c25d808f11e206fc0408c048aaf249c47f84bd1f0a23ac6ba88d91f62155c4874329809a0c9c1948694803f35e448b801f17621cc45b94697809a0c9c19485070d2b10a420f467f8876141a2f8c6f50be119a60268dec8cb701fc076465789f63ec2317c43b0c5b0c3c1ca45ef988e306c675456b8956406a1cec4fb0739155e02683270652110c20f452b8886222a293c2191f05148e80885008a3b12b42834515895a404a263c4eb1f310f9e37d81ad036632e20e7c1cf19190e666ed8fd4858f1e0c3aa429380a61ee211ec2ff047908de2778449020a3efa026c04d120d007e00f83e6839f328c0d78cc6809b0b1c02684e911f10136026839909f6073c28241bf852623c2026c61f0732145402682c7113a1904448830f09d208dc66984c7064e00540068325092a06fa28ac2c7086223e2263c89b086210dc494445b89ee14f21ccc04d20fe249a11bc04d20fe0c9c19286690cda0e642218237125d073e026861f1052356c0e74399858e0134332845b08520e6225cc1210925116e7fc856a86d70c346ee42c7858e0134194832506d635bc3338cdc846f08dc5f2436b888201320e8cc0503a2301a163c329064a10a46b78429009a0b1c2e9860906d6247c27581a70ea90dae026907f10ee356c493804d0c3e13ec0e7c76b061e190446c41a7860e232a026c04d039e1d242ab404d920e069c02641d186d630520bfc121097d013602681cf120e093c0bf908306363c42026c1cf120e093c1928d210a561454293804d09721aec6a0813d08ba31920e7c5230a3a19440e781d0876340bc283423d800208820e7c1cf047a155c222423d887e08f2156c2e51fc108f6483842902fe125430f8507105220bc6ad878708d6241c214891f047a13ec3b582e5121e31f447c423d92be250411dc5e10cb9073e28e85230ca208a40bf8515064e00543a382ff00022e5c59984c70c5e111430983b30762247c5e08ae117760ab40d98221191222fc70f899882ff073c32b8d7908d608ec291862f0a2a184c192891f02fe0ab46a2845b08b234aa0bfc1cf0bde11ac11d85230a3a194431786571af204fc09e85150c2600340f88225044608f4129830102fe0a3431684ad120d0bb622b82ec8caf073c235823b0a4618bc28a8613064a0bfc0008bc117622e2c48f82ad044a04ec22c8b1e8c5f10fc478462d864a319a2f7c74902f235e20e7c9070c5a0c9c19583290842050c24681cf0a3a148c0e886510e92155c2f78d3a8c5b241c291851d049e19440e8c327065207422f7c907034f069c2f7424f863618b412788fe8c5b18b46f6861f09f201340bc84950e9211ac2ab891f11f200c40d385e1205d069e21781a68c5b41fc48745f185ae3fd22f7c93b0862228a1edc3db0f59177e4d0842f20d117562808809105d162618d824e8ad713ac274893c8aaf13d46bc454b82b23232163c4f3058d13962728c6d17f514f6085814087870ca41928609078514ee6c481408a1709b418a8e6a89cb2fd41bc838519e111ae3a384f71af1116e09e8c68887b0b640b382a0834f10ec44e407d861e334a00fcd7900fa0c945c5800105fa007c006845d087a2c7c085829b08d612fc0008b33064e2e5c1928b8b0a3a005438882d50e660b645dd81a708b63cb2235c01f001a0c945c5845d163e042c03e8327172e005427284bb08d5139648b87470d3e247a263c365064e2e5c1928015001a023c822446b8e22000459982fd04f60a6c39982d91d4a2eec57081b31e59116e0d78b44887b0004599801f001a09ec13e810b163d01f6192807c882b115c5d843e786520cac5e584e2878713d40618406877721bc41543a9862a16221cec4310a0908e608681250292031c074417982f213dc48f42199bb613fa0bcc90709ea0e740bc84a111fd05e64838179121e13d41ce83a9122e23e42f085230a2a1d3c3098327064a0cac10c848b0472249c36388eb1a5613ec1868769110e357422b8e00875312dc483439d82f2243c3a785230a2a23e4309906082f3241c27a88f9113210c4483823b11e21394193832902f2110c20f89270733187c3208ddd061e2362176c45918d50b1e19483251fed0ab6156893b0bda234a156c5e10bc62332149c32f11f108ee0068365002a023c11d429196b2220211fcec508c108ee1928327038908e6193832b1e5d08de00a800d011d06fe1dd81bf07710866193832b207d05e61938329088605e20eac4cf0a09074e40483ea839f12dc2508946839712b428141bf8b6602320bcc63d083d01363a48d7880530e2c29a8029066a383c026414d8b8e172c126412d8a1e146430b404d809a038c1c58086819f14dc2c9409787fa417c0a04085860e178c2758754808f171c66a86128063139c28140018062011c000884d15a22d32039c6f10915012e2358b2c808f000402385571b8100c6214800116c6)) (q (ReplayFast.packedGroup 6 0x40e46fe8df8812739443688a54810f07f42c385b90e220de40008b33004e158429b831f02961d1c36a86cd20721fe43ff8dbd107221140b185db019e09ec5e0865311a101c63a38749155a1b4c529405b8e961d1c2a686ba809f0004599853700522e5c5b987490572013c028c1c116c5013e1bc856113c2270436e86d31cba40e2017cb7300022ccc0d981be8053038c5b98051176200a40178bbb0aea0e7c73683ab165a2c7c0ee812515c100be0148b73009e00bc5d2838b15c2019c01d809303ae2d8a017cb7300a22ec40148001166614dc0388b1f005e36f442187bb108e016c5e68411178e04cc1fc808715ed04ce2af8001166614dc2c3874d0e8e40ec2dc859120ba194c77c8bc0810f0004599853707ae0fdc5e081ff06f901c60008b330a6e00a40288bb109c2136c7ad854f1bc22f041eb807115ee10140ff81610f76211c1be813280e300a46f0804f07f22e941c58ae100ce3a52027c001166614dc01480511762016c5e68b7309c2136c0278071165a021c0178b1f1eb6153c6f0813b0809021e3db8dbd106e210c721905b168a2f2c0a88553199d00be0008b33005e1d2c3a381631f8a09ec5e587311c5d01c60288bb10052016c5e68b7300022ccc607847f0a1e3af47ad8bcb163e416c6df8fc4809f04ac570804f165a310c014805b179a359c5e58de120b6104c1fc8845160a3d8457b404f805201445d88c0f1ea210442878b4508262f1c41f8b050ad22bda014c0511762016c5e68b73171601c40958ae1005203945dd804f221a2cb2027c2ed0abe000459985430066013c0438125163e131438885951086365c6de833520a202c409d8af685db157c0008b330a8600cc3a3878d0f2236f4422816320b6165413d8bcb0e221872072c5bf16c500a65b18ba502562b840388b8b00b62f3455c874d0e821d1c3a480e515ee00a44ef89e105da27541f083e307b22f0410d861b0c3226c42a686671f962f2c5e388810ec6114c3f342ed974a01c40958ae101ca2bdc014800116662e2c2a1803300b62f343a684e109b61d1c1eb83ff1c22086c79e8d971776210c2af8f3120b6194c6b28bca805304ac570807100022ccc5c585430066016c5e68b73038207645a28bbb0ada0bb41eb80291e622c1432c841d178d0bb602d8bcd16e607045a2856d03b22eec0388b8b00a22ec43a6874705da0f8c5e0821b1a7a186c607854d165a16e476d42ed80022ccc2a180330e8e363c54c8f3103fa194c2f18619178103965d28b8b09c2136c05380e507ca10044cb412b82562dca038cb8b16e601c45dd8385037f2b84095ce6516c501c60288bb11e8e2dca028c05b179a0be417e84df092a01445c58071165a123c2368de7168a0b441528a5107020e0c5dd8ec115c101c60288b8b00b62f345b98071177604ac1c187fb15c104ae006805b179a01440388bbb0aea1d343a5812b05da14b2095cb8b0a8e435a038c00116662e2c5b9874b0e8e157c38a838108ae11646f78bcb163e210c14a80f31cea00f417981be80a3016c09585830aea2eec1948051071a2b8401d8df680a3016c09585830aea0ca45a2805100e22b82194cbcd17761c545a2849505f20bf426f8b2d091e0b4423682a514b2049c1b787348257125402d8bcd00022ccc26f8329177614dc1a19035108220dc0958b2d091e390c6f38b448257016c194834316e601c45708051168a37445b1405180022ccc5e68bbb0a6e40d44218dbd004e058c13d8841106e157c24a8b7300a204ac75d8b1f0546359c39a82dc80e301c4751434380b62f341948bbb0e2a157c24a8b7309be0e341c38ae1174a019c208903308260d8c5e38bc1160a123c82e8d9510822d1441b822b00ae0622194c00d16e61d343a585490a5a0bb425a80b711750bb65b988b1016f07645b1405b96e643ac7548b2d00b62eec05b82ed01c62ec45b9832903ba04a4570432989622772176cb7300b62eec8758bb10afe0bb43a6874b00ce386c570854907062e2a176c00d16e6016c5dd80b721d62ec42bf874d0e960bb4570838307122e2c5d285491c7611041a142ed96e6016c5dd80b721d62ec42bf81dd1cfa392475282ed1715016e7548b2d16e643ac5d8800116660e9c57087f7168a06bc2b1805b06520e1c1c08ba5171610448198413178e2f0458285c50caa08ac42743299d522cb45b983a715c21fdc5a2805b00022ccc0d780670a6e0f0c3cc818b10860a8c6de87d90e4a2f2c7e2832887872dcc7548b2d21d62ec43a387110e2e2f2c0938f93163d0e9e7548b2d16e643ac0948bb086df359c58f432b8e961d2483b43299d3a2c7a193c00d02a21d343a5837506d22eec5c585770a9214b2192c00116660dbc1ba8369174a2eec5c583a720662bdc0b08bc0849f15e43a5874911061c3c233834f06ea02dc5dd40e396e600340d5800116661d343a58b63012a2b840d981ad17762d146e681510aee1e54582852d1c9215245e58b8b01c616fc20a40e397162f0427084db174a0ffc071837f07c6265a0dfcb8b1782000459982ff09c2136c57b8225080e07fc50741a78c7a120a04ec00d0446088404e8db682ff0d74804417982b20812026c4ad093a29e200fc14b0a8600cc7dd401588523122006c907095a007c193832b001a41fc493846b123e13ac34b901b105a23ac3c280150d261c6c36386d10972) (ReplayFast.packedGroup 6 0xed44738903122605540a784b70ac6155c14f456382a6139c80d89230e920c6c74645579226145c29486bb0a5a139c18d901b124514be1da82dd07450ed61898e72874714bc6768d2502a2002c009814f011e158c2d983af07460ed4452855712b1158e6768d250016004c04783b7096233122abccbf198232346518f671985154e27b814088b7002c00e845a8a93332c63a82a5194514de30f85ee8a67184c112452f82a2002c009814f1d223492296c7471b0113062f9877505ee366426c85d0897331ec62f812517ed12ce07690110a0909261268249058d128e1a990548907184485c446d89da1faa235cfb51b223f52234d01101d91166250850288af12ec71f445589f200c2229c44f0232123a20ec0170022003220ac6fd0dee024a208c4fb09ce1e0c7da440386a612321ffcec508c5035e0f880bb01ae3f921fcc4f71ff23ddc1e1840287ef1924321809287c3084c18043d981fa227a05ac09b01be02d475c43c39e5231046cc85fb01250eae2bc8d990b8e02da1d3c5c70af6024a1cfc5b10cf90df619c80c108010dde22484f908e50dd617e874700020a64361404180820ff41a385530ebd00360068daa86e700347d9436f801a32ea0c3c00d030d0da6006912c86cf003460b4363801a312a1a7c00d22010d2e0068bd286870034755432b801a2142194c00d18210c9e0068646864b003452e42f3801a3e72176c00d21450b7e006906a838f00340e342cf801a43f2163c00d1d650af60068f0c8577003487842b9801a41b2127c00d22ad08a600690c083bb003481b41c9801a17da0dfc00d1f79062e0068634831300348544161801a40920a5c00d205104ce006901e825700342fa40e5801a4072071c00d1c3902de0068de4812700342964021801a0082043c6ed0edd01c616a8dc880d3157c2998e6080b713ac27d8e230a060b94719405189d613ec163404f89de3efa025cdf3017100be01b81408053038c0178bbb00522e5c5b984df0096013c394873300b6122c5d8809306ee0da45708b8b03ba00ec167404f809600bc5dd8029172e2dcc3a484df009e01440348bb106ee2b840ee8e7b13ea12cc24584a3156901a65b9802f177602dc0178bbb16e600a45cb804b00a215243a484df1dd62f340388b2d092611bc4f7405197160d9c1b48ba501ca2ec2027c04b005e2eec0148b9716e6137c03485730656013c15e848d00a20eac0434069809600bc5dd8029172e2dcc26f80690916124c0288071010f390482240719d9e2b841b980e5174901a65e68071009600bc5dd8029172e2dcc043806901272cb45e682f905fa0ddc1938ae1168a0b440ee82a51385021e038804b005e2eec0148b9716e637545a2808713da1b4c73887c31b7a13045d88377064a2b82043c02f177600a45cb8b7303ba2b841bb806880e300bc5dd8029172e119c0278bcd08d201a62608bb0809f1d2c3a485730e09012e0178bbb00522e5c5b987490096119c02d804f168a072487f89e121b62772027cb73005e2eec05b804e80b71ca43998bcd08d22ec2027c00d005e2eec02d8bc70ae2012c2338029172e2dcc0008b330e9a1d2c3a387491162277c4f08e490a5a2f2c29785491716013c3e18e7105461b743878bcc80b700bc5dd8029172e187c0288b6300e23882028c02f177602dc5b9404b805e2eec0148b9716e6012c0288bc70ace016c40087c700d22d1402f818916c60764038c22909c21d244dc8675083d01a626f8dd50926123439582de80b7385c1a78b4500ba37545964051801a012c0178bbb00522e5c5b9800116661d343a5874709be15c405b88b113be39242968bcb0a5e15245c5804f0ff2385c5a28dd50926421c16f404f806636f43538162809700bc5dd8b73016e275a017c029172e00045998537009e2ec41ba804b179a11a438a802f0695012e5b980011666012c0d781b3168a1fdc570404b80b62f1c0148b97009e2ec41ba8b730e9201a416f8b4521ba143c028870905460af40258e5080a300a45cb805b178e013c5d8837500022ccc5b1856116e6137c233848d1c2e378c028802715c101a61ba856100022ccc29b87110e4a16545e58843108236f46fd8fc51d623a1c58f8b2d160a03cc15e80690f82048c5a284670fee40e4570405b80522e5c0278bb106ea15845b9800116661d2c3a484df00b62d142be807110d60aec3fb87250e1e2b845e58467036640e472b883a80e300343a5874d00522e5c0278bb100b62d1470983750b0e2dcc3a384df179a122c234871515462a8439a86b70d26154c51e8b8b08aa11646c2826501c6294416b89d680b70dd40008b330a6e06bc02f805b179a40d472b8e6680b7017c0008b33035e0dd42b085370af243743888799031621041518dfb049d013e027812b15c1013e5b9804f0e560b7c5a2802f00522e5c2b080011666009c1bc90dd0a1e15e45e380511e6640e2028c00116661d343a387f90ffe36f44228825019e07f432986550c2a2f02027c02f00522e5c5b984df179a04ac5708379009e2cb4249846f1062275c0288b44809f00a45cb812b15c20de40008b33004e2f3401785610a6e161c18f814b0e8e1d240278b45216238c438885b900e20a8c02d8e711ca22f043e187c70da21b2c6de850d155a176c412407180522e5c1bc80011666009c2b085370e9201c404986d5010e))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c18f87130e3e115447186c7105220ac40e881508e61b34086811512c223b418982d51e751c7e191831f14b6364c22a471d89de1c4c38e88df0e4213e438f80308e43018c450471f86460c7c414881d08e6043408a850b11d11c7648284f9006220ac40a86cd12291c66191831f12a2258c27c80311052207423887178d8e420a38ac15d12491b3618e83230d991c4e18e83231f6a1a9c704470da01a349a1c7c081063a0c7c077838f10061e8a384c26d20291c1e1e983b9078200ec0a845098a12024a37dce9311151ba622683f68d9b1a7c277845e858301fc09b4231831e0b5c18882c104620942364c13b10e6042a362c2b902911a5e349871e8c47141c8088ffc8b8b09b416990c91f560082278c1f104e6088430a803f00410e161c28d2906da34c21c2c38506f2346a1fac3f51d7e371a266c1bf044506e6278839c809f12b47da804f110213342c141b784a63de20c6c4eb1f163e0a02ac58d00fe3e8432f813501da06e40db871f0e3a171431180550a8206320ffc7870f961e942c6807f1ffa3e840ff81b88d0f0f2c27a874709c603748478d991eee182c2fc868705e6024c761835d1ee906b60d681628d1713a41ce466987e20f1421345f5816207b43c48516854b32dc1528c808ba32fe40d68c948b93010c467452f8b8e1f4a253c54d0b92024a005c00b094d10e600585d0874f002c1d343f780160fda20ac00b08290eae00583aa8787002c1e143f980160fe204ec00b01390dce0058372830f002c0c3436780160d9a1d1c00b0d150d3e005834e8697002c21c434380160d2a195c00b06850ca6005832a864f002c19442f380160c9a176c00b05e50b7e00582ec859f002c16f41c78016071a163c00b059d0ae600582c6849f002c15c42298016093a0e4c00b045106fe00581c88317002c0df41898016062a0b0c00b0311054600581608297002c0a54133801604ca095c00b0255039600580e4829f002c41940b7801602da049c00b012500860058020803339fc3ad40138ba64482005c3a3035600640a8800b0026053c2fa43a380320e8c45643e78ce23fe21ecccb3192e06b45fe43959a2232cc0d78c9682a70f9c37d8c8b0362327200cc395003219040a88153062e316200cc0191236225448583d90cd21a5c1ca831702a2002c00988ad1b0214a42978b448d2f0e5412988c7124613ec34a46699b460e52297c1ad0d2d0e5633483d90cd214bc49186c91216225446b830f09d60e52334d07f12460064362825902a2002c00988951236235c456830f0cd223d42788903011a10c41ce807f1bba20bc3d280ed04562f82334c0c30c1219a2365c5d30ced1b1648186c90d8a235a364c01912351b1644a84eb04ba231c1838feb11ea13d436286c9028e44e483789230ba612b402846c9a0de199c80346c5827614bc491830f0d8a401c30f84ad19a51b160058013028e050c6c08b2d163e049434bcae11da62dca34ac43b03b519a60a9814f0449006600c88948cb316bc01444a781b2034c010834b094d0b0e2d8825703ce00e40f042bf85860afc1804655829e00840fb80e31e560692323c2731fd118d637482750595186e26b83531b12050c246461584aa35fa309c4eb0d4221a43f645ef8012001409145d18696423a2e1c3531d310ca616a832886eb1d2c1ba4377892e0dda1f0c00107c10df627a837c8b73157482e45259be2149220ec0090839142e16a850a8a87150c84442bb85ee0aea2bac5fd1e7d14b60008b308a530004599451f806a216a0e3c0bf038d10e63a38438864b147c19240a3801e028a194c3110651069e22081a6868332d41a045258afa3bf20c3c2ed030d0d0e18a83428a2f0c1c853424f85aa093a245c001219d116e06d885685770bfc15d44179afa184406190c71ebe42aa1dac1f10ed9055625b805081231d1c18040198e8e360429780190a4a147c0a9814f062e051c04881550ca216e41da82250ba6248c46b890b07f713ec7cd43b5862e0c4c0a2814702aa14bc1fd85250a3e19447fc8f7710ca0ed43928ccc87f7149428f86510a521c1c7fc8865076b05446578c7919de17bc15288d482ab324400c40918032324407e401d89ba105c2454019803a002c00c80c5226e14b418b800b0032007406283cb0a5a04fc3a385250a3e14bc0a3865109c63c2c1fd875c803b1d1c1da84f307962f3c00e8401087e149428f800b02a6004c0aa852f06020c5c0a3825d0ca20e8c0488612803b0ed427987470796138c28b800b02a600742948155060211441a2814709450ed62e18575076a14940a8814f0aa617440f28f77052a116a2e8d0491ff1170e1da825b062e14b22bac07711ea240c27484310aea03bc3d2882f0a5a0c6c76a89228aeb02c446343b58016004c1d1808d09ee05041d18151029e15d42968147115a170c1da819f0e5e3dda1dac013076a1e742e8461382a2053c2f78719115517de14a82dc8beb023438c45d185c2067a1cac43b072916fe405851c8b7310a47458431087624e2142c2850edd165614f87310531164639587230541127e6c8849e8b07202c2b14575862614b22b4c10d08e512ae255803087470e8c1da89030ad215d47bb891a8aeb0b6446e82d71c56239a2b4c2d90e622374005801d021604142568c5a8ac712b401845578ba63fe2297c749063636021dac3a30a5e) (q (ReplayFast.packedGroup 6 0x244131874114da2a0480c84e90a0a20b43d888290fbe07c40c18a4503e2037484781b7021a2724256879b80fe04d20c1c317061a0dac30f80dd211e060c128479986321e3a3cac60d0bf6024a15bc4ad056d1e461f480ee8f1f262c07e878102721e3c4c5478b85a6059c136878b1fcd1e3e3b184e920e629b23c6c2d302ce09b4641878ba30a3eac3d481f3020e00822ebc6210bae19723a0d0730e811e060ae8138873310c41cc477f8a263b823bec44b0b7d1dee27585051b223f2a3bac5b10e6d1b8e3a58dca80ab353412f8222806300c402a401f8062007a2eec0310bb91b2e018877e800700c400145bf806220822afc03110711436018850c8a2f00c43bd444b80621df2219c1f306850ba631385e10866218432e82e905ca358a1dac1ed0a2d0bfe35786b705bd0bf604087b483ab0b6412f41b9806206e434080ef0cbe01fc2af8d5920b506e60408d72827304e453c418584aa0ed20afc31302921dd41a184e105fe061209cc98b14fe13ac09c815f225e46445368a0308623f2c2f680b110fe2204404880b03aa0fc20afc4eb14f610ec0af8a030d2a02142f184cf203221fc32788091fb629b20afca7b087613ac18c90190a0a20ac6ae815f06322a0480c80d70876423c06e831705fa29b40dc8029087e2e9217ec4eb0a0a20ac6ae81f10bc231f43a882e50d26377430f825100de048c1a782fd00020a7a09cca7f131613ac09c8a7b0ec610ec2df8a31060a112c50185e307be3582225c5bf1462262c53f84eb02721d8c2258a6d218e0404027444b94f610ec2254683861635aa2dfc98b027229ec21d8a7f0d0602142df88808d07262c53f84eb02721d8c18d874914f610ec50181b914da112e53d85e1095a0ec41efc61f1bd906e686384f52016040408384ad058e0b3c283810d0eea20b464f87b120aa04bc0408a60827341fc50e8a7f13164064540830f02720c1c7f58a6d09ea06e421b8a61088213ac2b184ab14fa16bc36541b989d614146ee882b105e187c6ae87a5200e1d5406385d3216603aa09cca81140630f453681b91056357409c815f9f6a28c209cc03115020c3c80c8a03187a29b40dc88291ab61da427584311bba18ac314861f105e1e944158d5d102a23ec09c82e702be03b407780c9019602bc256826f1c02179c1f4845f0d06112c7dd426f80621a04352869f0fd22084411877d0dc6112c8c6415f80fe272412c8081213e298209cc03115020c3c6ad8769140630f453688fb0e861d543a985e70d022084286878102be03b407780c9019602bc1ef877d0272112c26a415f84f6280c03f89c902be09640b38c92849309540f88317213626cc2d28189049a0924083911704de137c63b4789a01609b416a8faf1b0e10741a782b914ad1e0e06191488eeb0d0c5ed876d87a60612091d1171aea048a3b1ca81143a18bc53d475f905614723aec30709551d0621d8431155d1cbe1828c7c8d9720a44158d5b1aba1dac3aa861f0d951cb66878bfd1e3e342a395c1bf09e11c868008123014603cc2a944ab9f0e364425547198b5e374a241c1bf030e168c33b441783e2105c12984828df71bc437380928c6307dc1a144c18c621302366c60d0ebd17561a983cb087e107a239c0a70202154a018c03112090df621f83cb0946138c1be83fd889e0b1a1c7c15102910cde0a882ce86470a14833432186a61dac3b4861f0d8e1bea18fd1370b5e110c02083b8847f08fc80683fd0aa50c7605e80c10041074e2a385450eb100c62568030824b214c1dc833705bd00c609281d3120a00c43a284eb11fa13ec18e8323063e0c843d68503105620bc40a88050d9a245444b8aa711de12ec1a98b8c8063049447e8031123908fe0228d671f5a1d62018c23f0202074c48284fb006108fe0e9890509f6154c053823f121a11cc47b889708760e3c809871911dd08fe0e9823f120911ce2398896847f13ec89b84e700821752018c31d0646139c11f80308e3f0d7c804471d832e024a1fec3fd0eb11c567a4849283a7074c38e871512391c7649289150d9a1a7c40a88670faa420a389c31b0e02369a0e9c12503a6249448e890511fa1c4c71e890c8e271bb43b7861f06361d2444b843b0762174c2f085e311ee1c4c4644719818e128a389c0c3218e13d41e5917d2176138c2038ce9044a113c022811f01c519fe2278119020e3ba20e9c1d3063a0c8c7fc8f770d2605744aa893f09ce181422f895d102a20ac4aa867f1151074e38c8ff91eee174c349815d07ae1c4c18e8323064225544ae845f085e074c40c471987ae0c7419183211ff23ddc0a585d300821c4c349845f103220241f5871d12861c644aa471d885210ac38e907b12951c7638c892d0976403a38cc637010d1c4e27384ed1269127e275849f0fd9175618e832306422e245c387ac88e70c7419084e908621752092c12512090e5e3498f76808313dc0208553008a417c1a3854f0eb10e4e398875a824b1c4c27e8467063a0c7c273871907262de45ba84bd0742049456443938e261c6427384fd08ce0c7c1c984bd171a1c740928ad287271c4c38c84e709fa0c7c1c981258a060c74191831f105220ac40e881508e60494230439387262e341d68acc87270e4c1cb8ad28e3b019c7b98e048e33139c27e874506460c843d645d58baa0fb2389c7150e321c744aa84f909de) (ReplayFast.packedGroup 6 0x14dc158825901da041416040ed93a238ac4df4009a11e023400284fb018e09dc0e5839d105220ac417830f1ab61f5c6ae87a50cae0aac19080090e3e0964076807f01022712155c2e91f6a2a32004d08f073a0c3c27d87690d8e1dac30f80bf01b6051c06383210e3e0e7c004835d090606942664009817e002424984d702821b240f582fb05560b421cfc029017e031c320835d08260e7c16d8095097204f40218f49044e11340df4641817e002424984d709ba11340a0841f00861b2411381eb037e19bc1558584899b0b4417d82750999120e3f882d70c6a06fa13bc0c7211e13ec163844f03960e74414830f1ab61dac3b486570c3e1b1c229849309760d7420c84130052138c09e80ff04e609dc24186408e3f10dc68c464185d20ac63da8a8c851304640a8810b0176050426c80a483f307c412982b2811b00143a384f7008232440fc808d0242046408f81450286105c05f859b0aa6010c855860d0bf6190412f82970816111414484bb0561190627b81f101223ca47b7408d9922423c12f864102920bd418486eb06a602342228095017e0a5a375c4fb039620a46ad876b0fd21da2046c35f06a6105c0468445089e0a5c09d80fe8c833244847825f09ee1904226844f058e02fc2a986c900860bec0fa90ab0c1a1bec049835d07321244187830d0726405450b46418e8e138c38a83d10f7107e60028c91008213dc3a381cb105620540fc908b0e3e046408f8145082e02fc0b4859b0aa61fbc32087590c1a17ec37d86eb0512146c3f942898ca20a2404946eb88fe0d4c20584ad0bbe1baa38fcc9109ee0524184871e83f3324427b8747028603740fc87590c1a17ec37d8715088e11342278093058e0d741cc80bf09220c3c2a984950976286c50c8101211907e606e8c9109ee1a4c1e186f106ba0e642498491061e111c24a81f914291fce2cf82790f8202441c9820f03d10a2642982890849190612986408fdf324427b87470d5a1acc7b291290df6024c1ae859f0f823fe41c9887b03d11f0674983bf1bbd1c7e1e183998de20d7476583988b3702fc295c0370aa5105e08580210176154a1ccc6f106ba124424a84bb19a6111481e41df83ea0892002c1cb095a20a44158d5b1aba00141cc81212116031c0ef82e3211e0e7418786571ffe334c20b86c70c3e0b3479b849320460b7e26e852a83bf0e6484580c7024218740e5882b1aba20a46ad84ad211e0e7432b8fff0d8e105c16f82c7089e077a20bc2e9151a1fb454542df84b20acc3f882fb03ea180c16f4399895a0e6420887c0800b12b420b87f71eee02dc84589f1000a113c08c81df8fde114a002cf77016e422c4f882dd1eaa405c20b87471eca166c00280bf02d21fcc6d785530ca2077a2cdc10b0e3e154c30f80bb19a60c241c745838b06223216fc7fb01260b7c2cd835d0cfa110c81147fb889a1a423fbc2e317ad02de7bb8f55202e13dc05b87f683bf00dc7fc81e503be18342db887b06a63cd238fc10b0aa602ec01081510e3d1fde7bb84f70e8e050c7fc860d0d82113438a47f38c0e09643f8c0bf02d2089a20bc1f1062e3ddc3f880911eca04648474185830a105a15fc0bb057d1fc60f883110dc63ddc7fc860d0d811fbe72784928fd709cc04847e98d8e187c80447e7850e1f84378863902fd1f860df81870b462f9a3ecca2f20120d4c1a48a2d0fab0cbc553439d89ce289450a839d14351f4e53a8fb5145d1f0e03b81de87330b7451b861d07311f0654884e7203629323dcc6f1016d072e27d81ca864312ec19047b59c5629221cecfb51b220e7231fc63f21c11e8e4d1842f13511e664c28e2b12f90c8622183208f030b1c08f876d82a211ae071876c87330e643c08a3a873313ec1cc8a4314562934218846a873313ec3c08f83073228ba3c0c6a31a2d0ba65178a3514720ba450a443592e626544c784fb0cae10d46ed8de88e833edc4154721896e2d82343c011000a042a334c61f076119060f886c901ea024200bc01701ea3d5a1f6cdd9058105be25684b11565018635880e505be05bc42a83551c96018420f855307a60d3a0c1ca790272060c89b898b14da10c43348a030f022a04345882f0f4a425c4e4818302720fb43208257217a0374390908e87db262c218866914061e04540868b105e1e9484b89c91056201c05884e9030604e450e82fd01de03ac1878a6100ee031c6ee84430b66187c2118855078a052c1f6832d18a919a609c8c9103050afe05f80208307060c15f41f9820a118a0c1c98b02721e040c18a0314f610ec5408741062e19a453e88bd1eee3fe482c85d30a9a20a441783b11ab607fc30f8f83139229140c780dd0d0e09440fc86168cd3262c3c08183203229ec21d8a810e8219a43cc8a308f3b10ec3ccc51d105a1ec43c7d08f021a12b43b1c105026119a609c84f70e8e1ad482785d30cd20b547f3826d1f5e361c0fb834e8cd304e44c5843b09ee1d1c522830d1f22187c06e908f0cd20f2c76184e301f6327a334ca030272262c53680a309d202c434585531056041c4038c9f0cd11d06273876281071d1c7f382d3010609b42acc1f71b0e003221cc0b10bca081a0c1c183057f03f44c5418382721e3c20b898b0f32060a131c31703e21b8c3a380d701ba423c21c82bf017e0944020855305e6010c0e986b30c1a15620c1c1f1062e))) (q (q (ReplayFast.packedGroup 6 0x13147278d892132124c22180470b8201520bfc14109ae154c246848f06be17041b38171053d03b60a084db0aa609241d181f91aea05c426690aa81bf01cc00a80050cfe04241d180ed098a0b1c72782cf21160bd417b83091fca0d3c19484e70dd629dc21880df0766110c22d833f02ce3ad40d18fa902fd0cfe10f822504be39540e08f9e81bf314461c80df181a02241708d0a865319fc08482c71fca0d3c7bb87bf0d62087c11286070f2a097c044819908b50bfe34f846281db001433f8109058e03b2093c10900da0d6407189b3025206fc11240ed802a0014039908b02920bdc7f2834f06be12442468bef089a220a039c015000a19fc8af80730282135c09384bb01da075417f82c701aa05c40248591012a124c16c85c51b42104c7ee83c285ff0e8c0fc8171012a01220ead00d068103b625d84d902920c5c017833f0fce1114076824b1b1202542bd816703bd049e039814109ae001400a867f091a123c17f82c706a6104c0b881d505f6089419485df024d0e7e16c848b04be087a17fc14109ae123c24684d902920bd417b80a503aa0d7c1b341d582e21ea4392829e80e7001433f8109058e01cc25d8de1002a001433f81090746457c0a482f7005e3f943f38367088a03b41af8c6f223a0252039c0050cfe04241638072825300044f14073802a001433f81090746457c0a482f7005e0d1c03983670fce0d7c248848d17de1bc40238d6d03bd01ce052820907aa1bea017c2f705ea05cc893910703aa087a00ac0050cfe050c05b801508fe01cc262802f028213641cf81711b1203861d983a5009101ce00a847f016e050c002867f097601cc0a084d9073e05c41558421088a0bfc33686651f11005605b8143028a047c09080050cfe04a400a8073028213641cf817101c207c412481f9044a133672a8d0c81c3001433f8143016e01cc0a084d9073e05c4011811f028a04a413d81fd095a30ec6298c9b0136038406f8d3b1826339401d8d270a861eec3cb80b907d2351433984cc8a6f12b46724073800a00be0a18278802b001433f811f028a050c05b812902420a1c13c814109b20e7c0b88015005e07c412481f900f6089430f82f30ba61adc2a28735091210842148a8f095a0ec2017c67f028602dc0a084d9073e05c426b8287028a14dc155807303be0bfc3f0802f0681077e328804703bd005600280b70cfe047c0a28143025209e40a084d9073e05c414384e7024213ec2a381f103f201ec112861f05e61adc2a287350d8e12243b28421002a22322a3c0050cfe050c05b814109b20e7c2738145024214dc29d853c8a6f05c40a084db09b20a1c1a9835d0a6e0bec14f86b706dd14de0b885a5044a14dc0df8047084514f605b814109b20aac210861f0852377229dc30f1f490e7e08f815101c6029213cc109023104a62a981091eee038c1478090816f02ec13c4005800a02dc839839e816f0014094853b0a8e0e7c7278f770a7a124c05b89f08a7b3ddc80b853c8a8f00141cf81290a76151c05bc0b72115151e7bb901713e2123c29ec44d0f2a3fe229dc12102860b7408c80bf0a7a11fc2628cab006e0ecc29d453d895a0fea08cc11f02321db2094c00502520e7a29bc6730889146e22782730e2a04f47f441279a7631940938c7e899b011c12544b9858e113c7a4848c890710dc2188a9a882f135c227853c81db11142ef80ec877f371c01b83be872716742d48092805f0d4c221861b005e0a2a094c4f7192204a425d8393088a0f0e2ef8d0a825313dc09483c306ba1bc424841298082324427b8119023e050c20b859b078604a41ae86f1088a16743e043fb85ba343a1d1c3170d890e7e51d8a95070b041402742e98a0e404407741299ff217ec3068f7709ee3e5c1e186fb08a60ba4248836106b2105c2ef859b1a7631fc0948c0c85d317ec3a38121023e05140a18f65082e21ec05f859b052d001600284f50186431c83983cb187a070c84782b105d2113c04684e3005217541a987e30ca10ba624a83cb0216371c01b80431dca101c214843f0ba6183c2fe85070052131441584e31e9a3574226809305d21ccc2cf857707b227447da89ba86db33e45fe836d1a010ba617481d1870a0742174ca6507f62862158c3cb0562113c271840300510ac613b83cb058e371c01b80431dca101c21f84130c1e17f401484910df60e8c2b987030b020b740a981e518e6343a13bc3cb094600a4271844d089e371c203860f0bfa024c1ae8ec30af212420e1c3cb0232050c0858dc7094600dc7728407005210a4205860f08f6138c76181c5089a187c1798d8b09ce3772076cc0d03863142046c5cd0ae9002608f814302a2038c744400589ce00140468009024205140a180ed03960e74414882d1ab61ec432b8277056228d213bc289017e13ec187876b0c3e04840868321095a09dc08082ab08fe368417482db012a2222174c2590a6d0a2608f811901c60a22155c42721320f4c0a08279817e054213bc12f010228b40278a6881db046409084fb03e2464414481f905b603b43638fc70c3e072c6ed876481db03b423f835306ba1ce439e85470b7503b6076830104f23d94289851b10a61cdc25d85ba81db137c81880288013023427d908f0012422c0a4830903960e743758829105e20b46d08d5b100a1ec4256876b0ed2195c30f86c70fb2) (ReplayFast.packedGroup 6 0x75c22d834e801319fc002831b0186001e8058009059d00160028995000a013c4ba8015131213a427d80071922263c848842f105a18b43d8878f12e501ae08280558b7a04c2027c005002a262427484fb000e13dc25685631052356c0278c91209e0a1c06f898f0f2a25fc32b830d12e60e6406e80d706ba047c1a7853c809f19fc3a38f7713221ac435c901b12fe422c189812101c23cec0a7829500d60afc2a94007800a001c0278005000e13ec00a89a5131202344c3842b0a0a20ac6ae80ec800f00144ca800701be023400a81d5000a261c4c4832f0952015469340df85aa1c2202ac005002a023400381d51312261c21584a9134a25fc02a836b0d8e187c06f847f0286046408482aa81bf19fc143908f086a1f843f3835d01aa0b1c06d8493069e02fc3de408d895a00144ca80df2116001c0028015134a13ec02a85030d8e20ac6ae808d01db264c7da8974811b12ec04680b704f21a240a0408d88a605242488209011a0bdc1ad82bf028202941a740df800e12ec06f81210b85037e00280df009e001c25d8015134a015436381432129037e0038005002a269406f86c70dea01544ca40df800e19fc25d814702861244046848f00da137c15f81410212049c15c80e3073e0c04147873880ab388c186897e800f001c002801500a9023626b848e80ab269484584ad132a264480d897e800f001425680df098a03b400a80df098a050c046806d0cfe0afc163800702120152076c61d009e06646a440df86a6023606f808d000a12b430e8d4912f6264206fc08d01be02fc00284e7095a02dc248867f0572063206fc1430cfe123426b81530281023600280ed017e02dc06f813b09ce02341fe8492811b1254363847901ea0ae4773808c81bf03b405f80de81db00140768993070a25d2027c97d020a013a0ccc97b135610444bc404f935a013c4be417f844a089c85582fb05a2070416540ed800a0054273849502fe050426b81430cfe124c076818d8d8e03d20bfc10702a70424163414f84da0b4207ac99500e73ffc4b94015a0e60052017c60f0bfa024a00ac02f01ea005486380c309ea01cc014814f079609dc2058046829f01cc01480f509ea0f2c7a6402f81ea005484590c7018613d4002900b020e00241d181491b420bdc1848e89069e0d841ad814f050e00bc1a2817f0125053e25684e7132a13146298e2319a632dc152822b12e103d686380f5002a422c06184f5000a139c256814f038605241848cd30c3e3b0a0a7c799135903d600a90c701860014805810709ce00240a483091d8612b430f8cd3132901ce2518015a0e601cc00a90c70286030c27a82b0802b00541a98029028613d423e84770e2901d63718092802b01d401490c700e6030c27a80150086105c753408d932a264c4c8897f031a25d200ac143211e001403a90c7028602340398687028e00a406184f507960ac402384e31d3a0fd4674844d08f240142ba860f01261b0c07a8969002a40b40e8898681eb167c39b81d105ae26744bb8e2b1301023603a90c7028601cc06184f5098a0ac203ac14300e613d40a3808d00ea00041be408da18e030c25d84911d3212344298fdf089e105c8948393077d01d60a18073218e13d40a3807505c6053c22780f5011a124c0a98c3d03b9054e0f88b730601053e86380c309ea053c0854075a18e030c27a807502a6042c227808d092606640eecfd70ba906660f88253043d054e06184f5029f0ce46cf407584b21e0a039d0c72016041c163401582a60f64399872909210016002867f002a030c863900b0012053c0a482f71d120d3c03a835f00e501d63088d7d0f7e0892039c015218e0014061814f0cfe402c004814905ee3a241a7908b00e60e8c0cc816703ba131404a917700e9077600a814f094506660a482f7044a087c304860f0bfa097c0cc8075011239948118d9b1e4d06660cc81c11c363c9c2268685092501ce00a80c3000a19fc80580090746431c27a8287029e052417b802f1d120d3c039835b06c20d1470d817f8bfa0f342034073802a431c00280c3029e19fc805800902920bdc744834f074600bc17c8073050e13d41e58c3d09463b0c35f84e3068a187c21491310ba617f40ee86fb08b6124404a849502ce0b642838f2710561a4c1d88d5d1c022a320a7c005002a402c06fc67f058d01ce35a8d7c808f100483a8404802b001433f8015008e04ec05d80bf0746008416382cf06be422c17a82f7061201cc0a78f770d6205fc06f816720963fe20bfc4c5204612344418bee829f422c1af817f05c2059c14f814f0b82408a0bfca9d17b21134249414fa1160d7c14f82990b820b8480484930112113471a845b0d76110c28882a880e70d7c27386eb00e610a424184bb22f101ce1af80730922053c10b8ce517d231720a7c29f0e4a0a62039c4bb1eba01cc3f3844481c309b4381836e81bf0a64170808900ea06640e08795044101ce0a482f50b2a085c66e4047802a001433f807301be154c0a084e709ae03b402380c7028e0b1c06a817100aa12542628e4f01c2124c61a857903be18cc0bf82fb053e053c0248077034610c453b84930d8e3ffc50d41a388d2141a0bfc9b3220e061a02ac1710282135c33f848d091e100c1ae81d5009202542e290d102fd011e33f80ed0282135c2a9908b02920bd417b8fe502fe)) (q (ReplayFast.packedGroup 6 0x13ec3458f6d1bba20a4415882f0aca1b6430f86291ab6201c402832113fe020425a84b3018e032c19787d507220d241a884270ff20f142af853107d5077600281dd05260774002825d189e0a2466e829f04f214ec7b68ddd0da6288c3138a8a853f420c00e84810a6d077600281dd053d0a96132830309a507763a3825d19ba11147fc8f7709ee0d4c09686b50d5a0fe4253852f0b96432c0a381dd06010a7e002858904ba313c1448cdd04f20dac222853b1eda187c1a984bb0d8e3a4c248814304950a4e3a3825d19ba11147fc8f7706a6153430b852f1eaa035406d8143028e0d3c0c08c22851f27dc0588a1a851327ec5268a431fd6285a142c2870d6e024a13cca95144e28347f58a7684ef0d3c2a9418189ee00d472582c70aa6432c1e88016807f0604021803f0aa500d601a852a83a7329c0e94275938e27447f589b684e713ec29d876a84bf29a41c28a2c848b1ab435982ec833707c40cd4227a056260a01cc039044d073e0b3909d044e0784032800d0176073a113c037230a0e6a0d9c1b3192508963138cd2844700ec1a3407d8c4e01f2110c7af0f6220544168fc10a01087e2ef8445098a34ea10bc6f10b09074e0e985b68343431c06181a083c7131429b419d8b8e15c433186508337066c1808275033a1caa0efc07f034507760a181c303b902760df82730139077634684928237046c323416b82d6078a0d7cc8f195206bc66f41d58e7e0ee41e0803b1eb1073e0b390ed1af5068610f81a10446154410f41c389be1a3c18041c189c2222c01440a580420afc05241a9889a1a3c894809283332f74845418d820a12b41f6850082eb0e341c08bfe82a712dc549413f98623a12092c3b900760f0208cc4d7216904262e9907c81e718f42ea40b780061e4a046c3cb0882107a045c2590b4e19ea024c4bb08820d4c2d781250ba900766f6831b19d100261bc8d42800f1acc3664005823200740028749000e1314004802389ea0df2004c0050046007400390830dfa1bdc38084c506ca393c83380db0012012409d813f057e206c33f841b07a2103c16e808b082a01043ca81d30eb2398c2aa880d03560234059c98f085e2622046ccfb193234246798d051c52159c78a4049800e0014011801d210611e437e86f70e021b1c262836520ce035406d8009095a1d240fe804906ce0b7404584f7008206643ca855309c610543ac8101081e074c34985551cc642ac03b81ab011a21c43d1408d993230bc6838d8f19e5022e00e80050046420c38082dd00120c6c0468ded12f633a43d18d0a80930014011801d000e420c380906701b60c6471284790dee1b1c0048749009204f4271841b1bd901262628319095a154c6f683f702ea0cec02483b701160b8412f90ab043e073c72a90ed12d6259c309896c800f008c002906701b600742568007016602dc246844f057d02de00283230e02419c00487490166123426b844f097205040a9810906ca06a2059c3530381008e00280b700460d4c1b280b301e6002400e84ad000a0634380815383fa0c6c18c815322ca042401b8043008a0b746588c9519ea33f45fc85d10525008e0598009003a12b40028ed701e60c6c18c812102a6459484180230212010c022848905ba32c467a8cfd17f215bc2e88e0a83530b7422285df1a0502ce00280b3016f120484140b3800a02dc26b81c31c7e1c041a983650012007425681fd1b4634bc1fd81a9027e050c33f8cb70636054c61d8c531c32008c04d80b30ff1070e05b84d9218e00742568005098a063424481c10c7a0ad20e0c4450bbe34ea0c6d083000902de05b814082ff38d42494009801200762c48004801300240c68199000a324427b87490382125418c817f20ce422c05b828905ba45942a9859b033e010c12f81c303ca1dbc00e81d30dd2138a0bfc31909ee1d240a184b9017e166c2a9817f00860b748b282850387324437b86fd082a1e540e981e5215507060048c9120e6013c0c6800909ee00143a481c120ce422c05b828905ba166c444847b09021dbc206864a8383141c41787a5001241cc0208005031a066427b8749018e036c0a181c1014e02fc09d82bf01d212e4227881b00ee1c542078e6303a610520e0c005031a00240e0817f8aa6050c18d8c9109ee1d2461b87010a36192438a8153089a010c3ca817e838300140a18507105a41cc02083190636066427b874905ba45940e0876f0e2a1924674844d082e024c681859b03a6398a0e0c55302021ec464886f70dfa10543ca81d30eb2155485581e500ee04da0ccc5fb1eaa1d620c6c009000a0c6c33f90730082054c05f81710212166c02441538f020b3a093c101048a419a08cd07f000900262568008800f420c18d874909ea030c863800705620f2c24340f584da0b4c28f40078cfe001a070cdf1029d00260028009002a023630e8deb05ba345a00ac015146e1a9c54840158d461a7c51c4009800a0c6c33f8009227237b430f804f0a0e20bc3c3808d002a02ec05f8336811b2a44539823b151500560048005063644e402780150ee5013e21d843114e1005600286f71bda0fdc0b983190e024594363831b2272141c41687b10f0a1c6c34980150a9e013c12f82e121da087a027c67f009e0434240813108ba349a027c2cf19d204240248d3b0116131200ad0ab044a089c6a681f321da) (ReplayFast.packedGroup 6 0x18ec2e9869304421d7c27487db100e099405883f1078a0cde06e835d084d09964bf826512e908860028a0d12de27e427d84ad031a04144d782212306409c4ff40e9867e0cdc27484fb0a0a1dec154882f105a293405887a50f620dac7fe861f13a216c412b83410cfe0b6419d80c7057203a40b69154868312b40358a38867f001450589fb141a00144b784e909f6141441687b1061a3db41c289f9050e12b43638317067e01dc03f8081135e27fc2d8825705b212ec813911503d22da439d828d05790cfe256813f8b7a04d202ac331000a00642748329027e26540a98507105a1ec402a81530a0e20b43d8882f0f4a02c418b8239133e3bb4535413f89d20014198801906520ce427484fb0a0a12b441687b100aa13a425684fb0a0a20bc3d280b1105a1ec418b8239133e3bb409f433b862e093481082fb21920e3a19cc991045e25fa19bca95132a02c40ee433190da0062194ca0d141208bc4fd4323905620bc40387a50f0e0c8a192c5e506470fc4075865d078a031c30f824a85bf20b43c2882f0f0e3e842c685d305bd0c8684b89d0863f33dc4c942fd8622385213fc27f0aa50b7e34b8758825b13dc7fc812d06610a063bd8a070e5e27e2132c26506060a02148c42f07e50a2e7bf87ec843313ec10c876484f312d429182fc846f25346aa90d2844710ec1488084843b189c19b41dd89d20772059c4430165046e2be9104816b048408d82ce814b038c0524025804a02d2045c6030115075624b8454838f127411b41b7800a060a0c0c1f1036d05562508e6e824b0ae41924061843a071a00cc18100321c7c4c48181003210ac69640198032060421480b3009e0ca40308988803300640c08321000a09e427d82df0862264c4b78991060e17b40aa40b389760d4c2d7828b067607541dc8125107a088c2a7867880c310c483f8322803302cc0c083390032262418f871e80330c8419c8a7701661d1c0c0842914e600144c4871f09ee3ddc7fc85ff0be60cfc0a390d30032010403086c0867f422c89a8a430756199c2d643398166060421584310672261c18fc35309760c7a19dc353097616bc210870714250ce60c08429064210ac21884e912e626444ca8987061e12dc80d8353066e01cc4bf861f0d8e04847404337896e334a198c0e50eb50ca60c0804f0646286c53b8a7109f6160c32b4323885e263a190d07f0167060402780b28553001415442b586660cc43be42a985522622137ca8d04de282a0ccca4d1f9627ea0c0c181189e066450d8a25000a25cc4fb828f03bb1dec7e585ed099e3df20ccc181189e066400282b504f213ec187862d0a0a0ac4414882b105e356c6ae87a506420c24191877b1f32262435381dd01be28ba191c181000a313c15a827909f6141441787a5061e066431682b11052356c190830912de07741c280df13f10c2653a899314160c2453442b58b120662134ca950c5a2a320ccc181189e00140cc826904f213ec1878f6d0c5a1414363882b1aba0ac415a82df94ea29cc3ae8a00856b422c0638005056a2a444c885f514110ad684580c7056a1dec4c980b10a290ad684580db01aa0484189800514163fb434f89f91c0219fc2e2814f0ba6096c81686788563313c15282b1131e3fac546427984f22652134c1dd12fe26541178990833300140c08deb03ba37b483f8989132625bc30f8269131d06060ae81811436289c27484fb0a0a20bc3d2800513ee25cc0cc81dc830305743a38005056a0c4c090908b0302139c02082df01be1bd487d84ad0a0e20ac41787cf0f4a0bb40a5863906ba165c2c281d1032e261c4ff89c5212e297a176c29f054a0ac418182ed0c5a263c532830981620bf2176c1ed151e10e44ca42df85da13dc0638747061229dc4c484fb061e37747b684b30c3e1b1c040871505be297a184c4f7018e1d1c184874509f60c3c6ee8f6d0c3e1b1c38a84ad00820c8c221841320450c8e22684dd088e107c1ae847702662e6468e83db1a710c260a98a0d185a2652176c7471ff23ddc2a686170a42172c7b842b583ba25fc4c4899506163fe47bb84e909f618b47b685d30d2614144c786d3105220ac4c88d5b100e2054190846d130d06660588198853f0a7c51d42b194ee18b453842ab949218b452742a993261dec4b742a5940e18b4506429f8c5a28d2149ca8b0c5a2a4a144c6b90eb109be2f2865c84d30c1c430422f896e13ec29341dd800a0774117826904de02c4144853b0ec213a43458ddd105e187c3d280eb018e0bf409f844322690a2600281dd045e09a413780b120fe054c13c862305d2274c03b808114d60d4c22185b300820ef2137c22f03ba29cc52184b720fe29dc67f850684d328244fd8a01096e13a480d907f141908be0ee8e3d000a0a4c14f874509f614ec13481cb09d202c43458829105e356c3d2832105fa286452081ed22be3fe41378a2c8397290c8af8f7709ce072c5178693105604141328303045d09be2e982a484d314ec27d8293189e0a247b68ddd0a0a20a44178d5b0f4a0c8413480b10ef60bf4534426989f6313c282882f0f4a20ac6ae86d90aca119c4798a1b14ea297c3148307098e1d540408539096603bc2df809b019602b4225826904dd0a7e53b82790162457c7fc8f771476174c34984ad020a1d0428342939c7a119c46289fb140227dc50684e90616)))) (q (q (q (ReplayFast.packedGroup 6 0x1aa4197833305ae1d6428b8a650f6e21042da8df900d2019409d809702d2308459780e8812f389c656810a811f00d40b481e880cb154c8328c56807313a44c7842f09fe20a44158d5b1aba3e1432b897f12e608a413180ec802713a400c8183094232440cd868b105220ac417882d1ab620543d287b11f0a004c04b88e5149a092450b82731ffe187c314862b0dae02744df82d90b6209647ee909d00720194047409d889210c425084e900fe03bc0d180ab015e032c04e81030d960ad428686a508bd02762248461025e044415a409780260b5413687a9224e0c4c89481611e26047408b80e31fce13840a180a4802700640c1819b0d1620a46ad8f851922128404b8a4d14564644345882b1aba13a418287530d3601442f385d911ca20bc40287a51052356c2188711142e14ec13981b50c5626fc28b85b104b2210400985b90886290404087910721025e189809d03e2095404b86e30c0606fc0c491aa813b00640c1819b19220e7400c84e90306066c345882d0f6220a4189882f0f4a207421884a1061e3ffc66986c70c3e084c10c89bb05ae09640af814301b60b341658635032e0bec04e415f84b20c4c0a4810d023a045c1bb82bf069242640af8141006e129210cc61f094201fc07781a3014e031c0a4810d06ee04bc1a4810121f1084e00c818303361284274830f19a618a430f8fff0db61b5c345882d0f620c4c415881508623244329871103fa071c48c8449031a04143d9846113a21aa419785b104b2145c12f87b71082110c115858f0cf614b464c8c6302d2084c6dd810a8337324427484a11326071c4ba824912e60c3c71186c70dba25fc16a826d06263cec3d4811d022e0d0c163846a812f09540f883130c2a08f405d819b0602091c06c84f080b307f400c818309420864218868b105220ac6ad8d5d05520c8c13d829309ee3ddc7fc80970d6221f43ca84bf043e349c64d855b06ca150c3db83551bf634bc1a6811300b232040a18c528527060c7c284e909420a4c19c8a49039629341568e22867335d4192c4bf17610a4e80c82931b8a3e8c51282e509550c8e15480190306086434588291ab63e1441687850862128427483231eee3fe4349860d06720c940f8874706261b8c7b84339894236a41494323855200640c182190d1620a46ad8f851056357421884e920320c8c19c84cb1f46187c172833b149231f4526433b886200640c184a1203209f46c189cd18fa274219cca8b146e357c5484323852609fe6e2827f14290a4e1498a2285530864345882d0f0a20bc3d284310032060c25084e90552092419883230e8e3ddc3c586931b52273c03f815508e603ba191c4e90306128412483230663072c29d8e2286471a2c4148d5b049210c40c184a1097e2ec43c583231b8a415c5124323886234ec4e7807f22c6304a154c21905520c8c7bb432583961c6c52543238d2600640c1868b105a1e144158815094236a427487b3146d0aa610c868b1052356c8c8801903060aa4178ca371b8a2852154c019030609fc0e38a9084ff371424f8a2484fb06ac03f82e30e59086627480190306128480c89910da209f44c7842f0432187c31389731f8e3c1213ec9910da212844c8850300e620ac41682491aba1e144ba87ed13260e5c38d426586260b5413691272252058479d8117023a04346e481ab00fe04bc0808faf05320dd40b886551fcd092e0da8d52811f427c047422f822a1e6a115c2c120a1089e36e881e81ab03541a141b58a0620ac6ae83050ea613fc41687b1105e1f2c03f82c1096609f411581b484430c0c0ac81790406029c178827e83bf0c0c6ab8fa28397394c3688a4a802720a44158d5b1aba1dac009875481d30f743d6405583ee04a200cc055003208840748f9514ee21b400281cb140103a602a80051402262400c822114ea03a453886951f2a13ec53b40e980aa262400c80e91dda1c7a074c055003208844368a430c7e29dc27d8c4f14ea001450089890a0a0dac415882d0c3e35743d88f990d261f4c256867f01d2031c06980d905720d3c0ef89c705b21dda074c317029204343cd80e9138d088602a8a73096e00644c48221009e141c4148d5b0662290c7c18da314ed088602a801910da089c0ae8a7709ce0882113c055003221b462782211fe229da110ca730ad6290a074c2d904ae0cea02ac0191b460154074842f0862263a074c055003203a4110822f0162089c54785e50a3a2a3c2748322844f006402a80e9044208bc05884e90d1620ac41788070f4a1e1c84b8265064a13a400c89cd055229241b5861f01ba092c1e28226855304842f84265800a00647bb8ff90a9a185c256821f06a60374297422f844213a44ca898f09f61794282882b100e21b419c897f06d60c3430f8f6d0d8e037412583c509ba0fac1978457130d088600284e912de2834345882b105a201c3d8886d13f60dac30f908f01ba043412583c5095a088405382278aae0fc2110c4f71ae20502074c055000a18640748221045e02c40ee8a8d0bca089a117c05501d2001430c8a0714161784113cd3f088a12b425d8d4481d313a400c80e9044202c40ee8a95152208bc4368a4c8443265427d82a881d30014274886d0651015602a842b086203a4059898681d310c4274801910da3bb4113405589d20064198805501d2052c7fc8f7722be) (ReplayFast.packedGroup 6 0x1a2c4148d5b1f0a20ac6ae8199094210c400c80691b8a023c192809080df016400380190306128480c806f00e61d1c05184310d1620a4415882f1ab61f3c3d28f85014a02c484b80ab015e292451589bf062e179418183b1040e187c0f5908f06023fbc73b40af8032060c05184310d1620bc3d29097016213dc3c3882b102a201c3e78829103a1d1c25084e9062202bc0c782d701ae28d4847810d022e004c2e983f1078a134427184750d8e0b2422840d781621794330820518e203ba009c0130eb102be058843104c226ec4e683030bca10e41d8901303d636d2055c431212e02c427480ef04f201dc05580af05ae03261558a16815f097427480af144228642f285b521420812057c29f05da07b418185b521420802055c9b70c5e2732052c68b1052356c7c2882d0f62207421884e90942281c4fd82a5062627dc06e908f021a1e6c4d7809700f7063c16b8231059201ec17985d3184d028e27484a112de263c4ba842f0bca3e6c49b84ff12e625fc414882b103a1f3c3ed822112d20374847810d00f6025e3638d7680f719a4118407389d2128403084310d160a040398269105620bc5468a0b126e0c0c04787cf0f4a179484b8a4d08720c5c1d889d103d6037430f818f04a101be02c80070032060c80c806f1eee1f947fc406f89420184218868b050201cc034882910562a345058d5b0f9e02c42f281de80c325bc4c782911325016600380192032060c274805908621a2c414882f1ab61e947c2806100de1d1c8af807b062e02440e583290eca425c30f89bf04ae42f406e908f2042028c13b40918d1620bc3d28829103a10c47f381f7012e425c04e8091139d027613682d321920d0c71640979412024636885bd1f9101ee003805900c201bc8af868b105e1e944158815105220746ad84310032060c250901909d20cc4189826d008212fc03d80b1212e024451189b70da23f2422482d32192043411c82cf1fa21a4c20e409188621a2c41787a5212e02c44148d5b094213a46e289cf05d209e403b8fcd14cd01ee4fb8dc5141101be03080190306016434588291ab63e144158d5d000e40640cc831304da01bc16a807b00ab2f546c383270c8a0a7414d8055001901ee21884e909421a2c4148d5b1f0a20ac6ae819904da20b43d8882f0f4a205440e808f061e3ffc66986c70dae1b6c30f86291e26043408b807b07e6425c13a830921920ddc22182c71e1d01ee30f826d118a282c04e8377135e0d2486485c5058e3452037c06100b210c400c81830942001c80c868b1052356c7c2882b1aba0664136882f0f4a01a425f8dc51762023c7f381f700de02c41f990971876274406282d3219101be82b8a0a80c300640c180590d1620a46ad8f85105e1e944158815100e10c4003901909d201bc030814b1eee3fe42cb86930ba61ecc2368a2b13f228b437990971376065c31c899a80c31a2c4148d5b1f0a20bc3d2882b1aba10c4250819900e601ec005806107e60c82030c4a10d1620a46ad8f85105635740cc800b105a1ec403089ae80170b5c12b818f0586002c7bc8631129d01ee03d808f88620a3c51281dd13ed01ee250807b0d1620a46ad8f85105635740cc882f0f4a1f3c21884e91ffe1b5c36d808f01620fcc13a830303da246418482d70b62081c13c84430bba3412047c1c7141501ee345882f0f4a10c4274909713ee092c505406f8032060c02c8007203201bc03d868b1052356c7c2882f0f4a10c4048808f1495024627b868b105a1e1425086d10b9e1c6a047ca09212e10244e7407b8d1620a46ad82f10d1620b43c2882b0f9e20a46ad84a100f61b446e28fa3051e27dc17782e50e361a4c8a6875880f71a2c41787a510561f3c2188745094213a45048911144602c484b8303061e3ffc0f689cf19a6081c10080ef202609e436b86db0c5217ac0ad80790192299c2ee850d088616cc5cd86cb04ce1eaa037c68b1052356c7c2882b1aba10c42509019033209f4034827f00de01ce4fc83f3147101be24f840913a101a650483f31521016600380190306406427484a10a0620a4415881d1aba0c7c02c915f13221b447e485bd00e5016627484a10a0620ac6ae831f102a25d401ccf7700271a4c3d9400789d200640c184a120320164009803908621a2c4148d5b1f0a001c0348a490556285c0f8831701ba423c4d9806f0c3e0bcc6ee82e518fa3104526406f83e209446d6807b00de1384091406985aa09b43d49127062644a40b08dc91e7601bc08b82bf01c63f9c04880010a65001e00c8183203212842748059002600e434588291ab63e144158d5d0862001c5248a2b0556357c50b8a4d03e20c5c06e908f01ae02442f780f900423d94037875904a201962e98668800f00640c1901909420164009803900ca001c1318059003240640098183094200e4032800700ea1a2c4158d5d00d227344dd8d5f13a101d60fc800b030101a600c80130306128401c868b105a1ec4030c07f027d001e189868b1056357440a8431094213a45108a151abe289427b80070892063408287b308c226dc349832f05ae1d6450c85fb0b6a05840308553012e00d40b4808f03ca083c0cb807480c320443f5806080cb0c4c345882b102a10c40fe8745094213a4187862f053e3ffc66989090d8e1b5c36d86290892071c0c681050f66118454689cd0d26)) (q (ReplayFast.packedGroup 6 0x286a052c0190306016441588150032000c0c18f770d261ecc51740a38032060a048c00314ee024400180190146060c2508059105220ac4168d5b102a35743d88f8511e629d4521826d05aa0c4c4c480a514020c1c7cc80510d2614e434c85db1f5e0a6c08081290c8a02ac2ac8a1a81571284224805910562054230882d0f6220a440e8fff0d8e1b6c79d85bf021a1ffc1bb8f43025d02961328013138d028e04880030032060c02c88291056356c6ae8a7514e63abc6e28a010492286a048c0030032060c02c882b1aba1f4a047d15d011d016e34f805a811f1ad484082d504da17fc2f98fd902c21dd2003c31305aa09b47d78645053644a4893812902c2001a030c7490dde1e2c28583a902361dba02cc4f908b1014e136912900b1007664182d500c243b2001c00309d200640298431003a060c27c84a10a0220ac4178d5d0f0e057483f8431011e3f2c1ef826e811f282c50383df04750076001815d09d2014c0db84a1086213e4280882d0f6220bc3c387a510522074001801d0e2241fc18c80af22ca02440478a4d151a045411789d102ce0b64051861f0cbe19742c385d303ca01dc077812f014e040485640a3812e1dba047c00300a600740db84f9094213a421885011052207483f80af1bda187c0478a49022a025c841408f8862023a048c319036e0244363876f0c3e0292048c4e9094210c427c850110521f7c0518a25149a024451c40a389d2128421884f90a0220ac6ae80a301562882051c4e9094210c427c8501105220743ef80bb014628aa05dc4f90e5e024452440af863206dc83f87110e921bbc3b7861f014a0ea43c58524814b13a4250843109f2140441787870f4a20ac40a8829103a029448c8a25151a28e42eb84490f6604143548461031a197c32e83e90a2a06e40658e5b08e1029611d80a48157357c50a40a5838e28d200ec4e900a606dc250843109f2140400180190039028e08a8d76803b420c3638829103a128425f8d3b003a04348424091822a1a0a047c5e10761014e02980030032262c250815d09d2262c27c85031056357418f406f822a1d8a034c0150c3a12fc6a44053800613a400c806900de060c4bf84f9094204542818829105620bc41688350fbe207440a8d5d0f0e1ec483f898f085e01cc4c8815d132617847f0875105ca0b9c175869300a610f44b48135054e06c433040538e86207408a84a109f2224c2748101025e11241bb90850d32118426a80f100a61b7c1e383c9056901ce08a86d51aed01be034800309d200644c584f90942140c41487df12fe25d4037830b063225ca037c1150e2e35aa034c0030032262c250806902ba264a034c31522fe263c21785e120ae0ec44c8861f0ee10166136831505a60162030c1670e923f9c0f9831504da44a40b9817103920d0c3b780e120cd01667cf80e50dfe065c6e44055905a1e1441787870b1a1e9c8388ab0806708a419c401384da0b4c0b3829920c63e7a003c4331e25000e2748019030640642508007132a24842188501105620bc3e788070f4a1e1c0098a8f00c201a413d8059141a02c484b85e507e20fbc33083b1040a03bc6ce84d1078e0f242ae803302c601e43db85170006040c135805480b313dc13d874f151e13a40c184a1203226542188501105a1ec4417878710562054414881d00de1c4435a904f0ba601645278115045e274c0b382d91e4e43b415089b302021e54224908508c611842ad86810a7e0cbc355885d1dde1982037c747151e20b43c2818315263ddc16f869313a6126c3c58a4e80d3001c51d899509d200640c184a1203210c4280882b0026018440a803880c32a3c27484a1132a10c4280882d0f6220ac6ae8829103a2a541f98d5f0bc2283451d87510d26415c5498059149e045411789d302ce0b641508101025e35dc04086c714d616d439b405984da0b541328f9f13a5004e003899509d200640c184a1203210c4009805900c2457c50680b104f229ac22184bf1a750186003899509d200640c184a1203210c4280882b00b2205401c8a3a802701643a384e90032060c2509019000e26542188501105a1e1441588150c0e004c8ae8a93097e11243ac86930d721ac424d846308be293c080832f04da35d42a98a6b017e02ec1898fe70f160d0c1b7820d0422274c2cc81af05323b2407a87208027181c27484a1203210c4280882b102a004c51d405989d200640c184a12032001c4ca84310a0220b43d8882b1aba2a541f98a0d00b201840378069149d01be08a822f13a60b642d88259213a073c03b8693025e1d44080810880d309b416a831304ca44a489389d30f163f743a5871c80c3060c4ca8431152a415c5494059952a071c51d405582221de2003c0190306128480c84e9000e0164037827b00aa1d1c03084310d1620a4415882f1ab620743e788070f4a1e1c7c280690e221ad43ac85d3011e01cc52489fb0cc202c484b83f107de081484784d11e5a15a2039c6b50eb21d1c039408f819201ce7f382d50b9636cc87640698e8e060c25f812d1ff2148428c85cb0e0a3f9c0e58d4a80c3006480c818309d225bc4c7842f0bca3e6c27f897310520c5c6ad8f8512fe09b45ea812c80ab01bc02c800709d200640c184a120320184218868b105220ac6ad8d5d1f0a0664136831300d20b540398055011d01ce31782b080d3) (ReplayFast.packedGroup 6 0x44007815d12ea27e471c8a3909d641fc51a843b0d2a178c27c8d611462187c0434011801e009c0088005030625d451d80330122128409184eb20e628e2019cc3d0121004600789750122003c019802704ba004451a4033801e03a451d9137006503a6013800f147628dc71c80e91471009e007802681cf1bd460f40e589423392066cc7919b211bc6774027947625d40198027036e128461e8a350cae10ec801402792ea28ec01380e51469009e4ba8a3b006627e422081ed061e236c89b84f51c7228e427580cd1462128402c8cd31c460144414882b105e187c314862b0dae174c2f487d70f9e1e9480385171da2031c3db80a7045a080407380270359033622083cb09f6012451684ad0052020421b8cd309c612cc30f80c71e1502661b48cd0802310ec66e843f03c5003e008800f01f2001400e831b0e920f2c27a90c70ee6138c0838ef0801f004418d8749001e00140309165003a015e80583cb09ea030c86384e3020e01346eb82c708a20b3c18085130d5e327c44286bf20aa370425e840707c2083c14d8e0d18560b644b4400f803a015c0ae907f001e13d41e587490a160b546418dcf10ea43b47848f8f2175003e1e5874909ea138c18d8dd70602003c833894d1bd9003e07d800f184a114202bd07f04ba1c4418d87490ec2119c00c8103010e19fc01186ed20160f2c27a91650c86192416384ad21aa0b3c23d8285071e31146548ce319c2026405e80570ada1a043708c2b019a1e7c431409f89ee0c6c3a480bd013e154c0808e8d02521f0c09b40ed92d226bc4e6869513a103a627d84aa81ab187c163835d1d85004600e801101ae03a2008c01d0236402c07680d5025a04e4250830f003a139c669861f09ea402c1e584410266401c0468dd70022041c38c8141028e050c07f84df0602204433b40d5823603b400e84f52016035409c80050cfe09742738b63095a33941878cd30c3e0f2c16390b681ab0c3c25080d51326263c275822481ab1284805807b09ce0c3c3178fff19a62924363861f06260b540388f1301aa0452076c0ed024d04ce1639006824f049c09c88bd003a139c1878fff19a61b1c0e5861f062609b48038143011a0b2c16882d31e6d049e09980ed027222f40934133861e264c4c7899109d60872093c4e702473ffc31786d11515046e00e900b0236048c0938139025b0a1c33f80e0824f265454a8c3d09d601644158d5d141a07b41838f990eaa1a4c2e9882f100a20ac3e784f520160f2c2208eff20de0cb405380bd0402055c1b980db08420d241ab8aa714d5048e4ca8a95151e048c0028a0d095a088a091c995151e10ec54a84eb0272406425080590d2a20b450687b1218e04040aa8693000e43dc527411b803a2a4c0a9811b01db0014076411b952a046c5479019187a1d74506411b89d6265421d9059044620ac5068815218e06dc0808096822b0f2c2118ec3087e3bd2084c4e1079d040e18d908b186e1c4c3808121029e0b4c6f840f189f212aa074c0f101d10326080813b0892032207cd07f04ba03b415b40f58e8e00640119137095a131412e8ce481e7006407984f5034d03c6839801c81d3007489b825d01d20ada051c0a30eb103be2c58cde8143097415b409f813e0284093814081db0064074c67f2016006416384a3098a12b4672825d0882401c33380c481cb139c31740e3a26e0072070c441058e031480386bf0c020e9a06bc4f31f8503268cf8406818b13d41e582c720de10841af831c817f339c3b38bf0815f02bc05dc0bb02ea020a05dc37b070e0e2460140af98023022055c49d02dd0296063834320cd028e2fc81fa807f13dc7e9803e812f112417f40858622063c16b81610591020e68f8d370706302a02ac2e305fa0b82029ccf918660f94685401d812205740018a750006024400e804f003204e42508a43022a13ac02c882b1aba20b43d88989045e271c0298a7305b204d4098899f00ee040452f81770b6a093c0428167213a0794129916480a713ac02c882d0f0a1a7c24d404f8122057400c800314da29d40e38a2e803b0244001801900aa00748af84bf0306025c0ea882b102a20a427b915f094213e43a48fe704da139c4c48a7314e2014c224804f05be271c16990c91f56020c12e8b4f16a213541e284e30146027c06240a385a6154c13b8101020e02847e8845118561a4c0de8ca4803b015427380190122060c02c882b1aba09b418a8749000629d483f80850f1a007476c82b680ab02440ae8091217e000c00c8183145e29cc24f8a7480a7025c53890bf14e60c5402989c7015e015204bc4c11bda420c31b86f9039204cc144408594e20214500401d85aa09b400e8c8303ea449c357832a812300cc0018a76806700cc00180190306290c03dc4a109f60c3436e80a50992388a019c0910066028c05584e7000629c425084fb00b220a44168d5b103a1ec432b8a1b1312013c847807b021a025a03dc31301ba423c03d810d0f36271a057c43b131102ae0518033000602447bb8693094229cc4c486d1009e1e82019c4e70006024400c813900b220a46ad8f851486000c53a800300b220a46ad84a1105635745388657003202145008a1b0066000c3e9409189ce0242052cf85022a089a048c00314ee024427d8003003202948af818300b220a46ad881d14e61b446e28fc90b7a))) (q (q (ReplayFast.packedGroup 6 0x8400e84e70a0620b43d8882f0f0e1e944158815020a1184196805b00de293202dc4f5087637b430f865d0ba6101c060805a80bf00644c9405b814e02f405280ea809705741c28a9104f6007425b804b0e9237ac01182dd0ead012e025818280af01e406581a280ab0b5c09080e6809f0c0c0ac8282809713e42b184e70d463b143d9400989de0022024c049016500ce27e8ff28063125405d402f8a260212015c64d066d009e18980b4804b12b40684021951a00661dd81d4801b432c18e40098d4e3ed470384648003007413d8007225e09ec0038da304f6001c004800104da0c5c3c48bd5064d00061eb800904f6001c18b800105b2402c006826103fa07c406190c7020e0a5474682b90a522c1457b8bcb013600ac2a0804b02c9003613d8007004e060c0048001094200343998ce4801b002406b800105b209ec003802703060084012900b062e0064766800d017e0904245402183e2068200cc001003209ec0038a57004e060c805800905b2035c250802106e600940068efb00ce082c06640218012000413d8007004e006480584f505b23c6c0be8fe300421cd41b884bc804b13e4076401984f6001c013818300121cc4072400d99ce06cc5f8400184f6001c00c800103e2094c0618d7a8003006400480d704f6001c01384f52016009400085b50b3e16ac25e83450e721c3c138877f058a0a72000c01904f6001c8058025083a0ae452b800d0322002401384f50e7e12f48778089000201540f34025801209ec0038019004e13d418b86b70d5e00942da859f0052024c15e83cd1bad009600486b704f6001c00c8027030612848058317005e009406980d904660d3c1ba8362804b1abc01381ab0e22009439e8d4318a61c3c8a8857f0326351c6978cb700be217c72d83650e19009652b86af0d6e402c01380d70e4612f40188193004900c618b82bb01261d345ea8363051a43ba012c4bd062e00c4012814880630c5c0f280011b720c0411a899a805f002435786b704f6001c00c8027030612848058317005e034c06c8143069e0da41b3837506020af4019824304823a54672872307421612017c0090d5e09ec0038027005e1cf43879151183900be13d8007062e002406b80310d5e1adc27a8027097a00bc0f081e903260ecc1d68508805f09ec0038027097a0c5c00480d70d5e1adc0008db9057a013c1d083b30d7d006613d8007062e402c00c81f10186431c4d98129020e42ac092802e8033402c13d8007004e002418b826100b60064030873700ae2162030c02121ce0bec13891510499016e06980d9069e026200cc27b000e002435b817d211e09840c1827b000e0c5c086814314524614080801880af0bec72f90e680ab0c5c84783cb193e375c7508ec2803312842738059105a1ec40984009803a002413d912f000d002613d800701ba007413d80070032015c233800900a900960e681d71a65002623384bf095a423c5d88a57013a13d41eb800902760f2c6eb88750909002662981ab028230ec0838dc3193e304c6978d0f004a0764004405584c207c425f84ad1762015468740578032119c15b405189ee21d43ac404f832616840f3403381b2034c18b81e903ce09040b68362806305346b2401984f6001c0c18019004f0c5c33f900b0572295c1c740218a26143c38740138e923a9a001c3d700050046095906e801f10fc25e4007800e003c50a8013030613e44b98a21087600c40138a2320b220ac40a8829103a12dc0398011142e41cc16f825d097e26dc1698cc4802725cc510843b0062009c5119059105a1ec441784b700260c6c3a48005020627dc12e9165142e088c0ff8a25136e13cc04f900b0cfe0e3c01080c700da145405380ad015205040808131021e00cc2fb80a31d1900ce66087c5194500c60018a1a804f004c2c48a21030613e418d874912e60574512869513ee01848b280568027289c0488027144625cc510843b20b220a46ad8f83142e20bc3e584b70f4a1e1c41687b10f0a00c44db82d31056205427380330306004c0504033800a43d2013c973144210ec01981830942141c41687b11056357440a807b142e0c4c27a84e7009e009c3a3904f1fce174c30585f921a60ec40b0861f022a01c2027c265002626da019ca2109f625cc21d8005050e037c4fb853b03b62894279904f201619fc2e9860b0bf23e4406a8092800f41fc0034011896e289427584ab012e45cc35e4007801e28545138091000e288c019801113ee013c8398a24809f288c51381830da212dc02d4033944e288c00289f70023004489b8a24802313ec3ae400792e6035c51284eb002204e4250807b00b2285c415882d062609b416a88151aba1ec40138007224e44a413286af012605844db819700e1009e16a826d0626289427589f70d7a131c02886930ba613d47d781090191004606b8a25000a1af422084ad00a2174c805867f0189003e0078011004e25d40028183009e12848638101006628dc61e8a3508764164415881520e628e427380968067013c27a80c3218e00140c184a120fe28d421d83cb0e92138c07b84511b8e1b9420380650edd009e0078975001e00440138033009e0c6c51b89f904ba28d425b843b044628e40438467097e336c21f8a2d03a603ba043c00f1472009c07a81828067057451b8e39147203cc0788182804f) (ReplayFast.packedGroup 6 0x5418b82f900061a1c00280010296003402c8025002a0c4c001802b05b6008c18b80171b420d7434380211d3a0bdc17a800504b201ac159844d0dce042c22987310d2100361e584f508820034023402b8002000c34380211d3a45b402c40238002001c00080030d0e008474e801506260c5c00285b105b617240a3813b033e19c489d825a802f000400380170002000c34380211d3a005418980050b620b6c0a3813b033e19ac33a8424802f0004001868700423a7400a8007028e3da46f08016804300140108000802b00140008015004301240034015802a016200ec007000100560008007003a00540228037038a00040028015006e011400e8023007a000c01580210b6200d406e8081095e2fac604867104b610b48be805a806b422c16d88890c960dec1c48bf28057104c0a4813d0815008e32c808115aa2b2c1c08ad6803b001425d8029000a12ec00a801d029211fc02c8005008a00dc01181d0804f0b6c272402580be00c402d80670071008e399836c803b04f40158001000e050c06e8015007a010c0018687000a00742cb87330b621c9c2d181a509263a6c22681c30352024c12d85cb0a923324025401d800a12ec00a8045006e005a00ccbe5001d005e0e88058802b000c10a80050002389c0858065071e423c09e8015002e138c6dd8f490e2a106c20782370de21c9c3738007037e19da00bc4bb0051005600180651c4e100c01484b8800b000402b80050002000c00380150e8e13dc020801906a6110c00e8023002e0b8c2d983bd006a075c16390cb083619f200ec01d08863bb41a984f70e8e050c23d913507a6054401a83bd033a3fe200bc001000e00642218353000a00540208017077a0f9c2d98be300fe00ca00bc0230002001c00a801908863bb427b8747000600d41638ecd089e432c38a83d108363ddc4f886850626009c360808b002d008e00080070032110c1a9801509ee05fc1d59134803b110c1a984f7228a0ee401a85b321be3b3408f8a1280330094262801509ee000400380031eee343c7fc90171eaa0b742ff834b0242006200ac001000e000c00a861d003a0b7417182a30242321401184c5004a01c2011c1ab0ca6119c1b283530b6634d46a7805d1ca215840318cbd03763282002c00300e6008c3a38015000901ce1e58001000613140128007088201c4302823f1c0501c600a8fb880df1874635400380060002036c33d023101ae0c3825902d5019e05885ed224a0ed202bc06720fe015a034c0030099019e329800680cb113c08540639e46033a000c001131901860008a4680bf0004543405b800229ba02cc00114c5015e0008a8280a30004542404d800228ca025c00113f900e60008a04806700044e540318002287a017c001151100ae20c8f4c804302bc018802101060dfc691402187163b7a00fc001150a1a8c519401d80021f3200cc2091f19004e0008a050f9228ca007c001142228fc2a589d8800f000407e40058c3a2f2a001c0630003004c0488007225e12b400f80010032001c01084fb0ac620b43d8882f0f4a20ac40a8013012213d40018a3511b610ec273800f1472076c4fc81b7000a030c863807b089201a408086871456118403a89bb21be196c03f8bd1025e026c0168113022202dc05c400f8002001c0098091003a007c0008019000e004c048802109f6158c414881d030601ec515908f001e04340198a368043004c51d401f803200044ba401d90da0c5c3a384f50796008c847802b2196138c11f811f03163d9418e844d2262153415e400f830a1d1c27a83cb01ba423c52b84e3023a045c1a1805108a20c7401a85f9005e0984615800f052d006600e84fb000e12b400c8562803b004c0488007225e012c00980070f3a2a3a00cc82d0f6201aa003c0130122001c89b80190039001e02680130122007c01c8183036e09740038b630045001e27d85630032001c41687b10042286201cc019003a00645108007009a128421d8507105620542738038809b00644b9401f8032004c5134019803e13ec00c856280231104763835f0021006600f84fb061e20a46ad876b0c3e004c0488057187a44dc80380db0022060c02680188023023422084f507960704865835d09c60c7422680108033007c27d830f1052356c3b5861f002602440468349200e031c00386290c561da441687b11056205440e87d7003224dc36b838509ce2464505810506ee3fec0f682c102261aa4116850d0f8e3aea02bc01f09f60c3c4148d5b0ed618a431580070cae20b43d8882b102a1f3c009809109ea0f2c00c80031212139c2568385020a2a343a3907309c6281c22381ed0606118c23086930d3a1aa43ac85bf0ba61fd410191831c21006602b80130122001c89b801880af007c27384ad00fa263a00fc007070a004c00f80e31529007e0258013152a1d1c009809109ea001c1e5907309c6111c00f818300462a3c00984ad000e10ec283882d0f6229ac010c1052305007e27384a100260164415882f105a1f3c40a87870f622a3c50681050042118421d81ed06061a4c34e80570eb2174c0f782030cba188431281310222007a025c0131329007600383851449004e00980070c9e0072010c4e703aa112424b83fe8027004c2c4804a80330e144c94013809a060c0ae805f20fe007427a83cb0026111c00c815d09f2)) (q (ReplayFast.packedGroup 4 0x405584bf026e01c403b8015001e3f32003c003002e001c0088017000e006c0bd80131925001e0008017187a001a008c01104c1006e00b84410039005e00180050002060c019807f004e0b8c02d801b012a005c2618bf8803700cc01382e3003a110c000807f0e162ff401483af0076203c00d83948053342c67c805307c638dc10d8d12804f01340c1800b00390096182805e8017002c0e3805e80471a84145402186ca164a00cc3650669005e24c8058802b020402c400fa26e0102005c74f001e00047fc8605011e181c7bb86930296174c026803900b60c0c27680b1002a1f447e781790062002c0194015820a1f7440b804f0f6600cc02a8182802344bc12d400f8002017c034815d005e018449b800d830600160018005001a007402480110e8e052c89b855319223ddc11f851906ba165c31c8217032a00fc779800f1e0e00541808f6500aa0abc12d8018802b00740028011029618e4378835d028a051c804400f8022000c00e8005192200fc0249137001a154c0ca814b06ba18e42cb8217047e3ddc7fc80dd10da064c12282db004e19cc00740118022000c002801d00920164026805f00b6041419784af0011004600e844109ea0f2c00280490052004486584e30c6618e4226812b012601b4070400d8002001c00b835d0042) (ReplayFast.packedGroup 2 0x1d00060134006800b0006007c082800500de44dc0004005800e06ac02884b10006007c082907f005e194c09d800107ae44dc012805f0c3a01c427780091f02008c61f84c50a6a00b400c86cf1b1a0082000c05b09da0014001801f020a060c8d880070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28936 : (runProg 6 (evenMask 217) (s28936,get4 s28936 0) p28936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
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
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h32 h42 h64 h72 h76 h78 h79 h80 h94 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s28936 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3651,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1116 u24 24),(R (R Z5455 u32 32) u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1972,Z6841,Z1972,Z1972⟩,Z2772⟩,⟨⟨(R u12 Z159 12),Z3878,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1330 u28 28),(R (R Z5742 u32 32) u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2225,(R (R Z7382 u64 64) u128 128),Z2225,Z2225⟩,(R u49 Z2895 49)⟩,⟨⟨Z459,(R (R (R Z4533 u32 32) u96 96) u112 112),Z459,Z459⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u94 94),Z6160,(R (R u93 (R Z1499 u77 77) 93) u94 94),(R (R u93 (R Z1499 u77 77) 93) u94 94)⟩,⟨(R Z2457 u16 16),(R (R (R Z7704 u28 28) u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3044⟩,⟨⟨Z934,(R Z4839 u72 72),Z934,Z934⟩,⟨Z1832,Z6556,Z1832,Z1832⟩,(R u113 Z2616 113),Z3328⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1143 u94 94),(R (R Z5538 u32 32) u96 96),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R (R u103 Z2025 103) u111 111),Z6953,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,Z2791⟩,⟨⟨(R u65 Z232 65),(R (R Z4031 u72 72) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1359 u94 94),Z5776,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u12 Z2249 12),(R (R Z7565 u64 64) u128 128),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z2959⟩,⟨⟨(R u79 Z557 79),(R (R Z4549 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6252 u28 28),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z7747 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3080⟩,⟨⟨Z983,(R Z4872 u72 72),Z983,Z983⟩,⟨Z1853,Z6620,Z1853,Z1853⟩,Z2664,Z3393⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1186,(R (R Z5653 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u103 Z2059 103),(R (R Z7107 u24 24) u28 28),(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u103 Z2823 103)⟩,⟨⟨(R u78 Z291 78),Z4303,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1402,Z5968,Z1402,Z1402⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z7634 u24 24) u28 28),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R Z2996 u106 106)⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),Z4620,(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,⟨(R Z1760 u106 106),Z6432,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2531 49),(R (R Z7816 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3105⟩,⟨⟨Z1020,Z5353,Z1020,Z1020⟩,⟨Z1869,(R (R Z6688 u64 64) u128 128),Z1869,Z1869⟩,Z2680,Z3498⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3855,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1253 u72 72) u96 96),(R (R Z5711 u32 32) u96 96),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u42 Z2158 42),(R (R (R Z7247 u28 28) u64 64) u128 128),(R u42 Z2158 42),(R u42 Z2158 42)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z357,(R (R Z4428 u32 32) u96 96),Z357,Z357⟩,⟨(R (R Z1464 u76 76) u96 96),(R (R Z6028 u64 64) u128 128),(R (R Z1464 u76 76) u96 96),(R (R Z1464 u76 76) u96 96)⟩,⟨(R u109 Z2325 109),(R Z7670 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3020⟩,⟨⟨Z906,Z4727,Z906,Z906⟩,⟨Z1811,(R (R (R Z6489 u24 24) u64 64) u128 128),Z1811,Z1811⟩,(R u49 Z2578 49),Z3211⟩,⟨⟨Z1037,Z5381,Z1037,Z1037⟩,⟨Z1935,(R (R Z6817 u64 64) u128 128),Z1935,Z1935⟩,Z2748,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1121 u24 24),(R (R Z5461 u32 32) u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1976,Z6856,Z1976,Z1976⟩,Z2776⟩,⟨⟨Z177,Z3883,Z177,Z177⟩,⟨Z1337,(R (R (R Z5746 u32 32) u96 96) u112 112),Z1337,Z1337⟩,⟨Z2235,(R Z7489 u24 24),Z2235,Z2235⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 Z502 78),(R (R Z4537 u32 32) u96 96),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1553,Z6184,Z1553,Z1553⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7708 u28 28),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3048⟩,⟨⟨Z959,(R (R (R Z4850 u32 32) u72 72) u96 96),Z959,Z959⟩,⟨Z1836,(R (R Z6567 u64 64) u128 128),Z1836,Z1836⟩,Z2639,Z3337⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,(R Z5579 u112 112),Z1148,Z1148⟩,⟨Z2030,(R Z6974 u24 24),Z2030,Z2030⟩,Z2802⟩,⟨⟨Z250,(R Z4047 u72 72),Z250,Z250⟩,⟨(R Z1383 u28 28),Z5784,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u42 Z2253 42),(R Z7571 u24 24),(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R u42 Z2966 42)⟩,⟨⟨(R u12 Z574 12),Z4556,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6276,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z7758 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3087⟩,⟨⟨Z988,(R Z4898 u72 72),Z988,Z988⟩,⟨Z1857,Z6636,Z1857,Z1857⟩,Z2668,Z3399⟩⟩,⟨⟨⟨Z87,Z3818,Z87,Z87⟩,⟨Z1196,(R (R Z5659 u32 32) u96 96),Z1196,Z1196⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z7120 u28 28),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,(R u103 Z2830 103)⟩,⟨⟨Z303,(R (R Z4327 u32 32) u96 96),Z303,Z303⟩,⟨Z1408,Z5989,Z1408,Z1408⟩,⟨(R u45 Z2298 45),(R (R Z7638 u24 24) u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3000⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4688,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1765,(R Z6456 u24 24),Z1765,Z1765⟩,⟨(R u113 Z2551 113),(R (R Z7831 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z1024,(R (R Z5367 u32 32) u96 96),Z1024,Z1024⟩,⟨(R u45 Z1880 45),Z6704,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u113 Z2713 113),Z3508⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3860,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1266 29),(R (R Z5715 u32 32) u96 96),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2197,(R (R Z7286 u64 64) u128 128),Z2197,Z2197⟩,Z2872⟩,⟨⟨(R Z375 u16 16),(R (R Z4471 u32 32) u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1470 29),(R Z6060 u28 28),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3029⟩,⟨⟨Z921,(R (R (R Z4788 u32 32) u72 72) u96 96),Z921,Z921⟩,⟨Z1820,(R Z6508 u28 28),Z1820,Z1820⟩,(R u49 Z2588 49),(R Z3234 u64 64)⟩,⟨⟨Z1041,Z5388,Z1041,Z1041⟩,⟨Z1943,(R Z6821 u24 24),Z1943,Z1943⟩,Z2752,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,(R Z5468 u112 112),Z1127,Z1127⟩,⟨(R u103 Z2009 103),Z6867,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2780⟩,⟨⟨(R Z190 u72 72),(R Z3996 u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1347,(R (R Z5750 u32 32) u96 96),Z1347,Z1347⟩,⟨(R Z2240 u111 111),(R Z7506 u24 24),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z2942⟩,⟨⟨(R u12 Z516 12),(R (R Z4541 u32 32) u96 96),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1590 93),Z6200,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7722 u28 28) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3052⟩,⟨⟨Z968,(R (R (R Z4856 u32 32) u72 72) u96 96),Z968,Z968⟩,⟨Z1844,Z6588,Z1844,Z1844⟩,Z2650,Z3357⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1175,(R (R Z5602 u32 32) u96 96),Z1175,Z1175⟩,⟨Z2045,(R Z6985 u28 28),Z2045,Z2045⟩,Z2815⟩,⟨⟨Z263,Z4274,Z263,Z263⟩,⟨Z1389,(R Z5853 u112 112),Z1389,Z1389⟩,⟨(R u42 (R u12 Z2258 12) 42),(R Z7581 u28 28),(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,Z2979⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4600,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u42 Z1729 42),Z6380,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u49 Z2523 49),(R (R Z7786 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3094⟩,⟨⟨Z999,Z5317,Z999,Z999⟩,⟨Z1861,(R (R Z6652 u64 64) u128 128),Z1861,Z1861⟩,Z2672,Z3434⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1200,Z5666,Z1200,Z1200⟩,⟨(R Z2133 u106 106),(R (R Z7151 u64 64) u128 128),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z2835⟩,⟨⟨(R (R Z326 u15 15) u39 39),(R Z4352 u112 112),(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨Z1412,Z6000,Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R Z7645 u24 24),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3005⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4703 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1791 u39 39),(R Z6467 u24 24),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2555 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R Z3179 u64 64)⟩,⟨⟨Z1029,(R (R Z5371 u32 32) u96 96),Z1029,Z1029⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6730 u64 64) u128 128),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2731,Z3530⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3864,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1287 93),(R (R Z5721 u32 32) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2210,Z7330,Z2210,Z2210⟩,Z2879⟩,⟨⟨Z429,(R (R Z4516 u32 32) u96 96),Z429,Z429⟩,⟨(R u29 Z1477 29),Z6080,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),(R Z7688 u28 28),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3033⟩,⟨⟨Z926,(R Z4814 u72 72),Z926,Z926⟩,⟨Z1824,(R Z6524 u28 28),Z1824,Z1824⟩,(R u113 Z2602 113),(R Z3259 u128 128)⟩,⟨⟨(R u93 Z1070 93),(R Z5410 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1948,(R (R (R Z6828 u24 24) u64 64) u128 128),Z1948,Z1948⟩,Z2757,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3712,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,(R (R Z5532 u32 32) u96 96),Z1134,Z1134⟩,⟨(R u103 Z2016 103),(R (R Z6880 u64 64) u128 128),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2784⟩,⟨⟨Z194,(R (R (R Z4008 u32 32) u72 72) u96 96),Z194,Z194⟩,⟨(R Z1354 u94 94),Z5759,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u42 Z2244 42),(R (R Z7545 u64 64) u128 128),(R u42 Z2244 42),(R u42 Z2244 42)⟩,(R u42 Z2952 42)⟩,⟨⟨(R u79 Z551 79),(R (R Z4545 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u93 Z1594 93),Z6220,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z7732 u28 28) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z972,(R Z4864 u72 72),Z972,Z972⟩,⟨Z1849,Z6601,Z1849,Z1849⟩,Z2660,Z3380⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1180,(R (R Z5606 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2049,(R (R Z7015 u64 64) u128 128),Z2049,Z2049⟩,(R u103 Z2819 103)⟩,⟨⟨(R Z272 u14 14),Z4280,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1394,(R (R Z5950 u64 64) u128 128),Z1394,Z1394⟩,⟨(R u12 Z2262 12),(R (R Z7622 u64 64) u128 128),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z2990⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4606,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1751,Z6412,Z1751,Z1751⟩,⟨(R u49 Z2527 49),Z7798,(R u49 Z2527 49),(R u49 Z2527 49)⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R Z1015 u24 24) u28 28),Z5330,(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1865,Z6668,Z1865,Z1865⟩,Z2676,Z3489⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1240,Z5695,Z1240,Z1240⟩,⟨(R u42 Z2151 42),(R Z7215 u24 24),(R u42 Z2151 42),(R u42 Z2151 42)⟩,Z2846⟩,⟨⟨(R u79 Z343 79),(R (R Z4380 u32 32) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1454,Z6012,Z1454,Z1454⟩,⟨(R u109 Z2315 109),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3012⟩,⟨⟨Z894,Z4710,Z894,Z894⟩,⟨Z1799,(R Z6477 u24 24),Z1799,Z1799⟩,Z2574,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨Z1033,(R Z5377 u112 112),Z1033,Z1033⟩,⟨Z1925,(R (R Z6778 u64 64) u128 128),Z1925,Z1925⟩,Z2742,Z3540⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3874,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1304,(R (R (R Z5738 u32 32) u96 96) u112 112),Z1304,Z1304⟩,⟨Z2218,(R (R (R Z7342 u24 24) u64 64) u128 128),Z2218,Z2218⟩,(R Z2888 u128 128)⟩,⟨⟨(R u65 Z446 65),(R (R Z4520 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1492 93),Z6120,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2383 45),(R (R (R Z7696 u28 28) u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3038⟩,⟨⟨Z930,(R Z4835 u72 72),Z930,Z930⟩,⟨Z1828,Z6541,Z1828,Z1828⟩,(R u113 Z2612 113),Z3317⟩,⟨⟨(R u93 Z1083 93),(R (R Z5432 u32 32) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1963,(R Z6832 u28 28),Z1963,Z1963⟩,Z2768,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3654,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1117 u24 24),(R (R Z5458 u32 32) u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1973,Z6842,Z1973,Z1973⟩,Z2773⟩,⟨⟨Z160,Z3880,Z160,Z160⟩,⟨(R Z1333 u28 28),(R (R (R Z5743 u32 32) u96 96) u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2229,(R (R Z7387 u64 64) u128 128),Z2229,Z2229⟩,(R u49 Z2907 49)⟩,⟨⟨(R u42 (R u12 Z463 12) 42),(R (R (R Z4534 u32 32) u96 96) u112 112),(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,⟨(R u29 Z1505 29),Z6164,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7705 u28 28),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3045⟩,⟨⟨Z936,(R Z4840 u72 72),Z936,Z936⟩,⟨Z1833,Z6560,Z1833,Z1833⟩,(R u113 Z2617 113),Z3331⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R Z1145 u94 94),(R (R Z5539 u32 32) u96 96),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z6959 u24 24),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,Z2792⟩,⟨⟨(R u65 Z233 65),(R Z4036 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1360,Z5777,Z1360,Z1360⟩,⟨Z2250,(R (R Z7567 u24 24) u28 28),Z2250,Z2250⟩,(R u42 Z2962 42)⟩,⟨⟨(R Z562 u76 76),(R (R Z4550 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6256,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z7748,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3081⟩,⟨⟨Z984,(R Z4873 u72 72),Z984,Z984⟩,⟨Z1854,Z6624,Z1854,Z1854⟩,Z2665,Z3394⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1190,(R (R Z5654 u32 32) u96 96),Z1190,Z1190⟩,⟨(R u103 Z2062 103),(R Z7110 u24 24),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u103 Z2827 103)⟩,⟨⟨(R u78 Z293 78),Z4308,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1403,Z5980,Z1403,Z1403⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z7635 u24 24) u28 28),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,(R Z2997 u106 106)⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4675 u112 112),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1761,Z6440,Z1761,Z1761⟩,⟨(R u49 Z2532 49),(R (R Z7822 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z1021,Z5357,Z1021,Z1021⟩,⟨Z1870,Z6692,Z1870,Z1870⟩,Z2681,Z3500⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3857,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1254,(R (R (R Z5712 u32 32) u96 96) u112 112),Z1254,Z1254⟩,⟨(R u42 Z2159 42),Z7266,(R u42 Z2159 42),(R u42 Z2159 42)⟩,Z2867⟩,⟨⟨Z360,Z4467,Z360,Z360⟩,⟨(R (R Z1465 u76 76) u96 96),Z6032,(R (R Z1465 u76 76) u96 96),(R (R Z1465 u76 76) u96 96)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z7671 u24 24),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3023⟩,⟨⟨Z907,Z4731,Z907,Z907⟩,⟨Z1815,(R (R (R Z6492 u24 24) u64 64) u128 128),Z1815,Z1815⟩,(R u49 Z2579 49),Z3228⟩,⟨⟨Z1038,(R Z5385 u112 112),Z1038,Z1038⟩,⟨Z1936,(R (R Z6818 u24 24) u28 28),Z1936,Z1936⟩,Z2749,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1122,(R (R Z5462 u32 32) u96 96),Z1122,Z1122⟩,⟨(R u103 Z2004 103),Z6857,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2777⟩,⟨⟨Z183,Z3884,Z183,Z183⟩,⟨Z1341,(R (R Z5747 u32 32) u96 96),Z1341,Z1341⟩,⟨(R Z2236 u111 111),(R (R Z7500 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u113 Z2933 113)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4538 u32 32) u96 96),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1564 29),(R Z6188 u24 24),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z7711 u28 28) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3049⟩,⟨⟨Z960,(R (R (R Z4853 u32 32) u72 72) u96 96),Z960,Z960⟩,⟨Z1837,(R (R Z6568 u64 64) u128 128),Z1837,Z1837⟩,Z2645,Z3351⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,(R (R Z5587 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2041,(R Z6975 u24 24),Z2041,Z2041⟩,Z2805⟩,⟨⟨Z251,Z4258,Z251,Z251⟩,⟨(R Z1384 u28 28),Z5785,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u42 Z2254 42),(R Z7572 u24 24),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z2968⟩,⟨⟨(R u12 Z580 12),Z4576,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6284,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2520 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3088⟩,⟨⟨Z989,(R Z4901 u72 72),Z989,Z989⟩,⟨Z1858,Z6640,Z1858,Z1858⟩,Z2669,Z3403⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,⟨Z1197,(R (R Z5660 u32 32) u96 96),Z1197,Z1197⟩,⟨(R u45 (R u42 Z2090 42) 45),(R Z7121 u28 28),(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,Z2831⟩,⟨⟨Z306,(R (R Z4328 u32 32) u96 96),Z306,Z306⟩,⟨Z1409,Z5992,Z1409,Z1409⟩,⟨(R u45 Z2299 45),(R (R Z7641 u24 24) u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3002⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4691,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1786 u39 39),(R Z6460 u24 24),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2552 113),(R (R Z7832 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z1026,(R (R (R Z5368 u32 32) u96 96) u112 112),Z1026,Z1026⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6708 u64 64) u128 128),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u113 Z2714 113),Z3512⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1273 29),(R (R Z5716 u32 32) u96 96),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨Z2198,(R (R Z7291 u64 64) u128 128),Z2198,Z2198⟩,Z2873⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4472 u32 32) u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1471 29),Z6068,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2332 45),(R (R (R Z7684 u24 24) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3030⟩,⟨⟨Z922,(R Z4796 u72 72),Z922,Z922⟩,⟨Z1821,(R Z6512 u28 28),Z1821,Z1821⟩,(R u49 Z2589 49),(R Z3235 u64 64)⟩,⟨⟨Z1042,Z5389,Z1042,Z1042⟩,⟨Z1945,(R Z6822 u24 24),Z1945,Z1945⟩,Z2753,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1128,(R Z5476 u112 112),Z1128,Z1128⟩,⟨(R u103 Z2010 103),(R (R Z6868 u64 64) u128 128),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2781⟩,⟨⟨(R Z191 u76 76),(R (R (R Z4005 u32 32) u72 72) u96 96),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1348,(R (R Z5751 u32 32) u96 96),Z1348,Z1348⟩,⟨(R Z2241 u111 111),(R (R (R Z7511 u24 24) u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z2946⟩,⟨⟨(R u12 Z521 12),(R (R Z4542 u32 32) u96 96),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6208,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z7726 u28 28) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3054⟩,⟨⟨Z969,(R (R (R Z4857 u32 32) u72 72) u96 96),Z969,Z969⟩,⟨Z1846,Z6592,Z1846,Z1846⟩,Z2651,Z3372⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1177,(R (R (R Z5603 u32 32) u96 96) u112 112),Z1177,Z1177⟩,⟨Z2046,(R (R (R Z6991 u28 28) u64 64) u128 128),Z2046,Z2046⟩,(R u103 Z2816 103)⟩,⟨⟨(R Z268 u14 14),Z4275,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1390,(R Z5854 u112 112),Z1390,Z1390⟩,⟨Z2259,(R (R (R Z7587 u28 28) u64 64) u128 128),Z2259,Z2259⟩,Z2983⟩,⟨⟨(R (R u12 Z589 12) u28 28),(R Z4602 u112 112),(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u42 Z1730 42),(R (R Z6400 u64 64) u128 128),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u49 Z2524 49),(R (R Z7790 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3098⟩,⟨⟨Z1005,(R Z5322 u112 112),Z1005,Z1005⟩,⟨Z1862,Z6656,Z1862,Z1862⟩,Z2673,Z3437⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1228,Z5670,Z1228,Z1228⟩,⟨(R u42 Z2144 42),(R (R Z7157 u64 64) u128 128),(R u42 Z2144 42),(R u42 Z2144 42)⟩,Z2840⟩,⟨⟨(R u79 Z340 79),Z4356,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1441,Z6001,Z1441,Z1441⟩,⟨(R u45 Z2310 45),(R Z7646 u24 24),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3006⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4704 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1796 103),(R Z6468 u24 24),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2556 113),(R (R Z7850 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,(R Z3181 u64 64)⟩,⟨⟨Z1030,(R (R Z5372 u32 32) u96 96),Z1030,Z1030⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6736 u24 24),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2734,Z3531⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1292 93),(R (R Z5722 u32 32) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2211,(R (R Z7331 u64 64) u128 128),Z2211,Z2211⟩,Z2882⟩,⟨⟨(R u65 Z434 65),(R (R Z4517 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1483 29),Z6084,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2363 109),(R Z7689 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3034⟩,⟨⟨Z927,(R (R (R Z4815 u32 32) u72 72) u96 96),Z927,Z927⟩,⟨Z1825,(R (R (R Z6532 u28 28) u64 64) u128 128),Z1825,Z1825⟩,(R u113 Z2603 113),(R (R Z3260 u111 111) u128 128)⟩,⟨⟨(R u93 Z1076 93),Z5414,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1950,(R Z6829 u28 28),Z1950,Z1950⟩,Z2762,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3715,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1137,(R (R Z5533 u32 32) u96 96),Z1137,Z1137⟩,⟨(R u103 Z2019 103),(R (R Z6882 u64 64) u128 128),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2785⟩,⟨⟨(R u1 Z195 1),(R Z4012 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1355 u94 94),Z5760,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u42 Z2245 42),(R (R Z7551 u64 64) u128 128),(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z2953⟩,⟨⟨Z554,(R (R Z4546 u32 32) u96 96),Z554,Z554⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6224,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2512 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z979,(R Z4865 u72 72),Z979,Z979⟩,⟨Z1850,Z6605,Z1850,Z1850⟩,Z2661,Z3384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3771,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1181,(R (R Z5607 u32 32) u96 96),Z1181,Z1181⟩,⟨Z2050,(R (R Z7021 u64 64) u128 128),Z2050,Z2050⟩,Z2820⟩,⟨⟨(R u78 Z281 78),(R Z4294 u112 112),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1395,Z5956,Z1395,Z1395⟩,⟨Z2276,(R (R Z7626 u64 64) u128 128),Z2276,Z2276⟩,(R Z2993 u106 106)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4608,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1754,Z6416,Z1754,Z1754⟩,⟨(R u49 Z2528 49),(R (R Z7802 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3102⟩,⟨⟨Z1017,(R (R Z5341 u32 32) u96 96),Z1017,Z1017⟩,⟨Z1866,(R (R Z6672 u64 64) u128 128),Z1866,Z1866⟩,Z2677,Z3491⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3832,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1248 u72 72) u96 96),(R Z5698 u112 112),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u42 Z2152 42),(R Z7231 u24 24),(R u42 Z2152 42),(R u42 Z2152 42)⟩,Z2852⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R Z4425 u32 32) u96 96),(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨(R (R Z1460 u76 76) u96 96),Z6016,(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,⟨(R u109 Z2316 109),(R Z7660 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3016⟩,⟨⟨Z900,Z4712,Z900,Z900⟩,⟨Z1800,(R Z6480 u24 24),Z1800,Z1800⟩,Z2575,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨Z1034,Z5378,Z1034,Z1034⟩,⟨Z1930,(R Z6794 u24 24),Z1930,Z1930⟩,Z2743,Z3564⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3875,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1307,(R (R Z5739 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2219,(R Z7345 u28 28),Z2219,Z2219⟩,Z2889⟩,⟨⟨(R u65 Z447 65),(R (R Z4529 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1493 93),Z6132,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),(R Z7697 u28 28),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3041⟩,⟨⟨Z931,(R Z4836 u72 72),Z931,Z931⟩,⟨Z1829,Z6544,Z1829,Z1829⟩,(R u113 Z2613 113),Z3318⟩,⟨⟨Z1091,(R (R Z5443 u32 32) u96 96),Z1091,Z1091⟩,⟨Z1966,(R Z6833 u28 28),Z1966,Z1966⟩,Z2769,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1118 u24 24),(R (R (R Z5459 u32 32) u96 96) u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1974,(R (R Z6847 u64 64) u128 128),Z1974,Z1974⟩,Z2774⟩,⟨⟨(R u12 Z161 12),Z3881,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1335,(R (R (R Z5744 u32 32) u96 96) u112 112),Z1335,Z1335⟩,⟨Z2230,(R (R Z7396 u64 64) u128 128),Z2230,Z2230⟩,(R u113 Z2921 113)⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R (R (R Z4535 u32 32) u96 96) u112 112),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u29 Z1507 29),(R (R Z6168 u64 64) u128 128),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7706 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3046⟩,⟨⟨Z941,(R Z4848 u72 72),Z941,Z941⟩,⟨Z1834,Z6564,Z1834,Z1834⟩,Z2626,Z3333⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1146 u94 94),(R (R Z5540 u32 32) u96 96),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R (R u103 Z2028 103) u111 111),(R (R Z6970 u64 64) u128 128),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,Z2794⟩,⟨⟨(R Z244 u77 77),(R Z4038 u72 72),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1380,(R Z5779 u112 112),Z1380,Z1380⟩,⟨(R u12 Z2251 12),(R Z7568 u24 24),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u42 Z2963 42)⟩,⟨⟨(R u12 Z567 12),(R (R Z4551 u32 32) u96 96),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6268,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),Z7752,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3082⟩,⟨⟨Z985,(R Z4874 u72 72),Z985,Z985⟩,⟨Z1855,(R (R Z6628 u64 64) u128 128),Z1855,Z1855⟩,Z2666,Z3395⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,(R (R Z5657 u32 32) u96 96),Z1193,Z1193⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z7111 u24 24),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,Z2828⟩,⟨⟨(R Z296 u72 72),(R (R Z4325 u32 32) u96 96),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1406,(R Z5984 u24 24),Z1406,Z1406⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z7636 u24 24) u28 28),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,(R Z2998 u106 106)⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z4680,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R Z1762 u106 106),(R (R Z6448 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2549 113),(R (R Z7826 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z1022,(R (R Z5363 u32 32) u96 96),Z1022,Z1022⟩,⟨Z1871,Z6696,Z1871,Z1871⟩,(R u49 Z2682 49),Z3505⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3858,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),(R (R Z5713 u32 32) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u42 Z2162 42),(R (R Z7271 u64 64) u128 128),(R u42 Z2162 42),(R u42 Z2162 42)⟩,Z2869⟩,⟨⟨Z366,(R (R Z4469 u32 32) u96 96),Z366,Z366⟩,⟨(R u29 Z1468 29),Z6052,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2329,(R (R (R Z7672 u24 24) u64 64) u128 128),Z2329,Z2329⟩,Z3026⟩,⟨⟨Z908,Z4732,Z908,Z908⟩,⟨Z1818,(R Z6496 u28 28),Z1818,Z1818⟩,(R u49 Z2586 49),(R Z3232 u64 64)⟩,⟨⟨Z1039,Z5386,Z1039,Z1039⟩,⟨Z1937,(R Z6819 u24 24),Z1937,Z1937⟩,Z2750,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3679,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1124,(R (R Z5463 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u103 Z2006 103),(R (R Z6862 u64 64) u128 128),(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2778⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3885,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1342,(R (R Z5748 u32 32) u96 96),Z1342,Z1342⟩,⟨(R Z2237 u111 111),(R (R Z7501 u24 24) u28 28),(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u113 Z2934 113)⟩,⟨⟨Z512,(R (R Z4539 u32 32) u96 96),Z512,Z512⟩,⟨(R u29 Z1566 29),(R Z6192 u28 28),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2505 49),(R Z7716 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3050⟩,⟨⟨Z962,(R (R (R (R Z4854 u32 32) u72 72) u96 96) u112 112),Z962,Z962⟩,⟨Z1838,Z6573,Z1838,Z1838⟩,Z2646,Z3352⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1169 u24 24),(R (R Z5598 u32 32) u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2043,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2043,Z2043⟩,Z2809⟩,⟨⟨Z259,(R (R Z4270 u32 32) u96 96),Z259,Z259⟩,⟨(R Z1385 u28 28),Z5788,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u42 (R u12 Z2255 12) 42),(R Z7573 u24 24),(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,Z2973⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4587,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1712,(R (R Z6292 u64 64) u128 128),Z1712,Z1712⟩,⟨(R u113 Z2521 113),(R (R Z7775 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3092⟩,⟨⟨Z992,(R Z4903 u72 72),Z992,Z992⟩,⟨Z1859,Z6644,Z1859,Z1859⟩,Z2670,Z3410⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1198,(R (R Z5661 u32 32) u96 96),Z1198,Z1198⟩,⟨(R u109 Z2121 109),(R (R (R Z7127 u28 28) u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u103 Z2832 103)⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z4336,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1410,Z5993,Z1410,Z1410⟩,⟨(R u45 Z2302 45),(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3003⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4694 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1788 u39 39),(R Z6464 u24 24),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2553 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z1027,(R (R Z5369 u32 32) u96 96),Z1027,Z1027⟩,⟨(R u109 Z1905 109),(R (R Z6712 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2719 113),Z3527⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3862,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1281 93),(R (R Z5719 u32 32) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2199,(R (R Z7319 u64 64) u128 128),Z2199,Z2199⟩,Z2876⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4511,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1473 29),Z6072,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u42 Z2334 42) 45),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,Z3031⟩,⟨⟨Z923,(R Z4797 u72 72),Z923,Z923⟩,⟨Z1822,(R Z6516 u28 28),Z1822,Z1822⟩,(R u49 Z2590 49),Z3237⟩,⟨⟨(R u29 Z1044 29),Z5405,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1946,(R Z6823 u24 24),Z1946,Z1946⟩,Z2754,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1131,(R (R Z5510 u32 32) u96 96),Z1131,Z1131⟩,⟨(R u103 Z2013 103),(R (R Z6873 u64 64) u128 128),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2782⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R (R (R Z4006 u32 32) u72 72) u96 96),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1349,(R (R Z5752 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2242,(R Z7515 u28 28),Z2242,Z2242⟩,Z2947⟩,⟨⟨(R u12 Z522 12),(R (R Z4543 u32 32) u96 96),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1592 93),Z6212,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z7729 u28 28) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3060⟩,⟨⟨Z970,(R (R (R Z4858 u32 32) u72 72) u96 96),Z970,Z970⟩,⟨Z1847,Z6596,Z1847,Z1847⟩,Z2652,Z3373⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1178,(R (R Z5604 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2047,(R (R Z7008 u64 64) u128 128),Z2047,Z2047⟩,Z2817⟩,⟨⟨(R Z269 u14 14),Z4276,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1391,(R Z5856 u112 112),Z1391,Z1391⟩,⟨(R u12 Z2260 12),(R (R Z7611 u64 64) u128 128),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z2985⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4603 u112 112),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨Z1735,(R Z6404 u24 24),Z1735,Z1735⟩,⟨(R u49 Z2525 49),(R (R Z7795 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R Z1010 u24 24) u28 28),Z5328,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1863,Z6660,Z1863,Z1863⟩,Z2674,Z3439⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3828,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1231,Z5671,Z1231,Z1231⟩,⟨(R u42 Z2147 42),(R (R Z7166 u64 64) u128 128),(R u42 Z2147 42),(R u42 Z2147 42)⟩,Z2841⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4374,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1443,Z6004,Z1443,Z1443⟩,⟨(R u45 Z2312 45),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3009⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4707 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1797 103),(R Z6472 u24 24),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u113 Z2557 113),(R Z3182 u64 64)⟩,⟨⟨Z1031,Z5373,Z1031,Z1031⟩,⟨(R u109 Z1917 109),(R (R Z6763 u64 64) u128 128),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2736,Z3533⟩⟩,⟨⟨⟨Z139,Z3868,Z139,Z139⟩,⟨(R u93 Z1293 93),(R (R Z5723 u32 32) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2212,(R (R Z7332 u24 24) u28 28),Z2212,Z2212⟩,Z2885⟩,⟨⟨(R u65 Z440 65),(R (R Z4518 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1489 93),Z6092,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7690 u28 28),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3035⟩,⟨⟨Z928,(R (R (R Z4827 u32 32) u72 72) u96 96),Z928,Z928⟩,⟨Z1826,Z6533,Z1826,Z1826⟩,(R u113 Z2604 113),(R (R Z3261 u111 111) u128 128)⟩,⟨⟨(R u93 Z1077 93),Z5416,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1951,(R Z6830 u28 28),Z1951,Z1951⟩,Z2763,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1140,(R (R Z5536 u32 32) u96 96),Z1140,Z1140⟩,⟨(R u103 Z2022 103),(R (R Z6883 u64 64) u128 128),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2786⟩,⟨⟨(R u65 Z221 65),(R Z4016 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1356 u94 94),(R Z5774 u112 112),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u42 (R u12 Z2246 12) 42),(R (R Z7556 u64 64) u128 128),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,(R u42 Z2956 42)⟩,⟨⟨(R u79 Z555 79),(R (R Z4547 u32 32) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6228,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),Z7741,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z980,(R Z4866 u72 72),Z980,Z980⟩,⟨Z1851,Z6608,Z1851,Z1851⟩,Z2662,Z3385⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1183,Z5611,Z1183,Z1183⟩,⟨(R Z2053 u39 39),(R (R Z7030 u64 64) u128 128),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u103 Z2821 103)⟩,⟨⟨(R u78 Z282 78),(R Z4296 u112 112),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1396,Z5960,Z1396,Z1396⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R Z7631 u64 64) u128 128),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z2994⟩,⟨⟨(R u80 (R u78 Z710 78) 80),Z4616,(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1757,Z6424,Z1757,Z1757⟩,⟨(R u49 Z2529 49),(R (R Z7807 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,(R Z3103 u128 128)⟩,⟨⟨Z1018,Z5342,Z1018,Z1018⟩,⟨Z1867,Z6676,Z1867,Z1867⟩,Z2678,Z3495⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3843,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z5700 u112 112),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u42 Z2156 42),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u42 Z2156 42),(R u42 Z2156 42)⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R Z4426 u32 32) u96 96),(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨(R (R Z1462 u76 76) u96 96),Z6020,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u109 Z2322 109),(R (R (R Z7666 u24 24) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3018⟩,⟨⟨Z904,Z4719,Z904,Z904⟩,⟨(R u103 Z1808 103),(R Z6484 u24 24),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u49 Z2576 49),(R (R Z3208 u94 94) u128 128)⟩,⟨⟨Z1035,Z5379,Z1035,Z1035⟩,⟨Z1931,(R (R Z6805 u64 64) u128 128),Z1931,Z1931⟩,Z2744,Z3566⟩⟩,⟨⟨⟨Z153,Z3876,Z153,Z153⟩,⟨Z1327,(R (R Z5740 u32 32) u96 96),Z1327,Z1327⟩,⟨Z2223,(R (R (R Z7352 u28 28) u64 64) u128 128),Z2223,Z2223⟩,(R Z2891 u128 128)⟩,⟨⟨(R u65 Z452 65),(R (R Z4531 u32 32) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1495 93),Z6148,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2394 45),(R Z7698 u28 28),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3042⟩,⟨⟨Z932,(R Z4837 u72 72),Z932,Z932⟩,⟨Z1830,Z6548,Z1830,Z1830⟩,(R u113 Z2614 113),Z3325⟩,⟨⟨Z1095,(R Z5449 u112 112),Z1095,Z1095⟩,⟨Z1969,(R (R (R Z6838 u28 28) u64 64) u128 128),Z1969,Z1969⟩,Z2770,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1119 u24 24),(R (R Z5460 u32 32) u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1975,(R (R Z6855 u64 64) u128 128),Z1975,Z1975⟩,Z2775⟩,⟨⟨Z164,Z3882,Z164,Z164⟩,⟨Z1336,(R (R (R Z5745 u32 32) u96 96) u112 112),Z1336,Z1336⟩,⟨Z2231,(R (R Z7397 u64 64) u128 128),Z2231,Z2231⟩,(R u113 Z2927 113)⟩,⟨⟨(R u78 Z491 78),(R (R (R Z4536 u32 32) u96 96) u112 112),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1509 29),Z6172,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7707 u28 28),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3047⟩,⟨⟨Z954,(R (R (R Z4849 u32 32) u72 72) u96 96),Z954,Z954⟩,⟨Z1835,(R (R Z6565 u64 64) u128 128),Z1835,Z1835⟩,Z2628,Z3335⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1147 u94 94),(R (R Z5541 u32 32) u96 96),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z6971 u24 24) u28 28),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,Z2796⟩,⟨⟨Z247,(R Z4044 u72 72),Z247,Z247⟩,⟨(R Z1381 u28 28),(R Z5780 u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u12 Z2252 12),(R Z7570 u24 24),(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R u42 Z2965 42)⟩,⟨⟨(R u12 Z569 12),(R (R Z4552 u32 32) u96 96),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6272,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3086⟩,⟨⟨Z986,(R Z4875 u72 72),Z986,Z986⟩,⟨Z1856,Z6632,Z1856,Z1856⟩,Z2667,Z3397⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1195,(R (R (R Z5658 u32 32) u96 96) u112 112),Z1195,Z1195⟩,⟨Z2083,(R (R (R Z7117 u24 24) u64 64) u128 128),Z2083,Z2083⟩,(R u103 Z2829 103)⟩,⟨⟨Z300,(R (R Z4326 u32 32) u96 96),Z300,Z300⟩,⟨Z1407,(R Z5988 u28 28),Z1407,Z1407⟩,⟨(R u45 Z2297 45),(R (R Z7637 u24 24) u28 28),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z2999⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4684,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R Z1763 u106 106),(R (R Z6452 u24 24) u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2550 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z1023,(R (R Z5364 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u45 Z1879 45),(R (R Z6700 u64 64) u128 128),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u113 Z2708 113),Z3506⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3859,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1260 29),(R (R Z5714 u32 32) u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2189,(R (R Z7277 u64 64) u128 128),Z2189,Z2189⟩,Z2870⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4470 u32 32) u96 96),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1469 29),(R Z6056 u24 24),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 (R u42 Z2330 42) 45),(R (R (R Z7677 u24 24) u64 64) u128 128),(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,Z3028⟩,⟨⟨Z920,(R Z4786 u72 72),Z920,Z920⟩,⟨Z1819,(R Z6500 u28 28),Z1819,Z1819⟩,(R u49 Z2587 49),(R Z3233 u64 64)⟩,⟨⟨Z1040,Z5387,Z1040,Z1040⟩,⟨Z1940,(R Z6820 u24 24),Z1940,Z1940⟩,Z2751,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3689,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1125,Z5464,Z1125,Z1125⟩,⟨(R u103 Z2007 103),Z6863,(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2779⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3958,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1343,(R (R Z5749 u32 32) u96 96),Z1343,Z1343⟩,⟨(R Z2238 u111 111),(R Z7505 u24 24),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u12 Z515 12),(R (R Z4540 u32 32) u96 96),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u29 Z1568 29),Z6196,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z7717 u28 28) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3051⟩,⟨⟨Z967,(R (R (R Z4855 u32 32) u72 72) u96 96),Z967,Z967⟩,⟨Z1840,Z6584,Z1840,Z1840⟩,Z2649,Z3353⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3761,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1172 u24 24),(R (R Z5599 u32 32) u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2044,(R Z6984 u28 28),Z2044,Z2044⟩,(R Z2810 u39 39)⟩,⟨⟨Z260,(R (R Z4272 u32 32) u96 96),Z260,Z260⟩,⟨Z1388,Z5803,Z1388,Z1388⟩,⟨(R u42 (R u12 Z2257 12) 42),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,Z2976⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4588,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u42 Z1723 42),Z6377,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2522,(R (R Z7781 u64 64) u128 128),Z2522,Z2522⟩,Z3093⟩,⟨⟨Z993,(R (R Z5316 u32 32) u96 96),Z993,Z993⟩,⟨Z1860,Z6648,Z1860,Z1860⟩,Z2671,Z3433⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3825,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1199,(R (R Z5662 u32 32) u96 96),Z1199,Z1199⟩,⟨(R u109 Z2122 109),Z7145,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u103 Z2833 103)⟩,⟨⟨(R Z323 u39 39),(R Z4350 u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1411,Z5996,Z1411,Z1411⟩,⟨(R u45 Z2303 45),(R Z7643 u24 24),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3004⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4696 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1789,(R Z6465 u24 24),Z1789,Z1789⟩,⟨(R u113 Z2554 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3158⟩,⟨⟨Z1028,(R (R Z5370 u32 32) u96 96),Z1028,Z1028⟩,⟨(R u109 Z1906 109),(R Z6719 u24 24),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2720 113),Z3528⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z5720 u32 32) u96 96) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2209,Z7325,Z2209,Z2209⟩,Z2878⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4515 u32 32) u96 96),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1474 29),Z6076,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 (R u42 Z2335 42) 45),(R (R (R Z7687 u24 24) u64 64) u128 128),(R u45 (R u42 Z2335 42) 45),(R u45 (R u42 Z2335 42) 45)⟩,Z3032⟩,⟨⟨Z924,(R (R (R Z4802 u32 32) u72 72) u96 96),Z924,Z924⟩,⟨Z1823,(R Z6520 u28 28),Z1823,Z1823⟩,(R u49 Z2591 49),(R (R Z3258 u111 111) u128 128)⟩,⟨⟨(R u29 Z1050 29),Z5407,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1947,(R Z6824 u24 24),Z1947,Z1947⟩,Z2755,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1133,(R (R Z5521 u32 32) u96 96),Z1133,Z1133⟩,⟨(R u103 Z2015 103),(R (R Z6877 u64 64) u128 128),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2783⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R (R Z4007 u32 32) u72 72) u96 96),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1353,Z5757,Z1353,Z1353⟩,⟨(R u42 Z2243 42),(R (R (R Z7521 u28 28) u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,(R u42 Z2949 42)⟩,⟨⟨(R u79 Z550 79),(R (R Z4544 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6216,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z7731 u28 28) u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3066⟩,⟨⟨Z971,(R Z4859 u72 72),Z971,Z971⟩,⟨Z1848,(R (R Z6600 u64 64) u128 128),Z1848,Z1848⟩,Z2659,Z3375⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1179,(R (R Z5605 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2048,Z7009,Z2048,Z2048⟩,Z2818⟩,⟨⟨Z270,Z4277,Z270,Z270⟩,⟨Z1393,Z5869,Z1393,Z1393⟩,⟨(R u12 Z2261 12),(R (R Z7617 u64 64) u128 128),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z2987⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z4604 u112 112),(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨Z1750,(R Z6408 u28 28),Z1750,Z1750⟩,⟨(R u49 Z2526 49),Z7797,(R u49 Z2526 49),(R u49 Z2526 49)⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R Z5329 u32 32) u96 96),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1864,Z6664,Z1864,Z1864⟩,Z2675,Z3488⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1234,(R Z5675 u112 112),Z1234,Z1234⟩,⟨(R u42 Z2150 42),Z7209,(R u42 Z2150 42),(R u42 Z2150 42)⟩,Z2843⟩,⟨⟨(R u103 Z342 103),(R (R Z4378 u32 32) u96 96),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1448,Z6008,Z1448,Z1448⟩,⟨(R u109 Z2314 109),(R Z7654 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3011⟩,⟨⟨Z883,Z4709,Z883,Z883⟩,⟨(R u103 Z1798 103),(R Z6476 u24 24),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u113 Z2558 113),Z3183⟩,⟨⟨Z1032,Z5376,Z1032,Z1032⟩,⟨Z1924,Z6777,Z1924,Z1924⟩,Z2737,Z3536⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨(R u93 Z1299 93),(R (R Z5724 u32 32) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2217,(R Z7336 u24 24),Z2217,Z2217⟩,(R Z2887 u128 128)⟩,⟨⟨(R u65 Z441 65),(R (R Z4519 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1490 93),(R (R Z6100 u64 64) u128 128),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7691 u28 28),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3037⟩,⟨⟨Z929,(R Z4828 u72 72),Z929,Z929⟩,⟨Z1827,Z6536,Z1827,Z1827⟩,(R u113 Z2605 113),(R Z3263 u111 111)⟩,⟨⟨(R u93 Z1082 93),(R (R Z5420 u32 32) u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1962,(R Z6831 u28 28),Z1962,Z1962⟩,Z2764,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1142 u94 94),(R (R (R Z5537 u32 32) u96 96) u112 112),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R (R u103 Z2024 103) u111 111),(R Z6889 u24 24),(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,Z2787⟩,⟨⟨(R u65 Z226 65),(R (R Z4030 u72 72) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1358 u94 94),Z5775,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2248,(R (R Z7560 u64 64) u128 128),Z2248,Z2248⟩,(R u42 Z2958 42)⟩,⟨⟨(R u79 Z556 79),(R (R Z4548 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6232 u64 64) u128 128),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z7742,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z981,(R Z4867 u72 72),Z981,Z981⟩,⟨Z1852,Z6616,Z1852,Z1852⟩,Z2663,Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1184,(R Z5612 u112 112),Z1184,Z1184⟩,⟨(R u103 Z2057 103),(R (R Z7035 u64 64) u128 128),(R u103 Z2057 103),(R u103 Z2057 103)⟩,Z2822⟩,⟨⟨(R u78 Z290 78),Z4300,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1400,Z5964,Z1400,Z1400⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z7633 u24 24) u28 28),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,(R Z2995 u106 106)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4619,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R Z1759 u106 106),Z6428,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2530 49),(R (R Z7811 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,(R Z3104 u128 128)⟩,⟨⟨Z1019,(R (R Z5352 u32 32) u96 96),Z1019,Z1019⟩,⟨Z1868,Z6680,Z1868,Z1868⟩,Z2679,Z3496⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1252 u72 72) u96 96),(R (R Z5708 u32 32) u96 96),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R u42 Z2157 42),(R Z7240 u28 28),(R u42 Z2157 42),(R u42 Z2157 42)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z354,(R (R Z4427 u32 32) u96 96),Z354,Z354⟩,⟨(R Z1463 u76 76),Z6024,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2323 109),(R Z7667 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3019⟩,⟨⟨Z905,Z4720,Z905,Z905⟩,⟨(R u103 Z1809 103),(R Z6488 u24 24),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u49 Z2577 49),(R Z3209 u94 94)⟩,⟨⟨Z1036,Z5380,Z1036,Z1036⟩,⟨Z1934,(R Z6806 u24 24),Z1934,Z1934⟩,Z2745,Z3572⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3877,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1328 u28 28),(R (R Z5741 u32 32) u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2224,(R (R Z7376 u64 64) u128 128),Z2224,Z2224⟩,(R Z2892 u128 128)⟩,⟨⟨(R Z455 u77 77),(R (R Z4532 u32 32) u96 96),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u93 Z1497 93),Z6152,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R Z2456 u64 64),(R Z7699 u28 28),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3043⟩,⟨⟨Z933,(R (R (R Z4838 u32 32) u72 72) u96 96),Z933,Z933⟩,⟨Z1831,Z6552,Z1831,Z1831⟩,(R u113 Z2615 113),Z3327⟩,⟨⟨Z1114,(R (R Z5454 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1971,Z6840,Z1971,Z1971⟩,Z2771,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28936 ok28936)
