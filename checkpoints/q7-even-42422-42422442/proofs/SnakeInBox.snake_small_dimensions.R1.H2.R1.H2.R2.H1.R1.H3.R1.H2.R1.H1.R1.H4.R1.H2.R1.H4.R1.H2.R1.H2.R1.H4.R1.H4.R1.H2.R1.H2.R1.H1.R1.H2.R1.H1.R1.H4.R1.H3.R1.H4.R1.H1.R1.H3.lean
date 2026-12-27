import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s27694 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162439) (lf 7674737355146901635140) (lf 155653)) (node (lf 8412526037914533249156) (lf 7527055291976643887128) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 8265105215404137693238) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 7674485122781442850828) (lf 1876163) (lf 1876163))) (node (node (lf 92919001325703) (lf 3187075) (lf 9076870070726705397868) (lf 92919001325703)) (node (lf 11611185293) (lf 7527091322972686172188) (lf 11611185293) (lf 11611185293)) (node (lf 128107132035269) (lf 1130533258238197772) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726059) (lf 1153056753933271052) (lf 15906726059) (lf 15906726059))) (node (node (lf 10134659219) (lf 116553870237726) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 1008911876090232862) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206733) (lf 1130534360702631992) (lf 15101206733) (lf 15101206733)) (node (lf 1135041812513849524) (lf 747678907909849108) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 5972893705) (lf 1135012670153392192) (lf 5972893705) (lf 5972893705)) (node (lf 516147) (lf 7822284272944942678060) (lf 516147) (lf 516147)) (node (lf 6510288981) (lf 6051171642093026263048) (lf 6510288981) (lf 6510288981)) (node (lf 3178761) (lf 8560172045895129923620) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3359055) (lf 8707908145663846449220) (lf 1597587)) (node (lf 8486322024707295297670) (lf 9298023787849274884120) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377247941) (lf 9298122889031309770816) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 9002686724887965515788) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033287691) (lf 734172511369134104) (lf 5033287691) (lf 5033287691)) (node (lf 16040452263) (lf 783718697226534942) (lf 16040452263) (lf 16040452263)) (node (lf 44535388921925) (lf 1130493676355878932) (lf 44535388921925) (lf 44535388921925)) (node (lf 9298226494919463764140) (lf 6789149494732342476814) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339626131) (lf 918841537642201128) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 1135030259721961502) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327135043605) (lf 138001997561926) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805122822326) (lf 9076843000750429503508) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1269907) (lf 1135019264605519939) (lf 1269907) (lf 1269907)) (node (lf 9224227824150015983770) (lf 9297969756748374245422) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056413) (lf 6125057697579801018376) (lf 2056413) (lf 2056413)) (node (lf 3408159) (lf 8781695104366632828964) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 1107994367903858758) (lf 10000375941)) (node (lf 15637749927) (lf 963856087935860764) (lf 15637749927) (lf 15637749927)) (node (lf 1035945575395639430) (lf 9298167937122211463254) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 9076545758776975998988) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293049477) (lf 89620666892316) (lf 95118293049477) (lf 95118293049477)) (node (lf 92487031301390908245950482) (lf 954857684640038942) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510062301325) (lf 1130531059885998102) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906709713) (lf 9076680867865308987406) (lf 15906709713) (lf 15906709713))) (node (node (lf 84022336846697872777953286) (lf 819750800632234030) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772813337) (lf 8264961092519480180776) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269653250196) (lf 127553751547992) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2056427) (lf 7305793441184017317910) (lf 2056427) (lf 2056427))) (node (node (lf 4362330141) (lf 7379400274593406222360) (lf 4362330141) (lf 4362330141)) (node (lf 12685058205) (lf 9298122879135705120814) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 8560117987306438590472) (lf 6241820749) (lf 6241820749)) (node (lf 3440941) (lf 1044926379995103270) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9597689991) (lf 3309923) (lf 1153051260938453072) (lf 9597689991)) (node (lf 11745468587) (lf 7822194192156302082076) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 1130531058946473992) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 936825694213242892) (lf 16577847527) (lf 16577847527))) (node (node (lf 95667109314694) (lf 1008913529384468508) (lf 95667109314694) (lf 95667109314694)) (node (lf 93091568025198314593222676) (lf 918833285130780702) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1504262754050588686) (lf 1130511269750145062) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16577880243) (lf 140747018534926) (lf 16577880243) (lf 16577880243))) (node (node (lf 1253401) (lf 963870381587324982) (lf 1253401) (lf 1253401)) (node (lf 106115288719529) (lf 7896161319033439420456) (lf 106115288719529) (lf 106115288719529)) (node (lf 122609976533143) (lf 1130538762238869612) (lf 122609976533143) (lf 122609976533143)) (node (lf 25636487230) (lf 6789149506826970382372) (lf 25636487230) (lf 25636487230))) (node (node (lf 417827) (lf 6641584554839210524696) (lf 417827) (lf 417827)) (node (lf 516127) (lf 7896161325630509187124) (lf 516127) (lf 516127)) (node (lf 15101321431) (lf 8707800026287440527368) (lf 15101321431) (lf 15101321431)) (node (lf 3359035) (lf 9076689898154307928120) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 9076689904751377694788) (lf 1106053)) (node (lf 30239321546759) (lf 9297942723055982067736) (lf 30239321546759) (lf 30239321546759)) (node (lf 1613893) (lf 7822320312737077985344) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 9002650696090946486284) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739076749) (lf 7527136358968959959068) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747652) (lf 140754333827084) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 68726792233005) (lf 9076473702282449567758) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46731190509587) (lf 123156241842206) (lf 46731190509587) (lf 46731190509587)) (node (lf 31339772698647) (lf 963880277192015902) (lf 31339772698647) (lf 31339772698647)) (node (lf 5704933395) (lf 1130512371275055172) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 828743701202665492) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462613) (lf 918844288233209928) (lf 101715094462613) (lf 101715094462613)) (node (lf 11584834534455200006170) (lf 7527172396562072010796) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510288969) (lf 8781289765007005958152) (lf 6510288969) (lf 6510288969)) (node (lf 3326217) (lf 8560181053094384680996) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3539279) (lf 9076861041537218084932) (lf 2483101701)) (node (lf 57727112241189) (lf 7896161310237346398232) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 7896161336625625464904) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 7231862344203410636812) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476787339) (lf 107212584501272) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 900812289282998302) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 1130517865612050452) (lf 59928820162573) (lf 59928820162573)) (node (lf 909359) (lf 7231952417295469838350) (lf 909359) (lf 909359))) (node (node (lf 117108525703317) (lf 1008913530189774888) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669463) (lf 8264916056523206393896) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974708232082422267924) (lf 1130537660177088582) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986913337) (lf 7674584207470803320854) (lf 7986913337) (lf 7986913337))) (node (node (lf 4093878293) (lf 1008922877850550356) (lf 4093878293) (lf 4093878293)) (node (lf 4362575901) (lf 9297978763947629002798) (lf 4362575901) (lf 4362575901)) (node (lf 2056415) (lf 738665111585325064) (lf 2056415) (lf 2056415)) (node (lf 3522847) (lf 9076897052742051069988) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 1153049061244076102) (lf 13221666949)) (node (lf 12416524453) (lf 6420223628153316507676) (lf 12416524453) (lf 12416524453)) (node (lf 57729259987013) (lf 1130485978969063432) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 828739303156154380) (lf 7047274567) (lf 7047274567))) (node (node (lf 918820095354028164) (lf 774704902311346204) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12282388627) (lf 810743593928343582) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 140754333909014) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941713) (lf 8560181040999756775438) (lf 1941713) (lf 1941713))) (node (node (lf 84023517546408279848181766) (lf 1008913530592428078) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3825655849) (lf 7896071247040891846696) (lf 3825655849) (lf 3825655849)) (node (lf 48934106488855) (lf 138005084799064) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436585662906428) (lf 891795195497594902) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 794655) (lf 9297861658262689251352) (lf 794655) (lf 794655)) (node (lf 16980091037) (lf 8264961099116549947444) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 7305793433487435923464) (lf 6241755165) (lf 6241755165)) (node (lf 3408175) (lf 9076861025044543668262) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10134610055) (lf 3342697) (lf 1062977062656868440) (lf 10134610055)) (node (lf 8633859947400709554314) (lf 6715398554930970476572) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874249) (lf 1130538755527983112) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 1153035863212032012) (lf 16577781927) (lf 16577781927))) (node (node (lf 122893) (lf 94562496643102) (lf 122893) (lf 122893)) (node (lf 134702322573461) (lf 1135006070465789982) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448841) (lf 1130531060959739942) (lf 5436448841) (lf 5436448841)) (node (lf 7852679253) (lf 1153049057485979662) (lf 7852679253) (lf 7852679253))) (node (node (lf 48929945346069) (lf 900825489529700416) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288703129) (lf 7527055302971760164908) (lf 106115288703129) (lf 106115288703129)) (node (lf 1108007568553951382) (lf 140754334629998) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224555201) (lf 8560036937906308562980) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1466531) (lf 7527028270378879615000) (lf 1466531) (lf 1466531)) (node (lf 105565935550638) (lf 9298122882434240004148) (lf 105565935550638) (lf 105565935550638)) (node (lf 141302345490641) (lf 1044909887320686600) (lf 141302345490641) (lf 141302345490641)) (node (lf 3506491) (lf 9002947957855609290808) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 8707800059272789360708) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 7084369463003828371480) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 7822338327135587500096) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925283) (lf 7231790286609372577804) (lf 1925283) (lf 1925283))) (node (node (lf 900803497552822404) (lf 3539325) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026049777679) (lf 9298023790048298139676) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249747592) (lf 1130512367651176462) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15906726093) (lf 7305649321597894688782) (lf 15906726093) (lf 15906726093))) (node (node (lf 46731190509573) (lf 138546787147806) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638307581975) (lf 963882476215304222) (lf 34638307581975) (lf 34638307581975)) (node (lf 16309215443) (lf 1044942876092203076) (lf 16309215443) (lf 16309215443)) (node (lf 7986667575) (lf 9076680871163843870740) (lf 7986667575) (lf 7986667575))) (node (node (lf 84122707067016) (lf 1008916274136809539) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056381) (lf 8265096202707324796972) (lf 2056381) (lf 2056381)) (node (lf 761939) (lf 5534689829625983565832) (lf 761939) (lf 761939)) (node (lf 3195157) (lf 8560226089090658467876) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3473749) (lf 8707800060372300988486) (lf 4630618117)) (node (lf 31338833158153) (lf 774704900767727644) (lf 31338833158153) (lf 31338833158153)) (node (lf 5839069255) (lf 9298122893429356281928) (lf 5839069255) (lf 5839069255)) (node (lf 16443580645) (lf 9002749775282748817420) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217674763) (lf 864774695835664408) (lf 42334217674763) (lf 42334217674763)) (node (lf 1433769) (lf 1008898681950502942) (lf 1433769) (lf 1433769)) (node (lf 100344827885064449117683724) (lf 1130534358286712852) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960209) (lf 8560117990604973473806) (lf 16040960209) (lf 16040960209))) (node (node (lf 99516339626117) (lf 900814488306475052) (lf 99516339626117) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 7379508369780556333096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470319253) (lf 138002668650576) (lf 134704470319253) (lf 134704470319253)) (node (lf 7852597337) (lf 7305658333195195957270) (lf 7852597337) (lf 7852597337))) (node (node (lf 846763051944411276) (lf 1008923970718318659) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8389107765) (lf 7896071250339426730030) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 6789149491433807593480) (lf 2056395) (lf 2056395)) (node (lf 3309861) (lf 1153022670817132582) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 1098992666073038928) (lf 2617319431)) (node (lf 128105521160357) (lf 7527028272577902870556) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120453641) (lf 882790748243132424) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 7305793435686459179020) (lf 7449927719) (lf 7449927719))) (node (node (lf 918828892453707908) (lf 864776894858919964) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 31339638579237) (lf 918829986595848222) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854109071898132620) (lf 936838892849070116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2105553) (lf 8781587005880947834894) (lf 2105553) (lf 2105553))) (node (node (lf 118207768879239) (lf 954862087988478004) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825639449) (lf 7822320299542938452008) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 1130534363923857512) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224719037) (lf 8560226081394077073430) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 532509) (lf 810731499300306968) (lf 532509) (lf 532509)) (node (lf 4362592303) (lf 7822284277342989189172) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 1153029265873731592) (lf 16980386013) (lf 16980386013)) (node (lf 3277107) (lf 882806687940509752) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 1108015258624950360) (lf 13355901063)) (node (lf 11068316684945203691532) (lf 7895990175650529263644) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 99135754491495030974873608) (lf 1130494775330652172) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7047258185) (lf 140746884317196) (lf 7047258185) (lf 7047258185))) (node (node (lf 663567) (lf 98960543219742) (lf 663567) (lf 663567)) (node (lf 101716973625493) (lf 954863182198259742) (lf 101716973625493) (lf 101716973625493)) (node (lf 663625) (lf 1130538757541249062) (lf 663625) (lf 663625)) (node (lf 68727329169461) (lf 1153055654555844622) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 31337759301641) (lf 918839882200670272) (lf 31337759301641) (lf 31337759301641)) (node (lf 864792845495992488) (lf 8264952087519248678956) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 48934106603593) (lf 5239505895649074839560) (lf 48934106603593) (lf 48934106603593)) (node (lf 3187075) (lf 7674674287159932289060) (lf 3187075) (lf 3187075))) (node (node (lf 88255274414894044227608610) (lf 7084324427007554584600) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17248559295) (lf 7822284278442500816950) (lf 17248559295) (lf 17248559295)) (node (lf 140752589668572) (lf 9076842994153359736840) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408193) (lf 1098979471933505592) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3440973) (lf 1071964470836396100) (lf 1597575)) (node (lf 6715398561535624495238) (lf 7527136356769936703512) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111747322053) (lf 7896161332227578953792) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876069) (lf 9076464693983683182604) (lf 1876069) (lf 1876069))) (node (node (lf 900812294652502148) (lf 3441023) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11745452199) (lf 9298113862040845713436) (lf 11745452199) (lf 11745452199)) (node (lf 13758980235) (lf 1071941932995690510) (lf 13758980235) (lf 13758980235)) (node (lf 15906676909) (lf 8781388847497343172622) (lf 15906676909) (lf 15906676909))) (node (node (lf 83418980840616371656237060) (lf 783718705078321192) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93696104730989123407855638) (lf 1008922871206674462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610181) (lf 1130537660042870852) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805928259798) (lf 8560226080294565445652) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 101165338624136) (lf 954875276826345539) (lf 101165338624136) (lf 101165338624136)) (node (lf 1466539) (lf 6715425586424339398702) (lf 1466539) (lf 1466539)) (node (lf 1558296054108602394) (lf 7305586267904576503816) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3277079) (lf 9076734923155465437220) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 1044943972181147718) (lf 9463472261)) (node (lf 11342766245) (lf 864776894657314844) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575462789314) (lf 9298113888429124780108) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676933) (lf 7231871351402665394188) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217805837) (lf 963853888912908312) (lf 42334217805837) (lf 42334217805837)) (node (lf 1581225) (lf 819749693805658142) (lf 1581225) (lf 1581225)) (node (lf 130305886871749) (lf 1130494776001740822) (lf 130305886871749) (lf 130305886871749)) (node (lf 1958121) (lf 1153022669206519822) (lf 1958121) (lf 1958121))) (node (node (lf 1237015) (lf 1008900880973979692) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 7084369471799921393704) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990909030104334484) (lf 1130534362313244752) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1693418338862694456) (lf 828744800714293270) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 8117414155484147122316) (lf 702645106767003672) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 8265060175009817395246) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 8560036922513145774088) (lf 6510321749) (lf 6510321749)) (node (lf 3309863) (lf 891803991590617126) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764852231) (lf 3162467) (lf 9003056057440805912656) (lf 4764852231)) (node (lf 15637749897) (lf 6715389547731715719196) (lf 15637749897) (lf 15637749897)) (node (lf 48933703852101) (lf 1130517864806744072) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040927463) (lf 1153029266142167052) (lf 16040927463) (lf 16040927463))) (node (node (lf 385039) (lf 954848888547205148) (lf 385039) (lf 385039)) (node (lf 64324987297813) (lf 1135002771930857502) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436399631) (lf 1098968476816801819) (lf 5436399631) (lf 5436399631)) (node (lf 7986896947) (lf 1044913185855569934) (lf 7986896947) (lf 7986896947))) (node (node (lf 963870386017198226) (lf 1008905279020490804) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 94298575369917379513745432) (lf 7822338313941447966760) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 12618104419557713690646) (lf 1130534364192292972) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 9335178535360133824700) (lf 1107967979624792086) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 794649) (lf 954846689523646488) (lf 794649) (lf 794649)) (node (lf 4228309023) (lf 7822320306140008218676) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 9076689871766028861448) (lf 14832803997) (lf 14832803997)) (node (lf 3506485) (lf 891813887195267128) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4899151881) (lf 3424633) (lf 9076861061328427384936) (lf 4899151881)) (node (lf 11611234469) (lf 7822230220953321111580) (lf 11611234469) (lf 11611234469)) (node (lf 110514274869385) (lf 1130517865075179532) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638012073) (lf 9003074034455920082956) (lf 15638012073) (lf 15638012073))) (node (node (lf 663561) (lf 105557613084702) (lf 663561) (lf 663561)) (node (lf 134702322458773) (lf 900825483422728222) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223437) (lf 1130517868027969592) (lf 6510223437) (lf 6510223437)) (node (lf 139104664461493) (lf 7674584206371291693076) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5972893717) (lf 963875879145463872) (lf 5972893717) (lf 5972893717)) (node (lf 516157) (lf 8264961094718503436332) (lf 516157) (lf 516157)) (node (lf 5973401673) (lf 8559919828922833928200) (lf 5973401673) (lf 5973401673)) (node (lf 3449251) (lf 9076626836764408348708) (lf 3449251) (lf 3449251))) (node (node (lf 99517145063557) (lf 8264916047727113371672) (lf 99517145063557) (lf 99517145063557)) (node (lf 565315) (lf 7896107283534492270646) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 1153056753664835592) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195205) (lf 1153049060304551992) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155655) (lf 3211591) (lf 891820484265033796) (lf 155655)) (node (lf 8412526040113556504708) (lf 7822203197156533583896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 9298122883533751631926) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 639588118806249484) (lf 1876131) (lf 1876131))) (node (node (lf 110511187370119) (lf 3219847) (lf 9076897092324469669996) (lf 110511187370119)) (node (lf 15906218149) (lf 7822239228152575868956) (lf 15906218149) (lf 15906218149)) (node (lf 114912455598217) (lf 1130534357749841932) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234301610) (lf 6051198666989325418510) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 116561319460894) (lf 12013707411) (lf 12013707411)) (node (lf 9002857884217955877012) (lf 1135012667535654942) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206729) (lf 1130537659237564472) (lf 15101206729) (lf 15101206729)) (node (lf 1103514964915290292) (lf 8560036929110215540756) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5973155865) (lf 1135012667535679552) (lf 5973155865) (lf 5973155865)) (node (lf 516139) (lf 7896071249239915102252) (lf 516139) (lf 516139)) (node (lf 53332287332377) (lf 6124958618387998687240) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 9076680879959936892964) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 9003056050843736145988) (lf 7158066364012550996100)) (node (lf 1384489) (lf 7527172385566955733016) (lf 1384489) (lf 1384489)) (node (lf 117111747289221) (lf 9298167925027583557696) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 9076473701182937939980) (lf 7852630117) (lf 7852630117))) (node (node (lf 9597722763) (lf 878287699444989976) (lf 9597722763) (lf 9597722763)) (node (lf 12819226767) (lf 810740295393411102) (lf 12819226767) (lf 12819226767)) (node (lf 59928551710789) (lf 1130494775867523092) (lf 59928551710789) (lf 59928551710789)) (node (lf 1957999) (lf 8560036925811680657422) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 954870334661230632) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802505339063) (lf 6641602578033813061672) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632900) (lf 1130531063107223622) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1112522164304265398) (lf 9076861015148939018260) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269899) (lf 963886879429279828) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 7527091332868290822190) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 6789140484234552836104) (lf 1810587) (lf 1810587)) (node (lf 3440927) (lf 9076843009546522525732) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 140750776631366) (lf 11074117765)) (node (lf 101716168335497) (lf 1008892084880654364) (lf 101716168335497) (lf 101716168335497)) (node (lf 1646665) (lf 1130480481410842632) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 7231952416195958210572) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 85766403506204) (lf 112710479093893) (lf 112710479093893)) (node (lf 12282405043) (lf 963864884028997662) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323533) (lf 1130534358420930582) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941737) (lf 1153029266276384782) (lf 1941737) (lf 1941737))) (node (node (lf 84023517438318590189256710) (lf 918829986596020270) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3825655861) (lf 7379562412976084877352) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 138004279394392) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 882787996242837526) (lf 2072701) (lf 2072701))) (node (node (lf 253977) (lf 7526974227183351070744) (lf 253977) (lf 253977)) (node (lf 16980091061) (lf 9298167915131978907694) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 8781478916191355863048) (lf 8389369941) (lf 8389369941)) (node (lf 3457325) (lf 1107976775717814310) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 1153052360450097232) (lf 10134560903)) (node (lf 11611234443) (lf 7895981168451274506268) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 1130533257969762312) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 8560226075896518934540) (lf 16040911047) (lf 16040911047))) (node (node (lf 11678113930) (lf 1134996726765027356) (lf 11678113930) (lf 11678113930)) (node (lf 101716973740197) (lf 954862082686615582) (lf 101716973740197) (lf 101716973740197)) (node (lf 1504262754050555918) (lf 1130512369261789222) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 9224480056519836713138) (lf 8781695092272004923406) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910037) (lf 963877534855512118) (lf 1677910037) (lf 1677910037)) (node (lf 106115288719513) (lf 8265096200508301541416) (lf 106115288719513) (lf 106115288719513)) (node (lf 135804116066455) (lf 140754334613612) (lf 135804116066455) (lf 135804116066455)) (node (lf 210014640652350) (lf 7305658340891777351716) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1351843) (lf 6715371531134182948888) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 8265096207105371308084) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 9002947931467330224136) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 936849883469054008) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3375433) (lf 1153030369411907652) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 7084360455804573614104) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734412161093) (lf 7896107289032050409536) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 1152999579327774732) (lf 1892515) (lf 1892515))) (node (node (lf 110512261111941) (lf 3441021) (lf 110512261111941) (lf 110512261111941)) (node (lf 8707709974640019669132) (lf 7822284264148849655836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 936859236700815496) (lf 1130494775464869902) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13429788191944845590604) (lf 6125057700878335901710) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 29139004497941) (lf 123151745310750) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424767508519) (lf 1008916274136809502) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430150867) (lf 1130517868833275972) (lf 14430150867) (lf 14430150867)) (node (lf 7986896983) (lf 8560117993903508357140) (lf 7986896983) (lf 7986896983))) (node (node (lf 101715094462601) (lf 954873077803057219) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564861) (lf 8265042159511796252716) (lf 1564861) (lf 1564861)) (node (lf 6510288921) (lf 9002650693891923230728) (lf 6510288921) (lf 6510288921)) (node (lf 3375377) (lf 9002902910864219226148) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 1153055658179723332) (lf 4630585349)) (node (lf 31338833174537) (lf 8265105198911463276568) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670170696942895236) (lf 8265096218100487585864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 7674584201973245181964) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 783715955561054232) (lf 13624270987) (lf 13624270987)) (node (lf 11745468585) (lf 918826688060915742) (lf 11745468585) (lf 11745468585)) (node (lf 59928551661581) (lf 137998642118676) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 7305739393590442262542) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190661) (lf 1135014319756378152) (lf 99516071190661) (lf 99516071190661)) (node (lf 135801968418983) (lf 8264925063722461151272) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726246480931749908) (lf 1130538759688732742) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986815065) (lf 738672808166719510) (lf 7986815065) (lf 7986815065))) (node (node (lf 6241361941) (lf 1135023665269669972) (lf 6241361941) (lf 6241361941)) (node (lf 8389140541) (lf 7379562416274619760686) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 8560027915313891016712) (lf 1826971) (lf 1826971)) (node (lf 3178789) (lf 1153055656032239652) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3539291) (lf 9076861042636729712710) (lf 13221798021)) (node (lf 11342749833) (lf 6641584557038233780252) (lf 11342749833) (lf 11342749833)) (node (lf 40136939708425) (lf 1130493675550572552) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 8560117989505461846028) (lf 7047274535) (lf 7047274535))) (node (node (lf 918828891447050372) (lf 783715955829489692) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308953267) (lf 819750793317302302) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132676) (lf 1130494776941264932) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248886993) (lf 9076689875064563744782) (lf 17248886993) (lf 17248886993))) (node (node (lf 100615582834835) (lf 1135002771931029550) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655833) (lf 8265006128515753967656) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254295) (lf 138005219033176) (lf 65426915254295) (lf 65426915254295)) (node (lf 1711436585126035516) (lf 8560181045397803286550) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 6510092319) (lf 756688302966554648) (lf 6510092319) (lf 6510092319)) (node (lf 9298023808193998979228) (lf 9297978767246163886132) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389369885) (lf 7674728314962298044424) (lf 8389369885) (lf 8389369885)) (node (lf 3457327) (lf 1153056755678101542) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208351879) (lf 3178861) (lf 1099005860212703320) (lf 11208351879)) (node (lf 1417261) (lf 7084333436405832597532) (lf 1417261) (lf 1417261)) (node (lf 57730333745161) (lf 140754333794312) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 1044912086343942156) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435940877) (lf 107213926793246) (lf 5435940877) (lf 5435940877)) (node (lf 103916265447589) (lf 864791188308672542) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223437) (lf 1130533259983028262) (lf 6510223437) (lf 6510223437)) (node (lf 8389566549) (lf 9076861011850404134926) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677910025) (lf 900825483422752832) (lf 1677910025) (lf 1677910025)) (node (lf 101716973658265) (lf 8264925065921484406828) (lf 101716973658265) (lf 101716973658265)) (node (lf 1108003719927611542) (lf 1130538762775740532) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17248821441) (lf 9002758795676143108132) (lf 17248821441) (lf 17248821441))) (node (node (lf 1351717) (lf 8264898033328603856920) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 9298167918430513791028) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 1098953083654438920) (lf 141302345474257) (lf 141302345474257)) (node (lf 3522875) (lf 9076734934150581715000) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3490121) (lf 9002947964452679057476) (lf 1138823)) (node (lf 100617059377319) (lf 7896026202248525037592) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926681079912863791333380) (lf 7896125303430559924288) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 666609716570521612) (lf 1990851) (lf 1990851))) (node (node (lf 900812293645844612) (lf 3359103) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11142112669538808283150) (lf 8265042150715703230492) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044949476249731208) (lf 1130517865209397262) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726061) (lf 7674584203072756809742) (lf 15906726061) (lf 15906726061))) (node (node (lf 46732801187861) (lf 138551552344094) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633159703) (lf 1008918473160097822) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134419) (lf 1130531062973005892) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 891794095985967124) (lf 7986667575) (lf 7986667575))) (node (node (lf 101165338640532) (lf 1135017065582231619) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564851) (lf 8265105209906579554348) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 666607517547266056) (lf 761931) (lf 761931)) (node (lf 3277077) (lf 8707800041680603316260) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3490133) (lf 9002947965552190685254) (lf 2483200005)) (node (lf 57728185999397) (lf 783712100156686364) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821732469624815622) (lf 9298167929425630068808) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241477) (lf 9076536751577721241612) (lf 15638241477) (lf 15638241477))) (node (node (lf 3020136461) (lf 900803493190197272) (lf 3020136461) (lf 3020136461)) (node (lf 1581231) (lf 1134999473395925022) (lf 1581231) (lf 1581231)) (node (lf 100344827939109294114947084) (lf 1130537656821645332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958125) (lf 8781478919489890746382) (lf 1958125) (lf 1958125))) (node (node (lf 117110136348821) (lf 900827139401121836) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 7527082322370501181480) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 1044949473161969744) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852597305) (lf 747680007421476886) (lf 7852597305) (lf 7852597305))) (node (node (lf 990878240020267148) (lf 1135024762163740739) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094009373) (lf 8265006131814288850990) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 7305658325498614562824) (lf 1663131) (lf 1663131)) (node (lf 3162407) (lf 7305793449980110340134) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 1107999865461997648) (lf 4764803079)) (node (lf 128104447385737) (lf 7822176177757792567324) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745223) (lf 1130511267736879112) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 882782498684698636) (lf 7986798663) (lf 7986798663))) (node (node (lf 1171471) (lf 900805692213452828) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 954858784151683102) (lf 31339638464533) (lf 31339638464533)) (node (lf 8707854107422429315212) (lf 1130517866685792292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1153052362330144976) (lf 9002947934765865107470) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 118209782161559) (lf 954870335466537012) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362543145) (lf 7896107275837910876200) (lf 4362543145) (lf 4362543145)) (node (lf 12618104419557713788998) (lf 1130537662458789992) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 9445872513900345131196) (lf 9076734915458884042774) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 794653) (lf 864774695634059288) (lf 794653) (lf 794653)) (node (lf 4362592287) (lf 7896071253637961613364) (lf 4362592287) (lf 4362592287)) (node (lf 15101304989) (lf 7674737322161552801800) (lf 15101304989) (lf 15101304989)) (node (lf 3375413) (lf 8560172056890246201400) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 1108019656671527000) (lf 13356032135)) (node (lf 11068532857727317475340) (lf 8264925057125391384604) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 99135754527523827993837576) (lf 1130504670935449612) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047028777) (lf 9003056020057410568204) (lf 7047028777) (lf 7047028777))) (node (node (lf 106505) (lf 100060054863902) (lf 106505) (lf 106505)) (node (lf 134702591025317) (lf 963870381587218462) (lf 134702591025317) (lf 134702591025317)) (node (lf 794705) (lf 140754334040102) (lf 794705) (lf 794705)) (node (lf 139104664576213) (lf 675621313871790100) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 48929945346057) (lf 954868685058244672) (lf 48929945346057) (lf 48929945346057)) (node (lf 864792845495992472) (lf 9297969755648862617644) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 5973401685) (lf 6789032397843495747592) (lf 5973401685) (lf 5973401685)) (node (lf 3260675) (lf 828752497295687716) (lf 3260675) (lf 3260675))) (node (node (lf 88255274378863047984037892) (lf 7379472332187444281368) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248559293) (lf 7896071254737473241142) (lf 17248559293) (lf 17248559293)) (node (lf 1153045214564942032) (lf 1153049057083326472) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522881) (lf 1107986671322464312) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 1098986069003272260) (lf 1204363)) (node (lf 8486322024707362447522) (lf 7822284261949826400280) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125907840344261) (lf 8265096213702441074752) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 7231799293808627335180) (lf 7315726437) (lf 7315726437))) (node (node (lf 1138699) (lf 3473791) (lf 1138699) (lf 1138699)) (node (lf 11745452175) (lf 9298122869240100470812) (lf 11745452175) (lf 11745452175)) (node (lf 15772246155) (lf 1130534357884059662) (lf 15772246155) (lf 15772246155)) (node (lf 16980484301) (lf 9002749776382260445198) (lf 16980484301) (lf 16980484301))) (node (node (lf 86321931657363) (lf 878301994170105896) (lf 86321931657363) (lf 86321931657363)) (node (lf 93696104730988573316399126) (lf 1135023662652096542) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972254741) (lf 1130538759554515012) (lf 48933972254741) (lf 48933972254741)) (node (lf 135805928259766) (lf 1044916484390453268) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 237595) (lf 963882476215304259) (lf 237595) (lf 237595)) (node (lf 2056371) (lf 7084360467899201519662) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 7674521149379438624776) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 1153035864822644772) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 1062958370959065158) (lf 10000343173)) (node (lf 101716168335525) (lf 900805692213149724) (lf 101716168335525) (lf 101716168335525)) (node (lf 963880284776317062) (lf 9298122895628379537484) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676901) (lf 7674593209172499939340) (lf 15906676901) (lf 15906676901))) (node (node (lf 95118293049483) (lf 1008889885857701912) (lf 95118293049483) (lf 95118293049483)) (node (lf 105564794618024) (lf 864785690750451742) (lf 105564794618024) (lf 105564794618024)) (node (lf 112713566560397) (lf 1130504671606538262) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105583) (lf 7305793436785970806798) (lf 2105583) (lf 2105583))) (node (node (lf 47830836387863) (lf 1008913530458210348) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 7379517376979811090472) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098999269653364884) (lf 1130537660848177232) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1693417238545760312) (lf 8560117995003019984918) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 2080563215) (lf 6346382606463792283672) (lf 2080563215) (lf 2080563215)) (node (lf 12953559197) (lf 8265096203806836424750) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 1153012773199069192) (lf 6510321741) (lf 6510321741)) (node (lf 3326247) (lf 8560181054193896308774) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617434119) (lf 3195235) (lf 9076843033735778336848) (lf 2617434119)) (node (lf 128105521160329) (lf 7084324429206577840156) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874309) (lf 85221278679048) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 7674737324360576057356) (lf 16577798375) (lf 16577798375))) (node (node (lf 3154370575) (lf 963856087936163868) (lf 3154370575) (lf 3154370575)) (node (lf 93089501971846011145191444) (lf 819754091852234782) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7449747471) (lf 1130537657895387172) (lf 7449747471) (lf 7449747471)) (node (lf 16577896691) (lf 1071934784022446094) (lf 16577896691) (lf 16577896691))) (node (node (lf 7896026202252887867526) (lf 1008913530995081268) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 7896125290236420390952) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164807) (lf 1130537662727225452) (lf 135804116164807) (lf 135804116164807)) (node (lf 25636552814) (lf 9076843001849941131286) (lf 25636552814) (lf 25636552814))) (node (node (lf 794689) (lf 963853888912605208) (lf 794689) (lf 794689)) (node (lf 516151) (lf 8265042163909842763828) (lf 516151) (lf 516151)) (node (lf 16980353229) (lf 1153030365385375752) (lf 16980353229) (lf 16980353229)) (node (lf 3522869) (lf 8560181064089500958776) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4899282953) (lf 3449251) (lf 9076897090125446414440) (lf 4899282953)) (node (lf 11611234445) (lf 8264952078723155656732) (lf 11611234445) (lf 11611234445)) (node (lf 128107132035271) (lf 85221547114508) (lf 128107132035271) (lf 128107132035271)) (node (lf 1049465172316979368) (lf 9076861010750892507148) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1225023080049508360) (lf 107215269134366) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 6936804533563976614036) (lf 918839882200645662) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510223433) (lf 138001058037816) (lf 6510223433) (lf 6510223433)) (node (lf 139104664330421) (lf 738671708655091732) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 31337759285257) (lf 1008911880586788928) (lf 31337759285257) (lf 31337759285257)) (node (lf 499763) (lf 9297978762848117375020) (lf 499763) (lf 499763)) (node (lf 48934106505241) (lf 9002641686692668473352) (lf 48934106505241) (lf 48934106505241)) (node (lf 3482023) (lf 1153022670682914852) (lf 3482023) (lf 3482023))) (node (node (lf 6641602578041397330052) (lf 9297933715856727310360) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 9298059833138968330294) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 6051171644292049518604) (lf 1892581) (lf 1892581)) (node (lf 3227973) (lf 9076861034940148318264) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 548871) (lf 3260743) (lf 8560181070686570725444) (lf 548871)) (node (lf 1368103) (lf 7895990173451506008088) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 9298167919530025418806) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 8559928838321111941132) (lf 1925351) (lf 1925351))) (node (node (lf 110512261111943) (lf 3375485) (lf 1153056760375722092) (lf 110512261111943)) (node (lf 12684992653) (lf 8264961085922410414108) (lf 12684992653) (lf 12684992653)) (node (lf 128106595131529) (lf 1130537656284774412) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 6051207674188580175886) (lf 1941613) (lf 1941613))) (node (node (lf 7748434236364146507923) (lf 117658683621406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424645268) (lf 918844280247222302) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159329734856) (lf 1130538758749208632) (lf 123159329734856) (lf 123159329734856)) (node (lf 9298262528114529304756) (lf 7231952420594004721684) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 48932092846089) (lf 918844280247222307) (lf 48932092846089) (lf 48932092846089)) (node (lf 516123) (lf 8265006130714777223212) (lf 516123) (lf 516123)) (node (lf 5973385289) (lf 6789041405042750504968) (lf 5973385289) (lf 5973385289)) (node (lf 3260681) (lf 7674737337554715590692) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1089541) (lf 3457359) (lf 9076843027138708570180) (lf 1089541)) (node (lf 31338833174565) (lf 7896125281440327368728) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172896167502018) (lf 8265060189303468556360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 6125057699778824273932) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476770955) (lf 89620398456856) (lf 11476770955) (lf 11476770955)) (node (lf 16040583343) (lf 819747494782369822) (lf 16040583343) (lf 16040583343)) (node (lf 59928820162629) (lf 1130504671472320532) (lf 59928820162629) (lf 59928820162629)) (node (lf 909419) (lf 9002758783581515202574) (lf 909419) (lf 909419))) (node (node (lf 86321931657349) (lf 963862685005930536) (lf 86321931657349) (lf 86321931657349)) (node (lf 101717107859607) (lf 7379472340983537303592) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762089264516544363790356) (lf 1130533262130511942) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913385) (lf 6789140491931134230550) (lf 7986913385) (lf 7986913385))) (node (node (lf 1286173) (lf 963886874261880899) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 7822239238048180518958) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 7305649318299359805448) (lf 1827027) (lf 1827027)) (node (lf 3473695) (lf 1153049058962374692) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 9003056051943247773766) (lf 13221601413)) (node (lf 128105521160359) (lf 1134992876326076444) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453701) (lf 1130481580922486792) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 7305739392490930634764) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552966797) (lf 107212852936732) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 1008900880973791262) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 1130537656955863062) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248919761) (lf 7674737325460087685134) (lf 17248919761) (lf 17248919761))) (node (node (lf 84023517546408279848181778) (lf 1008901984982138926) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 4362543159) (lf 7527136365566029725736) (lf 4362543159) (lf 4362543159)) (node (lf 48934106587159) (lf 138004547862616) (lf 48934106587159) (lf 48934106587159)) (node (lf 1711436585663037532) (lf 8560172038198548529174) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 4362330137) (lf 7895909108658213191704) (lf 4362330137) (lf 4362330137)) (node (lf 12684992669) (lf 7084369478396991160372) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 9002839845076273135624) (lf 6241820701) (lf 6241820701)) (node (lf 3522861) (lf 9076843010646034153510) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 9076897076931306881104) (lf 11208302727)) (node (lf 11745452171) (lf 8264916049926136627228) (lf 11745452171) (lf 11745452171)) (node (lf 57730333810761) (lf 1130534357481406472) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 8707800028486463782924) (lf 16040911015) (lf 16040911015))) (node (node (lf 11678113926) (lf 1134992876326379548) (lf 11678113926) (lf 11678113926)) (node (lf 101716973740181) (lf 963869282075574302) (lf 101716973740181) (lf 101716973740181)) (node (lf 1504262753647902734) (lf 1130517866820010022) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 2007157) (lf 9003056021156922195982) (lf 2007157) (lf 2007157))) (node (node (lf 13745439023113) (lf 1008906378532118582) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107875993) (lf 8265105207707556298792) (lf 101717107875993) (lf 101717107875993)) (node (lf 1108007568553951430) (lf 1130537662861443182) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249050849) (lf 7674593222366639472676) (lf 17249050849) (lf 17249050849))) (node (node (lf 1368227) (lf 7084306412609045069848) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 9298113875234985246772) (lf 12953575599) (lf 12953575599)) (node (lf 6510288977) (lf 9076734907762302648328) (lf 6510288977) (lf 6510288977)) (node (lf 3440955) (lf 8560226100085774745656) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3408201) (lf 936856480538820676) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 7527082313574408159256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412128261) (lf 8265042170506912530496) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990891) (lf 6051198665889813790732) (lf 1990891) (lf 1990891))) (node (node (lf 110512261243017) (lf 3473789) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433647) (lf 7896071240443822080028) (lf 1433647) (lf 1433647)) (node (lf 8560226109437932765320) (lf 1130504671069667342) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429720636300764741676) (lf 6789140487533087719438) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46731190542357) (lf 123158389325854) (lf 46731190542357) (lf 46731190542357)) (node (lf 30239992635415) (lf 1135017065582231582) (lf 30239992635415) (lf 30239992635415)) (node (lf 16309199059) (lf 107762542116932) (lf 16309199059) (lf 16309199059)) (node (lf 974935) (lf 882786896731209748) (lf 974935) (lf 974935))) (node (node (lf 101715094446217) (lf 963880282359513160) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548467) (lf 7822338316140471222316) (lf 1548467) (lf 1548467)) (node (lf 5973286937) (lf 9076437670186895654920) (lf 5973286937) (lf 5973286937)) (node (lf 3457297) (lf 9076689887159191650340) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 936857580050448454) (lf 1409392645)) (node (lf 57728185999399) (lf 9298167903037351002136) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172895966150788) (lf 9298113886230101524552) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 738667310608580620) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 783709902542848024) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953444525) (lf 954855485616750622) (lf 12953444525) (lf 12953444525)) (node (lf 100344827939109294114947140) (lf 1130531059751780372) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407344877742) (lf 7674674275065304383502) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 117108257235077) (lf 783720904101576748) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505322663) (lf 6715425583125804515368) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400518164) (lf 140754334302278) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986815033) (lf 8560027923010472411158) (lf 7986815033) (lf 7986815033))) (node (node (lf 85837127663780156267462668) (lf 1135023662652096579) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 7527136368864564609070) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 9076536749378697986056) (lf 1728715) (lf 1728715)) (node (lf 3195173) (lf 7674674288259443916838) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 9076897071433748742214) (lf 1006706695)) (node (lf 15637749925) (lf 6715371533333206204444) (lf 15637749925) (lf 15637749925)) (node (lf 48933703852103) (lf 1130494775062216712) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986864231) (lf 9002839847275296391180) (lf 7986864231) (lf 7986864231))) (node (node (lf 918828892453707914) (lf 810737553593761820) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8929043885775664726162) (lf 864786790262095902) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8117504253868195217548) (lf 1130504672546062372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2105577) (lf 936826793724870670) (lf 2105577) (lf 2105577))) (node (node (lf 118207768879251) (lf 878301994975412276) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543157) (lf 9298023796645367906344) (lf 4362543157) (lf 4362543157)) (node (lf 47834326425623) (lf 17181925464) (lf 47834326425623) (lf 47834326425623)) (node (lf 14020088509751603462204) (lf 9002902903167637831702) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 237593) (lf 774702701744472088) (lf 237593) (lf 237593)) (node (lf 1564735) (lf 7379562419573154644020) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 882780299661443080) (lf 15101305045) (lf 15101305045)) (node (lf 3506479) (lf 7305793459875714990136) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355835527) (lf 3244397) (lf 1108013059601662040) (lf 13355835527)) (node (lf 24741897609229) (lf 7379481341585722294300) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485877828) (lf 1130481581190922252) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 1098955282677694476) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 122889) (lf 95668450738206) (lf 122889) (lf 122889)) (node (lf 103916265447573) (lf 900819985864507422) (lf 103916265447573) (lf 103916265447573)) (node (lf 663629) (lf 1130534359494672422) (lf 663629) (lf 663629)) (node (lf 8389566517) (lf 1153052356020912142) (lf 8389566517) (lf 8389566517))) (node (node (lf 3825410071) (lf 900827140743299136) (lf 3825410071) (lf 3825410071)) (node (lf 106115288604825) (lf 7084360466799689891884) (lf 106115288604825) (lf 106115288604825)) (node (lf 1108007568553853078) (lf 140754334679156) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304157438144) (lf 1153012775078117412) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 29140078370853) (lf 6420241640352802766872) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047702584) (lf 7379562420672666271798) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1153045214564942032) (lf 1107960283043397640) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3350935) (lf 1153035866164822072) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 1153035866970128452) (lf 1204359)) (node (lf 100617059360903) (lf 8264961083723387158552) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681115941660810297348) (lf 8265060184905422045248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 8559955859918876213260) (lf 1990819) (lf 1990819))) (node (node (lf 7379454317793297612932) (lf 3383707) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11142328850567594852366) (lf 7896125283639350624284) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 630859) (lf 1130531059349127182) (lf 630859) (lf 630859)) (node (lf 16980484325) (lf 738668410120208398) (lf 16980484325) (lf 16980484325))) (node (node (lf 83418980732527781374738436) (lf 774711505823563816) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93694038668630720082395158) (lf 1135019264605519902) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 1130533261996294212) (lf 1744981) (lf 1744981)) (node (lf 135805995245751) (lf 8560181044298291658772) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 828746454143238280) (lf 1135017070347386952) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564843) (lf 9298122878036193493036) (lf 1564843) (lf 1564843)) (node (lf 680011) (lf 6124994647185017716744) (lf 680011) (lf 680011)) (node (lf 3293461) (lf 8781587017975575740452) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 9076734941847163109446) (lf 4630683653)) (node (lf 57727112224777) (lf 810733698323562524) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023060679) (lf 7896161338824648720460) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 1153011673955860492) (lf 15638241445) (lf 15638241445))) (node (node (lf 5167620109) (lf 918817891968114712) (lf 5167620109) (lf 5167620109)) (node (lf 1417385) (lf 783720896249823262) (lf 1417385) (lf 1417385)) (node (lf 100344827939109294114897932) (lf 1130538756333289492) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17248936169) (lf 9002839848374808018958) (lf 17248936169) (lf 17248936169))) (node (node (lf 7822230218758660702340) (lf 963864884029186092) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925142) (lf 7822230227550390878248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470204565) (lf 1130531063778312272) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852466233) (lf 7305739397988488773654) (lf 7852466233) (lf 7852466233))) (node (node (lf 990895282651873428) (lf 1135030259721961539) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107757) (lf 9298023799943902789678) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 7674593206973476683784) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211559) (lf 882796792335859750) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543626759) (lf 3490145) (lf 140751447720016) (lf 1543626759)) (node (lf 12416524425) (lf 8264898035527627112476) (lf 12416524425) (lf 12416524425)) (node (lf 48933166964745) (lf 1130512367248523272) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 8560172032700990390284) (lf 7986798631) (lf 7986798631))) (node (node (lf 3154370575) (lf 900827138327379996) (lf 3154370575) (lf 3154370575)) (node (lf 64325255864357) (lf 963865983540641822) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707854109071898083468) (lf 137999715860516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1990771) (lf 9076734911060837531662) (lf 1990771) (lf 1990771))) (node (node (lf 118209782145171) (lf 963869282075697204) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543129) (lf 8265042157312772997160) (lf 4362543129) (lf 4362543129)) (node (lf 12617969311018801217558) (lf 1130538761970434152) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 9445872513900345000124) (lf 1153035863883120662) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6510092317) (lf 900803493189894168) (lf 6510092317) (lf 6510092317)) (node (lf 532543) (lf 8265006135112823734324) (lf 532543) (lf 532543)) (node (lf 14832804045) (lf 891787498916200456) (lf 14832804045) (lf 14832804045)) (node (lf 3391797) (lf 9076680890955053170744) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122313) (lf 3252619) (lf 140753863868504) (lf 1122313)) (node (lf 11068532865973856059404) (lf 7084360458003596869660) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 99135754527527676485861384) (lf 1130511268005314572) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282128667113555558440) (lf 9076842996352382992396) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5435924489) (lf 105557411520542) (lf 5435924489) (lf 5435924489)) (node (lf 134702591025301) (lf 1008906378532012062) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750395977) (lf 1130511270958104632) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104664576181) (lf 6125057704176870785044) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48932092846103) (lf 954868679756505152) (lf 48932092846103) (lf 48932092846103)) (node (lf 864792845495894168) (lf 7527091331768779194412) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 48934106603545) (lf 7674476113383164837896) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293443) (lf 8560118002699601379364) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414891845003001860) (lf 7527046284777389129752) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17248559289) (lf 8265006136212335362102) (lf 17248559289) (lf 17248559289)) (node (lf 140752589668560) (lf 9076861008551869251592) (lf 140752589668560) (lf 140752589668560)) (node (lf 3547567) (lf 9003056044246666379320) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3490125) (lf 1107993268392230980) (lf 1335435)) (node (lf 8486285992611741450374) (lf 7896071238244798824472) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713432342661) (lf 9298113881832055013440) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 7674521151578461880332) (lf 7852597349) (lf 7852597349))) (node (node (lf 1006739467) (lf 3506559) (lf 1006739467) (lf 1006739467)) (node (lf 12819226791) (lf 9298167905236374257692) (lf 12819226791) (lf 12819226791)) (node (lf 1053954476615417994) (lf 1130537656418992142) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16980484269) (lf 9076536752677232869390) (lf 16980484269) (lf 16980484269))) (node (node (lf 99516071190675) (lf 900812295390167080) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957927) (lf 1008923970718318622) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610133) (lf 140754334285892) (lf 64327403610133) (lf 64327403610133)) (node (lf 135805928128694) (lf 1107966880113164308) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 253979) (lf 1008918473160097859) (lf 253979) (lf 253979)) (node (lf 2056363) (lf 7822230230848925761582) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 675614716802023432) (lf 1810643) (lf 1810643)) (node (lf 3490077) (lf 1044925280483475492) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3211609) (lf 1071965570348023878) (lf 11074084997)) (node (lf 12416524455) (lf 918820090991067164) (lf 12416524455) (lf 12416524455)) (node (lf 1035937878814244998) (lf 9298122900026426048596) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547845) (lf 747674509863337996) (lf 16443547845) (lf 16443547845))) (node (node (lf 112710479093899) (lf 1008913529116033048) (lf 112710479093899) (lf 112710479093899)) (node (lf 1466419) (lf 900814488306286622) (lf 1466419) (lf 1466419)) (node (lf 130306155323589) (lf 1130512368188047382) (lf 130306155323589) (lf 130306155323589)) (node (lf 1958097) (lf 882783598196326414) (lf 1958097) (lf 1958097))) (node (node (lf 47832447000599) (lf 1135001672419401772) (lf 47832447000599) (lf 47832447000599)) (node (lf 1515577) (lf 7527091329569755938856) (lf 1515577) (lf 1515577)) (node (lf 1098995421161226388) (lf 1130538760359821392) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2072827) (lf 9002839852772854530070) (lf 2072827) (lf 2072827))) (node (node (lf 10551816850382935736334) (lf 6420169582758764707864) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16980123837) (lf 9298113871936450363438) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 7674674271766769500168) (lf 8389402717) (lf 8389402717)) (node (lf 3375405) (lf 8560226090190170095654) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764917767) (lf 3228003) (lf 1153049061915164752) (lf 4764917767)) (node (lf 8560118005452542083208) (lf 7379472334386467536924) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535120437257) (lf 137997836812296) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 891789697939456012) (lf 15638257863) (lf 15638257863))) (node (node (lf 95667109314694) (lf 1008895937198424092) (lf 95667109314694) (lf 95667109314694)) (node (lf 93091568025198314593337380) (lf 864790088797028382) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7449665551) (lf 140754334023716) (lf 7449665551) (lf 7449665551)) (node (lf 16443662515) (lf 1098956382189322254) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870386017198214) (lf 1135006073083625524) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 101717107974313) (lf 8265060171711282511912) (lf 101717107974313) (lf 101717107974313)) (node (lf 118211661586583) (lf 1108015258624950299) (lf 118211661586583) (lf 118211661586583)) (node (lf 210014640652350) (lf 9076861016248450646038) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 303139) (lf 1008889885857398808) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 9298059832039456702516) (lf 4228243487) (lf 4228243487)) (node (lf 14832738461) (lf 936823495189987336) (lf 14832738461) (lf 14832738461)) (node (lf 3424567) (lf 8781541992974418231352) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40134926082057) (lf 3506553) (lf 1153055660595642472) (lf 40134926082057)) (node (lf 130303739125901) (lf 9297969746852769595420) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455614601) (lf 137998105247756) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449976939) (lf 1153051256375050252) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 109955995164702) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 954868679756480542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556937) (lf 1130531062167699512) (lf 123709085556937) (lf 123709085556937)) (node (lf 1135041812513980628) (lf 8560027921910960783380) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48929945329673) (lf 1008911876090257472) (lf 48929945329673) (lf 48929945329673)) (node (lf 499755) (lf 7379562415175108132908) (lf 499755) (lf 499755)) (node (lf 5973401625) (lf 9076428662987640897544) (lf 5973401625) (lf 5973401625)) (node (lf 3514795) (lf 7674728330355460833316) (lf 3514795) (lf 3514795))) (node (node (lf 8412526040113757855906) (lf 7084333434206809341976) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 8265060179407863906358) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 6124958620587021942796) (lf 1925349) (lf 1925349)) (node (lf 3260741) (lf 9076897063737167347768) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 9002902928456405270596) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 8264925054926368129048) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 7527172407557188288576) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 8781289767206029213708) (lf 1990887) (lf 1990887))) (node (node (lf 92919001325701) (lf 3391869) (lf 1153056760912593012) (lf 92919001325701)) (node (lf 103915460010125) (lf 7379562406379015110684) (lf 103915460010125) (lf 103915460010125)) (node (lf 128107132035209) (lf 1130538755796418572) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792478765) (lf 7674521152677973508110) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1220629) (lf 117653516083230) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 954873077803057182) (lf 1499191) (lf 1499191)) (node (lf 5839167571) (lf 140754334187576) (lf 5839167571) (lf 5839167571)) (node (lf 1135041811574325428) (lf 7305739396888977145876) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 84122774184073) (lf 918844280247222339) (lf 84122774184073) (lf 84122774184073)) (node (lf 417835) (lf 9298023798844391161900) (lf 417835) (lf 417835)) (node (lf 5973385241) (lf 8559928836122088685576) (lf 5973385241) (lf 5973385241)) (node (lf 3293449) (lf 891802892078989348) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3490127) (lf 1153049061109858372) (lf 1409359877)) (node (lf 22542605918217) (lf 8265060162915189489688) (lf 22542605918217) (lf 22542605918217)) (node (lf 7822338331541218279556) (lf 9298077857433082495048) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 6789140486433576091660) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624254603) (lf 83567380250648) (lf 13624254603) (lf 13624254603)) (node (lf 16040452239) (lf 864783491727163422) (lf 16040452239) (lf 16040452239)) (node (lf 44535388872717) (lf 1130512368053829652) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960495) (lf 1153012773601722382) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516339658901) (lf 963877533915988008) (lf 99516339658901) (lf 99516339658901)) (node (lf 135802102669479) (lf 7527046293573482151976) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400632852) (lf 1130534361642156102) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986913369) (lf 7305649325995941199894) (lf 7986913369) (lf 7986913369))) (node (node (lf 1946329101) (lf 1008922871206674499) (lf 1946329101) (lf 1946329101)) (node (lf 4362575917) (lf 8264961095818015064110) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 7674584199774221926408) (lf 1827019) (lf 1827019)) (node (lf 3490079) (lf 9076861023945032040484) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3473755) (lf 9076843028238220197958) (lf 11074183301)) (node (lf 128104447402121) (lf 6346436651858344083484) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933166964805) (lf 1130484879457419272) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986815079) (lf 7674674273965792755724) (lf 7986815079) (lf 7986815079))) (node (node (lf 774704907278172292) (lf 774708756574732316) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16308936883) (lf 1135001672419213342) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 1130538756467507222) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105581) (lf 891790797451083790) (lf 2105581) (lf 2105581))) (node (node (lf 84023517546404981246148614) (lf 1008901980485607470) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772715033) (lf 7822284270745919422504) (lf 31339772715033) (lf 31339772715033)) (node (lf 65426915254343) (lf 138004682096728) (lf 65426915254343) (lf 65426915254343)) (node (lf 1711436585663037500) (lf 7674737329858134196246) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 532511) (lf 8264843990133075312664) (lf 532511) (lf 532511)) (node (lf 16980091053) (lf 7822239241346715402292) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 1153022668803866632) (lf 8389369933) (lf 8389369933)) (node (lf 3359023) (lf 1153049059096592422) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 1153055658985029712) (lf 13355786375)) (node (lf 15771984011) (lf 9297933718055750565916) (lf 15771984011) (lf 15771984011)) (node (lf 48933703852041) (lf 1130537656016338952) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781959) (lf 9002947933666353479692) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739465) (lf 94568939094046) (lf 1006739465) (lf 1006739465)) (node (lf 134702591025331) (lf 1008905279020367902) (lf 134702591025331) (lf 134702591025331)) (node (lf 1712209) (lf 137999850078246) (lf 1712209) (lf 1712209)) (node (lf 8389566579) (lf 9076842997451894620174) (lf 8389566579) (lf 8389566579))) (node (node (lf 31337759301653) (lf 1008913531129298998) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703145) (lf 9298167911833444024360) (lf 106115288703145) (lf 106115288703145)) (node (lf 999917328870719638) (lf 1130538762373087342) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249050817) (lf 747687704002871332) (lf 17249050817) (lf 17249050817))) (node (node (lf 1400995) (lf 7379454317788934766616) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 8265105214304626065460) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401323098192) (lf 1153035862943596552) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3473723) (lf 8781587028970692018232) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 8560226106682844512324) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 8264952076524132401176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115943860034904130) (lf 9298059838636526469184) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925315) (lf 6124985642184786214924) (lf 1925315) (lf 1925315))) (node (node (lf 756688309476966532) (lf 3506557) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 61026049810471) (lf 8265006121918684200988) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044945627757707400) (lf 1130511268139532302) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16980484331) (lf 7231862345302922264590) (lf 16980484331) (lf 16980484331))) (node (node (lf 46732801155093) (lf 138549404860446) (lf 46732801155093) (lf 46732801155093)) (node (lf 65424633258007) (lf 954875276826345502) (lf 65424633258007) (lf 65424633258007)) (node (lf 14295916691) (lf 138001863344196) (lf 14295916691) (lf 14295916691)) (node (lf 974903) (lf 8560172037099036901396) (lf 974903) (lf 974903))) (node (node (lf 828746454143238280) (lf 963880277192015939) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 8265060173910305767468) (lf 1548459) (lf 1548459)) (node (lf 103971162662587912732344344) (lf 1152999579059339272) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3178773) (lf 936838888352776228) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3424597) (lf 8560226107782356140102) (lf 2483134469)) (node (lf 57727112241161) (lf 756690501989810204) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 8265105225299742343240) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 8560027917512914272268) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 864780748853870616) (lf 1155085) (lf 1155085)) (node (lf 1433773) (lf 963862685005709342) (lf 1433773) (lf 1433773)) (node (lf 100344237589254090412032012) (lf 1130533258775068692) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040960233) (lf 828740402667782158) (lf 16040960233) (lf 16040960233))) (node (node (lf 117110136316053) (lf 878301994438541356) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968320663) (lf 7084360464600666636328) (lf 135801968320663) (lf 135801968320663)) (node (lf 117112149942421) (lf 114359611883600) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986683961) (lf 9076536757075279380502) (lf 7986683961) (lf 7986683961))) (node (node (lf 103914386137229) (lf 1135023667417153620) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074909) (lf 7822284274044454305838) (lf 4094074909) (lf 4094074909)) (node (lf 2056403) (lf 1153011673687425032) (lf 2056403) (lf 2056403)) (node (lf 3260709) (lf 8560118003799113007142) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1044949469739286608) (lf 1543577607)) (node (lf 101716168319113) (lf 7084306414808068325404) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874311) (lf 1130504670667014152) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 9076626823570268815372) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046286980775231620) (lf 864780749122306076) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482805) (lf 900815587817930782) (lf 1482805) (lf 1482805)) (node (lf 8707800064226900869260) (lf 936838887815544859) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1908945) (lf 8560226076996030562318) (lf 1908945) (lf 1908945))) (node (node (lf 100615582834823) (lf 864790095440904244) (lf 100615582834823) (lf 100615582834823)) (node (lf 3825639465) (lf 7527172394363048755240) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003799) (lf 1130533264412213352) (lf 65426781003799) (lf 65426781003799)) (node (lf 141304224719085) (lf 936831191771381782) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509797401) (lf 783709901133430808) (lf 6509797401) (lf 6509797401)) (node (lf 4362592311) (lf 7527136372163099492404) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 8560172030501967134728) (lf 15101305037) (lf 15101305037)) (node (lf 3522863) (lf 7674728341350577111096) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208417415) (lf 3309933) (lf 140753058463832) (lf 11208417415)) (node (lf 59926403915789) (lf 7527055294175667142684) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135164195684672269221896) (lf 1130484879725854732) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 1107962482066653196) (lf 1908841) (lf 1908841))) (node (node (lf 5435940873) (lf 98966985670686) (lf 5435940873) (lf 5435940873)) (node (lf 134702859493557) (lf 918834384642424862) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510223433) (lf 1130537658029604902) (lf 6510223433) (lf 6510223433)) (node (lf 7852433461) (lf 9076897040647423164430) (lf 7852433461) (lf 7852433461))) (node (node (lf 5972893719) (lf 918839888039215168) (lf 5972893719) (lf 5972893719)) (node (lf 7084382990303170461848) (lf 7527082324569524437036) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 9076798001593970114710) (lf 140754334695542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 7305739405685070168100) (lf 3162371) (lf 3162371))) (node (node (lf 55528357437477) (lf 6641602569237720039448) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575609) (lf 7527136373262611120182) (lf 12953575609) (lf 12953575609)) (node (lf 123709958095056) (lf 140746615881736) (lf 123709958095056) (lf 123709958095056)) (node (lf 3375425) (lf 1044936275599753272) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 1044942872669519940) (lf 1335431)) (node (lf 127005875364007) (lf 7379562404179991855128) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115943859833552900) (lf 9298077853035035983936) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8929278100447367282850) (lf 9002677717688710758412) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900812294652502150) (lf 3408255) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11142328850567594819598) (lf 8265060165114212745244) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15772262603) (lf 1130533258372415502) (lf 15772262603) (lf 15772262603)) (node (lf 15906676941) (lf 8560027918612425900046) (lf 15906676941) (lf 15906676941))) (node (node (lf 83418980840614172431630340) (lf 878296496611885096) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855654) (lf 963886874261880862) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 46734814781461) (lf 1130534361507938372) (lf 46734814781461) (lf 46734814781461)) (node (lf 135805189939383) (lf 936830092259754004) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 101165338640520) (lf 954875276826345507) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056383) (lf 9298167914032467279916) (lf 2056383) (lf 2056383)) (node (lf 679963) (lf 6789077433839769534472) (lf 679963) (lf 679963)) (node (lf 3162391) (lf 9002947946860493013028) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 1153035867104346182) (lf 4630814725)) (node (lf 57728185999369) (lf 819740897712521244) (lf 57728185999369) (lf 57728185999369)) (node (lf 118210990497927) (lf 8265096220299510841420) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 6789149493632830849036) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167751181) (lf 954846689523949592) (lf 5167751181) (lf 5167751181)) (node (lf 1581229) (lf 810742494416699422) (lf 1581229) (lf 1581229)) (node (lf 114912724082829) (lf 140754333892628) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040927441) (lf 9076626824669780443150) (lf 16040927441) (lf 16040927441))) (node (node (lf 7822230220957683957892) (lf 963877534184423468) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 8264952085320225423400) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364932) (lf 1130533262801600592) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7047159865) (lf 7674674279463350894614) (lf 7047159865) (lf 7047159865))) (node (node (lf 990895282651873420) (lf 1135030264486920288) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8389107741) (lf 8265042160611307880494) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 747672310840082440) (lf 1810525) (lf 1810525)) (node (lf 3260711) (lf 8560172046994641551398) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 8707908152260916215888) (lf 2617368583)) (node (lf 15637881001) (lf 6420241642551826022428) (lf 15637881001) (lf 15637881001)) (node (lf 57729259986953) (lf 936833943771676680) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 9002893890470824935436) (lf 6912794663) (lf 6912794663))) (node (node (lf 253967) (lf 918820090991370268) (lf 253967) (lf 253967)) (node (lf 64325255864341) (lf 1008901980485435422) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449747527) (lf 1130531060825522212) (lf 7449747527) (lf 7449747527)) (node (lf 7986913395) (lf 1153035863346249742) (lf 7986913395) (lf 7986913395))) (node (node (lf 963853893275631750) (lf 963877534721294388) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825541145) (lf 9298059825442386935848) (lf 3825541145) (lf 3825541145)) (node (lf 12618104419557713788950) (lf 140754334580840) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 9445872513899808129212) (lf 1044917583902081046) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 532505) (lf 918817891967811608) (lf 532505) (lf 532505)) (node (lf 4228309039) (lf 9298023803242437673012) (lf 4228309039) (lf 4228309039)) (node (lf 16980353237) (lf 8560181037701221892104) (lf 16980353237) (lf 16980353237)) (node (lf 3424565) (lf 7674737348549831868472) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2751668233) (lf 3375481) (lf 140753998102616) (lf 2751668233)) (node (lf 11068532865973856010252) (lf 7527082315773431414812) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614661) (lf 1130512367516958732) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257865) (lf 1153049057351761932) (lf 15638257865) (lf 15638257865))) (node (node (lf 663565) (lf 105564055535646) (lf 663565) (lf 663565)) (node (lf 134702859460757) (lf 1135007169977434142) (lf 134702859460757) (lf 134702859460757)) (node (lf 5436448841) (lf 1130512370469748792) (lf 5436448841) (lf 5436448841)) (node (lf 139104664461525) (lf 7231862348601457147924) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1677893641) (lf 963875884313002048) (lf 1677893641) (lf 1677893641)) (node (lf 864792845361676440) (lf 7822239236948668891180) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6510288983) (lf 630578720528236552) (lf 6510288983) (lf 6510288983)) (node (lf 3318163) (lf 9002839860469435924516) (lf 3318163) (lf 3318163))) (node (node (lf 99517413531813) (lf 7895981166252251250712) (lf 99517413531813) (lf 99517413531813)) (node (lf 1153027620231151800) (lf 9298023804341949300790) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 140752589652176) (lf 1153055654153191432) (lf 140752589652176) (lf 140752589652176)) (node (lf 3178821) (lf 9076843020541638803512) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597579) (lf 3539277) (lf 140750642413636) (lf 1597579)) (node (lf 8486322021408760414342) (lf 8265006119719660945432) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377215173) (lf 8265105220901695832128) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 675616915825278988) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885804043) (lf 3539327) (lf 2885804043) (lf 2885804043)) (node (lf 11745419407) (lf 774711497837576222) (lf 11745419407) (lf 11745419407)) (node (lf 1679437) (lf 140754333843470) (lf 1679437) (lf 1679437)) (node (lf 15906480301) (lf 1153011674090078222) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108257235091) (lf 900827139132686376) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669491) (lf 1135024762163740702) (lf 135802102669491) (lf 135802102669491)) (node (lf 51132995510293) (lf 1130517868967493702) (lf 51132995510293) (lf 51132995510293)) (node (lf 1112522164304265398) (lf 8707908119275567382548) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1286299) (lf 1008918479804039244) (lf 1286299) (lf 1286299)) (node (lf 2056347) (lf 8264952088618760306734) (lf 2056347) (lf 2056347)) (node (lf 1810635) (lf 9076473698983914684424) (lf 1810635) (lf 1810635)) (node (lf 3359007) (lf 1107975676206186532) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 1098987168514900038) (lf 13221568645)) (node (lf 11342766217) (lf 954848888546902044) (lf 11342766217) (lf 11342766217)) (node (lf 8486466154191170060422) (lf 9298167936022699835476) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547813) (lf 9002758782482003574796) (lf 16443547813) (lf 16443547813))) (node (node (lf 112711552835723) (lf 1134990677303123992) (lf 112711552835723) (lf 112711552835723)) (node (lf 3691421747) (lf 918828887084204062) (lf 3691421747) (lf 3691421747)) (node (lf 114912724033677) (lf 137998776336406) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248919785) (lf 8560172033800502018062) (lf 17248919785) (lf 17248919785))) (node (node (lf 47832447049751) (lf 810743601377476654) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772813353) (lf 7896026211044618059816) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002017000365523092) (lf 140754334384208) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056435) (lf 9076626829067826954262) (lf 2056435) (lf 2056435))) (node (node (lf 253981) (lf 7084252369413516525592) (lf 253981) (lf 253981)) (node (lf 12685058221) (lf 8265105211006091182126) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 828737104132898824) (lf 6510321693) (lf 6510321693)) (node (lf 3391789) (lf 1153035864956862502) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4765048839) (lf 3260771) (lf 9076861048134287851600) (lf 4765048839)) (node (lf 3154485291) (lf 7527046286976412385308) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 1044920334828765192) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 8560181039900245147660) (lf 15638257831) (lf 15638257831))) (node (node (lf 9597698182) (lf 1008892084880957468) (lf 9597698182) (lf 9597698182)) (node (lf 93091568025198314593337364) (lf 900818886352863262) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1504246260973486094) (lf 1130504672680280102) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16577880275) (lf 1107963581578280974) (lf 16577880275) (lf 16577880275))) (node (node (lf 963870385950048390) (lf 1135014320561684532) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107974297) (lf 9298077839840896450600) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804653068487) (lf 1108015261108060268) (lf 135804653068487) (lf 135804653068487)) (node (lf 25636552766) (lf 9076897045045469675542) (lf 25636552766) (lf 25636552766))) (node (node (lf 319523) (lf 1134990677302820888) (lf 319523) (lf 319523)) (node (lf 516143) (lf 8265060178308352278580) (lf 516143) (lf 516143)) (node (lf 16980353181) (lf 8560226073697495678984) (lf 16980353181) (lf 16980353181)) (node (lf 3277113) (lf 9002902921859335503928) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79791760605869319544422404) (lf 3539321) (lf 1153056760107286632) (lf 79791760605869319544422404)) (node (lf 12684992677) (lf 7084369465202851627036) (lf 12684992677) (lf 12684992677)) (node (lf 128106595147913) (lf 1130531059214909452) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 9076897039547911536652) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422740499) (lf 112155286855710) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424759956) (lf 963875879145439262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432137) (lf 1130533261190987832) (lf 14027432137) (lf 14027432137)) (node (lf 1135041812513980596) (lf 7231871355800711905300) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3825410057) (lf 1008913531800387648) (lf 3825410057) (lf 3825410057)) (node (lf 499739) (lf 7527136367765052981292) (lf 499739) (lf 499739)) (node (lf 53332287332425) (lf 1152998479547695112) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 882795692824231972) (lf 3547567) (lf 3547567))) (node (node (lf 8412490009117514285188) (lf 7379481339386699038744) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 8265096208204882935862) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 6789041407241773760524) (lf 1990885) (lf 1990885)) (node (lf 3293509) (lf 1153055657374416952) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p27694 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe48a9519380aa06ec0a151918c6219ea019c1dd006546360ef918ca31f00240ab518d8c96016c1074439880610e28c5c8710f310c16036843c86030c141c68300a31317348c3c5e10bdd435e03990d6a30b04a42ec853aa30713f43834b7396e62f5c1da8b6c96e70eac1d283a716e5057601c808f0026032a0acc15d002a05628c0c1e3008607ea8bfc35706a6282a383c5cd0bdd1c0638385ff0e0145f600d80bd214545ee2e885030eca17ca8bcc5c7016e12d4344917784ea45ae44687c390e61f0a8b2c6ed0dde30720dbc08d090612140db825522ca17d41f989b907920f0415880e31dca45bc8b547c58fea1f128bac641040514be29785b4a2e7028c06351718db61bfa8b7c6db0c7a1bfa8b4c323063e0e82732c0b71cc9459e2008641040604840998023017a10b20dbc48322ce1214042808b011a095415c89b9033e174c0db913b22d122be8b788af038e22928b7c1c303ae23da8b6c3e7066145ae7f580f11d6d45a62e9908b033e06dc2fa84010eca3b9431e914d0a6a1c1c05e86fd024218540114ee583e603c4758cee51d61456e0808156a2b3456c72491591c953ac67578eb10e623ad2772cee50e6e1ccc76e4ee59db21cd47725167811a459615c9144a2c745840e181d915ad4586503915f8392273a8aec7ed10d1456e8ad8e6d0e6639aa8adc7370e6a39ca8acc7311c9907ce8ac9059209e1cd47f2402f83ba00bc13781f2a2b3456482887331fc5456639b87311fd1455e0808134a2ab028c06e51538146032a390c73d0ed91c7638e86070e41447e1c4911f110908863348220938f10042e685cf085917de88689c68beb17dc2cd85f48fd70e243fa87eaa2a322643eec87b0fb9453e3879064a29b100431e842d0bb214d484549c7a296271c0df89dca297070c0e68a42a293176484551478802190487f8123085945168a1914503b607244e95145a28627740e38a1ea287070c0ec81d71601450638d8719065e159a89fc3290acd26fe0cf81b6937326fc0eb81c703a226e24dfd13f137e06fc4e9513f8386073451c513d8146032289dc0a301bd44e60f38263004544de185820ea0e7005c30b4ffd9ffa1ccc3988ff29ffb3ff439b9072a26b0fec02f8432a2670b0c1d0513181e2361a897c7290e4e3fba896c0e510c544ae40088810f01224e4498895105544a600a801b01bd449e68182d3196544963758cb2a247148c445882f90f620ba890c03f08551b7e30b873f0dbe16d288fc8950fc144761e883ec90f3222c39c87798ef221e288dc5bd0e8944661fc8412a22f22044004b3b86162cea88ac1dd03e5444e1d88746a2230fe430f845b082500ce1698621006607d23adc6fb0ea9034624a85bb095d0336066800b01a11bde2ea841909991bce37b86f30c2d164e386875a896b0ed4344874a896312c42c984b4a21f433c3d1510d83b2074c0e489b88eaf176c3ab424f8e7a1d543ab86db0c6e185a04cc1e3007a18fc179824f0401025e04c8009012d442e0318096a21301242135107814e12dc065444180e21102427d091109d110620185630cce1102882c633084909160f28325048a087a3cac1e5047a0c9410f47778eee1e52881c1e50cbe090410e471f8cce1b6c194871ea2030b2c1d0505b8baa13427e2d05b1f821cbc7e2505b8e6e1cb47e14feba0b63f8c7f2872b1fd5416e880904f0e5e416a880c7370e5a414a879c19f21e53b9e080815a9d6f44047738edf0e6e3ada880d1011db21cb475751018e5e1cac75847df90e21f7a87fc40103c6012c01150fd91061e4264ccc9b193216d287dc7ad10c943e6320804b08511ffe42687fe8f5b220c3d650f78db61c7a23dc47b053b197487840ad834602b214cc29d05320e8241fc871107d43d605580dea1e716d41c881b88877100c21d50f1880610f284ec40321e1209684e8824a1e319ac21e50ef8cd2087a876c1e5044143ae27e85ee8f3b174c3ce50e9878a06d2096c11f025a008a0dac5d90369439e2ea8538a1cb199c871c40308814386201866b088143360cf90cca197067c8654821912a208286fc7fd10eb21c43c9486d90ea21b286ec6db0df91f6e2e784cc8eff1dfc3ed50db8e7a1d5a86cc8830ff1435e335821ea1ab21b443a87fa906b225441a477b8ef620923dfc8890f7d434e4438850a1a320d444a88849077215c41d50cf8ef220e2863c19f218d43362ee90cb877606da41ec7f9110620f2846c5dd2119431e2ef90c6a1931fe44418864a18f0f240db50c58dda0ec43a450c38fae21ec44550c18bf61c6a85fc77d111d42f6330871aa1771d7c857d09111090ebe1d790aea1730cec85bc399055142d606181b6a167079c0f483a0a1630184049800b01bd42be2e586ed0e911e6e444879aa15342a41f650ad8fe21f5644487d4a15715cc2838526a153221c3f850a79476275456f90a58782049c84550a3836e06cc1e08134a1430afc18c509f8b961d2242cc12f03311ece31e842a81cb22043d940e381c6004c07247f38efe1fca3e7c77f0f9d1dc63b888590bf14276439889aa137053c0cb50998ec2425e14a889b0f9721cc3e547c7912a1f1a84ac50b0a75221e44488868f3f22543cf5093913a1e9e42b87a6a1232254449508f870609d2846c19f018a1e761e281b68efb1df43ce41b5833e04a40da508b833e06d2844c4970995) (ReplayFast.packedGroup 6 0x109a216c40108591a0e3a086828eab1cf43aa47538e7a1d4a21fc403087d0b360f482cc83f7078c0fd47598e7a1d623cbc3b7213d10a62008428884b1004212479380de20b238fc66723ed09160378244862301ac8e94141880243e202cc05900be3a2a08bc4bf085102a601186090439027e0a08f850152017c7b28117013e018c38f831100b23a4c047800b0f0f0a7c070471f82823e14054805f0f0e3d922a2c50b0ac90c4604f811703164802186c23f012505060a08f8e8357062c12a910a8353090c8fe4141813e3e4439b872b0e623dc47cc8f970ac61c7a050c06503ca08fc14f821c813f48047c78117013e1d3c903409f9e523e3c0b78f291eca48040508ef9013e200208ac255011d028602d80a9022e3e3c04f8067022e0954715808e813f3e4402d80a9022e3e4c23c8f7d07f2110c7c7806703be333c0c68ef901fa146c77380350fee1ff444088710ede1e5c3c98007022a026c0d581a9013e037c749409f80b606ec8c980a1013e05042a2830d062216641c487e9109138ae08b803f00723e6c7be91bd1c553e6e08b8f91004a00fc7be845f23413e5633390f09f27016c0548f8f022e019c8788f910cce4812773c0352341334e33190f099a3019c84e48019f1e045c7c88737233a3dc46688f9a898f18e426347e990ae1fa2054cf85022e3e4433780a91f1e114c39b872b0e623dc47cc8f971f3606343a791c31eca122440091cb0446025a3a7c06504861d3a3ddc7ed0f75334612a83f506ed220e11691da907316742b242ef89321342173c31d074102a67c88f850c92045c6698cd11df248047c784530e561cc47cc8f971f3620e4400818b1e5246ac12a83f51d260dc403082ef05ce02a415191d88153037415d915501521b1c14548399f22114c32483fb060e0ca4794854923f246642194801822e09543fcc3f506e9147e33087188a2f0c1c8d84415a25a19d2209c03507f62194431888311021fe44008413082a10cc28f8517092a166441c85569b4f023c434c00b01c120b60f2832f21dd1e1e11f81179f22369c08b822f1eca473c3c3479183ca0c9c334821a8f0f3e446d38117045e3d9411b8f7104461d3c7cc872b1f1d087e0f2821f043a0c7414c47858bba45f23a7c1e52381045e6d38f91022e11ac7c74285911220b208bcda70e9e3d94028874f1eca3b9c90087871f1e369c2a18f910e561cc47cc8f971f36158c79481171df2470c7be861f00560a123a7cee724023e3c11e90d6822f05cc36d8f91004e05f43c280fd0f061e2418388830fda42f43fc879110d23e5432291a11efa045c7c9861b0ce9045e31e91bf0e9e14548b782cf022d46861fc861f23413b9e90087870a863e3c6d38f911f0a0fec32480530866200c400888311021fe43c087311f2e05f477c8f910e563e648e18f7d0c3e00ac03f858708291e1e9008f8f1b4e3e4439587311f323e5c7cd86db241a3d9432580510f0e3ca419490f7217a199c7ca8f8509ba3a4c0348ee71df205f43c487ed10d219d430d86c71f251e1e7c8872b1f321cc47cb920d1eca01440b9878702fa01fc77c802b23863df23c3cf91241a3d9432587890f0e1fb442688090f72463418390f70cce3e14901c3fb24054836334832721ed48069008f8ea4170a7c8aa453380e64382297c5330a5d48261fc8414841f077c10751db83be192c8ed422180de07941978220a40f48147c85201a4023e423c2c04f02fa1e148fc51fd83ca47f286bcf9103ca435c19392058e563e620bec02702fa01fa901c5490865480639b8f70a3ff166441cc83910f621128fec32521ad47ee03690e2a3871b6c31e91c2a38319a48e0515da2ba1e228fcc0fd02d2051a3f0c18d0fc147362af91cca3ef100c0388563087d47d62ea853aa3e7197421ec40300ce10f23f0c03b01291e6644a87e107111e163cc88710f0947c632d867b0bfe1c6a8f7c0fd02d2146c01a8116a35706ec8d551ed84b2025a8e7c06b239d47ae18491b8a37b437c8f14f91a37a3e428f4c6db0e35479e201865d08fe10f28f2c1e521ad150601d808e8a7b14f42ce8540a3c700c407e851b034e0452215c401085547862ec81b2a3bf00d428d80fd082a051c3fb91dd91021e5a8edc309041d131e2008045098d476614d83a0a3af0bb417283a0a3ab19f434651d3853e440a8e8c28d01c146b68d68806a39f03b474944c7899210a225dc4c7097616d28e6c55b0b69472e32b83fb060e0ca48dc8f290f7615243f68809086547260a98196a38f014c8da432d8dba0e82195c32b065a0e8242dc88310b617e28e2c1e5043d470e29a82f50e0544de0ef80510caa44da8e0c327043d3b9e0c48ee6a37f1b6c3a786fc8ac315842da5121805644828dec6cd1f3546ee36d8718a373077c32b820e848b197c12251b787f646c421951b587f6194c2a38432a367095404b51b18a861c72142c22f0c9605cc03f87890fda21a433a427b850a09ec1d051afa1b2200a8d6c84d0f7146ae0b0818d1f1e3be42a480fd233546a62d384caa34f1834356512187f218a428c84148adb100c23c91208ad715ac2d2856ca34b01cc84e51a38a1615a28d0c51b08291ece20087b28003013c0a3800100fd467e189918ca33b1cdc3988f7105ea3e5a8cdc3fb0866050c8ccd18b1009465e42687868673199c033843e866f0cdc1c98338a32b)) (q (ReplayFast.packedGroup 6 0x8a4841509d80c200e484e90ef9f2e024a870c45f20e1427e01b86210cea219486c87ad2232445424f826b232942760518061007211f4241904b205241c47c68f2b2107482c7e44f8d80c21fdc3fa8f8d1e46023c7d0c7371f3306347fd4f9784aa3fec39b90709f1b09547b94f7f8c963dfc0478f9b10ca218c86c80e520e21fd4791818d030e3fec4418f5c9f0b03dc73d4f7f80721a0473d4f738e6e3fea7b8c229045a3e9c7fd8f6581323cbe398908289ab192c117820c82fb0144117817c899f133c2cf84d49e57195c02f80e523a2083274ccf2b0a923cba340d09f1381045602e920280b345d408a8e9100b2027c7738e9884fb09f4340883e9e5b0b0c17d4e958cd20872742c53505f91d463a887009d0714d4216483f814a079a3fccf8d1e4d045602c806521c101668ba80591d2902162ee8ef880b345d47458085022a027c2f28f2d1d2201647b28e8d107e1fe4742854902de28ac2fa83f513b6071c50e47f98ff245f474b47f99eca3a343958e9d0ff23a7a41fc657088605840c5818d1d0a3a0c2a48433100a462c41f91f90b1e0c1c189851d1d3a3a6c87b86611d313d9639b8e970d9a3a7a796c11508fe019c74b872b21ca3a72792c4a522211fe619487f89107016c4414e8f8072023a617c66321c5021612c80849447173429c4085822a021404f825514463a5c26c8f891e5a3e72511c2551e4a288c08a809f185e09547b087371ecd30be12a8c2f1d1e42740428f731e5b43947c24e8f80aa088c22183090e6e3a3c7bf4c2f84aa11e4617909c944709545118f709e4b3e647464a23822a027c5118f2d04aa02148728f249447288c04f90ef04aa027c84e8c2f013d288e12a8115010a288c7b984411f09288e04f8f6514453e462e784ca9ecb1cdc39684411f3d3a3e325820f01ca218c7cd4c2f8e6e44b2511c4db21c6198c7d04115985e025c11f8114938300c47c84115a2ea045487c8e9122fa027a3f0c629241104568ba8e971eca3e5c617809f012e3a1474581151d22192c02d82551d1a220c3dc88070866152474a411580ce0ce474e872d1d1a095408a87e1012a37ec741803f1d1e058c0d384a71382452c511519987160cea8c9c63308513df632d867a861b01941864ef98776422a617d10522ea3a447b28e851d2a152477c8f97013e179461785f50d6a3a6277cd1051f2e3be401c81611eca027c8c991751d0a3a5c74a8e910c92152402e8433100a20fc2f28f7d0b1e3a3c28c872b0e6e3a6c74e920d1d193cbe2a88f9e9e573cac2a38f2ea32744147cb8ef9007205847b2809f232606348ba8e851d063a5c7458e951d22192c02f85490bca10cc401880521b220fc3fa8f7d1d1d464e8ba8f719ee23a327ccc7371d293e5e04f91751f2e3e64748917d8d723a627cbc06711123e5a123c24700ca024a8bcc65b237545d6078809ea2cf0b24082514b8bba06ca8a3d1af0865450629c85ad099944be2d385ee9dcf08fc0328ee6a25b13647c34f8d8a92152c7c64f2d89b23c9a792cf2d1e4a1cb4797510b836617742134f7d8b1e1cc428a8f7ca21314d43d9510580ce10ea7c2cf851ef21cac7ba4ef99df2027a87cc067111143be26c8f88a1af126405650bda316001a85cc3e72171428e0dd8f249ecb027c7b280391df1427e8648f9a9ecb018c21d8f65013e428c04a818b213d428e04f8f65214542d67cd861f006a219486c9208a147018c21d8255213f3a3484ec4d91edd3e6e30f86749f333a5c2278e909f2f3a542328e969f2746b44164f91894e44427c7c63908513e163978f849ecb018c7b280929f0b1cdc7d14f6584b2018c21d8f649efb10ac31e8e9a9ecb027c7b284d91ee33a5439b8e969ecb3e1c39b8f889e53174c0d94ef981e203dc6fd4e9989b2135c74c4ee785423a4e332821c952706fc54948958cd610fa444c65d087d22060b491de90f719a48a0421f847a087a439c05d233521c60f1916690c3067c851485f82f2478a42ec3b522f1215e0259146822f100408b41158072045242ac05f23d52136392912e909707648a5475b8e7a1d6a068c4eb01a121262ee90b483e307740f841f583ba07d20d6c19b0359103e1fc840e88230fe4208441787f2105a0dec19d037908460ef82108417077c105443387f610ca106c1df04191fd622f8ee68f531fd43d447e590ae1f92419c85710a9209e42b8832903b215c413481390ae20723f6c85710251e263f687888eeb21343ba4807909a201a40dc8731035204643988108f1b21cc3c6480f90f6203a3ebc87b0fad1f8e44487e28ee722243b948179112205a3f3c8950fcd0b0643882c08edf22043b745f990c217e2423c85f0bf1211642e85f88b33212c2cc4843908a1662420c8470b311f9e42085988fcb21242cc47e3908616621c4c7e507111f463f383888ee71f8c1c442c18fa20b02003c773000d1dbe3b780068eeb1dd40034e2b833e4782667c663087120b602f91b88673100c19c480188aa471a182c40306091fa60f19174805f189c01747578e7a1d5a019c23300651e7620091088f2b100488246e380de1e520d0c19f0f3904160d0810484d31cfc37141e783ce09a210ec1e50439086e0f2821a893b101424e41b1833e06c20d9c19f036506e60cf81b88407078c101420183c608020fec1e303f907fe0f181fe8433079410c44278802) (ReplayFast.packedGroup 6 0x442208bc045022d3b9e2598e7b90362102128c2510c6a369e17882008c570b543154d6180e20a726afc6a9041918ae31581f48f0f1e1c73d431d8d9e0c72669c9e5038e272a440c18120e10c760168df501f2417a188c4d721010286840802d1bea028418e90790f0e39ec0218fa7044e0c447e44787805a03cc6fa431d8012002c0168df5045e08d47e48fa7008639ec18e904b09ba1e1c775431d805a37d44408d5e814342040508e7b005a37d418e904b19a6357e0738eea99a700b46fa888120f21b3c07a905e910301b4111802d1bea08bc7e4829f064319ac10e431d844600b46fa8d611abe135c82f84dd1dd61b3c83c822f046e08d47e48ffb1f4e01ac14f8219043a0c7419085fb040207fc1758279074102860168df501423e9c1138fc9046a41e40168df506230c440768eea843f137477540a1844600b46fa88811ff602847e4822f043d2206111802d1bea08dc10fd07905020a1a050c2231ac2357c050828103fe46042fd85fd05c6087c14c80130436079c19083a081430bac0504873878206c23d7c82f10851dde31f82008ac3166c2b444c18bf643c220bc12f21290a9e0a68104812b018c0c58094850f18d40ff41479e5e41c208cc5a50bdd03f628d9208816315742b040a1850e07ea019c641040100b60198fc91dce42040508eeb005a105a04ec03f0906024a02ac64103fd00b60198fc91dce420411f806501423bac0168e7b0072024c23e84db20bd00b60198fc9047e4794183806501623c8c0508eeb013a00b408c847d112a024c04b8543007e00f40b0815320523e9c7ae83f903ba015407e90bd028d04660508eeb20be0464019c0a11dd61ebc83c8033090e11fc2604169850207fa019c03300c63e5c05087771dd500ce3d790791eba0a9c0588f2320e205a407e803301423bac32b8549037621ca3d7d0711ee21eba42fc0630316023a3d7d0711ee6028477580330f5e3e9c7b290708f5f192c02b86210cea218c072820d052242043c7c6bb21091306260904a8edf00f40fd403388860284775805701623c8c838876f20f2114c325845f209640a4033803f0126088c12a824b1ff63e9c01987ab01ca08341488cd321011dbe838844301423bac12c876f2052111c82580670eef024c01c80e91cf51dbe12c80a11dd6427c35c80672102105e26e904a816341c401d80b11eba018c0c38417011d130626c905e816304e401d80a11dd606ec058905f0982412c2b585490ede41e412c8487048e025c7e4818d1ff60cdc1848af28edf13048258549027215ac0508eeb037605bc7d089da898302c482f803b00ce11f4049841784b209547b990788823019c23f8092854f412c0d5c06723cd04667e48ee709b64202058c0a101e23baa050c0610162088c0509029213e41e426090831cf50286058822300c2046422184171ff602847e482a7011e06340c58f2320e23d74208880303561ff443a885f1cf6130483c847f2096195c08a41ab882e3fec03080b104460a9c047818d1e4641c428d80350232110c3fa920920f218b40d58fa68823105c7fd80610162088c153808f03163d74838818d1e46046422190d921fa104442f8e7a854f02847e4811901620184005803d1f4e08a483c847f090e412c82f84d701c20a9c84040a1882e3fec08c84430162088c030831101420a7c83c866b0432187c8258307064a3d746d3805d07f2063479190710a92220220bc0b1082e3e9c0d59079045a3f2423dc29f01c506ae0588223007a0464243863520be07fc1408f84823302c411180610126009401e803b00723e9c7918e7b0c5a04640d58ffb082f08cc112907906223f220d5c1ab20e23d7428d885f21be482208cc06121c241e48388459088e417c23d904a81633e5c03090711f1a3c8c7cc907906223f2484f9029006a146c795800b007a00e47d38e7b0c5a3dfc04b816101623fec16981f50f5e21d40d38118816318b428d803507f2077c0d58f5d01fa016c42f878f0eee21d43b787b10ffa445405884169eff0184221847f24123dfc8254f2b80c2024c2218f2aa13f00fc24280929f3341c403084c11cf63e648149083807e024c24180f720bd3e667c68f2321de117c28d90b49f1b018401d8093011e110c0c68f2b1ff640a4242873720f13cae03090831f1a41e418882591f92024c23f8487209641c484f80a31e561fdc2088f23030e3d742b585491f320cf419b8309167d104601a851b0822482424f862d232a0a047d34f8d9f1a41c2877c6430c9602847e44f8d89823e3484fcf8520bd3e367c6904b00c211f48774f8da10619247c69117022a3d740c58f72a10701840478f9784b23e5c83c4f7f9e561fda260c0390146130482f90831efe08fc12a824b1f923e9c32591112052116c84f5111a222119483851118c42192c7fd80610cea219443187ad1e5600cc8258f2308f244247fe4f7fa106028c01c80610126110c8888fa70c423dfc81484792096192433a8863225b3cac3c38fc89eff44447d380610072024c22190830982417c7bf909f1f92190c050511180c200e404984432106130482f80a30502032c0ff85fb083602848148f7f1f91420e051803900c2088c841808f1f4e0a048c080cb018e427609383c10bba422a260c0a30072018484e8223011e420c7d382812302032c063812707821304845508380c2))) (q (q (ReplayFast.packedGroup 6 0xf9490b8274a2fb0ef491187690dca0a1440b90c7211602bc083917d160e170490f85270ae617c42f08b08a43f17042ca850709662c24273920ca2fb422c083812921f2275456f835123c11fbe1e3917d03a205840ed8a3b1616174c853834d0fdd487634485c70e9947661e490da9757171c25a47ef957a489c2e983a717561a1490e921f160a1fbc58683c924411fbe1d3850107aa0fb43f787f12122221c8888b072312476290ed227015e09bc8638f29161a041c09482e1160e1f5c44591109757487405790c71755489e37686ef161a2c1c912c3c9036948762e9921d020e422c1e48bab961a2eac889521f8ba6487c58683c9211606d40838b0724461bbc90e52238d0a48863b290daa43b0e9c90e521f8b8e43143448baaa43b47843f883ed07060e0490dc27505be48663eb87c0a3c31efc3ea91e0a42f097c56752158a0e15cc2ab520d8bc217ca8f0c275070e0b7a8e1c3ed0fde42448e34bab874e222c44688910fae1f0c3f983ed07060e0413a80af1e623ca41e0810715be1bb416f43c797560f1c8be487f85be1ce43bfc77f10fd46b641785268f5308548b647758eea17e234cc70120e90f1e3d483c70d322c321e3cbab0f520f1c8d681db16151a663d4816117560eac0e881db14762c2c1e2908d21d2174c5828b07214e422c2e386eb069a4314083889123861fcc1c083ec8d271a643498616a3b31d7c3868b089e7b1c341ea875e9ddb1aa47764bab8f520adc57c496d83b22c2a4b4c4f90bcd1ea60e182b71756071c50b91db23b243a4604908d078a25b44b485d323c2422c0838127179a485460786f10f52302c0a8819700c202045a18701069e3cf40dd8eb48f53301c0ce920c8b33141c60385c1033a17d427380d7092a0f843f38599108220ac3d4877b0a4e06f42a484dea41b141c37885c10ae6149c906882aa42b0f148d652138a0e15cc386852711261d7a908d091241f0f848e3520d892a1f9a905c3c72359481e0fb82faa40b0b0c17f52038b4e1342900c10705c1474638491d0a3fb18e421550a9875642a43a44bab838e2eaa8fbc2bf0de2470a7d3c5c30e723e9c3a451eb9f3212b28f3c4950959478e06b81bc97570adc5d591e723c6476a8f3c3bf078e2f343768c0ea3c70adc5d591e30386285c8ec90e92116302409386ef1799478e2e685d118121bac60751e18ba6068484580410176046c0114bab856e2eac8edc1c918192eae15b8bab0386285c8ec908d180e43a460485c123b60cf42e9908b020e049c5e682bf238646b460751c38762470a18cc3d9027e1c440de83190fba1e8a8d6c5d12359477e31e8428a3b70f148ecc1bf150d2eae15b81c7039230340df8a870386285c1e285d317da0d7c5e690e918121bbc8d68701055e2eac06a91d30bc2302c07185731db9474e2f886d10bdd47460a98568a39f143c08251ad8eca46b28e5d0a92339471e386875e862b0c540dd8292a3870b7c3eb91c191161d22549c1c9152546be285856698631bbc39c4317840e0c5a5fdc2bf0e1e081c18b87dd113241c25eec70117ba46bc843870d0e1e2fe25eecbfb17ba30c4616870f027e1bbc7af51bf837e29b28ded12f09a146e609782fea35f1bac3768bd8a35b1a7486d51ab911e20cc2f351a18e1e4384838519d8b8643128cdc2f50e0145f60e381d713a920a61ef83e1159d208e33384388a9f036c35484e1104620a43bd87e30f52226c0de854f0ec544b624a8824a2571aa43b050bb8e1a42ea88ac887218920963b0882509c144462e186eb0e91442624a84b2a1fb1bac3cb50f98266422a877d0af0e91438639c90df8ef2226285ed0af20e1204e409889ca13f1f9444e5085905e148a841c6a90ec542062e98ef8a0f34244838c3db0e1e1d7a82fc2bf0f31412e2f085f0a0530eb42e080b9022606b27fdc5c71f930f6c38790bb21891f3e3e788289f4f1de4445483b907622727d0c66708793e66409888e9f2f18fc0fe4f8d9db206ec7ab4f85834e3c327bfc04703f539f63448e7c9ee71dec26f4f718c6a07f27aec5d321953cc62e989be9b6701c421d4d9987c60d8c1fb42e787ce0b9c1544d959e62366402f805d1b2936667988db300b63662798c04f00a2014c7984f2380a2115432b807f225610ca775c6351beb00f40ff4d5d88fe43e2440c7e70a5720ac29548718ee61f2414a47e18a421f8242bc7990f7a09d23c7c04303fd00963c78024805b19040164251808e094236ec6dd05991e26023863f05f208023c3c045084d104e320804b08590c76015807e862318342fe8702847708ec8fe40a184920bcc100402d809610aa012c787063a41e40168df5004a11ac8384025804a412c050802d01da37d210fc29109a9051e43880c681433bac036913a804b00b46fa805321020c7483c8645014235740a38025008a01048148f230c3e19d485a88670a36465c209816582ca01fa0a3d081043e420418e90790c8a00b46fa80a30622417c0a38789005200ac0138fa720523c8c25f913d10ae41c403481151eb91e260a380a320e200b46fa805321020c7483c86450142060408a807f1eba1e04034912c828f0c4482f802d1bea014c05088090f12051c440807e828f0c7483c802d1bea00a401580271f4e40a47918641097e10b429a81469ecb18b488c9115093e09ac8a94f2f8c66120408b4f2b8092) (ReplayFast.packedGroup 6 0x2aa631f8202950f177c55e4599825238aa25ac3c115510f1e2dd91ab09690b7616e87ef02160f1c5438b5516fa3bb45e683ad07c2166460786ed1812301c442909120e21d7c5f687090e1a33446054c07a43a14046034c0987c2174c8c38c0b0e1a1d7c44b889d110e1e9c8888c090252064c09c91e28b333bb42e983c9218e2d0c0da81250b32461c605870d01ae1d9486d87550c6e1c0c36d869b180e454c2768ed48b333bb45e683c9036a166460451498ba617c286fc1290a71428e0a8819699a3054c2b5819719a20cda84bd0a31d1930c63af90df069a30c216ec10b0fde0b745438eed8ba6429255ec12716850b763f7810b157a0b726d6c6ef0b82484a616c70d0a0e12542e0909f0ebd2af60e38abc96870f24845475787921d5c8634abd979a2a1c1e481b518121664549c7650be916662e886ef0792422c08385010ba21d942f885990bc2302a3abc4c30ead0a56354829485bb0cf43f7810b15260d945aa8a870fde0f1c5be8bcd181e2d0c37683b50ba60b7490e8c070a02461c605870d157a44446044abd8ba61fbc5e683c716fa2d0c0f6810b025206cc2f791810b4a027c29d853901ae03e48b78e9d216236b216ec1ed0dda0ed4445888d0fae1f0c56782dd020e0e1c55e81b296ab071c0854a938fde042c1e3833d150e174c5498501230e071c5e68bed18160c6615f80d706312a4e0e38b7d179a303c5f68c07076a1bb483890af24392a1e0df81c7150d29b637686ef18591fbe08583c70fde29b41dd8a93212e0acc3b58eec94db042c0df8b55078e042c52e82b314da429e12f8dc381aa1aa46e149f38ba227ca776c10b0bea1af407180db1dd9425e15991be984b1aa484b876296ab0f1c08587ef15260ae40da85d32116049c612818906c60fd42f885f50bc22d52612c76b0fa61dac6cc85d32116049408d8f5d0196004c04981972096057a5eec2bf0686035418c4b558e3a1b246fc8bdc95270ae48a48a93077606d40e48b5518560acc5db90a704be30948458107024e47845ed4c258bbe17746198c25076a1bac3449177243947861d681ed0dde2b3c8d6d21904e145f6334821aa29307245c550c384be217285fc5130209429e05780b7219a3092849c03b012541e61de87691b3137e61de90da9b870f8414a87cb11361d82413c3e10e26209a586c3b906d20fda584c06b04312c1e3768738960b46b4445476187c21d82576c7d705b92b3e1d681ed069e0b8255ec0af04e12aa609381b0947718ec0ff49ff852a1f3c27049f38ed2436a4eac70d12db21e43cb487f8e72437c3af4827827e1d8c84981bc8fdf0f1c08587ef13e60acc4ff80db07c21aa412f9097056644ac4ff47ef8386042a3e8c3ad057e0cfc0f682db243209da1b6c63b03f90c5610383d9033a0e243e887dd0f960c52086c2070525042e3f78af9021604344ea82b906ae2aa2086c3c7157a043458687ef15f20db4585876b05662b3c12f885d160a1f4e28085f486db058408583c7157a043458687ef15f20acc15c8acf1552074c12f8a3b10ba2c142ee834f214d042e3f78af902160ae4554410b8fa622343e183c70fde2be40868b0d02160db45858abd076a0acc56781d304be28ec42e8dc3160a09c42ee81ed214d1f4e3f78af9078e2af40868b0d02160db458585bd076a431425a9111160a2c1c2ea882687cb430c16e436d93aa2af41da83e506d20db41b18adf15522bb415f81ed0dda0b7483c87d287cb1dac1598acf01c6036475c410b8fde2be40b0810b05660ae404b8acf155201dc07180d91b0906b685f81ac82170f1c55e810d161a0ed43f78af902162bb41ad83e515be1f5c376888b0e9248742de8b0516161e4628083678ed617d2085c7ef15f22c241e38abd021a2c341da870f02162b7c1b387910ed625b23c8caa905662b3c1038aa902c2025c03b8dbb0f2237e2085c10b0dda0afc43f43e5876a0d6c1f28adf02161bb41704b098b1615f42c38b0b16122c1c3b5810f8b9a412a085c1070216043c51d8b0707764522841c38705b90f961ad836107ca2b7a6e1c0af016e4334582477d8efa06b2086c7ef15f20ae41e38abd021a0ecc51d83ad15be177c3f78af9077a422c09390a715521d9c15990db0eaa2b3c17a83570d66025c03b86a91b8504363f78af90ece0432814c5b90b02179a4b4c1fd105318fc31d8758904f074c853410d821a1fbc57c83bd0fb31a6c3ab479b89ce17d2086c7ef160a043444b879b16162be43b485d120962c2438682b3159e20a4841479b821a21442dd879b160e16044b4459785be1f4c3ec8799104e165c293479b8fde2be41de81d3147606d40ec89d487cb07b4554410d8fde2be43b3810c839f097c13a410d8fde2be41de810d0d0a436c2e885df1616074c51d410d8f7e1e6c1e38abd23c21fbc57c83bd07ca04343aa85d10bbe175c5858a3b160e073c81489d506d22b7a086c3c7157a1fbc57c83bd0f7e47841f287d50dca485c4ea810d0ba2177c58581cf147504361e38abd23c21fbc57c83bd021a45f458551e1815e02e48638a3aa2fb1b943ea87bf0fde2be41e38abd07ca0cf490b89d5039e28ec845810705ea478456f410d8dca1f543df879b077a1da4911917d147602e42e481ad07ca485c4ea810b021a2b7c3ad8b06a42f0cf46cc836906da2bb456f8aa9057e07b416e43e587ee)) (q (ReplayFast.packedGroup 6 0x1b7a979c25f075a1dca978c6a909c11d361d8874ca34f181c8d352ef9686422409a436187c60d841fb52ed8c7a1c0a06ec01d002e037239cc7110ae61ce2102c387057a081414952e78036005407050e7a1ce45bc29d52e38dde30fa82fc3d720bd0b6e97182da829305249738bd482930d341a18bf4828b006c00680c880070524001814489c3125427684e095db192c107438995da0e22975c65d0c2d4ba62838524a5cf0d145e452e58db6334438d52b984be4ae2971c7d707114b8616492408fd70e1c16882708e8f1fac4488746a5bf18d4100527189fe49c296ec5fb0dfd00ce0258032a5b7003400a808e8eef010c3bb529d88fa159a723c70f2539039e7238dbd01ce3ab296cc3a704e94b5e009800901954b5601c830c9f330f0409392c1096912c62588f991755498e304866124c6008a21ac43509214b4e06581b8a5a3142c967c41921cd4b369328c14a597018489d52c98e261d8a963c70f1c9d0b1e39f82c6a58b002407052c38016023a953d2a718112126373877090771b6c86086fc8f0b20ec2a941f9878204c40fc4205840a0cc224bcffd0782067c2ee909d10921e1424b923ca5834aec3c782faa57f221c88852bd8e1e3e9a95dc2fb0c7e0bfa95cc3df01b21aa4276849513fd4ade40b8285095e165429152779b7249da95ac3b52221079e0f383a08bb7176c34d8758a5671f1c14a512b87be44aa958c25f04e14abe030808e852b0f7c06c8294a4931d9c1fb516b8baa132a6dcc3b521f245ac9244db18cce1c6a2abc7110a0e15cc09f85569b4336c46d082331b714ab610383491d414aae2cd8538a55316bc2d085389b0b03d46c252a785ea2d0a952c5df16860bd43ac52a3829e1ea2950c713027a367a94fc5a124794a763868c00a53711246e9529985860cc2747c08f1d1e00ec0d852978dfa0bf26ddc039012136be6d78dbaa52b341c6ab823319b94a4e32d871a90d301844348092a5230f7c8e3475d87be1aa43ae889b0f960a5a947c06302b53a560328e94a51b01948e242978d520a5a925c5d9249536be6d782291be50a5e06c8296a50f4a1c602528b87561d220fcc1f905f54a261ca828aa50f2d9c1038bc2a50b01840348190a407166c901528380c2024a940c4f10862137a93fc6e50d0a1d1a93ec19924f7064c0318092a4f3142c8c25277a13a305218dc293070e0c6a7d3c6eb0b0e3e9a110c22104b949d68aa800922a5435637e82fe8d1b43543464121824204c401152738baa493a938c419099d49be00f80dea4db148485a526b868a2bd2934c2fd05fe011c0ff52679ffa306a932c5c70d1202dc5d5888d1036442224bc1210045079e24b849903cd498e13282a8a4c30114249525ba116496c4df525f87a60f3c57a525d80860a1a92dc041019549664df908b0082454a92bd0730c2e007c07042c7858e0e8292ac401080612221ccc3990605494e022842ca4a3019410c524f8832132a926c4190a790b8e17183a0a49704cc0dc510989da4422924c689249105a602181689ffb0f047fe439987320a2a924c0b704e9491e09383c1037148f61e0908a828f012c0a346dd88921b72910c64b2441478602891e0a3b711548ed468188b61a023c2c00b0f0909de31e8276a2ef142c86f42c189d645da0bec46b02f9087e028821e81fb00d407e41e183c20b0290ec067247907f631f81fca243118489047e1806a1f8287cc3b524393ff62ec90f89dd73ff4392872d0e563fc2424c19f10910ba61dd81b482070ba40814e838c7a3a0a02ac04b00a927ce1de89f29813177c604425384a63baa44ac07311291fa602587e8a107420c1385245937e4224065524387c21d7a920c21322d931f62e785010bd909de21285dd04ed31ee63e8c7b0b6948fe1e081b4a28f0eac88844c5807a092c51d44b9897213142da46dd8056187c32486dd00fe1e0c3c090d9222e48242b9921e8dbb1924015861f0b0e15f48a3920886ff0dfc420410382061b7226ac05109a948f623e922a9d07012474151f3890a47ca91dc00921e1105620a820ca0e7006483952398c3e446225ec477097a0502144c043051148de0258a3aa46b054c0c942898c760a240ff48dd91ba06fc484523388f2024a918c453021528ee1418a3a814318fc050522f88c6042a916c44b021548ae01c8092a45300e406445a38b66067c2d181a3019a031c02284caa44f0284100922385e214ea8c6c22f2319488630d822f0ce91d2e2e583b70e950c8603983208a2f039488b882d0a2e10ca791c1730a923c8a8f1c639007e120c8f14aa9808e2aa290fc053086548662b490e2a42f0c9c38d51e3897a10a28edc0530462476a8f0c22b23b7061403f51d986162cb23f7c70f041d1d6e2eb83c30eb51a5e0ed87ee83fb0bcc0fe46918d221a5c30b5089a18e01045a14a1789fe1a6c2ed850b0832285c29b90890de546fe285853895530be455451778b76442237cc6950d1e185a37ac6f50df2185a607c25f01b2303a668c6070bf61c0a607c3df0d5242625aac0bd0045285e33b8435091109de31e8f2b0856030c0dc427384ee0df413947ef83a6072451c42dda01e377c225902e82172d543f782dd0216070c50b4c0987921d5216ec7ef02160b740e391da980f177c8ec4b438bbe2d0a5e6c1270601073e1d381ce96fb177c1e487550d8e1d6255ec7d7159d) (ReplayFast.packedGroup 6 0xe7c32086df19ee2aa465280271e4633ea663c46308ae33d467b866726ed05961258001189e337c0288cbb049a33f4111919f0f72465c15a8cb50e4a340c5548ca5004e059265ac46b19f51c8e2559118800300043918cb499731b446ab4cb5849a21563978d428f0703cc63f47238e5a0006126839b072e0cc412582230e7e00043918db118d11c8e20187410b620e7c2d485a103c61c8c6748cb919e2013c0b886670dbe4ddc31f8ce119de0c7467393750f051c8e02887230cce3554663888302e21ee48cb8cb508d6352a18ec46306391c8e02884030e821cfc0f193770c2e18fc42a93890e461cfc2d485af0e3615a242ac8551982344c6a98171005601fc3c18d4326eb4364890485590aa46de6898d9588c2350a42ac46b08c6343a000c24d07360e5c198824b044646dc9bb938f1b2a1cfc000871b18d1000642a800126e9215639f871b198d00061848171000221544418d2280031cfc3db87b92316465c000807f0a8600ac3918d1aa6eb1cfc9be51b784963654126839b072e0cc41118643272a33a46268cb919c633c422b93750f02445c8db537582e2115c079807f18e2009c1408ca315524dd29cac24b1b2a093411193950cc235546348cc71a56115c44181710f72465c65ac0f300fe1ccc64380271ad60a045548cb4a72b09341cd8397066219b42d485af27194e4e6a1845718b94e4668e844b18d5258e3868962a71f4e3c62e8d210896343a9c7d38f18a61154684538f888e118462a52938e7e4a4a9c3d3871a1e116c698538d8ace1c729c5ccfb08a633da9c4c7331ad54e1e22f84651a154e1669e872d19f12a3e34b8a8ea707341c3968d6ea6df4dc49b75381a702113c22d8d08a703347c2248d0aa6df4dbc67d537fa6fe11242298d0ea6ff348422f8d08a6fb1c6c67847218bde1c829bdc72d0e5633ea9bcc5fb0e314dde3a0873f03c6100432086168c47188c28c84a5081d4dd63998ceea6e71ccc6ad53718e6e1cac682536f8e5a352a9b6cd231a26112c630461d8c3e187468c5357877a4d5a9b5c0650486024a9acc5cd26b14da631e9354a6cf0eec0d8536385e2460220ac64b08294c6e015862524114c3698d930c8eef0bcc3bb5361a6c24d8c6ed53658a3a2cd29b1d00b08c2410a9b0d3611bde112c80f5361888e11546e8535f860e0394416525d8502015289ac28124b9195e32b91349b2f36fc0b78d9696df12ac1378b6ea6bb17848d7535ba67e48aa123c03b048d4d6629b85a50be11d4e1de8752a6af1da43aa53558b9a42528dcc2c306be46e29a9c87925154d461de87670fb14d3e0f6809ea69b197421c43a5874a0d348e14b05a33a1bc4582531387c206f286fc5d921bd1b7602986dca3b700a48ed52e187b24c4a94fc36525c13d9601b8f64a1070eb4841454f87c2153a618c3d518610b8e0cf82f1253e0b8a9a5cdcd08b637a29a4c88726894d1e17e8f2b05f54d161da87488153079405453438b0228fa153c11d054d4d0631e842c9b1b03e40788d8c9bcb37940768ed4a67f004c00480c6a67b19ac30b4db7a5ae26fa264c4c91b6d1e4e3c985648d0708d41138fbc84cf099c34143998732109a99dd329265737349958de8a67317ec21f53378036003406553358bbe1d62999cf19034e398a925c3c124954cc6231900ca65f0efc14082f903614cb6090908aa6534ca480b844b20714cae2248dd4a653115c23190028a2718ec35042a78a260a9a993c5df218e028c9225269a4d2181c37e53258c6218d417e4f759eea109a952c6330855494e1e192a49f831c447ac439980960e627d7c5770b022c5a7bac3c1026201140d84f698bba132a162c0b514610a9e16282a69ecf40b482784571bb93d8631c84249b6f18e49294a298b1628a26d5c067007a024a6d1c0b7016628f2514c5770b0228a2175c03d25050b8e17582e293c7278c1a289e49b4336ac6db8da3045208d46d04db79b5608dc1168da09b47368c1178f609b5736ac6db8225046236826dbcfaf044e37026d5cf751ed208ac6d54da99f8236a411482351b6d36a66d4822f1ecd3f067ce8de9044e3f021ccc3bf008a01241cc4105858a047408253238c0e17ec37e531d83c607a498e53218b1616044ec531f8b022c6a98ec6150c064a5a98dc1db03922a9a98cd0c315754c5e2f19144a1ab0bfc36d92bb21a94c5600a8009026d4c4e09f81bca3870f548e153118c2618043814e4b9c96069c785436d80aa0db48c084cea61f071c573530d9696071c558530ba3023dfc0d852e383da3dda8bbc63f0dfd1d1e3a392e317d51d1e37687469dd317648bb4ee19dc23ba439b8eb881bb037492b530980d2055a969c01b001a4b4a983c90d038e25fa982d3051bce03dc6bf530581f203cc7344871857e21c2961c0612586037a89ec03922794b1600592c4a607002c00480dea5e300f404752c9953a074461142cd8dc20b32959c0d925e1454695987bc862f0f6c38992c922a20c5a980c1ed16954bfe10c925100de063a97ec19b033a290a0d9cc23038e2c82092c5dd024a06ca970c14b25c12a3e54781d1038e290a547ca8f037e2c0297dd0bd23394be656b81bf14e54b060a88061032d2fee19f83df17f52c361b48127096a2c341c992c0a5ef08a46ef47478dd62f8a136c3ad04da0b5416887468367030c0d952f5874a0e9c5b846df8cce)))) (q (q (q (ReplayFast.packedGroup 6 0x488c2d785a10a6e00f400280010c9218749ba8d1926fe0454662885f27034dd49be9222a6ff001440190d901fa32cc9bd937d8e6e340a9bdc00124b94dd63989222a6db1ccc67d533d90424aca1acc0010b6216a42d085af0d920d6290bc73f0cd2485a108cd13195a1f843fb80e5222e4cf432186690cc233a46a8805f0cae150c108871ca67b1cfc38c871b0a860c9c32b8ce8a36346c433a4211860e1aa410852eb96ae2d443788b30a4bb00f4178818d25b604d2911c6d11a990d666a2816906b1059631f81648ce31c9433851b198d608bc6794da7808e369a8cfc72502ca352289bc8490fed08ae115913686b312ac63d416580021cfc39e878925521bf2002c443000a0d640b28141271d05960b28001233e015414087dea33f05943f780010b621684364913509a51fbe00085b10b42133414484ca8fbf00042d885a10fbe015426686c109a51f7e2d885a10d3e1b3c268416582ca0d6400284bd98c2348c22a939282cb00141ac816518aa114c62e416588ae05921acc005000200f41ac92df006612f49bf8d22897b00140008359006600f496f81fb0fde018414084bd089232540748c7e897b4dfc68943598fde0184002844306b21f7c65e84bd0d72467c2228c9309ba34e28cfcc8f09ba345a65ec845028112f69c084bc8fbf0d6400287df0c6a19049c08d228fbf00142628359007a110c00085b10b4207fc14084d102824e0469186cd1a590d662218001012e00141ac87df10d71b3c69147df8fde018c0028cbd00ca338c0308c9100020e5c1cd919f067a08b43dbc3090662035c55243598fde0584167839700c60194000839b10d6114c8cf833d0662339c65f8309045a220c55287b70fbe071c1ac519f800a110c2d085af26fe4e2c0168099244521ae3f780610d9e21aa6cac6bd055121ae35e8c9509ba35423f7c03d0886000404944bd9a26111469a40058886000425e8dab000912f66ca8535088612f468981410fde211600085b10b4248dc92e84d08fdf12f429a8cb8897b36542358d0f097a1c949bd867180a6352225ec5a90806078c2d087410b620e7c320824d8dbe352a050c72d0e4a33d40298d18800b14d463086710a6a318439480a11b2a314c9bb85a90806078c2d087410b620e7c32086df18d233c462684430c8614d4630919f10d6039433980050fdd02860f18d9518a619046788c4d03be4ddc3318c650b52100c2d087410b620e7c36f8c690c86110c025853518c2093462c84bd233e318c436867d108a1b5c63380a10e5a313a8cfd3770cc631940a0849f0002015413584bd23aa318a6cacd9508c6110c22f8c5d000236aa7c9c73319f1365600085351b2a31842218daa8a6b078c31a85348a2f145c791d19f1a0536c60158f2499e31d0439f8403267908e63548bb0800308e412480009977339c20187410b620e7c2d485a103c61cac67886df0c7e1cc467748558e7e36c23c1c05318cd1ca662c824d88ca3172125cd190e62343a029c73f0e7a014a080c781222e46c432b40698e7e1cf469587251a52014e179917680030934029810100021d0439f81e300d2092c20186170c7e354c39485630e311ca63948d5484970934029806926ee33a412582231a464db442a873f0e321c6c2a18307198d01a665d8053049a000430485fb10aa199c33087831aa2348c0218281040601a426e8c9480d30a0402183910b42078c03480a3265a45ca42ac053049a040442a8d549a0b1c346b74cc79f26195a65dc0530496093463045358e821cfc20192ea85f3127c106c0430502454a029c05302021cfc39e87370e66352431f86fd22ee0be495441478e8216c41cf85a90b42346c68484030dbd014e0808147041a014c28bc73702f71ccc6a4405380a614d465d405380a61cdc673405382f6115c02993770c86088c39b872d1956352c013807f0a2e1e0265dc641196b1cfc39e86fc82f706140bd8caa8cab135c6b2420d8202092c0fbc73718b9051e3208401049604043a085b1073e16a42d081e3028e315436f872d18d1051e0a381f71a4a1b1c69641f7828e040432084010e8216c41cf85a90b42078c36f80250d8e4e0a012c72d0049051e08081470b5219040f184010b421d042d8839f0dbe1cb49b88d4a828f04049bb800119c61cb469586611a4e07dc431886701ca465c10f8c9100d234840be80f3194e31dc14080a3028d07de910816588d63482080c0010496313c66f816519ea083467b93770cc6340432e8cfd00e2012c20081e30caa218c43380e5232e087c6468cfb02fa32940808023014607da32ad3770cba33f465a8cba841b08341268cfc841b059467a93770c86092c6278cdf00a2000411184570caa33e465d886301ca083426c828d191a01a48aa80f518e532ee9108cff0d8e341a32ac4570caa48843648cfe8cab014443180e5041a0a3435e8d0109ba3234034915503ef03cc639416582ca33dc1268cfd0496313c11186dd19f505963a0873f03c6100c0b28cfd0c6a4baa0b2ccdf0002092c62781651a0a195411184631f3601444339197063a060467d41658e7e158c33387188003092c111824d0002313c66f8cfd1976014432581651a0a331c0fb8cf51f36219c8cb831d02e633ea0fbc24b189e093467e82230e7e1cf48cf8d031e4607dc8bb519f8e6233ea791c5a903c610042d087410b62) (ReplayFast.packedGroup 6 0x8ec193921885d733c465142e3806a0b8c3648d2485c714d417186c91a9d0b8e3648d450e6205946ad421188fa36aa050c0a1028d045601a8d1f0a6a34d408a80351a3e14d469a84030e8216c41cf85a90b42078c31f86df00a64e120fec7410e7a144a08acd3b0e6234c201ac1150fde0b8c01a8c79041a324c26e8d390d7634fa01ac1150fde00d410882e305d634d40fe8d3b04a20f6c69b864907f60014000853f1efe0bc47c9453f8c3e00c43ff84ab1a76168439e85af195214fc2908b8d132e30e434386e70bf10f6e1358211022a0b8c1758d350c3e001469b83db1a7219f414086b487b70b8c08a83db050231e21edc2e3022a0bac69a8035085e00043a0866519ca08bc62c865501d2324a0fec61f000a00043a0863f04a205a469b8c79095600c43fd886d03fa09ac8ea8d390cca3394117822d07b507f631f800103fe07f401e8cf9046e31621edcc59013233e2175c11505c60f6c31a82e30422045400280010e821cfc0f18d3705d634e4327867d0dba185c32d865f1a7a3394385913518f11c2e0ef862507f600c43fb91170ee21c2c32b46dd85c6045469b82eb1a7219f410886250c6a00140008011050e09ac0b486b598f212ac346c68d00610bae17181150d6a34fa171c2eb0d720bac35d86dd05d600d408a87ef085e00043a086651aae1364171820d18e208bc32a8c4285c700041ce8397191631b41168281191a460417180cc8dbb0bac35d8d570e820bac332821109b2270486c88650db9199615086650d591b76108861f0c92045421780050002327c32a91b08d5f1fbc12842eb822a1fbc26b82eb04a23562175c4d7042200d40028625094a0bac632802b22321fdc88b86af0d9a35a2357cc651aa2192411b822f243e3404676870d242e359a175c4d70b6216a42d085af05d61abc26c8c988d5f1abc6a842eb80021d0439f81e30c6a094c26c8c9b055e495c33b82ea8d5f19bc08a842f0002195230ec2810c3a07ec85280cc84a31d0439e863b04a1195601e80610912024a141c6ad1a2d00d601a8211822a342c68e86bb09ae345a01ac1150fde001400087410e7e078c14180350c6a08442528b4f12421952108c0350c6a08440838115000a00040f186af255232d2357c1070e821cfc2d085af0a7e34ec53685211246195201ac283042200d408381150fde001400085a10b5e1abc31f853f0dba1924391926d1a751c8e79290c90ff91b7669a8d53094a14845ac46af850618941088035022a001439f873d0dba192433a90b510ca145429090d91e4a1aba36ec2830c4a084401a81150fde10bc00280011a6a355c2528b4f223212343fd803d10da07fc13591d50d763542141c211022a001439f873d050634dc31d83db1a6a192485a85150a421abe37e8d3a85070594108810725520454217800500020a0c337848916a2146c2908d488507084408392a9022a1fbc217800500020a0c391852116a2248c24486dd00021d0439f81e3051218ec63f86558cee185a141c001094e2d642908d5b0caa1abc6a9425185061a82108c0010b4216bc10887890a6e09423fec6491f351c8e0008d5b0512321230ec28102b9094600082110f1204543f7842f000a1cf41288d3b0c3a1ff463c8723091a21d2391c0010f1234ec39e83db0e4634da3fec001022a0a243fe8d3694db1cf443acb510dd62d5a3fec1150fde10bc00280010e7a05a41408635091a2d5c5a78689164918761288211008e04543f780010c3a31e414081fb02ba049c066461d84a204543f782110c3a34dc00087891a761cf4391c4ab16be1bac5ac403180621c8a30ec0010f1234ec31d8da719f20f6c3998d3487b71afc69f42518422094425284a70c3a0f6a36ec635000205a4640461d808e000431a8169000228ec64043db894e1294000878907b618740008789051233fc9b98d4e8c3b31cc642873318fd0f6e0008789022a10bc002873d1b4e0bc431d8d5b07b64baa128c1150fde00041288b5887b7497424642518422000408a87ef0e7a2d7c2e18921000a2d3c21787410e7e16a41cb839b0b5e078c244863504a2185c32f865b0666159459e86eb16b60f6c9094211822a1fbc0008ca90c3a4aa41088b5900021cf45af80532249187600084a5094e32bc1448c6e842304543f78ca904221cfc39e86fd022a32a4217800500021d0439f83910e7a0e6c0f18cb305fe4bac1008011007a185c24684d70cb232c2108c0010722168439e839b0b5e18ec31f92bb195e32cc29f84a516b22d7c3788b32822b059430e824b244616bc2d085370c3a0844367842f000a000436e87fd10ea2d44247803d26f61cc43248cb30fea1fdc88b811510be331243ac5190a36319c9bd8cb28ffb4e0430e46298e624df230ec21124461b3c2178005000216a42d085af1a26059429b8d530a322d4424786290c3a1ff42b38cc10a922d8230eccfd1aa60e441cd8cad05fe0b5c59a42118d9e21d46899223085e187424780050b421cf42d781650a6e354c53687350a321c9c5ec8cfd1aaa0bc410848758c3a488c217873f0b5216bc398872b02ca319c6b5822f10f633ba30ec16524461b3c2d085af0a6e18746898d530c521cd467e47fd80c600040c392f08c531464314842f000a16a439e85af26f632b407e87fd10ea4dd42b38cc10a9247bc3768c3ca6eb00f4000885e8c3b)) (q (ReplayFast.packedGroup 6 0x4015803307220e6c17f812f0d9e014c0508001012e001408086d118d5040611b89e7030a05ea050c6d11a0d014e6a98cfd00971cd46a140359a8a1cdc67f4025806a014c025802b0c82100400087410b620e7c2d485a103c648dc6928cff0a6a1b7c0124053809600ac9bb8001246e00d402984d71ab1014e67f86590cc200960128d4e806b00ac2738845006a104a026c78126be0402025c04d09ce00ac9bb8cbd0096121429a865918aa135c632404b800200ac02a82b709ce1a143a085a90b42014c332804a80a7139c015800100aa0adc342937700a6198436980698b52168439040538056139c4228413006a014c9bb866d0d764e0c6ab40538056139c4228413197a013432084010e8216c41cf85a90b42078c36f847918ba00d49b88c60809b1a14273802b26ee000402a85a90b4201d465e82b70cee1244331804b8e421b4a01ac02b0c82012c00085a10b5e489a018cd6909ae34b2015c04d09ce00c403a802b0a6a00d424991a480a3136c64a4035806a00ac29a8031009a139c3f780ef01ea32541068c7e806b00d4018804d09ce1fbc00280010e82186c0298ce1045e48840288863051a039403484a918ea05a410685fb191e087c1414069805614d40188075009a139c3f780050002124c5a74053809a00d40158031000a36c486c8865244232ea01ac165009a00d468a84a7190200c427387ef01de083464b4035806201d40158535009a139c249802b0a6a00c402684e70fde00140008b4f04a2353c11791a519d500ae02684e70fde00d401582511a4900ae01a8d090056348c30f804d09ce00c403a848d07f21fbc00280010e821cf42528db1184e26145a787f7046e08bc67b8ce300a619946948d270cfa1914424402b806200d4684802b009a00140348d250c4a129488c87fb10da045413580a0822b00d4684804d00d2349425280310056001431291190fee039431a83f900021d0439f81e31ee20a1c00886170cb6197c0a38d2b19c634a411582f319ed01a601a85350d7e34b2018c069006a14d462a825304d6342431a804d09ce1fbc002800104a205a46928c770c4a129401887fb10da02868ea86b91a4d01a6026803500d2315405080f718ed028601e804d09ce1fbc00085a10c3901a603481150141059602684e70d5d0456201804d09ce1fbc39f81e302ca0454398872b1ab635ac0fe86670d25045620187410b620e7c2d485a103c635146a4863b0e4a0932050c069009a139c3f782511a9d01a6201804d09ce1fbc3a0873f0b4216bc0f180690142344c6a884a50cc6185c31f8d531a8614dc28c8d4309ce16a42d085ef0bca30da050c0a1009a139c3f780f101ee326c1068c828143078c39f87410806198c30b863f01421aec6a640a18e621aec6b64069809a000433e806918c2314c30d8645094a0284621868113821fdc3fd886d0d16136c6228115189a0a7c190411598a60fe40ef822d0ee2313c37387828143013427387ef041a136c622406980d2028431f824b009a139c050863f00d21a8c34285a90b421cf436981150c520fd42f7876c822b16bc2d08537009a12941fc86450c3619f427387ef000a1cf46a48115081e265c89b8c38822b1484655937b26d90286034803d000207fc140803503c6028401e800103fe09ac2d4840303c616843a085b1073e1b7c30d804d094a475443787ff1382321c395919e80d300f4026867d000a00046898625094a01a40ff816904d61a3463f40698c7e354c0268d13094a18941fc867d09ce1fbc00285a10b5e350c29b85190c46265c3fb80690ee21944326873519d235543a78cfc80d3146439e86e7187101360268115006a01a443541478c86196432d865f1a4e34ac671867d0dae077c3b84069809a14d465c8114809b013408a806900a61af46b287311a8d01461178051082901a602681150d7a351c39b8d00809b045411d80690422191417181f705e2436417c82e30c3600d400281e307b608dc33a886310ce03948cb804d1a3218fc678814704563382026c61b000a00ac0189239009a352431f8358809b00140159239093e08dc0c287f523c20c7402682eb190a083464e42eb8002078c31f878905d50f6e0008cf519f6340c3fa878919490be608a82e300d208ec10881f705e243643998cf5224233ea178c6450c3600140f188650cea488411b8cdf19e218fc79141f783ee313a11dc06904220b8c30d800500020f6c432886321b20394029823b05e2314c63380310fc2310c17c8c4685e3014c86c82e30c36001400082f1043e338467780310fc231c465182f985024d8a178c2e30d46436417c86450cfa186c002847d03be08bc028820f060e0bc223ecce1191600c4036915518e10be630d8005073a0e5c14682a909aa3384018802b18e20be491c42f1a1b20b8c30d800505e2014c42a8d1b1ad60fe498d86e910b50f6e02982e3000a0bc41ed87311a96485c673922118b90f6e6338d6b2442485c67742f18e5619c2034c21105c6186c01a80051a1231541ed82f121b221949108ce3242e01a2178c005000200c463b82810eee460469482f10fc2329a1edc02b0c8a186c0028cf7046e3e6c432886721b2465c018923918ee127c1068c91009a05fc18e4211806a084469083db0e6e33da1edc03501321cc469442118002084211dc0010b5216bc33591e500e6) (ReplayFast.packedGroup 6 0x77431680370ee907fe8488f3c8023004410f86230639077e37585c3242505ee2a88d6e81c31bac9094011856e0042067c28720e10046008821f0c4a0c7200fcdaf044e08d47e34019909e40a2008c0110c020ae40ff801909ce087c18e80cf05d2007c2a780e1049619442de817b268a223c41981c92052240a0bdc1c911d503861b48bcc803f0ba41dd80190022007c86385df150e032c26193110eb1033e10f863b063900860c5856a8033087c18e863b03be00840bd821f063a00649a886010022101420084070bba3da486f90a50406033c279809f01c218d20bdc403080219e4046848c81c31824309871b0c021c14125914e819f0eec3638d9881734674054c88f106613cc814402183be006410f831d080a1004010867102f63da2010c21f03b20c7200cc21f063a033c33280cf0c12180400c867b0032096420080e1004240442019031019e3784225864280431b0c00cc0cf0c1e180401080190022007c32286a105720acc23e8a3b0196024c054809f0c3a247c05c86808c8b03840678403080240c480890570892190e4c489330022007c0658e6481c3195434280e10c861d9c369464381c2033c00c80110d3a0ae4049861c81c3033c3048601057219ea067c2b3019e1d9c35a801f0032038432a8403206e418c26e8ed6819f1ad4307860100321a8406792550cf2094c04f864305661b3488190611f7e3fb4112867c8c870064008808f0c12180420186130802217c1b18369031a1c6c37f853d0ad6092c3229064819f190c2018401091a1b34008801f019e4c12321c4030802122c008801f0196087c1dd86b5063a180420180190802101c15c81ff011e027c92d81b1096a166c0c384890ace1b34321866c8d6b087c279831c82f71b0c0bd46af87be1aa406c88248d3b2624499868913291a6e22784691b911a3615c80928d1742bc5d546878e1a30c2340ce3b0452398a33ec92112561a2448b46558caa087c18e46558caa188a338c1d3114519b6493895703da24da332c4f909f6262232ac60f0c121952331d07d210e1cac83a465585661ab2175cdd10caa376a125c2eb049519562248df28ca3072448946458e1e258a321c57720a9188e0ed86228c77074c0e488c48c6b253448d81ed125d18960e481d91151188e0e488fa8c3b100c200861d05ba112430fc4571b95187620184012002083481745f99036214a29fc5e7222a214229ac69b180d0efe1ad83f6863b14d44bf831d11c20efc23ec47d218d0efe29f853512fe0c744708011003e0adc1df909d019612d21dfc9b70bf214d44bf831d11c20eec29f8d9905d226a4300861312b61c1437883be8bf314d44bf831d11c210142008767136e0adc15986d11276252486186c71ed2267a2a7c6010c261bfc7fe86fc8a7f22f40e1890c8a6b0fac98345218dde42aa289c5df0792301c3ec869d248913563b384a78d3a37e2240c7670eb511f6008801f26a21d9c065869d180d103e1e481b887b71bac85443bf92b6259c30486010032004415982b705722524876893b040624a40f682071ed50d661a792e286430ec48e5431d837e2432175c6eb05d50b06428881705810be61f1833085e313ac1e340b991aa262405c893285d71bb44a942e38e323412143c84f0bcd087e0ef8503043e0a0e36685f4849b1c3476f423b892a13b42a7421f83be100c20085030911077e0ef810a83fb17842b341df83be07f411d824d0d9a087a126c6d103bd08ee0fe845908be111c0ef84030d9a1b4481741df847607f40ef840104b209342238453204d093620184012016117c824421f8806100410f900508ca400210fc453089a403a0fec1df080208ec12681fd04b2087a128c5d1241907f611d81df04b21b44837824d089210040fe8ebd0d7a137480c424d88061004801823b03be096481c845b205a1b44821423b80220064221809303bd087e10f900d0892413a10fc44f088a405a0efc4010806087c0ef82370d964d8211bd32908aa11ac2309004843f077c10f86cb0476100c20082370423111c2298dce83bf077c108424b935e1bbc4af423b8806100499542379b9208ae22f8dd6843f100c20093608423100c20082111b9a37542228ddc8423100c200821108a21174801421188061004806844b205907f600c926e83bf077c201840103f90836231929a83fb07f46e4844d1b9507f622c84471ba5077e23081de83ef0b0c1df920683bf100c200846708aa40020bdc4ff24a905a601c926082cb3ff486e41478c4219d2029c50b255646ba026c18b251d012e29c91df0a7500ae015804b009a11947a581bb1d9101367a481bb1d8d012e226844f1f1900ae01581bb1d9e3b342298ec480573d447a384531e9d009601b9208800b17449ab4001804a0014698802b26ee0004019804d19f20bcc69d87310e4e012a026c72f0e6e012e69e865b1a690016000802b0066190402582f3244600140a081170da21f7c05040058056012c911800100660bcc3c49377000a120c2408477009a00ac24092230da2014a08ac549199101366528cfd189e33dc9b8866919be05f4117804c8143341c029c7371aad012e000802b0c8216842d7804b1b4e14ec016c02d09fe104a025c02b009600b4240851700a5012e01580a10902012c7918cfc809700ac05084810096040639986291a91012e0258d528143))) (q (q (ReplayFast.packedGroup 6 0x15c91080f51e5632344328c7319ea43643d680411ec9040601a85b10b42040439b8f2b1a62343c265817a822b014433780690002028412e829102290286012806900a20c14123810a80af192c0a3886301ca188402b80a1041e340469c830b061213646b38cc30e3e349a123c01105721b441c885a90b424e1c01f85ef151e26fc8458f2b048e02440da811b08561e743018b54860b0094368806900a20c14085429180020cd41488ccc866b0004119822d19950c169c3803f060a3cac049824780ce091a182c03f24f6025a08ac39107360bec598830502290cbe7d08566862716a42d7885527190c1639f85a10e7a16bc37f87010c7a14e216cc70122de14e216bc45f02150a46119822919bd091e080938a80a300943668050848333ec16a8d4880b34a0c02c423187360e5c1998cfb19ce08c46a5423f98d200046258c4f072e0e6c6268333046308948ec417b894a2d3a08ac001022a333466d82d71941045689382d505b2329207ecb15076a2afa028c0510216318425e91b701fa34d42338d4280a3009403486d11a6a000466b8cfd0b620e442d0839b0d8e1aec6a78051022a00ec01f803905f632b48458d13099631fc16981a7094a29da028cd5100a234d208acd3500c24a0c158915501ee31fa07ec0ed01e6325463f83050bf6045a034c0250da201a2050c29100ae1052034c02507ea01a202fc72908d211ac698403781ae2ad2012c00119ba08c469681151aae00941238cb7047e34743168d4d088e03f43fb9117006e33cc02f8657236a150c1718d6e806f02841188d2d022a355c0128d4d048e32dc0008cdd047e3474316844701fa1fdc88b824118d6146c2d785a10a72091401b874f199205ec614424180023374113880119e6485c6b7423f802208c469681151aae009411180a10c663df46b78653048e32dc0008cdd0e821cfc2d485af1a9a15942a3823f0482263440286172316197c679822700be31ac01f809519920c4c8fc423f9a9a04546ab82311a5a113411f4025822a355c11880a10b5216bc0129293227e0b8a012c2310b5216bc2b28d6f065e009408a8d57046234b405083351a9a33246b78397073611542018c6b19e60cec12d8313167d0cd601281151aae08c469680a1048a33cc387882d0f6a1eb46a68455080231aa197c1151aae150c68282e38e7e196c38c4025822a355c012832f1ad219642a1873f05c50cbe08a8d5704621a8c018823f8d9e34fa012c1151aae08c469680a1047e00946b4864f048220243dd803719e6017c6af40378b5216bc01b42418cae10cc679805d048a3322012c011047e04546ab82311a5a02840008cdd0e821cfc2d4873d0b5e196412b891d16ae464430b8d6d0c3218cc68e80251006195c6798037848a485c2b74025806e43643d680250de207d211fc1151aae028412b8b52822b353419780a10002337408a8229046a33cc3a78c6a822b08c46968d4d08a6028490b8cf3047e1c741838329022a331a11fc2311a5a353422986490a86195c0008cdd100e219c0a342319a9a08c46b785a9072e0e6c2d7823f1a3a090466485690a962254679833b06262fe422f84611aae35746354241846235bc3958d611aad08fe118823f0cba0902197c72b1add09061208d6e847f08c46b7823f04831cac6ab423f8e821cfc319907321e108c608582311aae35343338f950e821cfc033907318d618cc2308d1c8463199c118843d18d508c638f8cc9014235340008cdd005208d4027817308d601fc3c080e5242e2154679830715d902861188d0701424a4c6b7872f1a9908c611880a181423532118c41103ca09046968cf11a0e000466e823f18d608c401486310c6635b468e862b0f621ffc8908d4c8483004420881e50e821cfc1978d570cbe185c120847c865f10bc208873f0b520e5c1cd85af065e21ec19a432f88220cbc9c14411860e341c0008cdd047e31ac1188397073633cc19983310e3e34b441684110f7111f6683800119ba08fc635823107220e6c3188633264a35b49c882d5166110468cb91db1a99100e00881e50e821cfc22984471aae347432f86330c2d10060008cdd089a114c2238d3f1aae347479791e3191200bc6b1423f9a0e08fc12c8402847f08fc67984011a0e0e5c1cd841100c2018c64f87b7199110462008d07000233741c885a1073648ac2088092847f1004683800119ba0e442d0839b25aa08fc1868411991200ec65b82fb03720b4c0d38a4a88031004683800119ba0e742d883910b420e6c1118247252a089465b82fb19e60b4c96a80650d86322404e8d630516134c5b78d1c880f00ec03181870121100668384010807355c39b8d4c880300442018d07000233743a0873f0722168439e839b0b5e09642008cf3044a24742038d6f0cb6185c31893250c6635b429b92ea880f0e5c1cd870906662cea200d2d50d861002201cd3f0806347422c8d4c880734fc2018259007e353422684111a59100e6ab84651a99091e0008cdd0806341c94a8231044a31ac1238cf288070044111800119ba1d0439f840318d608d41138d5719e6079432f86170c661b3c68e8d3f080b11740854403831a025a200cd631a7e000466e839d0b620e442d084d119120a2c254826f171109ce0f68272863b0c744f2834d13c10c761a88355165d0a1e26492ed0eb1092e006918e843f) (ReplayFast.packedGroup 6 0xfec332c70d0c22154a321c3f9000a1b94294810721024d4446b4611a19e2264907459187f20ffc1fe86eb210a210a2aac3ff07f604ec2aa452d906e1842294c5290b2214b230ec2c3240a0c0c1ae878e88971874813844b209118762318457201504361eb810c8c330ff41ff87e28c2b1644308c70d0aa505ee20c85d50252437c24b91410a1e14340bd80bd001e19dc249460b95d607245fa46098b7a3f2204ac3c9264d003600680948c07152c2a38f348b5b0f144df453f872642da182cf351e7e151c79c400f801e0c1217ec00f05f9004600780108243003c0904517801e190a120c00f048108fe007823e825b003c0964231801e08c2107c00f041d05ee007817a828f003c0a34101801e0402050c00f0141008e0078022865b0cb43aa44a7892a4a0224bc47d0b5a4b3a20ec1ed21050fce28185f487e316f42c484ef0a7d07a61ef909883cb174c8c341e383da3a7a0bcc6cd01bb1b0c603401f844a3f1a00ecff91f6208a47bd4017803e36bc7b6822f1f49003e25386030c2a007400b82b701ba0fd436683f307e21b1c007819f216616842d8802524b611f498e8705083a145c6a940dd83ca003e25380170c2a180c30c82b7001e078c00e80c701ba243c47388c1039a02cc452817911de18240f686ff1c6105e600b84a703d1037600b82b3092e129c30a86030c22182c06e8619056e070c0df80d51142231c0f486030c2a078c46681ed02f21bfc74d4497919606fc47641e5802e185430186110566182c06e8619056e078c1dd81e5125a23b40e481c3128a22ac7768d99092e24fc38d894103da1c3c74e41e5802e185430186110566182c06e8619056e303c47380d50776067c0f281e31d4e3a7c64f822521660fbc75c4619856e0ae41598919181e2452269c5bd2356467200bc0170c39130e1a983da802f129c33288af002e3bb42694017894e005c26185d30cf6180c30a86ff0ce2174c33d867d0c3217c233ec5d30cf61b442f786198c3216948c2467183fe071c48241ffa28e07fc442454fa1de483a00bc6030c2a129c37f894f0dda19c41d888f709a6005c2a7896f020e04a42e389730e92222c41790ab12ee19ee2f0918701bf1b442f840178c16005c30a801d0a02461c06f871912ee1c3406b8eee8ce3174c269466d8686468230cc9730c320eac336454f8ba6003c00e908b0a9e3ca2336c9732386268a0f4c3b903d119964c081c7121d19761a690a88cb30154023853c8caf47943c9427b84f6032a32ac2c9217d194e004843a89631a24258465189fa45aa324c3c92669056e1b1871c801b0034004815a8c8b4afc428447d8baa11f2145c5dd0515084622a8210841b116c10643818b9a4832137c63122e109b6137826c840b0e0410246438cd2498a18dc3d706350e667b0839880230f04008437b86f61faa14bc3df052d18ee1ef8c248c6b3ff47ba462d898e103a314c2c9029645b2253c4a70c521872253c629003a18b43b39351077a177c253925a8c5b23740e981c9118118a600e85d10c520f2490587650fb24912315c3e7067518a626986258eca05dc4f94623897e17ba30ec61d11ee076c484461d8392071c4bd4569831615a20f4c36903d118661a689508987074426142fb8d5a1b4a0f4c1e903c60bea30bc5c30dd615cc9a946138756470a17dc2fb025e4c72261c8c107d6130a207c5df081d183e35480db104d182637688ee88fb13fc927441d88fa1bb420e41798dda238a0bbc6c90be9058e0bc816302d605dc779416382f2364c0b18d9c82f305e40c0816f1b2105fe0bf816b1e71180644688910f861fcc96c838307d9153e1e280ca89a7130c26988f68a8b173c8de44d383a2230225ec19d0979133674c87f91f0d130e0e381bf119d08ee2e0823a897b125477344a989fa17d224bc0d901ae23b223ec95d0dde26aa219c38b066110763758950882f0f9c15444158df6105a208c2111b910326009800901910f6609f83430e220f6485042ff85860d7c17f44038b861f8a200c4af0b2a14921cec1bb1d790e6e11a8faa8477067411d439183f64d3a19ac4f30bcd0c16044808300450bf633090db0cfe028216ac06d08750a466c68de48517107406184cc849f17842a24247808a1324216863d0eb10046008932c8243004409042418022125a11fc0110d2504b6008812c8463004437c420f8022285a0bdc0110d21051e00886f4822b004489c410180221bca050c011049d008e008802280d343c4302849c80bf017c76d84d92079017e26b84db1d8d015e5a081c9154901462e18b04806b00fc2134025804a014403480350e7e16a42d7887b26dd00d68d2802580a219bc034802500020e741c8839b0522028412e803500be040408a805702f6312c62e8c6708be314c31e8f2b0d8a045c17d8c4718c6310c145814682f700041ce85b1072216a42d0839b0b5e11ac2318cd51a92343c31e8f2b0d8a045c17d8cab1a8a0a2c63d814785a609bc591411599f611ac6274101989a11ac673405780020e6c1c886e505fa19bc12e8291072e015c6258c5d05aa114c11f8c550e3e0cc462483091659015e000839b07221b9417e829108d6115c66a8d210052090431582310f561c7c0728883197d01068579242806b014433780690002028412e8291004a045436386d10d7600d40808cfb199a313c66f8cf90c52)) (q (ReplayFast.packedGroup 6 0x12b447f44e589821ab41b085c30b82045c1fd83fd0dd22684159864311fe250c41580db0d52208427246e9822e0d842e186b507fa4d44472908d0566244449e894b07c2035c354825f13fd1ab61b085c30b8219941b385710bea264c4698757130d1306332836109821e1446d86ad0b82170c4cd89b30eae17d2356c4c1120e1a460ce86b50d59199633286e906c2145426083670d22263a332c3610dd2170c33246e9822e1da426083670dd11ad608b836109820d9c35a85c30f361da4374c77713651ad63cd81170ed20d8428a84c106ce1ad44c789b30d23161434889068d6b0d84332c5730a5a0e143824473822e0d841fc83ff07f63be41dd81071b32149441588350e16154c0ce871311e50d86260836707f2045c35a83bb0cca263c4d282e91ffa22e43a0895506a21dc44d986ed2342258423989250ed60d82239c3f907f601f433984730dd21cea3b8cf5d0ed227cc263901e8ccb045c35a83670ee2262c33289008ee30d9c1748ffd0f1e042c2bc83ff07f61c343b8855307c220d445388f110ee0d44583478f9eba0d9c1fc87770ed227cc263874f203d1dde4c9866512211ad635a84c106ce234c46d88c30ccb0f843b84117822e23e4260811712f20ffc1fd836712d615e433246b58336045c3c286b50eee23e41fd811706ce25ac3c0c5790c211ad63c286b503360fec3c985790a5a1e0430888fe8f030d9c3c2878126a21e3a3c9c3670f0a1e0435a898726a2264a3c0c19b07fe0ff42e587808f1f1e140cd836707f6264c48885790c2214b23c2c6b50982266c26081170f2225e235ac19b0b921ad43bb47818a5a1f8c2bc8897241e23f23bbc4c1022e0d9c4b589790af214b23a7c57902151c2e1ff83fd0fcd1ba63f6887c8daf0fe41fe85c723d62eaa260c5e10982174c8e9467f815e12ba260c5f30bc2045c1b383f907fe0ff433f84c111a225ac4b8819b09ee02d437444c18bc217cc33f84c1033606fc47f86b5816a0fe41ff83fd0ed621042fa881b09ce12ba260c5f306ce234c3b5810f0d6a130233fc5b70be2045c33f876911a217244b8467f8dae23942e489a08be71784236c5cf0a0217ba08bc74f0e161ddc2f9867f08da0d9c1ea87710f0214044cc899b24f23ba42cc863d022d1e062e991870f011c2e3bb85f30cfe11b40eb88b5116e14041ea91890ee222e22f9c7850be61d942e985010eee0f543b89187136517ce28085d30eee17cc2f085350e1626ca3c2c77708da26841ea877113361e0e2f086a08cff161433f4781838e241a3bbc36702151c2e2bc870a8eeb00942da446f902211ba3adc439087617ec00484288d6b161446c461580e243c2236c615152611b230ac46d0eca071c0e888c30d92301a236c46d0eb6185427387770b8e1ad40eb88a68c2b46241ea87750b8e185445c81c5120d18561ea86150e0a1a74453475b88da1d3c2cc90e9015e1d6c3bbc1c712211dd61b38993231226cc3b8c5790e091d6e1b383f90eb623f447484e909611d6e2e3836707f20ffc1fe819d0fca2104447881b175612bc27489308e9f07440e388c28e8315e42c688b88df30ffc1fe86f88d4317443a044c187f20fec80f9043084e109400484c0893f0fe41ff919d0de2448a236c46d0e9e24041b3898b093e15e44d285e103a213dc46c85d30be21d9435089ac8e9f0d9c391c585021511b623681c7120111b61b3810b0cfe11b42e981c70e4624442f087418eca17c2236c46d03a2230a236c5c107f20ffc1fd83fd033a1f9c3f1880b1056225c29192430e4a13dc236446f87f20fec03c846e8e5317f424e47238e16241a390c7af0a49024601f80670121194e32984268c2b15f438543678a0618541b38a9312211c7e12b825509251c2e1ea870587fe0fec349c70d0f0a471a1b3c71f0e161c141b38615120e229c34988c321d205ec474926511fd1a4e2e586928e3f4624385c6150e161c7c0f288c28e3f0d9c30a8907120215cc33f470b83a20d9a349c3d503360ffc1fe87e30d251c160eb83668df3427c89543678a060d9c37c46fd856e232237cc8f90c2b185437ac50315251bce4588975244a2342374ce7b095d15560ce83ff07fa15d420185548dcf140c8c3461583861852349c897238d19c605e80c300ce008a2aac8370aa918662e985ee8c2b19c430a819d038e140c2fa876b11621a4c30c89748d270ffc1fe85c30ae61f9c4bc8885230e43f42e988d08c331b9c0ce87070d26169490792cf112e25c42e386188dcf06741ff83fd020e1b7c4ba81290d26234490785cb213d1b7e1fc83ff07fa170c37588808dbb173c875469d833a0ffc1fe87e70fc6221444b928b0e4e490a338c5030bea071c3b589828c2b19c430a89b30bc2071c4c1876b0be2174c0df88e48d030c247dc46158ce21a0430a412d893204b2340c1c7033a0ffc1fd83fd0d021a4c27384fd0dba1a744b846dd85d21ad436bc5cb0b8e235a35ac19d0d5b0ffc1fe88410ef60fec1fe80d709bd1a4e1b3918912f11a0634986808d4306741ff83fb07fa266434ec5c701ae3dcc42046938d261dac4ba4693833a1642348c19d0b222692340c5f507f20fec80f847720851856338819d117222fc30a810f0b2222da33fc3f907fe1bac2e19123228d18560e3876b1161184630886148cfb0674296c3ff07f60ff43f1852c8b23170c2c8467187fe) (ReplayFast.packedGroup 6 0x499456144c18982074426084ad043e19642b8465d895e2a5232cceed0cb243a40e385828cb30f542e485c3038e2c5a2e4c1c70b9118c62e185c7186913063168bb1181e12bc2608b828c5f07442b8462d951a06fc57f441d869e1072256c4e507d60acc25645f98dda1bac5f044e589ca17e40e38b1c8bf3076c27245c987fa2b92272cc1f03922bfa1c8cbd317060e445a444ad89ca17245df82b7095917260e481d31482072410f82e9056e2b545618b17076a097c88885c9111a433484e87c3015e2b9413881ed05722aba295c0c3219913965d8852b183e074c54684e5176109fe06b80d915a909e613c827f0741172656a8b1121862b0a2aac1270325087e10f8555038e276a2e2c5030e0d164639f9100843f075c2aa40d181a2087a003c0d1000d162e06888468ae3071c52045558aaa28741598555140a15c44e281bf13b515c62578a25211a303c4fb45558aaa07340e18a408aab15541598571211a070c2c1cad5181e2b0a2b8c1c3162212bc56a456d8d3e0314901449fa4ca127a2aac1c315fd14b63c3879d1e5114ae6078b8289cb42342578c128983423460944af8b224aca256cc0f17250b1e1638718893f0abc5c1447388062c740e18a2a880707240ec89da87ff1c3c1038fca87fb1bb432e43fb8d5215521fcc6a909d644b216fc5df09a90a1e85e9110841f0ddc19b419b83f63e5c32c412382464b3a08bc63d0849034606881d3022e17e408b80d10336172c4da85c926a226720cdc11701a2066c37c82b3128d034610781171216083c08b80d105be22ec14389b507fa25f434e85c3095a269a143c117041e0b7c45d828711be034460383f9132215e42c289b1134e3ba4094862c87f30a1c08b820f11be30243728c070792177c16f88bb01a20fe41fd81c712fa0ba485289a7218e2d0c6cc85730992041c08d896525ca26c41ff870f09ca402421b80c285bf058424f4287841e045c46f8287080626d41e481b50b8a22ea143c117041e242c20189b511be03444d385870ae622ec4d88b43150e0a1c083811b12b20e8c37784e507fd0a1e107811701a2269c2c289910ae626c42c388bb12160f8420189b511be431c5a18a87020e046c4ac86ef07fe139484680c308e624e421b8197075a15ac19e87090ebe225c3ea828705be1c5415f8964850f045c10789a712b21bbc06885851322237c1e485df07f20fec143848f200e0dfc38143ff87f20ffc260852a8807083c08b890b022e1d0c3b6849f07fb083c08b88df01a20ffc1fe82e9134e15cc4d8890b033a1b7c2018107112e3be483892430b3a166c8e88964895b045c10788df05d2071c4be449f822e083c0e188ba841f14b4068820f0ae111be25f836684ef0f2423782770ada103a1d1c151074511ce04183a3a18e030e05e80c300450dfe318862f0c91083e1bf80d1041e162c45f82e90959083e91280d10b160dfc1d188a701a216242c588b30a2a067410788b50b761be445681cb05661bca1d1c3a30b1615dc91288b8874715dc4d94385808a45321bfc0d1074615dc1bf417b89fe05ea1bfc37f13360e140ec81db117225e4174909d134a46744aa43858b7a0ffc1fe88850fce0674483437f8bca16f41fc83fd08e624d41bf888d103612bc05785ad0bb216044d2437f8bca11cc49a83c50b7a0fe41fe837f095e02bc2d681b10bb226942c1919d1172049c4aa437f8b7a0ffc1fe8815103642443f3837f070a1d24393875e8747127c2de83ff07fa199417481b524f20e8c3728749110a1f9c0ce81db11f1199606885718b0215c2321c0a303224a1401c80228ae30724480449f81a2162c24f455584be07a2239c6890dad03462aa857101a20764239849f8392229a239c1c90b7a0fe41fe81db11f20ba4480849f11e2427425a88ff015e11ca292c5d921290346068857103920764453446f80923cac8fe864881a3190c2b8855501a2041c09481c907f20ffc48889010b72149414288510bce13e423740d187f20ffc1fe8b4313063be49b389110b6e1774057819d13421f9c40a80d08c87076c2b8c1170ae217e64be81c7121516463bd889b225515c62aa81170bf222ec485819d05d215c44da8b43020e4d442c84571822e17e445d890b033a15c22fcc1170b8b070c4854591822e0fe41ff83fd134e1394390457185d216444d3456d899219222aac11711be14b60e488c288e713e423944e5822e13944d385c1133913962dc85bb133113060ce870a895b076c4c1449f8b86127a239c5e70bf212ba237c8ff26a223e21b3c3c90bbe091c20780491d0610b431c864886c3019c99c856c822f0d9c085811709820d842e2819b0ae214b208bc4c106c20d9c272811711a615c433e88c2822f12b42e784e50982199435a811706c20d9c1fc83ff1df2041c2aa88fd0ae211cc29288a708de20c22aac4e50d2112b627284c10cca1ad41b083670c861ab4256898711ae15c42e9847311fe155445a44ad89ca130408b836106ce0fe41ff86e9033a12b440c882f1186174c77c88fd020e15c429244ad8d6a045c1fc83fd09591ba627286b5022e0fe41fe870b102a12b625684af0d1202bc7ae86fc8d5b045c1fc83fd134223947ae80af122212bc0ce870b1029190e26086b506c20d9c32185710215190e08b80050dca27cc342836107f20ffc1fe8523105620c4385881b033a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c343d64267a17619fa080c507089503860a182eb01c2286425782af13f9038607089f10bc21a8413340e194320174080920b1442171c4dc89d30ba60f141f0908b020e471c44b8887218a282c7fe80e1143504064f882670ba21d9450c89f1257227f4276805d1372274c0cf83c9218e301c289809501ae4cdc96b80a50e1a055c17e8ed51d121ac409f810114210bf639e82fd0e3a0cac20b45298d16471a175c14305d61e4a1fec4af14050e162058e5885d726e42948ffd07aa0bac3c785c707fa1ed2175c76524160f248638c071812043c96b83850bea140c6dd86c1021610ec175467f8b8e2eac86289ee8a5326e43d785c107aa1e0c3c786eb228e222c446882f10361ec427385030216161420585290a46041c2ca867f1e511e0e3b28b431812041c37292130f0601723dac1c713a11ec64dc85d303fe461c02e47af838e27623d6c70f14251e6e4e78a03140a06746164771a38e224c3b84793838e275a3c7ca21038e277a0a1d145144e0acc0a14297a5661f3c14b4785939a4ae44e7477da57228220bbc177180d1dde1c7826524b5050e2578a06800f001c0a147718ae64ba23b4d00f209e11846ef471b86ee1c6c1ba4411a67608dc208431d863a0d3c8bf426784ce28623afd33725ae055a3acc0b316e91d5e2188bec8ea70ccc16481568e9b0d6c79647419f5a08bc7f242c784ca145c163458b84ca1c6a0f0c1e10b150dee1bd92f28d67423c8e346398d661aec6034591a112455c5a14267a4ca288206dd3170566036a118c88f020e1df210bc6390c7a1d4a080c3c90bbe496c13290c7266e067c39e83e721721c6c2c8821725de2df4118826702011c86109825c8e370f9c899470b816e29621d4c3ab0752291206dc0db0e160764500470b81b6125c0ec8705981e27d206dc0db0dfb07648af46f9a4ca27b2356c1c91399036e0ec849701b6303c4e644eb89d6033a328d2b913750b1605b82c48c0302d405b8a568aab0f7c4e7449b80921ab2006c18b00190e8e1b48554829b05341d14473883219421b0c47906c1024623c8090874f0e9c30041478786051c3aa440fa28e434c23942678936099a021c203008e010c20746f39dd641aa1dfc3e3077d1ba601f842c8dbf1754210853884c7098c2b546d787c6164236ac6ef163505c60b88f4e8d6b166c8d445118bfe4302131c5110e3502b613180ac8d5b3e3c79587588d4b00fc01d85388d3b018c03391ae8cab46947d0833682ab055432a4691a18a2c6a00fc03f2681007600e801f045a08cc7b6467d813e19f411982251f7919f67f282291f59007e00f8fa48ccb35842b24135a5ce4b1409a43e587ca1d3232ec46b08be372a20ac5d7082919665f88bef08162fb2327c0d701b22b32318c489007e1242317c12f25a118b632d91e88c57199c32d84908733109431e83988c3f142c2b28071234517e63548acc822b045405f80228b9312442458633085916262fd842c8b070f148454571815612722b0c0d715b114968b28bd70dd62f421a5c34b167113862708ee88a1f16742b04509a37e45bc29244e1a3be49e219dc2c30675045608a802288971bac29342dd85ba083430f900080d301a42da42eb88960baa08ac11521ad09a628882688183054427040bb81760302277c1510ace019c0c844e58b022bf224bc4970bc60adc5474497855e125a270c14d00450fe6377866c81b70f7406d83f889ab053408d8192892f0adc24b44ad8046003c851401989d600648954497839242340ed8afb095e2b32239c4f920510ab62c484ef0bcd09ce7d091a2839f087c02e83bd0bbe073c85290cb168602bc08382391bf2366434284d5057205dc13981c917ce2e4c60087d116c909ce5578af315861f445724239843e1d9c02e41cf843e177c02e87671bf21b242fa847281a30054004813480bb0174317862c80bb139410f8b43218e02bc24b87650a2614d46038c090136028c0528685155201740e381d715862c444ed8eed244a2b9458b85c12212207c3e281cf04e6172456a405d8eca301c34786950d0a0f2460490890a6a453486380af033e174439e8aff182606740e184ed01ae125450e8eed244a30642e09109102a1e7c41084e109be193c66887030472028436a832d26261a941f38ee700ba0ab42848ec101a23a7224bc21f2416139223ec2170c550e462c286ef0e7504b6938847d092e4cfc09640c18182008a003d18b000d048e2878122855b1c3c5f9427f8392074c520421f843e0e441568b95095a15c458f827f037e2a6a13fcb1f033a1dac77682b307762fa45e08d9904fe0eb412f83dd18061aa443844ad872231040e48b1e855b15c41568391095a2a6c0df8b1e895b0e442568bc08ae30e4461081c7163d12b684684af18750e461c882b3095a0e4415b81bf0b051306103875c895b0e4415984ad07221e44260865d14e11306256821f07220ba477687011dda0ba42fc80e304fe127e3b58ef087230e440e88391043e12b4260849f0ae20f54776908d038e0eac5728ac3069a1bb419083ed162e1fc42cc87bf0faa02bc84181ed0b930ac4557449f87aa15c4776865921d218c42e443918c5a127c10f84ad09823bb4092908d17a62e0c280866505620e42332c6ed076203dc2788c0b02f63064888888b111a1f5c3e182b1083a2d2224fcc13093e130232cc1c71622) (ReplayFast.packedGroup 6 0x42c0e5876726a2033410b81d30392368c1c28a3c842f4d443b38217084916563858a808aef074c51a45279efe1dbc0cc404194f2010488844f5a0e22bc21fccb0f07f22bba18ccb1b07f22bda18acaad15a62fec57841db86860c620e5c1db03960c52259c2b1169912c61588b4685e3102c95b41cb83b6072c34b85bd096613d417885e50a4e04a471580af0962102477485768a4f16042d942f183b612cc27a81cb05e216f2259c1db0d2e48942d985810396076c34b90c70bbe0f249128b430b7a006427983670b66041c05784a1021616ec2f3885103922b7437787d5102e0a145678527154e165404686790966124c34286d121b516f60e48afa87231bbc1a7867307222b3a2d9c1c915f913d60e48b0289cb097c0a544a18b7613d4205857f080221442f34401902e0a142004481905e1284421441586ca1c82201d11115d1072e0e581db062b072455d41cb8392076c34b801915ba13cc0e58b03062a2bf40bd83f102150c5628a83148397076c279801915ba1a5c2f1922516862bf40e581070b72179c3778851181e1f545668acf05624c3218ac1cb09a5052e15f833f0629047e0a5811e878f199c8fd43c39ea6414c2a49034866b2dfc9798bac862f0cfc18b40cf8dde0d0c39c4019803216e406783351ffa07640e489d8866b4434067c0190b7616e42df85bd0b6e42940e48a3d148a0f0c51f401980324c5c00c8335150e3ff4067433580321a5a067c1c9039613cc06741cb83b61392067c1db16062aec2d98afc8033006416782b3080500661e38ffd019e072416782b3039600642a18faf06690f1e0e482b30396303c3f840cf878e3ff40e48a87263e427458a84f9019e078c57b43c78772072420a876726a212046cc81d3078e28f23fbc1d3147d1fc60e98a308c8b43442ab45b3876a19142f341f990f24d120f1c3690572078a0f3c5b303cd068e51882e9157500061e0836b0346000479641a386d60f04161929f03464a8c0fc8022828f177c603868f028d1fbe04681968fdb1bac54542c5858a368c55f47eb808a477a11bd1e5046e47122c5c2c3254604740d1c1a30b151f9e25a909d266e4b5c0af475981120652334c0b50eb1164e86788990b2510468f2928d046f19a42b5422ba2524c22108d33b082208dc108822a8607104c18147e588a240e23f0cded1b3a15446ea430380920c0a3efcf4f0aa240b23ecc065011d1bf680e85511e85098e131856684cb099486b44038032100c13c468d824206c2201c5e30bee100c0ec93171ffa07242a18a2913be276420783df238e141c0ef86eb112e22740838285110e20cc77c8523223640a42ee84a513ad100e0e4840289d704fc7e044038bc617dc0ec83df262e3ff45a189d9020e16e490986e50ece30221dfc9d313b207fc4ef427f87720efa00cc0190806087c543827e803313ac00c462fa3420d2452344eb895e09e21e3c5bb268613ac51b42878cf2124200cc1c9003209e41e3849706d20ee43178abf03a6097c51e8a8705d2049c25a8b1501fa2c3c0579111111a1f0c13881eb050e3cb4577462fa13a4d4420a83690dfa142c2ea812f0c5e21640c986a502a21a3237ec1d326860cd21e3c01901b64d4413c85e30bee0f1c7fe9321066b16f419a441583a629121e3c1d913bd006602e81c903b60f1c57d827900322c0c24b931880332bec06d841500322bf2207c5bd0b722c6a1e3d317213a1a5a13cc7d903971bf43f081cb0fbe427417481c915a22b4c27c8581092e0f1c55a41d5a14a1684093819f06d20ee41f182c304f23cb20e5c7e10dfa1f940e581d5146648fc84e8ad3081e2b423f2c1c915991f8637e87e103922b623efc1c90fbd1f860e48a870fbf074c51947d983922b223e7c60725b91f1636886cd0cf91eee6078b6c866b0cd489547b7820e077a19ac89d10660cd20f3c5b103cd1ed638886168aef15dc02e46fb807245ca1e1c3c30df6176a16dc2bf07ae0b6a3d8c34f1d191ebe1178e8a8f3719743cd47ad871a466232ec7ad0cba1da23d6c45908ca119c6e744539bbe3d9c2298dd28f374d2c6ee4793809210a224cc49915891e3e0388156843b2b1424c8ae6803b3dec7fc801d046a08740328dc68f0b1d1c7ff47838a0e47fc2ab477f888a042a1c8c77f072118ee12f863a8efb097c386863a88670e34219411f8592047c8e747058b0a303237ccb37057e2d02267c3e11b5912660f68ab08847133c26884230932008a0a1c34d0285010e1e485df1052010a358c557221e4b8234ac70d21c24a4233fd0ad159d19460f68b408aab1a54381432b86be078e1618f98823b0474095802282870d4c59b40e1828603840f185e10ed60cac4eb81bf2292270a195c2b306560adc32843fd8d52381a195c1e30ed6043c2e982b30dce038c085852d0d823b0c20583fc84cf1b244f941e38ed619fc13389d7037e035c4e18f5d05663ff40718a0d05720adc4f4918103c627d2133c267056e0acc25786f884cf0cac33f82b3039e3ff435882b70aaa099a360c0d901ae273a358c2b705661ac43be89fa8d631dac0bb467f8cfe0acc50082b70e091a2e386921521a2444233fc2b30aaa12bc3cd455587c21552195c32b0566482c328c651037e1e12328c65113790bf624a86a905f9112e37684178762153a195c9df037e272217ec5c10e1a141c84f876285d7)) (q (ReplayFast.packedGroup 6 0x2faa250c0170941133e00b84bd05d22f8c5438c3e897b0cb416c8017038e2a1c59044a187120f0424fc3f1082f071c0da8b1887e3005c9334389802e0b645ea4359802e2f241fc8ae6866b005c5c28bd504be1bac93b432d802e308c5438bd48637005c0e38af524d61ed216fc01716020fe45fa42d9802e4c3a147cb810a52304213ec01717fa430c5bc4275895e305203fc44300fd057e1d2828f04ea0eec3b58d9901c60ba40af8743059e150c380871d05b209f41c486ed0e1a3bba13ec15f051e09f413a42d984ea0a3c17482cf02be1d0c38080e301ae1bb424f428f851e2b3416c8c0f15750b660af828f05be09d2147c27502be1d0c167828f065a038c327829105b20c6c5d642d98dda0cd2148c5d3025214040bd846d0b4a1b7c8c282d90dfe1c343038ed51dbe0a4421e810b089a3b2a0a7c599036a04a408f80c3029e064403287ac866b0f8419a83871b850cd60ce83b10a9e471c2e38335112d0cb6147832d175e429c5c0432d82be170c225428f82be4234874828f18220c6e2e3844a851f057c2e190e9059e1d0c292841684eb0cb400b82cf02be0adc17487430e8e0a3c56b8b19158a097c6dc8b130bba09d477c428f802e0ba4167815f0e861c043a382b706b20a3c00b8bbb17ba2ffa147c0d7002e0a3c3588ba6851f0eec16785430e3a0c6c15c930b1f520a3c1bdc01706f50d6600b82e9059e1d0c380874707760d8c15c930b242222148ce8b9106b22d8a18dc0171c8d0a3e1ee819d076204fc15f871325c2209c3d087a50f461dcc3e587dd051e0c6a196c01717662c041ee819d02be0ec437691c70a9e225c2e185c7183630542cc90e902f602bc5c28c0d0af20cb434a42df8ba60f14874908b04ea2bf2156c5c70a9d09f68408275820e0146283857300a108ee2b9810082bf0e9400b823b07760ba40af827517862ef456c876b01ae36643588ba884eb08ec0af83bb04ea1dac6cc827d15ee1aa415683f084fb0eec3b58d9901ae0adc307877d16f509d600b82e9187e0b3c3a385730d2a0d3c15c8b6682bf0ba41dd85430bbe4d448638b430ece0ae416f80af020e046c6038d9924b24b5c342815f04ea09f45658aa10fa22ad213ec5430e3a09f406b84ce84fb2e940ec8ba284eb2d0c1dd87671b32431c60382b926a20b7c96b811b0a86057c34280af04fa09d455c84a1153d09f61dd87671b32150c38e8b431812040c39e819f218e301c13e83a1079a1a142ef935105be496405782e9033a035426784bd04eb0eb412f915104e9133e09f87131d1112f65ba82fd16ed0dee3288b78847708ec846837b09462c0c5da8b8701aa1df2251c7650a690dee00b823b211a2c046118bb3170a06741f083c9244a431c2ed8c1b015e483c37285730d2a225c196c7bf06f508ee1968b03176a305c11d90e925722e1a196d225218e2d0c1b380af020e128c9058765012a3024603832d15f62b34240d2b915750cb6342864f09020b3c2a18cd123760cb2240cbad03b22eba196c32d0efa2dfa196c32d25722e02196c19d0a0e170438685211d82120419644a3802e2d0c0838b01182a133c60d423b982e08ec60e4423980a0fe606a86b083b3141c27685c10979036e0448196802f005c88680db0566108a06dc01703b2036c846915f181e0fe2250c6a90559125e25187448847005c98b440f868a2b6a201c0d91465036e06d8017892e005a1ffc54d0fc50fe600b86ac837346047bf81b887233b5474385511d890e2606c8ad2870b018c0ab432d8d923b5218cc6690b290c5e57c817b15f90c5615f825f03da0cfc1c442c1875a1392156c2bf062d09e62b98686842f0d7c2c541d38baa108a080c5c30201072e2e191f68003049c00041c984f22e7a0cdc5d90a11006639f832c802f07240e5801705d200643f840b9a49a4b3c28686fe8033072400c40a98862184200cc1cb0572074c00c8017033602e405481cb05d229143048a2f146e0d3c0f683631ef61b44279809e8173072c15c81cb002e0ba49a88da3019a1d9c15685d7077a00644b48e3503da074c51740a98396005c17482ac803b003c84d8022802f02a400b81c91581005e0e480a9042e006455b801701722b1a00bc1cb077602a400c8ab700862d0c3b382b9180e30241598d99153e1b0c668834f043600740c68016842f1fc4054c1c900320b0438081cb042e02a4571840f16361a443768885212213d457183bb06c60ae4985835915590b060e58217077602a400c876705720acc6cc81c9062a2b8a10bc0a903921fda054c1cb0032085c160870101520c64378919d111e20cc0e58581205203e407b80f11bd639b476e80830566455218cc1c9263e1bbc18c836305723fc41a78ab2815307241c283b50152100a1c2c1c915d10bc609290cd017a12b2160c1cb077a1d9c9a882f1218e0ae41598d99015e4b5c10c81c91812006460392e50d0a0e142c083f909f20b048144385954609e41ff8ada85e307240e59351019a1d9c6d185811ce10ab600c8576842f042c0e48019070a13ec0e58217055a1bbc1c881071df24d9c2ee80af0afe16e42f384d310a20bc458a43918afe0e4426983f185722aca156c5b915d20ed41569110870b07240e582171686041c86380af0942006415c935115c20e4455542ad911e20cc15642178216085c0e981c9003229141f88a34842f) (ReplayFast.packedGroup 6 0x3ddc015c21d038e09d200cc0a90002073c2ef83c91686431c91280a30032062401580a1181100ae5a18019031a489405182770636042a00cc0a3244a2d0c00081cf0032302460386370162061c14840198146431c5a18107211202a402183c90162061c00c814301264a0c1d392d707aa076c2ed4019a18e42245a1811b0162020401180a70152030c04a8187244a028c2ef873d0002073c00c802b16fa334421e402b8ad64b945be40198002073c0cf8019239a0c3419b40198da20ac40ec802b003102c600b9225014609dc00081cf032e054c0a68149021614140fc40a3a18e2d0c91280b1180e1324051818d0d92124a058c001039e2d0c08d9225218e028c0c683a3086e030c1b386d10925028e8638b430236041c84480a9008600040e784ad014602c40c3808d02860e9c1ea8b7d03b7005c0ed81430dca4c3416c81c707da19fc56243a7802e2c0413a90968163431c8448b43023612b405392250bbe1cf40cf819701620e8e248846f091d0e260e3821c870f005c3828c1a8623301c60483c90bbe02a400081cf098e3ba4050ccd10622028429a856b25ae43c21acc01716e22e5c1908b90866b12fc3c3431b8da20c5e3cd865d062e1da422e9016862f11a499842ad802e1c043c2429199a21c0c36d843d0ad50a3e33b847f090a15ac77491e90e2a1c0a13ac017170a4c045ea421d802e08720fcc79b0cba3fbc2318fd083b7005c97a4143802e050c5ea834f1695076600b8b8b1616429c5db40a9856e02a20eac01717864a1c3ae41a5802e2ecc5fa84c1169502a605481a38ba6000433d81ce82ef005c5ea8c23182a3fec5fa40a9855e02a20afc2b506e102a684680a9029f071c00c40a9802e423413a8bb28033005c56b84af162500060af82b3002e075405480191dda0b3c0af81e3213a3ff4000814f038e0fc460a8b850c161bac32290f8829f005c580831b16310006000832a81532a1c00cc15f056600640548177211a06940d18b73038e2ba40ff8ae32386053c20741a5815205dc846801915ba068c5b98bd707c2471c44b889d110e1e9c8888bd101ae4b840a78bc4834705dc25180a882ef00640ea81770346071c1ea8ae9156e14a457041a3815200649128b430eca041c1f981a282ef075400c8177003207545b68bcf016e02a4912876515ba2f44603868503b1068e0e38ae115c62b7c1ea840b0b821dc20bbcbd7179e49945b640cfa3ea14f42d2862280a32bec9328aba80330cd41d2805100321bb40bb80cf15fa068c18b8aeb0af219b20d1d0e9034a068c9328afa82ef483c22588990b86171c3ee83d917e22fbc0bd8bed0eae1e0200cc0a900a205dc581815f015248945a184a300322bf40838afb079a36b20bbc17703b62fda0bbc76502ed01461d28050829f04a42e9814e80a3057c05483e70032174c0d28291051e014409490e9034649940a78afa80a31c3437683b1055a2bf455d80510ae6170c345810703f204e4845833d069e0e349208aa6851f0a44376815f01520f9c00c85d3241e112c44b85c70f7e1f54147812921d21664057814f16fe10741588b44851f1bb49078897110e444c34287d50f7e112c2e183e10ba60ab41478b810a021514057841d0961053e236814f0b4a439a148c15f01520f9c00c8b03241e0f8444d889d0f1a1e9c1ac8129023e166405780d7262604e40c8864300ea0a4460b84ed01f50d663868c1d0a4a15cc43f834f096500662e9819f0792489490584a30eca1ddc00c8c090aaa301a067c3b12222222c3bc80cf15d50ab61d883c5211a422c083805115fa0ab460840a9802e02a40af82b317aa0b64054c0a9066b0acc0af432d8e1a0f8443f40a9874a02a217fc689016e0e9c5d542799b4a4a0c74840a9802e09e41d8815f0dda0abc5c29265182a2c042a785c3183605ec606857901510bf61d885c70d1236e41c383e484f306cc1e482fd002e09e420b42fd802e075402183c902be150c5c2870d036a306c2b9801705622df45a58cd103da46ec7cf41b3802e06ca0eac2af02bf057c0ea8eed05be0bf4174908115922e7408383e105fe077c5d042ff83aa3bb40af82df05fa0ba45ce8ac920f22e6406b86b085fb057c0ea8eed05be2e6c0e38ac885bf07540af82df05fe420408382e91dda0bf41ef91c703be22745718bc70f4e035497042ff82be075416f82fd05d23bb417f8ae917960fe45f242ff83aa189416f42fd87761dac6cc42df83aa3bb40af82df05fe0bf419642ff8ba63bb456e83dd0f760f14874908b0f6e2f4216fc1d502be0b7c17f81d51dda057c196c1c7181e2ada17fc1d502be0bf68468eed038e12bc57042df9dda2b745eb80d50e1a0b7c31d8b6c85bf3bb49128bd115ba0f740ce908d05fa2f3a0f1c0171642071c19641d5802e057c0f181c915ae005c5438bc31ffa2eec3758573214a16dc84e8bb9096a02bc0ce81c7176607545d386b10f06155c0788837256e221c24b41e382be078c16f82e905fe150c15b87e707450bfe00b835917c50b7e17f84a106360b7a17fc017099e0d6454384231641078e00b815f03c61d0c17f82e9056e0ae41958ae717c61d1c5b885c3076a153a17fc01702be078c1c483c1024e0d7c17f8f2d093e1b940af838907be170c19a90bb25150cd60af932f0669078e25e84d303ab07540f144d3802e12f41dd8d990ece))) (q (q (ReplayFast.packedGroup 6 0x1556543802a88bf146c22f41f786ba07da2a9cf371b7a05cc7f142278aa6361c75182271d2d154e2a98d83045236022a9c2350f5d153e29a844f1bd1153604f868325ee36d229ac35508a611942268dd688a711a423387e486ab114c7b3846b08aa40ba08cc59d02310d2e1aa834a841f0cec10745298e8236f21e8c3d108b9149e7dc8fc30aa23cca261c6031fc111162a385491eb50b761c59288841b111416e820d0d3511762e184c2888b0b74293845d088a375a293cdcf08a24012290c59f225d143628791868a1317ec9344505912e41c227dc1c301c113a60eb80e0899315cc2838692894f01148c9429194620a440e38a5a85230a442648a630ed60fcc2fa8a5d0a02297c06b84a70ef6226c90744c985221dac08782b314ae0f74148876b14c2070c4dd83f314ba132453389f326a241e43428a5f14b21704205870f0d5213a48f388130ec5132653082910ed60fcc52e85850dd6132413f82b90c5e2962264ca610dd61d0c34c40b9856602e225ec277095b06fc1f8441f843a06fc14881ed04ed107625081bf07f10cfe10b8f2c83f30a440df83868393103c0df828e81730ae40fc82b701720eec8b18b0d01720eec0fc91631b3212b417482b709920ae418b81c9261607b419f841d039212b420f86ef0e1e3ddc9728f78883b02e41dd81f922c6366425681c905720adc174841f02064bec25e41f983f20adc26441f987ea0ae418b8767097a02e426081f9038645820fcc1f905d2107c95a86eb110a222c44690910fae1f0c838841d095a05540e441f9815e02dc86681f889f318040598a6e88e711cc2d391828927183441f86d687df141c95a90d10aa50e0e42e83830a510fb613781bf0619040e5a193510776177c3b387551d06040c86d90c702ba05e436480a189260282081c3bb0bbe1d9c86d868f0eaa1cf40cf8363218e2d0c081883f07430fbc1d0434d807600e49b34345981e0f620c7c71d2541050e13484af062d00660a18019068a071c1fc4019a28a050c0c7801903a20d3413b418f867a2a3c0aac001024e48d40e74143a2860cf41f684f902860b641a4860b05862a3c000812707823e6425a90e9214a2a1c0e7815521aa16742cd8153017615bc033818e89f30ac415a81d9181e0d9a27ac2d903a209ba279d32323211216242803f085512c612187d888bf117c3fa883d0961005e00b86f88933005c24c40e1802e0382272c0170e8d138600b92fc89ab005c92f44d3802e2772267c01713f1132600b8b6a8983005c56b44bd802e2f0a259c017153912c600b858e895b005c5d344a1802e2a1224fc0171791125e00b8bfc88df005c6024463802e2c62211c0171835107e00b8bba882f005c521440f802e2c4a1fcc01715e90fc600b8ae687db005c50f43e5802e30521ecc01716e10f4e00b8bde879b005c50743c5802e2f8a1d3c01717d50e8e00b8a148737005c516438d802e2de21c4c017172d0e1e00b8ac486ff005c5c74367802e2e121acc01717210c8600b89ea8637005c59b4317802e2caa188c01716510c3600b8ab085b3005c5a542ad802e2d9a148c01714c90a3e00b8a9684ef005c53d4275802e2d8a137c01714a909a600b8b5c83f3005c5dc41db802e29ca0ecc0171765068e00b8b208337068c159819b14d1068e53f81c7146d066e44c912a82ef1c0413440c9819248aa0a7c0171846070c0df8a21152205362e990a5005505262f086dc825304a452380b714a104a605980b5164d049600b8bb303a229ca06ec017150a07445fa40bd802e4b2205cc01725f1028e2e9923c80a3014458140a1862e042a04ac525038e010e0218ae30dd62ba2021c6ed0da900ae0d18018804300843798eeb1fea1cbc83d40218dca2134775906d0e6a3fda00cc0a90002073c00c80a10146025401592791dd209bc24291f300420532015c01704a61c043a38fab0086096c015404384a6096402140a38002073c5a190c706fe48940c380a318120a3c18840a386fe1afc324828f0521028600c8001039e02840518095017a005c38087471bee005c3a3870101f21b3c83340a3803200040e780a3025206640c881530cf20dc2051c01701421d1c3808095003202a433c81431ee24c347d5821d04ea0f4c1ac81ed05b1028600c80dd012b1b3400cc001039e006405080b90146062c0c680950bb249e428581b50b323ba4352838d0c7a45bc21490bf0ce215aa04ac0170142028c0c680b9067a00643808747012a41f483a8387024a2f6c6198c2b07aa0c82092c46508be419c8158335007e442a051c0b90002073c05180bd825249e42cc8ee90fd604940c8914b017a030205cc0a1003200040e7814902523ba420f819b0172053c23c8020829f06440a9837102ee0ac40a74149802e025400c80a90e021d1c051808d0ede00ac7d540a3802e00643a38701012a00040e780a1015241f400b87470e0205241b882b1014505266fb815306ca06447bf839b2619028e6fb80ed014502c600b8b85259a308a050c001039e02840588149029b1764094850b0b321a9427084d5032605440614149802e025400c87010e8e0ab483e873720e902c600081cf0152028404685270286025400c8043025205ec91a8f7b071205da051c0e31de1028600b8095003200040e781970332054c09481490559025600c876c8087005c0a187010e8e) (ReplayFast.packedGroup 6 0x4062b9810087270f54264433f86be0cfa130c2610eed076692381d886cf0f04346434b87d600aa16fc28d05bd05ee3198484825b05ec096432ba20a4d34050431982324b3a17fc6330f250b4622c810a82e305c42a94297a346142c332429385263b3c0768dde852703e4898427d847201746fc821e84ef2bec0df8a8884e3107c1f64245888a3d5c2a8906c800b413481f8f4d0ad6152c02e8005043d086e7a590390a96411a0efc0d701b22a820eac5e10add01e603c810a82871704200412989e2042a080c1df02021bac2e18379105e470205ec76b0fa6038201bc0191dda03341b4876b07720acc15c8d99017a04a40a1821b03aa1b2401b89f31cfa158210dc21b048a2a841a48aca848b09141a481bf14d109160df8a488437038c6ff414395a206fc537412989f2155c5b440bd80321dac05e89f30d92075205ec01907720da43b583f70726366415c82b31dda050c09480d9017907562fa8018839303b46ba41298566038a05ec0cd1c160c6409482070179050e10d92ff025e142205ec0cd1bfa3a841a481288033086405e84b5024e055400c836901720a3493a81c905724bfc0a183e52559072613e846e803302f4093923d04320b3c05881c703c616141c3801905fd02f60e483670432072405e926503a9072610c81f9039202e40c2d0c3068105ce79d8fef02e63702075c9c7230d01ce33580730bc2438a073c0e701d636146ff4175832209120b8c175030a05c2137c66b0cbe08320bacddd02ea366a136c431021503be077835706a60d2450840ef8696278a075c0ef01d635ca128c055268d01f603e810a835312440d4423180e230ba106c48d041a042a108c2110215086610c8743016d086610291450ece09fa102ca8703df2a3c0f5c435052d0786205810a83b3432c01541038206076a0d6c0b9181e0e1a07fc1ad03d60adc13680ff070e0764543909d0656068c20783f921860acc12841d9856e0e1c1dc8417076602cc3b381a30b960d2420e81d9046209c207fc767067a09b40f581ad0466089410c80b9037e0adc148825f07ba035414987cb11361f343d387c903de067410281dd09660ed43b9931324861d841a480ff0db2193435381e084330adc84e84b506564b5c159821922aa1f1436680f11d4509b610282b707e209b420f81ac84db1d9c17483c5056e0f640d68225074e170c05c825f07ba035414987c909ca4d22102c34f035b08140d682b70621081618681c307da0c84543909d056e0ab41348311218602e20d6c30d033a0c6c16883ad0ece165414783e104da06b413782e9017209d412f911f233906b61d9828f040a172c18d82d3035a0eba102c1ed0959037615b876f04de0a4413b81ed01ba1b441fa809f069e03dc74686fb1c4d037613782b7052209dc0f683ad0172097c3b780dd07c60d8c270841707ba14d404f80f725621ef43cf87c70f32081409c81bc8a6b02e415b829101ba0d8c14686cf01c63b8206ec26f04ee07b43b7828d24a203747b644b18b1a042a250d323062d0ef63a183bd1b3202da21acc0f01710d56386805c864b1b4438343178cc60c5c392873120ed0c5e83f872720dd09160b180e08487169c2f8400d801a1b8a026c42926d2109a006c04d001a091421a866b03530d54085404d8486062c04b818b0352091431884b0801b14cc0068245009a1244085404d864a062c12192db00990036122832508860d54121800c8597023c04b806709110a5e15b81f8851f0ab41a783a684e306fc0d1879721fa1b948dc846284a30d2418b41db877a49220ecc3b90e9906ce3b2825082f31dac1f9417782a61c5416591a302ed0496387860a81bb128410381da816f07640d980b701c24d448a240b783660a3c2a080b7056e0a3c0d98541016e02a40ea81b3051e150405b80a909ea0abc06e80a9024a081c14b40b78a9e05e418d8311002e015c13483ad016e162c3b380b904be0f5c1f68c07061a1a140ce885682f3153c13885df079200ac92c81790ece0acc08183e51dc109c62a782bf04e2162a1b3c53506cd09c613880b885830dec24f427183f2138420f8271082e1284160827684e3097c0df83b307f20fc4138905f0f79153e543854f056e0acc1b480cd057e02e41f68555037e0fe410383491c6e45f49634555882e128406a8207069237fc5848e368a9f2a1c547454183664d442aa81b326a22a3a29ac1d105211306607829087cb035c06c84c0851f06cc14782b9151d0a3e15c855483ab0f940e8828e836706cc15c81d4868312cc0df81a283ab11bc0d982b30e1e07520ecc1d922850afe2ab857f06fd07660e181d90ece068a0ecc1c30346070c0ec82b705664d440e68387082e0fc41fc840f0982097c05b83ad180e30245a182bf06821a143728107243507660b082b7039a0acc20b8c090a262d0c953801315520ae42a08219061a05e46d040bb89de02ea0d2c1d9034a036415a863b06cd114e375857312d902c60588a8e82ab0d7c0aa40b18bba0f9405882af095e07621aac3550a6a114c2a78dd48b731bbc54c45b38bfe4de22ccc7cf237516562ca8351069e0c822cac31b06ae0f322c7c7cf2321162e0158a8e8b0b0f940e3840e8b0312d4015457f816e02cc14745778e0215dc7f444ab9cba40ec25590028af31c3c541457783ae14922b7c8390be1155e05a80b70521)) (q (ReplayFast.packedGroup 6 0x3dcc44d41118bc228e48bd8a4507aa1172007c1b5000e014c00280b70316017400781110dea0cf452286131471044602e81c704ee1bd40a785c7038e483c386844b113a29d43d3835f14fe1c7409f92e101d2388a007c1b5000a033402e800700a6020c04480b70316063419e8111147a003c51c920b063104460da8005038e09dc89e805d000e014c0418089016e062c0c6800f069613b406b85730a063b32084c2c1145d003e2e6800f0b9a051489e80cd00ba027423c81190a7604240e380d709da06941c8871d0646145c8dd4109892a13b435782af1465001e00281b50742001c06681bf03a2032624a84ed0d5e0abc566409b8b9a46fc04cc5e1013a11e40884007831602dc0da80050742014c0418007013a11e408c81fd00ba02d42768e5b1cc2152470e400780a602dc0c6800700b21734007c5390b4a1712003c1bf013606d400283a1081a074405a88f5154e026408481130a362b741af8aeb000e150c388871d1cdd001e1af818b1c3e014c041816100ba0a9c11b800f000e38f204cc1b5031a074400283a1016a2a9c0298083016e062c70985190ae6385c02e80990bc23834064835f046e383c1148e1508fe121c088c1190acd03262f0851522f61c0204dc18d05fa06d400283a10ae6026c05a8e10813701740df818d05fa014c041818b02c204240888113034e147470d8e57013238a40ee81d1154e2b741af82a7046e2bac0078e39000f026c104800680a700140da818d00a6019c049803f007203241d083bd0192014c0338093007206d405b818d0b9a1a94285805d1112037c3a781148193014c0338093016e03242e686a50a164412064c053000a06d40c5832f0696019c0498039007e0b3418d8a3c80a700140da818d040a03240298035065a1b3c1b043bd80b207841de87231e190ef60d387231ca50d861b0839d0742078402cc1bf00b10e860e88276873b3c3c0d38e5486c30cbc80b834b03c20d3613b81c714790d2e54581c7147d0cbe1978723147d0cbe39181c715150cb60da80de8637078472980e921623af217ecf851ca50b3601a81c704ee2a2c0f08f4321620e7206fc0df048a06fc160c1c7149d037e12282cc80a7081400281b5016e062c0c6833d0b9a037c02985390a7a01742d286e50be21b2c160874f05fa09143b28ab313aa28ba17ec74f01923c6c39d8e6b10ee069c8488f3d14710b0619e82c081bf02dc2e68205000a063401f804b0b4a037a166caa703a228ba102c005016e063408c8205040f00fc0258426840b02dc08c818d144602dc2fa8765031602dc0da8005023207f417e82cd0132017419e84f326461c041af928d21ee133410d82070e9e13ac10281c70cb1081e08c81fd00ba081c293822906322a9a17ec5f5067a017417e876506321c3451c8afd08a62c0a18cc1d10e1a291430b8a3e85fb17d43b282d9837e071c3f6814e859b0b3416c901307b2414216cc3f70efe406a166d03f200e0b44819404b8b9a012a160c74f0659090e2f08119065e143206ec70d0e9e037210ec59f0485081e3a78723162d001600280b7040e13f425486c70a89081e05b90b1000a17cc02e910504da1d3c72e80e91d8d045678d81a71cd5001601c80b7036a063419e8005038e06fc06b811500ba081c27e831915161ac42b9832d14fe1bbc1af8a74840f4a0c882874f04da3b1a08ac5f3016d001605b85cf03160634002835f022a140408c9187020a017438e86430e1a414c0788ede822b06d405b85cf0316063408a918700ba1d3c2b98319019d045627e921d097e1d3c391805d00a6033e51f805983a22bf2002c0b70a0202dc5498371007202dc2e781b50316063423685010b4a169c2d485ab0bc217d48b3805d0c8601640418319001e04540218701014a0f2c8b480cf040e00141b086c70995081e2a485471ebd033e76e80f120a1016623685e100ba14042d280390b9e4d6c9b591050d3e1ad40198059019e081c021870102f6001410d840124624142103c53b0b1e086c3a7852704522a8c1d28aa6819f173c2d98599019e10aa102c6fd200506d60a680b6834b2a242578a6a816f02dc1b1835f0b15049619e91c281bb09b482040b781ba02dc0928019213a2a3a06ec2af016e081406e4125816e0dc206ec125034902de1b482b70ede087416080b7036a063415980b924a2081c77a82cd1c4a03a40d380dc859b00e48b9935b019a3a2c27f917485830da415b818d033e0eec9b3834d1df20004042859d0b3616840e79337019615a416680a5074108761b482b7016e06d40c683f5056602e49288207077a0b049b382e9010a087438084e5232a035475242c186d20adc13840b7840a182c15b836905820da424f82b7071a063419e80b70dda0bf424b8085083908160c6820501770fac2c0834b0002429484e805d0b3a166c00c82a7017508161f58a8e836b015c19e820505b20dc41e781b4840b0fb41b4831b00ae06345a18ef9055a16dc7e441b5840a0ab41f584f5214a0f040da85b707b609d2221c4430ce9042e23a810a889b11c4085444988c2042a03dc07b0215111e27b810a888b116c085443588ce042a218c57b0215107e22b810a882f1154085440b88a2042a200c44f02150fde226810a87c3112408543d9888e042a1e2c46b02150ece234810a875f119408542458ce6042a10dc2450435) (ReplayFast.packedGroup 6 0xd2a0a5c6e10e3104fe09f923107b2409209fd06d07c2407208dc045041902c610c80b12149044625b849c821b17ec21e4103811a001207fd15d088503f6004842a81f70c1407d8fd90aa23fca07dc5490985035621887e0817302e47ac816b1bd902e60c0816f1b3d0216281927302221064361816900d70b2c05040618202033a02bc0551f220a243ed4037806e1e4400bc0b900d6097c15b81f901720adc035825f070e035415c82b3006e02f4167806101fe005c07d935105d21c04272805680d70ae415982b7006e02f4167806101f601ac07f8363002e038c1f287b080d7018400b80fb010a02f401b9351056e0ae407e806a81ff0db43b781fb0da213fc962807b07ca363a035c2b9056e00dc9a880b9010a02f407d801700d601840fc86ed076210741eb831481fb02e403583b10bba0ba477c90cd020e02bc07e834f05b60b848d6838c81fb0b3c272406b859e13842ee83bb05d206e438084e519b1018615c808501f60adc18680b901aa005c05e82cf006e4d4415986ed07da17741dd82e903721c0402bc0e31d35005e07d80bd059e02e415b82b900c20c4424c819d07ba015c1b1837b002e4bcc28240578572021407d8061056e0c4405e8499017203541ee825f07620b3c01b93510dda0fb42ee83bb05be0ba477c811b039e0bc413a8701020e14ac39185c302a2015c2cb8eb5057a005c03582f880af03fc1a18d9900ad018605e81ed01f60b3c04280b9006e4d4415b82b9093203540fc85dd05be0ba477c811b219a073c1ac810701861bc4380834f00c20d8c0e5837a80c30bc475a807b00c2371207dc0370bee177477c82b70bee02f401b82b9010a041c07d8321099e07b405c83b1219a02bc95887c10dda2af207dc2b7038606b205ec0fb077202f401b9351056e0acc15c80fd02060f8c161827f06b6079c36886c70b46124c08685f71ed20154128841b252d043609f916a820702e41ef80fb017a021415b82b90206052c1d184d3099e067406a825f076a04343e487cd0ee61e9c0de830f0c75052e2fb8ffd03860e1c06783f9076a0d1c95e4103861a070c19040fd817a00dc86685f681f702f41e681c307e102f60f580b9006e427415b8344810b00dc9a880bd010a0e9c84e80fc810b0ae415b803726a202f41c482ad01720b3c0f683ad01f64ac43e087d701fa0ba4042828f09ca480207ec03726a20d0207dc0af0166433425940bd8736070c0d14037856e02f407d80cd05660ae407e81850ed6040c0a581a5006e155c0ef815b1bf6131412986d2806f06140a581a5020603f415b80bd01f6155c06682b30572140c0ef80971bf600dc3b7414b8206061415b80bd01f6155c06682b30572038c0ef814b1ae1040e0c2876b056e02f407d8557019a040c6bf82b9056e063c0c2876f036a00de15b8036836b0adc15c876b1bea17f42fd8253098a0acc04b850305f506963b582b305720fcc434418f81fa0adc05e80fb0aae03340c2876b1c69061605c82b7017a03ec07e84e10aae17dc0fc801904be12f41d692b10f7a417c20e83e306c6076c0c2415b83be155c35e84ed1c0103f607e82b7017a03ec2ab82b30572038c0ef83ed056e03343b58e0a8297077c0718557019a13b470086cf0a0638141e28e0281fb03f43b5814b0d9e17d20a5c0bd01fa1dac1f980fb056e155c06682451ced040e3b583f300f503f607d884b01c20adc15c801904e203ee05e82b7057203f408180fb01c2070c95c8a9e81f70adc15c80fb25720c42081c2b3057202e4550876b0386051407040fd817a13b415b82b3057203f405c876b21023d742e98107015e4cdc96b814501c205740e180770206043c3738ad30962042e122810a82070acc05c82b7156a1dac0a282b915aa055c0a583e302060e0c56c414b95aa063c56541458ba6069207ec4af017903ee3b5814481b302bc07d933d0f1502f615b82b3057202f40a580e101b2056c07181c3081e2afc5558f5d04be01dc05792d702ba0a5435487c91b121efc35c86390d7a3a4c14980fd1b0608a4958415b817a0adc0a580e1039a13020a5c2b702b60dfc00c83d3075a0ae413481ed017a097c15980d9036a0eec98580e3081e052c24b83630f6106d605e82b702b60dfc00c83d3075a0ae413481ed04be0afc8a892b082b70adc05e876b028a03340bc82b301c6056c16280d90252380435e83fc82b70adc05e876b028a05e406a8129037e17d414886bd0d9e097c354815b1db648c4771415b852a1aa43e6881d09c505162e982df02b502f615980b90ed6051453785d315a2070c05e81a58002056e82581ce828b0acc0df8ad082870fac23181d103ae28fc0a689d8819f050c231814513b2053406741458286075c57e4143856e2b0460782b315a504fe16180551d0a3cb208ac3b7076a0a42088c4fd0ded042e0f0810b0286203205bc82b105e424444591c706f21d22002c0b7000a05e405ac00506d2063405b818b0ed617d4280800f016a17c40ad85a5040e288c133876b0bea1c0408840b5800a02dc3b585f506d217442e68701016a0446367876b062d02d60c58005016e1dac007815a8137143c8254053947202d457d400fa096001e2ce850f1f4207f2002c1b5016e062c0c6800500a6020c0038109001e026c1a581110227071c13b80d7092a13b4373859d0a1e07f43849243085e)))) (q (q (q (ReplayFast.packedGroup 6 0x94c063817b207200fc002810724fa0a5400f80bf8e6640fa02ac055082602fc11e42d385a608949b240c7807e019c91940a7818e033405382cc84c715ac32d825304c50b4616883af06050b4618283f705a24012182c305201d0c46005801301250c3e7e892311f990c367f282d71fc50c161ec902e86070b7c91882d720010bee28d805880d318cc075404b848e012c085800b00d10be628582da81eb382476980f51b150bc639a8733202d09c613881bd03ca073e0f9818d89da026a0c4c6c7017904ae1af818902560634165851101d6073a170c72300b1068617082f107ee0682178cfcf07b23f5a0b4c33902d210fa177d06920420b4482b42e9887a3e840b442e19fb23f8c3bf8fd085bf0b7c80690030802405a16fc2df205a0f8482742df8efe111481c40ad85ba142c0c3804a802f02b400b4047808e005a00ec01d002d08f611e8016840b081400b41db83b6005a141c283002d077e0ef80168133026400b4145828a005a16ed35d002d015e02b8016810b021400b40238046005a0bcc179002d07f60fe80168097012c00b42db9446005a039c073002d05260a48016859b3e4400b421d843a005a0eac1d5002d0136026801683cb079400b41b38366005a165c50d002d0b269068016858b186400b42c188e6005a075c0eb002d046608c8016857f148400b40a38146005a15ec3f3002d0aee2518016829b053400b42b78dce005a159c52d002d0ab62368016854f1a8400b42958dba005a149c545002d0a3e1c08016849f093c00b42898952005a13fd355002d09de9ac801684eb31f400b4271a30e005a137d20b002d09a6798801684cf3ca400b4265a312005a12fc9c7002d094e2f08016848f173400b42438eca005a11fc76b002d08ee2808016846f13f400b42298be2005a10cc5ef002d08462f6801683f717a400b41f98ba6005a0f1c5d1002d06f62e7801683430b447e64183802e16a42d085f1073e16c42d7802b0409060628c805882ff019c61740fb80ba056438e80fa82db123c108410f82da02de08780b682db060c0b641778342005a0b6c10f1b2d04f60049192816f02dc6ce413b827a04ec57b810115e1048e0c3929c823b01b487a41138e1a02e2087c18102fd036e21181c3143602b60a68058808f001c0a9802b0a1900760a9800700561d9406d8179021e148407182bb003a0a040a4802b03ca05e402c8047015a0e8408981d1154d044e276867c815b042452281f91471011e0bc802b03ca0524089401d800e054c0cb8083246a0cdc38b8715047e02b400e811d0592011c16e8330808f1db42f08177021e001c0a991770246011c3ac4123800e00ac96f80e31dc9043e0a987ef000d02be0f0809b87420d32003c0070da202ba003c007001f043c00b400782a6003c00b81452096026c0c881970246001c38b931521e1003e0a9800f002d055680d903f07c241aa057c0af017b17d400b40af82a602f40aa819706c6048c8c380ae82b710d41fb82d11b9105560a98243002d051e7ed817b1f9902f60a980bd0caa050e1b28004817b054c8d28143066e0d8c3d6850f0a1a06440e780bd0eda176c24d4143804a054c38b855f0ab643c400980090d9a0284085819703220d8c0a184b90976151405741438f3a10a40de852e8217042c0a18d33078a315a0a1c435075e317a085c1fb18b502f600b85e10216050c1928017017a1c020a1c0170eca042e00b810f02860d7c0858700828747240a9800e817b02f433d410b8ba2412a05bc16d1b7d005e00b80ae80c301844ef40b1846e407c1148dee815f056c8a24077860610b200cc0190146041c1e08f31015e3ff477680e10386033c0eb8aa715f601dc05b8b030b0e02c41ab85d3048e00ac3b2920b028e4a9c0ae867704de13b429440b780323bb407081d703862bec7fe80cf07823cc405780a3020e075c0e18aa700ee17042e986eb0b0e02c43738aff016e08ea058c4470215006616782191ffa097c129815500320adc98681e30162071c26a845d0285097e84e8253806e4512128c377066508f62e782ee846f08dc20b8449201508de6ed83d91ba108a6916904284131c8c0674207840e40346e584172001081e1038449245a40b2103cdd307b23772102c5eb0ee907fe2fd81bd002643c20fdcd2f076635020fcc3d1146507be2208533066507b64118ccf1b6642e20f5c74f1b51079e0678aa7155e07fc55941df847a076a0eec5b914f9076e2f091e50cae07f20e7c6cd0141073636681a883970fec4f841bd8bfa108424e41b9a0de0ecc82a41ad835a407c82a84051bdd06b60d69015086a37420d6c2d10892379a05ec007017a26e40d6876b04fd001e0d6815306be001c0cb41b583c2407a0d6c0bd03dd048e2cd859d024502f62e98155059e02f48a24123a27e1592061c7f306a64472055c26d08621562045cffd13a1008e27e84190246122405080670116030c01186f701560992093c0e1211a26e205dc4d709b23aca015c0370a0613fc0d681b503ae03840158127017506d68a280b1816200aa0d6c503151d06961e187df0a96151c7a341a39cc235d41e28e62831f063c75e8ec707c23b620c7c18f1d760b5c764418f87b248c475f4185830a394c1f08e5c830b48c416b8e5082d34c8c01040018002073a088c0a70221056e54780a90056427400c405980b2) (ReplayFast.packedGroup 6 0x39d470c8e331cde192c0be82350c4203fa0c2c71d0cc21c641f391a683031c7433087190dc20cc20bdc6cd0421056e0fc82b6828f0794000413d8b06032c1334045808a01241334137826e27940e18aa6826f071c0eb89ca8247048c09b8d410892344209bc3c5245e3432091cc5f18b60b5c628410d8c9e075c0e886c1029a100a085c037137104263868a1c81830e5c17180c081fb10ec21c85fb01f903ae09f904081cb03946ec92311be1039620b83c5208d031e386904081830ddc19d8374817f08fc05e40af804a464c0d440ad815a02bc6ed83f71bcd02be21a8417206d02b682a8def0816410a053c247037a1e1a04fc253048e142c04ec2050451007e6f6906d083e4102002c005003d011e08481d1008d0266094823904da1d3c8164093850601d2025c07523da00ea012c025027a0a72012c0870eb600942858253048e042c2da81ff08521e4c004804a810f1e542128035084e17ec91d81a8810710c4136902c80eb0b4416f403b840e056c103803b1b9a1dfc6ea406584ca1d6c195405ba54a05ec0248198808f06fc553403d8d9a1b3c05e403b840e102c2029002807339243958e4e805b094c10c81190912097c2888564800b00147f783d91fa5001621783e1061d000e12982ad000a000c04680870852109c08680ac803f00ec7ed4005800a000c00f82550059007e001808d010e00e405682b9003d00e612982ac805b094c016808d054e0ba2017c09b00b20b840da402d811a094c28582db030e09ca00fc003011a094c0a6801f00b2400c0f082ad0135007e0a682e0803b02bc02c400584b2000e129854302c2001400f802d00ca00e40f28189057e0b34001866f005e00741888093088a424c16b9229007a0c0c18681931e2e027c2b18232803b02fc337808904a608640f1802d000a3fac0f990dd0c7e007441d402f8006019401c801f000a011c00280f101ee016c017913b0e6e3af202dce4322763aa2023cfcf0e6e4032017c7371ca5000e0328039003e0794016804700ea401480b8003006e0b82001c1892042020c7c08627000a3f4c129821903c6168405e81e5005a150c0b080890132158c0c98f4505e2408c380809d059e03047db82250612000c3d581f1005e09ac0538e548007016c07291dd0416000c14681bb01c63afa060c0050326104410b8e948133405c00280991fa5020e80b80051fa6020c2b180998e5e4092041c0051fa6064c3c482f1204501d603280390505011e0328039003e01d41418047006e0afc0c482cd03ca026c1298005005a079410c81e30132062406080828133026431f90dd1fd50306002878904e10266827818120b1011e04482bf03120b340168005006e02fc00e8feb04a608640f181e51076073a00ec0bd000a094c10c81e30b4207940a99235008e007474a809903e502fe01b82bf03120b340f2818c8133027419f8700803b10cc00e833f0c5204da041c4a51e3e0bec834407580ca00e415f801f03120b3408c81e5005a001400383110126424c0ed9229007a064c03a856303560bbc04184a5006e026a041c09f1fca3ef478c9333034d01d608c82530aca06848f880ea80cb007c016800500c64b04033808300ca001c03a8263031e3d2c81c81bb041101d6337818f007601d416b8f41017e3eca03acf491f7202640dd822d154900ee7e682d71fb100e600f802d000a05840638089007200ec003819300ea03047838f051e1206ac16b8f0a8183150c091866f0182158c0a38fd10e563f520a3c45f1c9203a48588eae8247099c09185631f9a06147ec412382463f340d58fd28247048c0d586cb03a9048e1338fef1fee146c725857880eb0014063803b032600e41338089000e00f4273801f005a094c03a854302c2048c8f28563035609e414a819b0466051c7e281a7844a2934529830b0a3641b20a3c147034e146c735423388be08cc0d3872d1cdd08ce1198a5303c20ab4528419b84ce066c11987371f6a0bf411e901c8337099c812844d073a3edc407830b03350a56169823305ee0b5c78882951dfd0bde78e8f01052b0c2c14a42d39e423c0c1858225052b2a940df8a4c84f3099c14a82791dee3bf416b8efa84f33f140d38278852b38b471782d71c5109e614a82d31f0209e47c142d385ae146c7d1830b15050a567ce8f9f04f308b411ec30b1499061628d803700b1048e3678122828f06fc0674123807600e41338089000e00f400f802d01d6061439b8f131f0e069c1198037021103ae80290391e2a397c28d81a714a60d2454140c78056024a060cfcd1fb23f6c22f8f06813b0bdc3a840998d023d22016c253048e0994285869d0d4a0b6c0918092803f094c00f82650d3a027200fc03f003e190401680ea803f05ec063803f000a01d404c8f891ede007c0038311012609e406080651e4e3d8c05fc1bb045a02fa00fc253018e05ec04c8f891f0e0a5400f87311f15026612980c70812001404c8fd9028e08f414a801f0e623f7a11ec409018e00140a38fd9007e4a0c1d78eab1fae0cd40748e44813305ec063803f047a026400383112506024c0608ec900ca3d2c0dd8fbb044a02fe1848aa4813308f405f817b04a6031c002808309060a5404c8119003e061c0a986570602411478a82d31f7508f639b80bf82f6031c01f9039047a3c4c0c381fd0232120c3d980be847b)) (q (ReplayFast.packedGroup 6 0xac409b402f8bf617fc03e871901a9001601580010476038421880250c6a0abc016804503f209840cf9153035e4b5c0c1915b016e1af41738004805b011402682670ebe05d2014c0011371009e012800100560ac404b4025806e08ec0138029159a2bec240802b000208ec070802700522b3457d864f00f200940fc84e701b216b2014c001047613a2013c001047613ea012c0010215008605080250351003e0158001001e038401081892405003e00781d703860d4456e400f800226e486381770056003c15f86f70051003e00089b9218e003c0158701012a15dc07b8e4c803f07e44dc400f801e00044dc826702ee009c00f800106ee00ac12a802d012a04d438080f501e203a40e4402d85820384014c1c303ae0142013c00105620dda010c001055a038200fc6c70579007626d8eaa802f135c26e8eac800f0f1c95781a8800b000401b82b106dd00060008179000e001400b8afb029a014c276801d0192014200ec00102f20534015801c800b06fc002401d848609bc0668e68800b005c003800102f200140a6802b15121c3405e824324862a4444b889b113a171c3bd87a7151206740c680d7092a137c1ff9312802f001c0008179000a053401580bd0486007451c8b03076e005c342869f0e962aec442888d016642443e186b2802f172c15f81bd0582132c00b84090a0e43f4375857322450076000802b017a090c15f8179000a053438681bd000e06fc921814f112e0a14443801d0d3e0b04265801705b2102428385c30ae6148a00ec001005604640de8179029a0a4408a92b515161064096927f0a6d001e000800f038e00040bc8005029a001c1d491c306a6011a003c00102f200140a6808d000e10bc00e83a5072601640e88859146900760a683a90249003e12182bc800f0004015808d050d000600386cf0001000e36580b08003001400180070002208c11d875b220a1c343a7906d203a48bc6f640058006007a000c003003e009c0078003000e000411d80370e1a026c3a7802104da40e438e900301be050c00e80050e66410c0aa82430d8a1664255812f03ee0332013c0070476000c007803f085216cc06e4021827e03ac80482d7208d003e001800f003f00dc02e400f800600043a7802104da003c821823f008d003e003823b02da000c007801e804301ec1228de8803f1c34072801e801f05042d9871d0f2610541b282210329001e00780bf000602f400381cd00ba02d40a1818b04b61c74014400780064d348828003017a001c050818f00ca194a007c037001e00840138003112a10ec21c934d220a36cc00485fb056a09740ca842b025e1fa2013c00300ba009c06e40298436069420083af018d009e0108283035200fc0078081004e000c2d9842b0e3a047c003818903a5009e0108283035200fc214863d025207ca010c00f00060cac03a82590075003e0948003017a0464121800f0042009c0c982db00c6024c6ae8168804f02f484980670131008601d80a1032e01c4444400f801e3cac02481f3057e02f4003805b23261afc82d400f833200fc93e40078006001c010803d00ea029c263827d259602f43a7826d205a1aec0074021800e0a0c0d4400f8e9e017a006c03b094e06a2003c0030002001c99f843a800f000c000889504de087c05e823f269a441415a828103d6011a001c253055a00340018007033e07e40a381d901520acc0229107013d001e001800d001e109408b8795000e144418b8021047e009c1cc815e804f000c003800d001e1094288800d0006003c08b8795062e08fc3c38035004e026c22385570345009e3688316801f003c3688264801b009c3688003004e08ec0068145006e00ba013c00d0006009c014803b053a35840f28003000e094c08c82cb09de065c98a836b23e100a600180270356024a013c0a1004e01d2006c2470a1614dc001800704a600343168296801b000c1298029054e0032014c2f905ba101c0b6400d85f204bc123850b0a6e1f3c001800704a610f487881230142004c0a8861f04760c4c8b887292399000e0158265029200340018199032e00a42b18033014201249a08020805306a4245804900d1000e0158119017a0224001842f03fa054c366802c804f10bc001400d805606cc1328103001a06448cd80bd025604641298567086e0b2c384814903ca05e4013809b09da378c07980ed1cce44ec76940278a4a010c0e081dd0dda0eac020400d805605240818033001a079415a80cd0352158c0bc809b0aae009a006c1490056099408180330142104c00681e502f2011c0c6854c804f00ac13280330052009c6bc80f91cc500ce0158282804f00cc01c804f0c8e1cac7388d7704861c048cd82cf05e6384c71680270c4208d40fa90fb0885013e0198039005619bc0d48e8104861c048cd82f306d60d7c8f280fe80671cb439b8e6e805300ac0bc816122b2040c0d480a1030e39b46bd8e730e5639fc019871d0312158c2ad84371cf23884027807f23ca0dc471f8105045e00a402a90fe80ff088c12480298c3638c4014807f232e219c221864b03be38fa019c1031af605841838329064e0d7c1b28e211c7e00cc027918d045e38c43dc8029232e01fa0c3d159030e00ac8ac8e63020603e46bc418780561cc40c38e60831f1b1c1494187820603e46bb417d8b12438a07fce411afa) (ReplayFast.packedGroup 6 0x174510810913e2002c50d401180120044009c1b700090046002825300ba058c083919b0386033c2ba8011027605ac1ae80431bd500467a780f91b39003e144800d800600b4006835d0012095412b825302ea1c7c0d480d1009205f2006c5ab0b52166c1b980a307820b940988269001a004405291d705620fa2006c01325ae0aac1f480148013002412a8004801300240fd802f001207ec00b800c8013002400d80170142003c20c80e10172094c1aa400f84a6017408981a904a60b5402e800505621b043a7824c8013006c12985ab0b52169c2cd871d06460c7c00181a9014200e4411801300121064002835d002a003a006c237001a038200ec2b10009006e12b8004802f00f41298017004210646d9801c802f094c125859b002e07ec0d480710f1e456c00d813d1371005e010825302b20ca400b83168043094c2cd85a50a7200d40b64017802e007600181a8802f094c125863d085211dc05e40158b5616a413d400d807605bc0b58dee801715cc1f74005806e0012003c0030179001600089b9008e001c1578004800f009c00381290002025c070800307920f040058021053a012c041808705fe00a402e400b804e001c000809703f2002a002c02703f236dc002400b8012000c01080af00320cac129817a800b00040038097004e000c010829d009600340024007800e000400583770782011c157802703f236da003c00100160dd41bb82c30782011c1578007004e07e40ad90e321ca11f401f878e8017001c0fc800b056e011c1f380010a66005411582310a7e07ba00ac533008e0f9c000820f22da199c0a5400b800e479400a800b03f2011c00180012586019c747838f05521aec164817e802b001c000838b0016019c747400b8002009c070815b00a5001e0ad8051002a001c0268027008e000c00082af003a002c1bb831d002e0a8401881810496055c047933700b500c63a9820e8017011c1578051002a009c0fc800300020f04747800b0062055c01fd15b25a500c616183c10002067c0238003041e0a84018829880170f040cf85b3001604841b3861d019645e408d400b8016006c163401d82b6014400a8007004e067c023800300024b0c14d829f045644ec107803f0b6600741bb82e523ae0bb492582f500ee0304106401d808e000c8b6862b029500560cf8047000600041c58395072e0f9c38d80ef05460a9400b40078012056c01380470006000415792d7003a0054925805106ee0c7410a820f0f52060400b814b0cee001a00ac027008e0abc96b81f9002a00240008860803b009c02382af25ae002400a815b000208ac1c28027000600040d485c90d72492c1bb801c809b000c0e686cd02b60004001863109121f6435d804c80a30004028404d80024b6c1c292c3004e011c02f90b90a7e0abc1f385b306620574374924b06ed009e00180bd00b2009c039803d04a6015415d8047055e000c00086c70d761ad429f8057009a01c40ac844104820f9c128404d808e00040308cd3083207b402640578002000c36386b5012201cc2d380570a9a03c41134027807a0164129805d008e000c2d38055057600040d4809725b60e1414580850fb202f435d805f0a7e45b41bb80a3020e009a030c00119a6070c0f3405f800600041ba80ef002d016e00180e680b3000c162405583f2000c00092c300aa02f436681a9023a01b489d84d080ab000496193030576000c36386c304ea094c035800703520b548fd8419094100c60188d3e80a70564087405186ea03bc07d404d8002025c001837501de05cc0b884b1076636fa023c037000226e4023804d026e013c02881d7139d0146354912b03d2227c1be80c2809f2b342578c0f15f6423455d404d808e071c0e18127039627f2023c6c1021a071432740419b4204da01fc1b110e60ddc219401d863a005e00e8fd7002e3f9a00ec0bb003a3f72017c02f000602b40d6803f0082011c82e84351be5011e1e283af1bcd010605681ad007e06e46f7403b8076000c7aa403f853a4d34004828f254900ee27380bc80734734872403580e2456a017c001236500ae386868b0202059c7d34027804e017403081c7029e040406d402783ae070c06781011605009613489b88033122c01d400585fe06c2001c0370da208740028027000605b4365802b000a009c0588003806a000c0178005004e009411d802b00021b3c09189b903f2060c2da8253087603441588018806b16942ce8034800700bc00280030a621b4413b4003800600fc1238005004e00e201fc013048e00bc00280270056169412981fb0a6e00fc9a680b0807f00040b689b9087204cc28987ce8007091c00280270056000c01c825303f610ec05840398056027411486cb0245000e015850b0876000c0b6402f805e00140138025047600ac0008039007e1b3c157816d024646946d980710aba43c41298605137207e402091530222032c2da80a5072e0aa2020c1f9036243cc1c5838f0ae20aa201fc02b0d6e1aac30a816c8073009c11d8174805f009c11d81750002092c12986d1003e08a2016c377003226e2014c27f22de093a002c029000a094c01c4005847600a40158001004e0094157802d03f2098402e800504d20e2c017822b22b601bc6ca403983f200d63688228805f009c014805d0056000411d80e1008a1d6c2148025005e))) (q (q (ReplayFast.packedGroup 3 0xefc1d2808a8013274c002800304a60174004812909da00cc57d856d05762aec5818c0f076a2b340158023019d0026129805d13a6000c0038009003a038c32785f91da1002638680030afa414c3518593000a000c38682530e3a147c0c291a70db61b841098331027202ac01981f2800f26e41298009000e000c002800b01fa0caa005c255003206a402292a4800f002c363800680170024005800d04a60564194822b00ba00141ae87010562025400783bf0d82071c0848eee801f070c0eb804e801b494c2c8400b8b4e166c006823709961344062800f0012094c02e80050cf2090c00883bf002606a421781c704a6) (ReplayFast.packedGroup 2 0xa7c00582530456034c004800700ba0cdc0e182eb248622743d392e1038e2842005c25304564c0c07180070e3a16cc1f3847b22da10cc94c814b0cb6002c15582030e424b2c012400b84a6001c38e822b01c611ec8b6814b0cb60f9c94c85b326064abc1008040801326e400481d701c20aec129805d0012)) (q (ReplayFast.packedGroup 1 0x141588009001a002c004800704a601744dc81c301c20aec129800f006609b49a6874f1d8d003e1298eb71d6216cc0b28598801b070c360400b81c6) (ReplayFast.packedGroup 0 0x50006000405e8219047e007a002c0370002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27694 : (runProg 6 (evenMask 217) (s27694,get4 s27694 0) p27694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h60 h63 h64 h72 h79 h80 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s27694 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7733,(R u1 Z5 1)⟩,⟨Z933,Z4970,Z933,Z933⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5693,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2509 113),Z6893,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z175,Z3866,Z7844,Z175⟩,⟨(R u88 Z1133 88),Z5129,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1856,Z6084,Z1856,Z1856⟩,⟨(R u113 Z2714 113),(R Z7036 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4227 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1357,(R Z5263 u79 79),Z1357,Z1357⟩,⟨(R u120 Z2070 120),Z6520,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z2995 u124 124),(R Z7220 u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z583 16),Z4546,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1473 29),Z5457,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2254 60),Z6734,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3351,Z7525,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,Z7754,(R u65 Z32 65)⟩,⟨Z988,Z5010,Z988,Z988⟩,⟨Z1755,Z5741,Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z6929,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4050,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1181 88),(R Z5194 u79 79),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1925,Z6180,Z1925,Z1925⟩,⟨Z2785,Z7096,Z2785,Z2785⟩⟩,⟨⟨Z491,Z4280,Z491,Z491⟩,⟨Z1391,(R Z5305 u79 79),Z1391,Z1391⟩,⟨Z2156,(R Z6576 u108 108),Z2156,Z2156⟩,⟨(R (R Z3050 u124 124) u127 127),Z7281,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4615,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),Z5519,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),Z6793,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3462,Z7553,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R Z7780 u108 108),(R u65 Z66 65)⟩,⟨(R u88 Z1022 88),(R Z5067 u79 79),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R Z1817 u103 103),Z5855,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2558 113),Z6969,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z290,(R Z4122 u79 79),Z290,Z290⟩,⟨Z1278,(R Z5215 u79 79),Z1278,Z1278⟩,⟨Z1965,Z6272,Z1965,Z1965⟩,⟨(R u120 Z2878 120),Z7135,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z533,Z4374,Z533,Z533⟩,⟨Z1416,Z5358,Z1416,Z1416⟩,⟨(R Z2188 u108 108),(R Z6630 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7353,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z780 16),Z4911,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1532 93),Z5575,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2334 45),Z6833,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3530,(R Z7612 u108 108),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R Z7811 u64 64),(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),Z5095,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1833,Z6008,Z1833,Z1833⟩,⟨(R u113 Z2612 113),(R Z7009 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4172,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1333,(R Z5238 u79 79),Z1333,Z1333⟩,⟨(R (R u39 Z2001 39) u47 47),Z6412,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u113 Z2934 113),(R (R Z7157 u64 64) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z565,Z4491,Z565,Z565⟩,⟨Z1444,Z5397,Z1444,Z1444⟩,⟨Z2233,Z6684,Z2233,Z2233⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7490,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4939,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5632,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2409 109),Z6858,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3589,Z7703,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7739,(R u65 Z19 65)⟩,⟨Z944,Z4977,Z944,Z944⟩,⟨Z1712,Z5710,Z1712,Z1712⟩,⟨(R u113 Z2513 113),Z6898,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z182,Z3875,Z182,Z182⟩,⟨Z1140,Z5139,Z1140,Z1140⟩,⟨(R Z1865 u108 108),(R Z6100 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2754,Z7066,Z2754,Z2754⟩⟩,⟨⟨Z466,(R Z4234 u79 79),Z466,Z466⟩,⟨Z1368,(R Z5271 u79 79),Z1368,Z1368⟩,⟨(R u45 Z2090 45),Z6536,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2999,(R Z7241 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z594,Z4556,Z594,Z594⟩,⟨(R (R u29 Z1483 29) u61 61),Z5464,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u60 Z2259 60),Z6744,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3359,Z7533,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,Z7761,(R u1 Z38 1)⟩,⟨Z993,Z5036,Z993,Z993⟩,⟨Z1761,Z5768,Z1761,Z1761⟩,⟨(R u49 Z2530 49),Z6949,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4056 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1200,(R Z5198 u79 79),Z1200,Z1200⟩,⟨Z1940,Z6204,Z1940,Z1940⟩,⟨(R u63 (R u39 Z2807 39) 63),Z7118,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z498,Z4296,Z498,Z498⟩,⟨Z1396,Z5322,Z1396,Z1396⟩,⟨Z2160,Z6592,Z2160,Z2160⟩,⟨(R u60 Z3056 60),Z7312,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u16 Z683 16),Z4656,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u29 Z1503 29),Z5530,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2320 109),(R Z6799 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3467,Z7564,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R Z7786 u64 64),(R u65 Z70 65)⟩,⟨(R u88 Z1026 88),Z5074,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1821,Z5968,Z1821,Z1821⟩,⟨(R u49 Z2578 49),(R Z6985 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z295 u72 72),Z4131,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1292 93),(R Z5222 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,(R Z6292 u64 64),Z1969,Z1969⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7139,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z537,Z4404,Z537,Z537⟩,⟨(R u60 Z1422 60),Z5367,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2198,(R Z6644 u108 108),Z2198,Z2198⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7363 u108 108),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4919,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1536 93),Z5593,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2338 45),Z6839,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3538,Z7625,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3800,(R Z7818 u108 108),(R u65 Z125 65)⟩,⟨Z1091,Z5103,Z1091,Z1091⟩,⟨Z1837,Z6024,Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R Z7015 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R Z4195 u79 79),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1343,(R Z5245 u79 79),Z1343,Z1343⟩,⟨(R u39 Z2031 39),Z6428,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u60 Z2949 60),(R Z7162 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z569,Z4514,Z569,Z569⟩,⟨Z1451,Z5422,Z1451,Z1451⟩,⟨(R Z2238 u108 108),(R Z6700 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3306,Z7495,Z3306,Z3306⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4943,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5641,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2469,(R Z6863 u108 108),Z2469,Z2469⟩,⟨Z3595,Z7709,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,Z7743,(R u65 Z23 65)⟩,⟨Z962,Z4991,Z962,Z962⟩,⟨Z1734,Z5718,Z1734,Z1734⟩,⟨(R u113 Z2517 113),Z6907,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3879,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1167,Z5146,Z1167,Z1167⟩,⟨(R Z1869 u108 108),Z6136,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2763 120),Z7086,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z477,(R Z4247 u79 79),Z477,Z477⟩,⟨Z1377,(R Z5279 u79 79),Z1377,Z1377⟩,⟨(R u109 Z2121 109),Z6546,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3009 60),Z7255,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4571,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),Z5489,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2298 45),Z6748,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3413,Z7540,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3712,Z7771,(R u1 Z42 1)⟩,⟨Z1003,(R Z5058 u79 79),Z1003,Z1003⟩,⟨(R u39 Z1770 39),Z5777,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2550 113),Z6956,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z257,Z4079,Z257,Z257⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z5203 u79 79),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1947,Z6220,Z1947,Z1947⟩,⟨(R u120 Z2869 120),Z7122,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z502,Z4331,Z502,Z502⟩,⟨Z1407,Z5342,Z1407,Z1407⟩,⟨Z2172,(R Z6604 u108 108),Z2172,Z2172⟩,⟨(R u60 Z3066 60),Z7323,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4675,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1507 29),Z5536,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),Z6807,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3495,(R Z7587 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,(R Z7800 u108 108),(R u1 Z91 1)⟩,⟨Z1030,Z5079,Z1030,Z1030⟩,⟨Z1825,Z5990,Z1825,Z1825⟩,⟨(R u49 Z2588 49),Z6992,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z299 u72 72),Z4147,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1309,(R Z5226 u79 79),Z1309,Z1309⟩,⟨Z1974,Z6370,Z1974,Z1974⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7148,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z547,Z4442,Z547,Z547⟩,⟨(R u60 Z1429 60),Z5375,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2209,Z6660,Z2209,Z2209⟩,⟨Z3197,Z7371,Z3197,Z3197⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z4924 u79 79),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1555 29),Z5601,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),(R Z6847 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3559,(R Z7690 u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R Z7825 u108 108),(R u65 Z129 65)⟩,⟨(R Z1116 u24 24),Z5109,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1841,Z6052,Z1841,Z1841⟩,⟨(R u60 Z2642 60),(R (R Z7021 u64 64) u108 108),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z4203 u79 79),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1347,(R Z5251 u79 79),Z1347,Z1347⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6444,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2965,(R Z7171 u64 64),Z2965,Z2965⟩⟩,⟨⟨Z573,Z4519,Z573,Z573⟩,⟨(R Z1461 u124 124),Z5438,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2244,Z6713,Z2244,Z2244⟩,⟨Z3318,Z7514,Z3318,Z3318⟩⟩,⟨⟨Z905,Z4955,Z905,Z905⟩,⟨(R u88 Z1641 88),Z5656,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6872,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3615,(R Z7715 u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3674,(R Z7750 u108 108),(R u65 Z27 65)⟩,⟨Z983,Z5003,Z983,Z983⟩,⟨Z1749,Z5732,Z1749,Z1749⟩,⟨Z2522,Z6915,Z2522,Z2522⟩⟩,⟨⟨(R Z193 u72 72),Z3883,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u88 Z1175 88),Z5176,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z1906 109),Z6154,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2773 120),Z7091,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z485,Z4258,Z485,Z485⟩,⟨Z1383,(R Z5293 u79 79),Z1383,Z1383⟩,⟨Z2150,Z6560,Z2150,Z2150⟩,⟨(R (R Z3046 u124 124) u127 127),Z7266,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4595,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),Z5509,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6770,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3427,Z7544,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R Z7776 u108 108),(R u65 Z62 65)⟩,⟨(R u88 Z1016 88),(R Z5062 u79 79),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R Z1812 u103 103),Z5800,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2554 113),Z6961,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z267,Z4099,Z267,Z267⟩,⟨(R u120 (R u88 Z1245 88) 120),(R Z5210 u79 79),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨Z1956,Z6244,Z1956,Z1956⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z7127 u64 64),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z512,Z4351,Z512,Z512⟩,⟨Z1411,Z5352,Z1411,Z1411⟩,⟨(R Z2184 u108 108),Z6616,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7346 u108 108),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z722,(R Z4904 u79 79),Z722,Z722⟩,⟨(R u93 Z1527 93),Z5554,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z6812,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3505,(R Z7598 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,Z7805,(R u1 Z101 1)⟩,⟨(R u88 Z1034 88),Z5090,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1829,Z6000,Z1829,Z1829⟩,⟨(R u113 Z2602 113),(R Z7000 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4163,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1327,(R Z5233 u79 79),Z1327,Z1327⟩,⟨(R u39 Z1984 39),Z6389,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2908 49),(R Z7152 u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z561 u79 79),Z4451,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1434,Z5383,Z1434,Z1434⟩,⟨(R Z2214 u47 47),Z6676,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3209,(R Z7381 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4930 u79 79),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1565 29),Z5610,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2362 109),Z6854,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3569,(R Z7698 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3860,Z7835,(R u8 Z159 8)⟩,⟨(R u88 Z1122 88),Z5120,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1848,Z6072,Z1848,Z1848⟩,⟨(R u120 Z2673 120),Z7028,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4211 u79 79),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1353,(R Z5258 u79 79),Z1353,Z1353⟩,⟨(R u8 Z2045 8),Z6504,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2990,Z7207,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z578 16),Z4531,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1468 29),Z5449,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2250 60),Z6725,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3333,Z7520,Z3333,Z3333⟩⟩,⟨⟨Z923,Z4961,Z923,Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5666,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6883 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3633,(R Z7722 u64 64),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R Z7734 u108 108),(R u1 Z9 1)⟩,⟨Z934,Z4972,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5696,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6894 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z176,Z3868,Z7846,Z176⟩,⟨(R u88 Z1134 88),Z5131,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1857,Z6088,Z1857,Z1857⟩,⟨Z2731,Z7039,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),(R Z4228 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1358,(R Z5266 u79 79),Z1358,Z1358⟩,⟨(R u120 Z2073 120),Z6524,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R Z2996 u124 124),Z7221,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z584 16),Z4547,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1474 29),Z5458,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2255,Z6735,Z2255,Z2255⟩,⟨Z3352,Z7529,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,Z7756,(R u65 Z34 65)⟩,⟨Z989,Z5012,Z989,Z989⟩,⟨Z1756,Z5745,Z1756,Z1756⟩,⟨(R u49 Z2527 49),Z6930,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4052,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1182 88),(R Z5195 u79 79),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1930,Z6184,Z1930,Z1930⟩,⟨Z2787,Z7101,Z2787,Z2787⟩⟩,⟨⟨Z492,Z4288,Z492,Z492⟩,⟨Z1393,Z5314,Z1393,Z1393⟩,⟨Z2157,Z6580,Z2157,Z2157⟩,⟨(R Z3051 u127 127),Z7285,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4650,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,Z5523,Z1500,Z1500⟩,⟨(R u109 Z2317 109),Z6795,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3463,Z7555,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R (R Z7781 u64 64) u108 108),(R u65 Z67 65)⟩,⟨Z1023,(R Z5068 u79 79),Z1023,Z1023⟩,⟨Z1818,Z5956,Z1818,Z1818⟩,⟨Z2575,Z6982,Z2575,Z2575⟩⟩,⟨⟨Z291,(R Z4123 u79 79),Z291,Z291⟩,⟨(R u93 Z1281 93),(R Z5216 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1966,Z6280,Z1966,Z1966⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z7136 u64 64),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z534,Z4387,Z534,Z534⟩,⟨(R u60 Z1417 60),Z5363,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2189,(R Z6632 u108 108),Z2189,Z2189⟩,⟨Z3158,(R Z7355 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4912,(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1533 93),Z5579,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),Z6835,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3531,(R Z7616 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,(R Z7814 u64 64),(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),Z5096,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z6012,Z1834,Z1834⟩,⟨(R u113 Z2613 113),Z7010,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4182,(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1335,(R Z5240 u79 79),Z1335,Z1335⟩,⟨(R (R u39 Z2002 39) u47 47),Z6416,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2942,Z7159,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z566 16),Z4492,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1445,Z5398,Z1445,Z1445⟩,⟨Z2235,(R Z6688 u64 64),Z2235,Z2235⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7492,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4940,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),Z5633,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,Z6860,Z2435,Z2435⟩,⟨Z3591,(R Z7705 u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3652,(R Z7740 u64 64),(R u65 Z20 65)⟩,⟨Z957,Z4980,Z957,Z957⟩,⟨Z1723,Z5711,Z1723,Z1723⟩,⟨(R u113 Z2514 113),(R Z6900 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z183,Z3876,Z183,Z183⟩,⟨Z1146,Z5141,Z1146,Z1146⟩,⟨(R Z1866 u108 108),Z6120,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2755 u56 56),Z7082,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z471,(R Z4235 u79 79),Z471,Z471⟩,⟨Z1369,(R Z5272 u79 79),Z1369,Z1369⟩,⟨(R u109 Z2110 109),Z6540,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3002 60),Z7242,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z599,Z4563,Z599,Z599⟩,⟨(R u93 Z1484 93),Z5468,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2261 60),Z6745,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3392,Z7536,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R Z7767 u64 64),(R u1 Z39 1)⟩,⟨Z997,Z5042,Z997,Z997⟩,⟨Z1762,Z5769,Z1762,Z1762⟩,⟨(R u49 Z2531 49),Z6951,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4066,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1228 88),(R Z5199 u79 79),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1943,(R Z6208 u108 108),Z1943,Z1943⟩,⟨(R u120 Z2820 120),Z7119,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z499,Z4308,Z499,Z499⟩,⟨Z1401,Z5335,Z1401,Z1401⟩,⟨Z2161,Z6596,Z2161,Z2161⟩,⟨(R u60 Z3060 60),(R Z7313 u108 108),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u16 Z684 16),Z4666,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u29 Z1504 29),Z5532,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),Z6800,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3488,(R Z7565 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,Z7789,(R u65 Z71 65)⟩,⟨(R u88 Z1027 88),Z5075,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1822,Z5976,Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z6986,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z296 u72 72),Z4134,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1293 93),(R Z5223 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1971,Z6352,Z1971,Z1971⟩,⟨(R u120 Z2883 120),Z7143,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z541,Z4415,Z541,Z541⟩,⟨(R u60 Z1423 60),Z5368,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2199,(R Z6648 u108 108),Z2199,Z2199⟩,⟨(R (R Z3182 u61 61) u64 64),Z7364,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4921 u79 79),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1552,Z5596,Z1552,Z1552⟩,⟨(R u45 Z2339 45),Z6840,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3540,(R Z7632 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3810,(R Z7820 u108 108),(R u65 Z126 65)⟩,⟨Z1095,Z5104,Z1095,Z1095⟩,⟨Z1838,(R Z6028 u64 64),Z1838,Z1838⟩,⟨(R u113 Z2617 113),(R Z7016 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4196 u79 79),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1344,(R Z5247 u79 79),Z1344,Z1344⟩,⟨(R u39 Z2032 39),Z6432,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u60 Z2958 60),Z7165,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 Z570 16),Z4515,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1453,Z5426,Z1453,Z1453⟩,⟨(R Z2239 u108 108),Z6704,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u120 Z3310 120),Z7498,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z883,Z4947,Z883,Z883⟩,⟨Z1606,Z5645,Z1606,Z1606⟩,⟨Z2475,(R Z6866 u108 108),Z2475,Z2475⟩,⟨Z3596,Z7710,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3658,Z7745,(R u65 Z24 65)⟩,⟨Z967,Z4996,Z967,Z967⟩,⟨Z1735,Z5719,Z1735,Z1735⟩,⟨(R u113 Z2518 113),(R Z6910 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3880,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1169 u24 24),Z5152,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1870 u108 108),Z6140,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2764 120),Z7087,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z478,(R Z4248 u79 79),Z478,Z478⟩,⟨Z1380,(R Z5280 u79 79),Z1380,Z1380⟩,⟨(R u109 Z2122 109),Z6548,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 Z3018 63),(R Z7258 u108 108),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4583,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),Z5494,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),(R Z6757 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3417,Z7541,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,Z7773,(R u1 Z43 1)⟩,⟨Z1004,(R Z5059 u79 79),Z1004,Z1004⟩,⟨Z1789,Z5781,Z1789,Z1789⟩,⟨(R u113 Z2551 113),Z6957,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4083,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R Z5206 u79 79),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1948,Z6224,Z1948,Z1948⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7124,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z504,Z4332,Z504,Z504⟩,⟨Z1408,Z5343,Z1408,Z1408⟩,⟨Z2180,Z6606,Z2180,Z2180⟩,⟨(R u60 Z3067 60),(R Z7325 u108 108),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z719 u80 80),Z4687,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1508 29),Z5537,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z6809,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3498,Z7588,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R Z7801 u108 108),(R u1 Z92 1)⟩,⟨Z1031,Z5081,Z1031,Z1031⟩,⟨Z1826,Z5992,Z1826,Z1826⟩,⟨(R u49 Z2589 49),(R Z6994 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z300,Z4151,Z300,Z300⟩,⟨Z1321,(R Z5228 u79 79),Z1321,Z1321⟩,⟨Z1975,Z6372,Z1975,Z1975⟩,⟨(R u120 Z2887 120),Z7149,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z548,Z4444,Z548,Z548⟩,⟨(R u60 Z1431 60),Z5376,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2210 u47 47),Z6664,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3206,Z7375,Z3206,Z3206⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R Z4926 u79 79),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1556 29),Z5602,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2359 109),Z6848,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3563,Z7691,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R Z7830 u108 108),(R u65 Z130 65)⟩,⟨(R Z1118 u24 24),Z5110,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1842,Z6060,Z1842,Z1842⟩,⟨(R u60 Z2648 60),Z7024,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z4207 u79 79),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1348,(R Z5252 u79 79),Z1348,Z1348⟩,⟨(R u39 (R u8 Z2039 8) 39),(R Z6448 u64 64),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨Z2978,(R Z7181 u108 108),Z2978,Z2978⟩⟩,⟨⟨Z574,Z4526,Z574,Z574⟩,⟨(R Z1462 u124 124),Z5441,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u60 Z2245 60),Z6720,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3323,(R Z7515 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z906,Z4956,Z906,Z906⟩,⟨(R u88 Z1647 88),Z5657,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R Z2485 u80 80),(R Z6873 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3619,(R Z7716 u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R Z7751 u108 108),(R u65 Z28 65)⟩,⟨Z984,Z5005,Z984,Z984⟩,⟨Z1750,Z5733,Z1750,Z1750⟩,⟨(R u49 Z2523 49),Z6922,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z194,Z3884,Z194,Z194⟩,⟨(R u88 Z1177 88),Z5181,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 Z1917 109),Z6156,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2774 120),Z7092,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z486,Z4268,Z486,Z486⟩,⟨Z1386,(R Z5296 u79 79),Z1386,Z1386⟩,⟨Z2151,Z6564,Z2151,Z2151⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7272 u108 108),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4599,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1495 93),Z5510,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z6771,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3452,(R Z7545 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R Z7777 u108 108),(R u65 Z63 65)⟩,⟨Z1017,(R Z5063 u79 79),Z1017,Z1017⟩,⟨(R Z1813 u103 103),Z5805,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2555 113),Z6963,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z281,Z4103,Z281,Z281⟩,⟨(R u88 (R Z1248 u72 72) 88),(R Z5211 u79 79),(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨Z1957,Z6252,Z1957,Z1957⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7128,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z519,Z4352,Z519,Z519⟩,⟨Z1412,Z5353,Z1412,Z1412⟩,⟨(R Z2185 u108 108),Z6620,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7347,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z729 16),Z4906,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1529 93),Z5567,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),(R Z6817 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3506,Z7599,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3767,Z7806,(R u1 Z102 1)⟩,⟨Z1035,Z5091,Z1035,Z1035⟩,⟨Z1830,(R Z6002 u108 108),Z1830,Z1830⟩,⟨(R u113 Z2603 113),Z7001,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4167,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1328,(R Z5235 u79 79),Z1328,Z1328⟩,⟨(R u39 Z1987 39),Z6392,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2921 113),(R Z7154 u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z562,Z4452,Z562,Z562⟩,⟨Z1440,Z5384,Z1440,Z1440⟩,⟨Z2229,Z6680,Z2229,Z2229⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7386,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4931 u79 79),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5612,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2363 109),(R Z6855 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3570,Z7699,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3861,Z7840,(R u8 Z160 8)⟩,⟨(R u88 Z1124 88),Z5122,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1850,(R Z6074 u108 108),Z1850,Z1850⟩,⟨(R Z2678 u124 124),Z7029,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R Z4212 u79 79),(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1354,(R Z5259 u79 79),Z1354,Z1354⟩,⟨(R u8 Z2048 8),(R Z6508 u108 108),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2991,(R Z7208 u108 108),Z2991,Z2991⟩⟩,⟨⟨Z579,Z4534,Z579,Z579⟩,⟨(R u29 Z1469 29),Z5452,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2251,Z6728,Z2251,Z2251⟩,⟨Z3335,(R Z7521 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z930,Z4964,Z930,Z930⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5670,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2506 113),Z6887,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3635,Z7725,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3647,Z7735,(R u1 Z11 1)⟩,⟨Z936,Z4973,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5700,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),Z6895,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z177,Z3873,(R Z7848 u64 64),Z177⟩,⟨(R u88 Z1135 88),Z5133,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1860,Z6092,Z1860,Z1860⟩,⟨Z2734,Z7054,Z2734,Z2734⟩⟩,⟨⟨Z455,(R Z4230 u79 79),Z455,Z455⟩,⟨Z1359,(R Z5268 u79 79),Z1359,Z1359⟩,⟨(R (R Z2078 u72 72) u103 103),Z6528,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2997,Z7238,Z2997,Z2997⟩⟩,⟨⟨Z585,Z4553,Z585,Z585⟩,⟨(R u29 Z1475 29),Z5459,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 Z2256 60),Z6737,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3355,Z7531,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z35,Z3684,Z7757,Z35⟩,⟨Z991,Z5023,Z991,Z991⟩,⟨Z1759,Z5756,Z1759,Z1759⟩,⟨(R u49 Z2528 49),Z6946,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4054 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1183 88),(R Z5196 u79 79),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1936,Z6192,Z1936,Z1936⟩,⟨(R u63 (R u39 Z2801 39) 63),Z7104,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z496,Z4291,Z496,Z496⟩,⟨Z1394,Z5317,Z1394,Z1394⟩,⟨Z2158,Z6584,Z2158,Z2158⟩,⟨(R u60 Z3054 60),Z7309,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z671,Z4651,Z671,Z671⟩,⟨(R u29 Z1501 29),Z5525,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z6797,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3464,(R Z7556 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,Z7784,(R u65 Z68 65)⟩,⟨Z1024,(R Z5071 u79 79),Z1024,Z1024⟩,⟨Z1819,Z5960,Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z6983,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z293,(R Z4124 u79 79),Z293,Z293⟩,⟨(R u93 Z1286 93),(R Z5217 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,Z6284,Z1967,Z1967⟩,⟨(R u120 Z2880 120),Z7137,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z535,Z4402,Z535,Z535⟩,⟨(R u60 Z1420 60),Z5364,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2193,(R Z6636 u108 108),Z2193,Z2193⟩,⟨(R (R Z3179 u61 61) u64 64),Z7356,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z783 16),Z4915,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1534 93),Z5587,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),Z6836,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3534,Z7621,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,Z7815,(R u65 Z117 65)⟩,⟨(R u93 Z1082 93),Z5097,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1835,Z6016,Z1835,Z1835⟩,⟨(R u113 Z2614 113),Z7011,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4183,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1336,(R Z5241 u79 79),Z1336,Z1336⟩,⟨(R (R u39 Z2003 39) u47 47),Z6420,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2946,Z7160,Z2946,Z2946⟩⟩,⟨⟨Z567,Z4495,Z567,Z567⟩,⟨Z1447,Z5403,Z1447,Z1447⟩,⟨(R Z2236 u108 108),Z6692,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u120 Z3304 120),Z7493,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4941,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1581 93),Z5636,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u16 Z2453 16),Z6861,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3593,Z7706,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3653,(R Z7741 u108 108),(R u65 Z21 65)⟩,⟨Z959,Z4982,Z959,Z959⟩,⟨Z1730,Z5712,Z1730,Z1730⟩,⟨(R u113 Z2515 113),Z6903,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z187,Z3877,Z187,Z187⟩,⟨Z1148,Z5142,Z1148,Z1148⟩,⟨Z1867,Z6128,Z1867,Z1867⟩,⟨(R Z2757 u56 56),Z7084,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z472,(R Z4236 u79 79),Z472,Z472⟩,⟨Z1374,(R Z5275 u79 79),Z1374,Z1374⟩,⟨(R u109 Z2115 109),(R Z6542 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7250 u108 108),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z605,Z4566,Z605,Z605⟩,⟨(R u93 Z1485 93),Z5474,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2262 60),Z6746,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3395,Z7537,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R Z7769 u108 108),(R u1 Z40 1)⟩,⟨Z998,Z5049,Z998,Z998⟩,⟨Z1763,Z5772,Z1763,Z1763⟩,⟨(R u49 Z2532 49),(R Z6952 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z244,Z4067,Z244,Z244⟩,⟨(R u88 Z1229 88),(R Z5201 u79 79),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1945,Z6212,Z1945,Z1945⟩,⟨(R (R Z2839 u103 103) u127 127),Z7120,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z500,Z4314,Z500,Z500⟩,⟨Z1404,Z5340,Z1404,Z1404⟩,⟨Z2162,(R Z6600 u64 64),Z2162,Z2162⟩,⟨(R u60 Z3061 60),Z7314,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z696,Z4667,Z696,Z696⟩,⟨(R u29 Z1505 29),Z5533,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),Z6804,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3489,Z7580,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,Z7794,(R u1 Z89 1)⟩,⟨(R u88 Z1028 88),Z5076,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1823,Z5980,Z1823,Z1823⟩,⟨(R u49 Z2586 49),Z6989,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z297 u72 72),Z4138,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1304,(R Z5224 u79 79),Z1304,Z1304⟩,⟨Z1972,Z6360,Z1972,Z1972⟩,⟨(R u120 (R u88 Z2884 88) 120),(R Z7145 u108 108),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z542,Z4424,Z542,Z542⟩,⟨(R u60 Z1426 60),Z5371,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2204,(R (R Z6652 u64 64) u108 108),Z2204,Z2204⟩,⟨(R Z3183 u61 61),Z7367,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),(R Z4922 u79 79),(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨Z1553,Z5598,Z1553,Z1553⟩,⟨(R u109 Z2356 109),(R Z6841 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3542,Z7688,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R Z7821 u108 108),(R u65 Z127 65)⟩,⟨Z1101,Z5105,Z1101,Z1101⟩,⟨Z1839,Z6032,Z1839,Z1839⟩,⟨Z2626,(R Z7019 u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z4198 u79 79),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1345,(R Z5248 u79 79),Z1345,Z1345⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6436,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u60 Z2959 60),(R Z7169 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z571 16),Z4516,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1456,Z5432,Z1456,Z1456⟩,⟨(R Z2240 u108 108),(R Z6708 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7500 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z894,Z4952,Z894,Z894⟩,⟨(R (R Z1628 u24 24) u64 64),Z5653,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R Z2482 u108 108),(R Z6867 u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3613,(R Z7711 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,(R Z7747 u64 64),(R u65 Z25 65)⟩,⟨Z979,Z4997,Z979,Z979⟩,⟨Z1736,Z5720,Z1736,Z1736⟩,⟨(R u113 Z2519 113),Z6911,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z191,Z3881,Z191,Z191⟩,⟨(R Z1172 u24 24),Z5159,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6148,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2771 120),(R Z7088 u108 108),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z481,Z4254,Z481,Z481⟩,⟨Z1381,(R Z5283 u79 79),Z1381,Z1381⟩,⟨Z2136,Z6552,Z2136,Z2136⟩,⟨Z3041,Z7259,Z3041,Z3041⟩⟩,⟨⟨(R Z615 u108 108),Z4584,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1490 93),Z5497,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2306 45),Z6766,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3418,Z7542,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,Z7774,(R u1 Z44 1)⟩,⟨Z1005,(R Z5060 u79 79),Z1005,Z1005⟩,⟨Z1799,Z5796,Z1799,Z1799⟩,⟨(R u113 Z2552 113),(R Z6958 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z262 8),Z4087,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R Z5208 u79 79),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1950,Z6228,Z1950,Z1950⟩,⟨(R u120 Z2871 120),Z7125,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z509,Z4347,Z509,Z509⟩,⟨Z1409,Z5345,Z1409,Z1409⟩,⟨Z2182,Z6608,Z2182,Z2182⟩,⟨(R u60 Z3068 60),Z7344,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z720 u80 80),Z4703,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1509 29),Z5540,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),Z6810,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3500,(R Z7590 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R (R Z7802 u64 64) u108 108),(R u1 Z99 1)⟩,⟨(R u88 Z1032 88),Z5083,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1827,Z5996,Z1827,Z1827⟩,⟨(R u49 Z2590 49),Z6995,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u8 Z308 8),Z4152,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1322,(R Z5229 u79 79),Z1322,Z1322⟩,⟨Z1976,(R Z6376 u108 108),Z1976,Z1976⟩,⟨Z2893,Z7150,Z2893,Z2893⟩⟩,⟨⟨Z554,Z4447,Z554,Z554⟩,⟨(R u60 Z1432 60),Z5377,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2211 u47 47),Z6668,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3207,(R Z7376 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u16 Z793 16),(R Z4927 u79 79),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5603,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2360 109),(R Z6849 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3564,Z7695,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z141,Z3854,(R (R Z7831 u64 64) u108 108),Z141⟩,⟨(R Z1119 u24 24),Z5116,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1844,Z6064,Z1844,Z1844⟩,⟨(R Z2651 u56 56),Z7025,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4209 u79 79),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1349,(R Z5253 u79 79),Z1349,Z1349⟩,⟨Z2041,Z6496,Z2041,Z2041⟩,⟨Z2979,Z7202,Z2979,Z2979⟩⟩,⟨⟨Z575,Z4527,Z575,Z575⟩,⟨(R Z1464 u124 124),Z5445,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2246,Z6723,Z2246,Z2246⟩,⟨Z3325,Z7516,Z3325,Z3325⟩⟩,⟨⟨Z907,Z4957,Z907,Z907⟩,⟨(R u88 Z1650 88),Z5658,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6876,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3620,Z7720,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3677,(R Z7752 u108 108),(R u65 Z29 65)⟩,⟨Z985,Z5006,Z985,Z985⟩,⟨Z1751,Z5736,Z1751,Z1751⟩,⟨(R u49 Z2524 49),Z6924,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3885,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1179 88),Z5185,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1920 u103 103),Z6160,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2775 120),Z7093,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z488,Z4274,Z488,Z488⟩,⟨Z1388,(R Z5298 u79 79),Z1388,Z1388⟩,⟨Z2152,(R Z6568 u64 64),Z2152,Z2152⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7276 u108 108),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4603,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1497 93),Z5514,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),(R Z6772 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3456,(R Z7546 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3726,(R Z7778 u108 108),(R u65 Z64 65)⟩,⟨(R u88 Z1020 88),(R Z5064 u79 79),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R Z1814 u103 103),Z5841,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2556 113),(R Z6964 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z282,Z4104,Z282,Z282⟩,⟨Z1254,(R Z5212 u79 79),Z1254,Z1254⟩,⟨Z1962,Z6260,Z1962,Z1962⟩,⟨(R u120 (R u88 Z2876 88) 120),(R Z7130 u108 108),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z522,Z4363,Z522,Z522⟩,⟨Z1413,Z5354,Z1413,Z1413⟩,⟨(R Z2186 u108 108),Z6624,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7350,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z750 u47 47),Z4907,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1530 93),Z5570,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),Z6831,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3527,Z7606,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3769,(R Z7807 u64 64),(R u1 Z103 1)⟩,⟨Z1039,Z5092,Z1039,Z1039⟩,⟨Z1831,(R Z6004 u108 108),Z1831,Z1831⟩,⟨(R u113 Z2604 113),(R Z7002 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4170,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1329,(R Z5236 u79 79),Z1329,Z1329⟩,⟨(R u39 Z1996 39),(R Z6400 u64 64),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2928 113),(R Z7155 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z563 u79 79),Z4462,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1441,Z5385,Z1441,Z1441⟩,⟨Z2230,Z6681,Z2230,Z2230⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7390,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4932 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),Z5615,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2364 109),(R Z6856 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3575,Z7701,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z161,Z3863,(R Z7841 u64 64),Z161⟩,⟨Z1131,Z5125,Z1131,Z1131⟩,⟨Z1851,(R Z6076 u108 108),Z1851,Z1851⟩,⟨(R u49 Z2682 49),(R Z7030 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4215 u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1355,(R Z5261 u79 79),Z1355,Z1355⟩,⟨Z2067,Z6512,Z2067,Z2067⟩,⟨(R Z2993 u124 124),Z7209,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z580,Z4535,Z580,Z580⟩,⟨(R u29 Z1470 29),Z5454,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u60 Z2252 60),Z6729,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3337,Z7523,Z3337,Z3337⟩⟩,⟨⟨Z931,Z4968,Z931,Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5675,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2507 113),Z6888,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3637,Z7730,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7738,(R u1 Z18 1)⟩,⟨Z941,Z4974,Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5708,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),Z6897,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z181,Z3874,(R Z7852 u64 64),Z181⟩,⟨Z1138,Z5138,Z1138,Z1138⟩,⟨Z1863,Z6096,Z1863,Z1863⟩,⟨Z2743,Z7060,Z2743,Z2743⟩⟩,⟨⟨Z459,(R Z4231 u79 79),Z459,Z459⟩,⟨Z1360,(R Z5270 u79 79),Z1360,Z1360⟩,⟨(R u45 Z2084 45),(R Z6532 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2998 u124 124),Z7239,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z593,Z4555,Z593,Z593⟩,⟨(R u29 Z1477 29),Z5462,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2258 60),Z6742,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3357,(R Z7532 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3686,(R Z7758 u64 64),(R u1 Z37 1)⟩,⟨Z992,Z5024,Z992,Z992⟩,⟨Z1760,Z5759,Z1760,Z1760⟩,⟨(R u49 Z2529 49),Z6948,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4055 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1184 88),(R Z5197 u79 79),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1937,Z6200,Z1937,Z1937⟩,⟨(R u63 Z2802 63),(R Z7106 u64 64),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z497,Z4292,Z497,Z497⟩,⟨Z1395,Z5318,Z1395,Z1395⟩,⟨Z2159,Z6588,Z2159,Z2159⟩,⟨(R u60 Z3055 60),Z7311,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u16 Z682 16),Z4655,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1502 29),Z5527,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),Z6798,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3465,Z7559,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,Z7785,(R u65 Z69 65)⟩,⟨Z1025,Z5073,Z1025,Z1025⟩,⟨Z1820,Z5964,Z1820,Z1820⟩,⟨(R u49 Z2577 49),Z6984,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z294 u72 72),Z4130,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1287 93),(R Z5220 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,Z6288,Z1968,Z1968⟩,⟨(R u120 (R u88 Z2881 88) 120),(R Z7138 u108 108),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z536,Z4403,Z536,Z536⟩,⟨Z1421,Z5366,Z1421,Z1421⟩,⟨Z2197,(R Z6640 u108 108),Z2197,Z2197⟩,⟨(R (R Z3180 u61 61) u64 64),Z7362,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4916,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1535 93),Z5591,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),(R Z6838 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3536,(R Z7622 u64 64),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R Z7816 u64 64),(R u65 Z118 65)⟩,⟨(R u93 Z1088 93),Z5100,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1836,Z6020,Z1836,Z1836⟩,⟨(R u113 Z2615 113),Z7013,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4194 u79 79),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1337,(R Z5242 u79 79),Z1337,Z1337⟩,⟨Z2030,(R Z6424 u108 108),Z2030,Z2030⟩,⟨(R u60 Z2947 60),Z7161,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z568,Z4496,Z568,Z568⟩,⟨Z1450,Z5410,Z1450,Z1450⟩,⟨(R Z2237 u108 108),Z6696,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u120 Z3305 120),(R Z7494 u108 108),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4942,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),Z5638,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z6862 u64 64),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3594,Z7708,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,Z7742,(R u65 Z22 65)⟩,⟨Z960,Z4986,Z960,Z960⟩,⟨Z1733,Z5715,Z1733,Z1733⟩,⟨(R u113 Z2516 113),Z6904,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3878,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1161,Z5143,Z1161,Z1161⟩,⟨(R Z1868 u108 108),Z6132,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2762 120),Z7085,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z475,(R Z4246 u79 79),Z475,Z475⟩,⟨Z1376,(R Z5278 u79 79),Z1376,Z1376⟩,⟨(R u109 Z2116 109),(R Z6544 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7251,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z612 u80 80),Z4567,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1486 93),Z5476,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2264,(R Z6747 u64 64),Z2264,Z2264⟩,⟨Z3412,(R Z7539 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,Z7770,(R u1 Z41 1)⟩,⟨Z999,(R Z5057 u79 79),Z999,Z999⟩,⟨Z1765,Z5774,Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z6953,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z4078,Z247,Z247⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z5202 u79 79),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1946,Z6216,Z1946,Z1946⟩,⟨(R u120 Z2867 120),(R Z7121 u108 108),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z501,Z4324,Z501,Z501⟩,⟨Z1406,Z5341,Z1406,Z1406⟩,⟨Z2171,(R Z6602 u108 108),Z2171,Z2171⟩,⟨(R u60 Z3062 60),Z7318,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z714,Z4668,Z714,Z714⟩,⟨(R u29 Z1506 29),Z5535,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2323 109),(R Z6805 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3493,Z7582,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R Z7797 u108 108),(R u1 Z90 1)⟩,⟨Z1029,Z5077,Z1029,Z1029⟩,⟨Z1824,Z5988,Z1824,Z1824⟩,⟨(R u49 Z2587 49),Z6990,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z298,Z4146,Z298,Z298⟩,⟨Z1307,(R Z5225 u79 79),Z1307,Z1307⟩,⟨Z1973,Z6369,Z1973,Z1973⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7146,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z546,Z4426,Z546,Z546⟩,⟨(R u60 Z1428 60),Z5373,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2205,Z6656,Z2205,Z2205⟩,⟨Z3195,(R Z7370 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z790 16),(R Z4923 u79 79),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1554 29),Z5599,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z6842,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3543,Z7689,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3816,(R (R Z7822 u64 64) u108 108),(R u65 Z128 65)⟩,⟨Z1114,Z5106,Z1114,Z1114⟩,⟨Z1840,Z6036,Z1840,Z1840⟩,⟨Z2628,(R Z7020 u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u8 Z360 8),(R Z4202 u79 79),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1346,(R Z5249 u79 79),Z1346,Z1346⟩,⟨(R u39 Z2035 39),Z6440,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u60 Z2962 60),Z7170,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u16 Z572 16),Z4518,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1460,Z5434,Z1460,Z1460⟩,⟨Z2241,(R Z6712 u64 64),Z2241,Z2241⟩,⟨Z3317,Z7513,Z3317,Z3317⟩⟩,⟨⟨Z896,Z4953,Z896,Z896⟩,⟨(R u88 Z1637 88),Z5654,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6868 u64 64) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3614,(R Z7712 u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R Z7748 u108 108),(R u65 Z26 65)⟩,⟨Z980,Z5002,Z980,Z980⟩,⟨Z1737,Z5723,Z1737,Z1737⟩,⟨(R u113 Z2521 113),Z6914,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3882,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1173 u24 24),Z5160,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z1905 109),Z6152,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2772 120),Z7089,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z483,Z4256,Z483,Z483⟩,⟨Z1382,(R Z5292 u79 79),Z1382,Z1382⟩,⟨Z2145,Z6556,Z2145,Z2145⟩,⟨Z3045,(R Z7265 u108 108),Z3045,Z3045⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4593,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1492 93),Z5501,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2308 45),Z6768,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3422,Z7543,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R Z7775 u64 64),(R u1 Z45 1)⟩,⟨Z1009,(R Z5061 u79 79),Z1009,Z1009⟩,⟨Z1800,Z5797,Z1800,Z1800⟩,⟨(R u113 Z2553 113),Z6960,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z263 8),Z4095,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R Z5209 u79 79),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1954,(R Z6232 u64 64),Z1954,Z1954⟩,⟨(R u120 Z2872 120),Z7126,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z510,Z4348,Z510,Z510⟩,⟨Z1410,Z5347,Z1410,Z1410⟩,⟨(R Z2183 u108 108),Z6612,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z3072 60),Z7345,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z721 u80 80),Z4704,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1510 29),Z5546,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,(R Z6811 u108 108),Z2329,Z2329⟩,⟨Z3503,Z7591,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,Z7803,(R u1 Z100 1)⟩,⟨(R u88 Z1033 88),Z5088,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1828,Z5998,Z1828,Z1828⟩,⟨(R u49 Z2591 49),Z6998,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4155,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1323,(R Z5230 u79 79),Z1323,Z1323⟩,⟨(R u39 Z1983 39),Z6380,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2895 49),(R Z7151 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z560 u79 79),Z4448,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u60 Z1433 60),Z5380,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2212 u47 47),(R Z6672 u64 64),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3208,(R Z7377 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R Z4928 u79 79),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1564 29),Z5606,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2361 109),Z6850,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3566,Z7697,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3858,(R (R Z7832 u64 64) u108 108),(R u8 Z158 8)⟩,⟨(R Z1121 u24 24),Z5118,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1845,Z6068,Z1845,Z1845⟩,⟨(R u120 Z2660 120),(R Z7026 u64 64),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R Z4210 u79 79),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1352,(R Z5256 u79 79),Z1352,Z1352⟩,⟨(R u8 Z2043 8),Z6500,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2989,Z7205,Z2989,Z2989⟩⟩,⟨⟨(R u16 Z576 16),Z4530,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1465 u124 124),Z5447,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u60 Z2248 60),(R Z6724 u108 108),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3326,Z7519,Z3326,Z3326⟩⟩,⟨⟨Z920,Z4960,Z920,Z920⟩,⟨(R Z1655 u80 80),Z5661,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6882 u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3632,Z7721,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3679,(R (R Z7753 u64 64) u108 108),(R u65 Z30 65)⟩,⟨Z986,Z5007,Z986,Z986⟩,⟨Z1752,Z5738,Z1752,Z1752⟩,⟨(R u49 Z2525 49),(R Z6925 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3886,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1180 88),(R Z5193 u79 79),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1924,(R Z6168 u64 64),Z1924,Z1924⟩,⟨(R u120 Z2776 120),(R Z7094 u64 64),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z489,Z4276,Z489,Z489⟩,⟨Z1390,(R Z5301 u79 79),Z1390,Z1390⟩,⟨Z2154,Z6572,Z2154,Z2154⟩,⟨(R Z3049 u124 124),Z7278,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4604,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1498 93),Z5516,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2315 109),Z6777,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3460,(R Z7550 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R Z7779 u108 108),(R u65 Z65 65)⟩,⟨(R u88 Z1021 88),(R Z5066 u79 79),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1815,Z5845,Z1815,Z1815⟩,⟨(R u113 Z2557 113),Z6968,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z283,Z4115,Z283,Z283⟩,⟨(R u29 Z1255 29),(R Z5213 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1963,(R Z6268 u108 108),Z1963,Z1963⟩,⟨(R u120 Z2877 120),Z7131,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z531,Z4370,Z531,Z531⟩,⟨Z1415,Z5357,Z1415,Z1415⟩,⟨Z2187,(R Z6628 u64 64),Z2187,Z2187⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7351,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4910,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1531 93),Z5572,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),(R Z6832 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3528,(R Z7611 u64 64),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3771,Z7810,(R u1 Z104 1)⟩,⟨(R u29 Z1044 29),Z5093,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,Z6006,Z1832,Z1832⟩,⟨(R u113 Z2605 113),Z7003,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4171,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1330,(R Z5237 u79 79),Z1330,Z1330⟩,⟨(R (R u39 Z1999 39) u47 47),Z6408,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u113 Z2933 113),(R Z7156 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z564 u79 79),Z4464,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1442,Z5388,Z1442,Z1442⟩,⟨Z2232,Z6682,Z2232,Z2232⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7395,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4935 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5620,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2365 109),Z6857,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3585,Z7702,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z165,Z3864,(R Z7842 u64 64),Z165⟩,⟨(R u88 Z1132 88),Z5127,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1854,Z6080,Z1854,Z1854⟩,⟨(R u113 Z2708 113),Z7034,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4219 u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1356,(R Z5262 u79 79),Z1356,Z1356⟩,⟨(R u120 Z2068 120),Z6516,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z2994 u124 124),Z7217,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z582 16),Z4536,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1471 29),Z5455,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2253,(R Z6730 u64 64),Z2253,Z2253⟩,⟨Z3339,(R Z7524 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z932,Z4969,Z932,Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5688,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2508 113),Z6890,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3639,(R Z7731 u64 64),Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27694 ok27694)
