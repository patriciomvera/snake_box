import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s20427 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7896161312436369653788) (lf 57349) (lf 57349)) (node (lf 93696104730989123407855638) (lf 140747420631048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 9224371956932425629850) (lf 3490077)) (node (node (lf 9887797112474035109892) (lf 138553498501216) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8523341871) (lf 828743699054985236) (lf 8523341871) (lf 8523341871)) (lf 8929278100447367282850) (lf 3490135)) (node (node (lf 1253401) (lf 129752774959212) (lf 1253401) (lf 1253401)) (node (lf 127557309112518) (lf 7674737337554715590692) (lf 127557309112518) (lf 127557309112518)) (lf 1135037413930598604) (lf 1134996726496591896)) (node (node (lf 1515687) (lf 1130534359494672422) (lf 1515687) (lf 1515687)) (lf 64327135043605) (lf 140753999134952) (lf 918844280247222339))) (node (node (node (lf 872488965) (lf 12214255662) (lf 872488965) (lf 872488965)) (node (lf 1405158271937314840) (lf 882796790993436680) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 14832804045) (lf 3440941)) (node (node (lf 1543675923) (lf 1008922871206674476) (lf 1543675923) (lf 1543675923)) (node (lf 1663171) (lf 7305658333195195957270) (lf 1663171) (lf 1663171)) (lf 15906676933) (lf 3195235)) (node (node (lf 3825410057) (lf 138005219033096) (lf 3825410057) (lf 3825410057)) (node (lf 100344827885064449117683724) (lf 7305793459875714990136) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 202317522370664) (lf 548910)) (node (node (lf 11068532865973856059404) (lf 140749837393976) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 7986667543) (lf 141304224719085) (lf 1135024766928781398))) (node (node (node (lf 1006706695) (lf 139650057355316) (lf 1006706695) (lf 1006706695)) (node (lf 516123) (lf 936857579513495560) (lf 516123) (lf 516123)) (lf 1843297) (lf 3277113)) (node (node (lf 117108525670547) (lf 1008922871206674478) (lf 117108525670547) (lf 117108525670547)) (node (lf 118210990497927) (lf 1062940778772611104) (lf 118210990497927) (lf 118210990497927)) (lf 15638257863) (lf 3252619)) (node (node (lf 85837127663781805736280076) (lf 1062934734143586324) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8707854109071898132620) (lf 8781541999571487998020) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980549861) (lf 14362001475)) (node (node (lf 1482805) (lf 1130531063778312272) (lf 1482805) (lf 1482805)) (lf 5839167513) (lf 9408965512754617893054) (lf 123155503644696))) (node (node (node (lf 9740205143286557491204) (lf 116561655005256) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4094074925) (lf 1062926485121400844) (lf 4094074925) (lf 4094074925)) (lf 843843) (lf 3342661)) (node (node (lf 47832447000599) (lf 1008916274136809536) (lf 47832447000599) (lf 47832447000599)) (node (lf 57729796874309) (lf 1071984262045827104) (lf 57729796874309) (lf 57729796874309)) (lf 16040943819) (lf 3408255)) (node (node (lf 1400995) (lf 138004279394336) (lf 1400995) (lf 1400995)) (node (lf 6510223437) (lf 8707908152260916215888) (lf 6510223437) (lf 6510223437)) (lf 17114783975) (lf 139648916504620)) (node (node (lf 134702859460773) (lf 1108015261108060268) (lf 134702859460773) (lf 134702859460773)) (lf 1007711) (lf 3260681) (lf 10469507100)))) (node (node (node (node (lf 1106053) (lf 376876) (lf 1106053) (lf 1106053)) (node (lf 7010591510958326464662) (lf 140747554865160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8389402717) (lf 3178789)) (node (node (lf 10537246853) (lf 1008905279020367916) (lf 10537246853) (lf 10537246853)) (node (lf 11806208975238779568160) (lf 1071938082556870676) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7047258181) (lf 3342681)) (node (node (lf 31338296188951) (lf 137999849668616) (lf 31338296188951) (lf 31338296188951)) (node (lf 13758980235) (lf 8781587017975575740452) (lf 13758980235) (lf 13758980235)) (lf 8523735087) (lf 10940022812)) (node (node (lf 1908901) (lf 140754334040102) (lf 1908901) (lf 1908901)) (lf 134705007206597) (lf 140753864818872) (lf 954875276826345539))) (node (node (node (lf 2483134469) (lf 14227767342) (lf 2483134469) (lf 2483134469)) (node (lf 1515703) (lf 882806686598234120) (lf 1515703) (lf 1515703)) (lf 14832738461) (lf 3359023)) (node (node (lf 1220629) (lf 1144037459110920236) (lf 1220629) (lf 1220629)) (node (lf 97926090784102505085681668) (lf 1153029266813255702) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15369543845) (lf 3309929)) (node (node (lf 101165338640532) (lf 1062934733606715404) (lf 101165338640532) (lf 101165338640532)) (node (lf 114912724082885) (lf 1153030368606601272) (lf 114912724082885) (lf 114912724082885)) (lf 202317388120144) (lf 524323)) (node (node (lf 11142328850567594852390) (lf 1130531062973005892) (lf 11142328850567594852390) (lf 11142328850567594852390)) (lf 118211661586583) (lf 9445872513899808129212) (lf 1144037463741677664))) (node (node (node (lf 2617368583) (lf 116560447045686) (lf 2617368583) (lf 2617368583)) (node (lf 1548467) (lf 140750776483848) (lf 1548467) (lf 1548467)) (lf 12986944728738600452128) (lf 3440955)) (node (node (lf 99516071190661) (lf 8264961099116549947444) (lf 99516071190661) (lf 99516071190661)) (node (lf 8486466154191170060422) (lf 1071957873766367264) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16577781959) (lf 3449251)) (node (node (lf 990895282651873428) (lf 1130504671606538262) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 7449665551) (lf 8560226106682844512324) (lf 7449665551) (lf 7449665551)) (lf 16443416757) (lf 16912769148)) (node (node (lf 29140480991253) (lf 140754334384208) (lf 29140480991253) (lf 29140480991253)) (lf 6510256201) (lf 17249050849) (lf 1008889885857513496))) (node (node (node (lf 1188989885655097348) (lf 139651399532616) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 8389107757) (lf 1153012773467504652) (lf 8389107757) (lf 8389107757)) (lf 1925349) (lf 3342663)) (node (node (lf 10256777044238889312262) (lf 1135030259721961536) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 57729259970569) (lf 1108015258624950304) (lf 57729259970569) (lf 57729259970569)) (lf 7315742765) (lf 3539327)) (node (node (lf 10773348923200854310916) (lf 936838892849070116) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15101206733) (lf 1153055658985029712) (lf 15101206733) (lf 15101206733)) (lf 140204310192311) (lf 1008905283517022260)) (node (node (lf 9002857885867424759956) (lf 140753327054956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1827037) (lf 3244301) (lf 117658213859356)))) (node (node (node (node (lf 1138823) (lf 13422362668) (lf 1138823) (lf 1138823)) (node (lf 9076653869361651826838) (lf 135247849324552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6241820701) (lf 3309861)) (node (node (lf 918820095354028164) (lf 123151745286188) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1441187619047669792) (lf 7674584206371291693076) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 7852564549) (lf 3490139)) (node (node (lf 3825410071) (lf 108862053597192) (lf 3825410071) (lf 3825410071)) (node (lf 44535388921925) (lf 8781713118765142343716) (lf 44535388921925) (lf 44535388921925)) (lf 139654017663206) (lf 85766403784732)) (node (node (lf 3154485291) (lf 1062950674377408539) (lf 3154485291) (lf 3154485291)) (lf 990909030104334484) (lf 2089211) (lf 1135019267223158860))) (node (node (node (lf 4630814725) (lf 17046683694) (lf 4630814725) (lf 4630814725)) (node (lf 12416622745) (lf 891820483057057800) (lf 12416622745) (lf 12416622745)) (lf 794719) (lf 3522863)) (node (node (lf 46732801155093) (lf 963870381587218478) (lf 46732801155093) (lf 46732801155093)) (node (lf 112713432342661) (lf 8781713111068560949270) (lf 112713432342661) (lf 112713432342661)) (lf 7047274567) (lf 3408241)) (node (node (lf 237595) (lf 140754333827084) (lf 237595) (lf 237595)) (node (lf 130306155323589) (lf 8781713129760258621496) (lf 130306155323589) (lf 130306155323589)) (lf 16577880275) (lf 13422362691)) (node (node (lf 3557187603) (lf 1130531063107223622) (lf 3557187603) (lf 3557187603)) (lf 135804116066455) (lf 14093884496544902398014) (lf 10200924184))) (node (node (node (lf 10134610055) (lf 13422362688) (lf 10134610055) (lf 10134610055)) (node (lf 2056371) (lf 1062977062656868360) (lf 2056371) (lf 2056371)) (lf 140752589668572) (lf 3350935)) (node (node (lf 117110136348821) (lf 9371954894725486215220) (lf 117110136348821) (lf 117110136348821)) (node (lf 57729259987013) (lf 1071964470836232224) (lf 57729259987013) (lf 57729259987013)) (lf 1908841) (lf 3391869)) (node (node (lf 53328528777241) (lf 1062934734277804054) (lf 53328528777241) (lf 53328528777241)) (node (lf 1712209) (lf 9076861041537218084932) (lf 1712209) (lf 1712209)) (lf 69826975031351) (lf 10939121708)) (node (node (lf 64325255864357) (lf 1130537662458789992) (lf 64325255864357) (lf 64325255864357)) (lf 1549285556453179416) (lf 3285391) (lf 1143997876691910680))) (node (node (node (lf 11476770955) (lf 138552156323916) (lf 11476770955) (lf 11476770955)) (node (lf 16980091037) (lf 1153055654421626892) (lf 16980091037) (lf 16980091037)) (lf 1925351) (lf 3490125)) (node (node (lf 118207768879239) (lf 9371864833728054919240) (lf 118207768879239) (lf 118207768879239)) (node (lf 7047028745) (lf 1108019656671526944) (lf 7047028745) (lf 7047028745)) (lf 7315497005) (lf 89620398571544)) (node (node (lf 1026919682161262724) (lf 140754334023716) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14430150867) (lf 1153052362329145452) (lf 14430150867) (lf 14430150867)) (lf 16577896633) (lf 1144014371850010678)) (node (node (lf 1499191) (lf 140753864188020) (lf 1499191) (lf 1499191)) (lf 1810587) (lf 3195157) (lf 1008892084880769052)))) (node (node (node (node (lf 1204363) (lf 15033172012) (lf 1204363) (lf 1204363)) (node (lf 35737953558553) (lf 936838887815544840) (lf 35737953558553) (lf 35737953558553)) (lf 15101305045) (lf 3309863)) (node (node (lf 1171597) (lf 1008918473160097836) (lf 1171597) (lf 1171597)) (node (lf 614467) (lf 891795194289324054) (lf 614467) (lf 614467)) (lf 16443580645) (lf 3473761)) (node (node (lf 3825410069) (lf 129752774836232) (lf 3825410069) (lf 3825410069)) (node (lf 59928820162573) (lf 1153030367398641702) (lf 59928820162573) (lf 59928820162573)) (lf 139654017663206) (lf 1134996726765027356)) (node (node (lf 33538124849165) (lf 1130534360702631992) (lf 33538124849165) (lf 33538124849165)) (lf 1761367) (lf 14020088513050675347516) (lf 1008922877850550356))) (node (node (node (lf 11074183301) (lf 116560312827956) (lf 11074183301) (lf 11074183301)) (node (lf 499739) (lf 1071964470836232200) (lf 499739) (lf 499739)) (lf 1040479) (lf 3408183)) (node (node (lf 83418980840616371656237060) (lf 139646432968750) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8412670170696942895236) (lf 936838887815544864) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7986798631) (lf 3195253)) (node (node (lf 1269899) (lf 1130494775867523092) (lf 1269899) (lf 1269899)) (node (lf 130305886822541) (lf 1153055657374416952) (lf 130305886822541) (lf 130305886822541)) (lf 68727329169461) (lf 14228414548)) (node (node (lf 12148170899) (lf 1130537660177088582) (lf 12148170899) (lf 12148170899)) (lf 1108003719927611542) (lf 141304358887615) (lf 109961363914776))) (node (node (node (lf 13355901063) (lf 15033172032) (lf 13355901063) (lf 13355901063)) (node (lf 4362575925) (lf 140753326931976) (lf 4362575925) (lf 4362575925)) (lf 843877) (lf 3506497)) (node (node (lf 7822230218758660702340) (lf 7896161326730020814902) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7047028807) (lf 140750776483872) (lf 7047028807) (lf 7047028807)) (lf 1908937) (lf 3506557)) (node (node (lf 303139) (lf 1130538756467507222) (lf 303139) (lf 303139)) (node (lf 6510223433) (lf 8707908146763358076998) (lf 6510223433) (lf 6510223433)) (lf 13798732086115580952630) (lf 116559171977260)) (node (node (lf 93091568025198314593337364) (lf 1130534364192292972) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 761931) (lf 3547567) (lf 10469343260))) (node (node (node (lf 1155085) (lf 139652204838996) (lf 1155085) (lf 1155085)) (node (lf 4362592303) (lf 1153029266276384782) (lf 4362592303) (lf 4362592303)) (lf 1990891) (lf 3490127)) (node (node (lf 963870386017198226) (lf 9371909871923351961676) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 128107132035269) (lf 1153022670682914852) (lf 128107132035269) (lf 128107132035269)) (lf 1135037413930598604) (lf 900803493190197272)) (node (node (lf 1035927981061849222) (lf 1130517866820010022) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 46734814781461) (lf 17248985321) (lf 117653516083264)) (node (node (lf 65424767508519) (lf 675621309442588680) (lf 65424767508519) (lf 65424767508519)) (lf 1728715) (lf 3326231) (lf 954848888547180572))))) (node (node (node (node (node (lf 155653) (lf 8265096193911231774748) (lf 155653) (lf 155653)) (node (lf 101717107859607) (lf 747680004065902600) (lf 101717107859607) (lf 101717107859607)) (lf 1810525) (lf 3522845)) (node (node (lf 9887797121270128132100) (lf 139653010145376) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 17114325175) (lf 936830091722489876) (lf 17114325175) (lf 17114325175)) (lf 1876069) (lf 3178841)) (node (node (lf 13745439023113) (lf 137998238859272) (lf 13745439023113) (lf 13745439023113)) (node (lf 127557309112516) (lf 1153030367264423972) (lf 127557309112516) (lf 127557309112516)) (lf 138554371768524) (lf 1144003925751349272)) (node (node (lf 1908903) (lf 1130537658029604902) (lf 1908903) (lf 1908903)) (lf 102762974726246480931749908) (lf 140753999134904) (lf 963880284506996808))) (node (node (node (lf 1409359877) (lf 524334) (lf 1409359877) (lf 1409359877)) (node (lf 101717107974297) (lf 891803990382395400) (lf 101717107974297) (lf 101717107974297)) (lf 16980353237) (lf 3457325)) (node (node (lf 82814444134824463330082835) (lf 1008923970718318636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1728707) (lf 8707610882799672016918) (lf 1728707) (lf 1728707)) (lf 15906676901) (lf 3178857)) (node (node (lf 101715094462613) (lf 17181138952) (lf 101715094462613) (lf 101715094462613)) (node (lf 100344827939109294114947084) (lf 8707746009480191049784) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 1657385143260479568) (lf 12080930868)) (node (node (lf 25841409253391) (lf 140754334187576) (lf 25841409253391) (lf 25841409253391)) (lf 65426780905495) (lf 9445872513900345131228) (lf 1144031961552699459))) (node (node (node (lf 1543577607) (lf 12214337590) (lf 1543577607) (lf 1543577607)) (node (lf 417835) (lf 1044943972181000200) (lf 417835) (lf 417835)) (lf 6510338081) (lf 3309881)) (node (node (lf 86321931657349) (lf 1008923970718318638) (lf 86321931657349) (lf 86321931657349)) (node (lf 1035945575462789314) (lf 1071947978161569824) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16577847527) (lf 3277175)) (node (node (lf 85837127663780156267462668) (lf 1130534358286712852) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8707854109071898083468) (lf 9002902928456405270596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16980549845) (lf 15033172003)) (node (node (lf 31339638579237) (lf 1062963871671484496) (lf 31339638579237) (lf 31339638579237)) (lf 6510272585) (lf 17249067261) (lf 138548666662936))) (node (node (node (lf 1188989884648439812) (lf 117661166649416) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4094074909) (lf 1107962482066194444) (lf 4094074909) (lf 4094074909)) (lf 942147) (lf 3162439)) (node (node (lf 10256632912558071889926) (lf 954875276826345536) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 44535120437257) (lf 1108013059601661984) (lf 44535120437257) (lf 44535120437257)) (lf 16040943787) (lf 3441023)) (node (node (lf 1466531) (lf 129752774836256) (lf 1466531) (lf 1466531)) (node (lf 6510223433) (lf 9003074071839315427408) (lf 6510223433) (lf 6510223433)) (lf 17114783959) (lf 819754099167117364)) (node (node (lf 134702322458773) (lf 1108015258960576620) (lf 134702322458773) (lf 134702322458773)) (lf 778267) (lf 3293449) (lf 109961632350236)))) (node (node (node (node (lf 1138821) (lf 12080021548) (lf 1138821) (lf 1138821)) (node (lf 9076653869361651925158) (lf 101158828113928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510321693) (lf 3195173)) (node (node (lf 13758472325) (lf 1135006070465789996) (lf 13758472325) (lf 13758472325)) (node (lf 1441187619047702584) (lf 1098959680723746836) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7047258149) (lf 3359067)) (node (node (lf 2214797335) (lf 138001057775624) (lf 2214797335) (lf 2214797335)) (node (lf 15772246155) (lf 9002947946860493013028) (lf 15772246155) (lf 15772246155)) (lf 909359) (lf 10469531676)) (node (node (lf 15637880997) (lf 1130511270958104632) (lf 15637880997) (lf 15637880997)) (lf 121510330671253) (lf 1024123) (lf 963882483530252364))) (node (node (node (lf 4630618117) (lf 14362001454) (lf 4630618117) (lf 4630618117)) (node (lf 12416639129) (lf 891813885987192840) (lf 12416639129) (lf 12416639129)) (lf 16980353181) (lf 3408175)) (node (node (lf 46732801122323) (lf 1144052852273938476) (lf 46732801122323) (lf 46732801122323)) (node (lf 97926681079912863791333380) (lf 8707800033984021921814) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1892455) (lf 3342697)) (node (node (lf 12349284502) (lf 1130533258238197772) (lf 12349284502) (lf 12349284502)) (node (lf 130305886871749) (lf 8707800052675719594040) (lf 130305886871749) (lf 130305886871749)) (lf 7986913395) (lf 1335360)) (node (node (lf 11142328850567594852366) (lf 1062957274601717828) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 135804653068487) (lf 9335178535360133824700) (lf 1144052854756982908))) (node (node (node (lf 2617434119) (lf 117659958689846) (lf 2617434119) (lf 2617434119)) (node (lf 1548459) (lf 1044949469739221000) (lf 1548459) (lf 1548459)) (lf 141302345490641) (lf 3473723)) (node (node (lf 117108257235077) (lf 1008905279020466228) (lf 117108257235077) (lf 117108257235077)) (node (lf 1035945575395639430) (lf 1107986671322202144) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16577781927) (lf 3187075)) (node (node (lf 990895282651873420) (lf 1130511268676403222) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12322920488879407054918) (lf 8707800059272789360708) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 139104664330421) (lf 16912449603)) (node (node (lf 64324987412517) (lf 1062977065811017832) (lf 64324987412517) (lf 64324987412517)) (lf 6510256153) (lf 141304291885280) (lf 1134990677302935576))) (node (node (node (lf 1006739467) (lf 116561923440716) (lf 1006739467) (lf 1006739467)) (node (lf 8389107741) (lf 1153022669072302092) (lf 8389107741) (lf 8389107741)) (lf 1990885) (lf 3375437)) (node (node (lf 100615582834835) (lf 1144037459110920256) (lf 100615582834835) (lf 100615582834835)) (node (lf 7047094345) (lf 140753326932000) (lf 7047094345) (lf 7047094345)) (lf 7315693613) (lf 734172511369134104)) (node (node (lf 10773348927598900822020) (lf 1130517866685792292) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15101206729) (lf 9076861061328427384936) (lf 15101206729) (lf 15101206729)) (lf 9372058511608756486326) (lf 1135006073083625524)) (node (node (lf 9002839869819446395028) (lf 140754334613612) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1810643) (lf 3260685) (lf 123155772080156)))) (node (node (node (node (lf 1204359) (lf 13690830892) (lf 1204359) (lf 1204359)) (node (lf 1515577) (lf 17180131336) (lf 1515577) (lf 1515577)) (lf 8389369933) (lf 3162407)) (node (node (lf 1171471) (lf 138546787123244) (lf 1171471) (lf 1171471)) (node (lf 1441187618913452064) (lf 1153022669609173012) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 7852564517) (lf 3318163)) (node (node (lf 2214797333) (lf 138001997414408) (lf 2214797333) (lf 2214797333)) (node (lf 51132727140421) (lf 9076861023945032040484) (lf 51132727140421) (lf 51132727140421)) (lf 16040935654) (lf 900805692213452828)) (node (node (lf 15771984011) (lf 1062950677531951160) (lf 15771984011) (lf 15771984011)) (lf 1098999269653364884) (lf 2056435) (lf 1144026466477916236))) (node (node (node (lf 10000375941) (lf 12080119860) (lf 10000375941) (lf 10000375941)) (node (lf 1515673) (lf 936856480001851400) (lf 1515673) (lf 1515673)) (lf 8523620447) (lf 3391797)) (node (node (lf 46732801187861) (lf 1008906378532012078) (lf 46732801187861) (lf 46732801187861)) (node (lf 8412670172896167502018) (lf 9003074039953478221846) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7047274535) (lf 3457393)) (node (node (lf 221195) (lf 1130531059349127182) (lf 221195) (lf 221195)) (node (lf 114912724033677) (lf 9076861034940148318264) (lf 114912724033677) (lf 114912724033677)) (lf 16577880243) (lf 13423370312)) (node (node (lf 7717953587) (lf 1062958374113345606) (lf 7717953587) (lf 7717953587)) (lf 1108007568553951430) (lf 14093884496544365527102) (lf 98966247473176))) (node (node (node (lf 11208351879) (lf 13690830912) (lf 11208351879) (lf 11208351879)) (node (lf 2056347) (lf 1071986461069115400) (lf 2056347) (lf 2056347)) (lf 1153045214564942032) (lf 3375425)) (node (node (lf 6641530511650192507012) (lf 1008906378532094006) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 40136939708425) (lf 1107993268392067104) (lf 40136939708425) (lf 40136939708425)) (lf 1621353597059760200) (lf 3416479)) (node (node (lf 53330676293661) (lf 1130533258909286422) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436448841) (lf 1153055658179723332) (lf 5436448841) (lf 5436448841)) (lf 13798732086116386390102) (lf 98966985670700)) (node (node (lf 64325255864341) (lf 1130538761970434152) (lf 64325255864341) (lf 64325255864341)) (lf 1549291054145536024) (lf 3416479) (lf 7379508360984463310872))) (node (node (node (lf 13624254603) (lf 139651667968076) (lf 13624254603) (lf 13624254603)) (node (lf 138551150149788) (lf 1062927584633028622) (lf 138551150149788) (lf 138551150149788)) (lf 1990887) (lf 3539277)) (node (node (lf 118209782161559) (lf 9298167929425630068808) (lf 118209782161559) (lf 118209782161559)) (node (lf 114912455614661) (lf 140753998102560) (lf 114912455614661) (lf 114912455614661)) (lf 68726792233005) (lf 810737553325326360)) (node (node (lf 1368103) (lf 1130504672680280102) (lf 1368103) (lf 1368103)) (node (lf 16309199059) (lf 9076897092324469669996) (lf 16309199059) (lf 16309199059)) (lf 17249001705) (lf 112155286855744)) (node (node (lf 31339772796967) (lf 140753998143606) (lf 31339772796967) (lf 31339772796967)) (lf 1827027) (lf 3277077) (lf 954848888547033116)))) (node (node (node (node (lf 1335443) (lf 16912449580) (lf 1335443) (lf 1335443)) (node (lf 35737953542169) (lf 1062939679260966920) (lf 35737953542169) (lf 35737953542169)) (lf 15101305037) (lf 3326247)) (node (node (lf 1712271) (lf 1135019264605519916) (lf 1712271) (lf 1712271)) (node (lf 680003) (lf 1107967979624333334) (lf 680003) (lf 680003)) (lf 15638241477) (lf 3490145)) (node (node (lf 31338296188937) (lf 138004547862536) (lf 31338296188937) (lf 31338296188937)) (node (lf 59928551661581) (lf 8707800042780114944038) (lf 59928551661581) (lf 59928551661581)) (lf 7449976937) (lf 1335340)) (node (node (lf 59926403915789) (lf 1130537659237564472) (lf 59926403915789) (lf 59926403915789)) (lf 5839151175) (lf 14020088513050675216444) (lf 1135023665269669972))) (node (node (node (lf 13221666949) (lf 117659824472116) (lf 13221666949) (lf 13221666949)) (node (lf 1007677) (lf 1098986069003108360) (lf 1007677) (lf 1007677)) (lf 15101321431) (lf 3424567)) (node (node (lf 86321931657363) (lf 1008916274136809518) (lf 86321931657363) (lf 86321931657363)) (node (lf 8412670172895966150788) (lf 1062939679260966944) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 6912794663) (lf 3277173)) (node (node (lf 1286173) (lf 1130504671472320532) (lf 1286173) (lf 1286173)) (node (lf 8707854109071898132676) (lf 7674737355146901635140) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13724904574675183108148) (lf 14227767363)) (node (node (lf 16308936883) (lf 1130538759688732742) (lf 16308936883) (lf 16308936883)) (lf 1108007568553853078) (lf 9445881521099734106334) (lf 112160387203096))) (node (node (node (lf 13356032135) (lf 16912449600) (lf 13356032135) (lf 13356032135)) (node (lf 4362575917) (lf 1099009158747635720) (lf 4362575917) (lf 4362575917)) (lf 942181) (lf 3522881)) (node (node (lf 7822230220957683957892) (lf 9371909859828724056118) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4899528713) (lf 1062963868517138464) (lf 4899528713) (lf 4899528713)) (lf 1925227) (lf 3539325)) (node (node (lf 319523) (lf 140747891458070) (lf 319523) (lf 319523)) (node (lf 663625) (lf 8781713137456840015942) (lf 663625) (lf 663625)) (lf 17114783987) (lf 123156241842220)) (node (node (lf 134702322573477) (lf 1099008061853302892) (lf 134702322573477) (lf 134702322573477)) (lf 1007709) (lf 3178761) (lf 10469359644))) (node (node (node (lf 24740957888523) (lf 123159664394326) (lf 24740957888523) (lf 24740957888523)) (node (lf 8523358271) (lf 9076861011850404134926) (lf 8523358271) (lf 8523358271)) (lf 1925315) (lf 3539279)) (node (node (lf 7896026202252887867526) (lf 9298167931624653324364) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 114362699792580) (lf 7305793448880598712356) (lf 114362699792580) (lf 114362699792580)) (lf 138554371817700) (lf 918823944382414872)) (node (node (lf 1368229) (lf 1130531060959739942) (lf 1368229) (lf 1368229)) (lf 7852433477) (lf 17248985273) (lf 138549404860480)) (node (node (lf 65424767508503) (lf 81366008102920) (lf 65424767508503) (lf 65424767508503)) (lf 2056403) (lf 3375389) (lf 7527172387765978988572))))) (node (node (node (node (node (lf 155659) (lf 9298122869240100470812) (lf 155659) (lf 155659)) (node (lf 135802102669463) (lf 891795194289242120) (lf 135802102669463) (lf 135802102669463)) (lf 6510321749) (lf 3244321)) (node (node (lf 10537246859) (lf 139654889193596) (lf 10537246859) (lf 10537246859)) (node (lf 17047216310) (lf 1044916484389994516) (lf 17047216310) (lf 17047216310)) (lf 7315726437) (lf 3277145)) (node (node (lf 31337759301653) (lf 137998641561608) (lf 31337759301653) (lf 31337759301653)) (node (lf 630859) (lf 8560226089090658467876) (lf 630859) (lf 630859)) (lf 1957999) (lf 1143997876692082712)) (node (node (lf 15637880999) (lf 1130538757541249062) (lf 15637880999) (lf 15637880999)) (lf 134704470319301) (lf 135256306679992) (lf 1135017065582231619))) (node (node (node (lf 2483101701) (lf 13422362670) (lf 2483101701) (lf 2483101701)) (node (lf 12416639157) (lf 1062940778772611080) (lf 12416639157) (lf 12416639157)) (lf 14832803997) (lf 3506477)) (node (node (lf 10134659219) (lf 1135024762163740716) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 8707691947592964833302) (lf 1613893) (lf 1613893)) (lf 16443547845) (lf 3211625)) (node (node (lf 10268885140) (lf 17181925384) (lf 10268885140) (lf 10268885140)) (node (lf 100344827939107644646129676) (lf 1153029269094957112) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 202317522370640) (lf 12080144436)) (node (node (lf 34637770711055) (lf 891820488761327684) (lf 34637770711055) (lf 34637770711055)) (lf 103367511432038389123694614) (lf 9445872513900345131196) (lf 1135030262339436640))) (node (node (node (lf 2617319431) (lf 109963377180726) (lf 2617319431) (lf 2617319431)) (node (lf 94905178124558540946620442) (lf 1062958370958917640) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 53332689952801) (lf 3359035)) (node (node (lf 99516339658901) (lf 1135024762163740718) (lf 99516339658901) (lf 99516339658901)) (node (lf 963880284776317062) (lf 1107976775717404704) (lf 963880284776317062) (lf 963880284776317062)) (lf 16040911047) (lf 3309943)) (node (node (lf 846763051944411276) (lf 1130538756333289492) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7449747527) (lf 9076689904751377694788) (lf 7449747527) (lf 7449747527)) (lf 16980549813) (lf 15033720928)) (node (node (lf 31339638579221) (lf 1130533262801600592) (lf 31339638579221) (lf 31339638579221)) (lf 6510272537) (lf 141304359002337) (lf 139648178307096))) (node (node (node (lf 9740205143286557491204) (lf 123158724870216) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8389107765) (lf 7674584201973245181964) (lf 8389107765) (lf 8389107765)) (lf 106994141370981130044981282) (lf 3260743)) (node (node (lf 10256777027746147745798) (lf 1008918473160097856) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 7047028805) (lf 1071986461069115424) (lf 7047028805) (lf 7047028805)) (lf 9224444023324234301610) (lf 3473791)) (node (node (lf 1351717) (lf 135247849324571) (lf 1351717) (lf 1351717)) (node (lf 123709085556937) (lf 9076861048134287851600) (lf 123709085556937) (lf 123709085556937)) (lf 17114783927) (lf 98966985769012)) (node (node (lf 6936804533563976614036) (lf 1130538762238869612) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 614427) (lf 3326217) (lf 112160655638556)))) (node (node (node (node (lf 1204357) (lf 12214255660) (lf 1204357) (lf 1204357)) (node (lf 9076653869361651925142) (lf 107756703186952) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6241820749) (lf 3227941)) (node (node (lf 13758603405) (lf 1008906378532012076) (lf 13758603405) (lf 13758603405)) (node (lf 11806208975238779568160) (lf 1107966880112705556) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 7315693637) (lf 3391835)) (node (node (lf 31337759301641) (lf 107762541953032) (lf 31337759301641) (lf 31337759301641)) (node (lf 1053954476615417994) (lf 9076734923155465437220) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 8523735087) (lf 89620667007004)) (node (node (lf 1908921) (lf 1130512370469748792) (lf 1908921) (lf 1908921)) (lf 134704470204565) (lf 1040507) (lf 1008918477656555596))) (node (node (node (lf 2483200005) (lf 15033172014) (lf 2483200005) (lf 2483200005)) (node (lf 12416622745) (lf 1062950674377408520) (lf 12416622745) (lf 12416622745)) (lf 1826911) (lf 3457327)) (node (node (lf 29139004497941) (lf 963869282075574318) (lf 29139004497941) (lf 29139004497941)) (node (lf 97926681115941660810297348) (lf 1153035863883120662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449944167) (lf 3285391)) (node (node (lf 12349284500) (lf 1130537656284774412) (lf 12349284500) (lf 12349284500)) (node (lf 112713566560397) (lf 1153035866164822072) (lf 112713566560397) (lf 112713566560397)) (lf 7852679219) (lf 548928)) (node (node (lf 1466419) (lf 1130533261996294212) (lf 1466419) (lf 1466419)) (lf 122609976533143) (lf 2089087) (lf 85772107743256))) (node (node (node (lf 4764917767) (lf 123157516910646) (lf 4764917767) (lf 4764917767)) (node (lf 1564851) (lf 1062963868517138440) (lf 1564851) (lf 1564851)) (lf 141302345474257) (lf 3506491)) (node (node (lf 117110136316053) (lf 8265060178308352278580) (lf 117110136316053) (lf 117110136316053)) (node (lf 1646665) (lf 140749836845088) (lf 1646665) (lf 1646665)) (lf 15503777959) (lf 3219847)) (node (node (lf 8117414155484147122316) (lf 1130512368188047382) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12322920488879407054862) (lf 1153035866970128452) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 9298262528114529304756) (lf 17046986878)) (node (node (lf 33538930286629) (lf 1130533264412213352) (lf 33538930286629) (lf 33538930286629)) (lf 5704851481) (lf 3195139) (lf 83567179055128))) (node (node (node (lf 2885804043) (lf 117661435084876) (lf 2885804043) (lf 2885804043)) (node (lf 12685058205) (lf 1153030365653811212) (lf 12685058205) (lf 12685058205)) (lf 1876163) (lf 3440973)) (node (node (lf 118207768879251) (lf 7822338331533634011208) (lf 118207768879251) (lf 118207768879251)) (node (lf 5436416009) (lf 1108016358136594464) (lf 5436416009) (lf 5436416009)) (lf 8389501005) (lf 10939990040)) (node (node (lf 15369412773) (lf 1062939682415673380) (lf 15369412773) (lf 15369412773)) (node (lf 123159329734856) (lf 9003083094431732973676) (lf 123159329734856) (lf 123159329734856)) (lf 17249001717) (lf 1144013272338382900)) (node (node (lf 9002857884217955877012) (lf 1130538762373087342) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1810635) (lf 3162383) (lf 138548935098396)))) (node (node (node (node (lf 1335431) (lf 14227767340) (lf 1335431) (lf 1335431)) (node (lf 35737953558581) (lf 882795691481792520) (lf 35737953558581) (lf 35737953558581)) (lf 6241755165) (lf 3211559)) (node (node (lf 1215997189164187654) (lf 1008916274136809516) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 565315) (lf 1153035863748902932) (lf 565315) (lf 565315)) (lf 6778560549) (lf 3375457)) (node (node (lf 31337759285257) (lf 138002668584968) (lf 31337759285257) (lf 31337759285257)) (node (lf 59928820162629) (lf 7305793449980110340134) (lf 59928820162629) (lf 59928820162629)) (lf 17047609578) (lf 954852741669879836)) (node (node (lf 128654337392778) (lf 1062950675384467512) (lf 128654337392778) (lf 128654337392778)) (lf 1098995421161226388) (lf 2056427) (lf 1144026463994478659))) (node (node (node (lf 11074117765) (lf 109963242962996) (lf 11074117765) (lf 11074117765)) (node (lf 516157) (lf 1044942872669356040) (lf 516157) (lf 516157)) (lf 778327) (lf 3424565)) (node (node (lf 83418980840616371656237074) (lf 1144014369366392878) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 7822338331541218279556) (lf 9076861016248450646038) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7449927719) (lf 3482023)) (node (node (lf 1286299) (lf 1062934733740933134) (lf 1286299) (lf 1286299)) (node (lf 130306155323533) (lf 1153051259327840312) (lf 130306155323533) (lf 130306155323533)) (lf 9224480056519836713138) (lf 13691543628)) (node (node (lf 3691405331) (lf 1130533262130511942) (lf 3691405331) (lf 3691405331)) (lf 999917328870719638) (lf 115457101795695841518534718) (lf 100065759117336))) (node (node (node (lf 13355835527) (lf 14227767360) (lf 13355835527) (lf 13355835527)) (node (lf 9224227824150015983770) (lf 1099008059235991560) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 140752589668560) (lf 3408193)) (node (node (lf 7822122132367603810436) (lf 9298059833138968330294) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 5436416071) (lf 1062958370958917664) (lf 5436416071) (lf 5436416071)) (lf 1908967) (lf 3441021)) (node (node (lf 53330676293657) (lf 1130534358420930582) (lf 53330676293657) (lf 53330676293657)) (node (lf 6510223437) (lf 8560226107782356140102) (lf 6510223437) (lf 6510223437)) (lf 13798732086116386258998) (lf 10939269164)) (node (node (lf 64325524299813) (lf 1071986461069115419) (lf 64325524299813) (lf 64325524299813)) (lf 1549291054011318296) (lf 3482023) (lf 918817891968090136))) (node (node (node (lf 13624500363) (lf 123159530176596) (lf 13624500363) (lf 13624500363)) (node (lf 1564735) (lf 1107963581577822222) (lf 1564735) (lf 1564735)) (lf 1892547) (lf 3359055)) (node (node (lf 819738705199775878) (lf 7896161338824648720460) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 128106595147973) (lf 7674593222366639472676) (lf 128106595147973) (lf 128106595147973)) (lf 139104127639757) (lf 89620398735384)) (node (node (lf 10847144907794593103878) (lf 1130511269750145062) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14430134419) (lf 1153056760375722092) (lf 14430134419) (lf 14430134419)) (lf 17249001657) (lf 116559171977280)) (node (node (lf 34638441930791) (lf 140746883694600) (lf 34638441930791) (lf 34638441930791)) (lf 1827019) (lf 3162391) (lf 1008892084880785436)))) (node (node (node (node (lf 7158066364012550996100) (lf 17046683692) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1405154423445291032) (lf 1071946878649925640) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 16980386013) (lf 3375405)) (node (node (lf 1712269) (lf 1144026463994478636) (lf 1712269) (lf 1712269)) (node (lf 1614019) (lf 7674584207470803320854) (lf 1614019) (lf 1614019)) (lf 15638241445) (lf 3514795)) (node (node (lf 2214797321) (lf 138004682096648) (lf 2214797321) (lf 2214797321)) (node (lf 100344827939109294114947140) (lf 1153035864956862502) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449944145) (lf 548908)) (node (node (lf 11068316684945203691532) (lf 1130538758749208632) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 7986667591) (lf 14020088513050138345532) (lf 1008923977362178134))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (node (lf 516147) (lf 1107993268392067080) (lf 516147) (lf 516147)) (lf 17114603743) (lf 3178809)) (node (node (lf 99516071190675) (lf 1008918473160097838) (lf 99516071190675) (lf 99516071190675)) (node (lf 1630279) (lf 1071946878649925664) (lf 1630279) (lf 1630279)) (lf 16040927463) (lf 3162487)) (node (node (lf 18143888187405) (lf 1130517865612050452) (lf 18143888187405) (lf 18143888187405)) (node (lf 8117504253868195217548) (lf 8560181070686570725444) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16980549875) (lf 14228676692)) (node (node (lf 16308953267) (lf 140750776918086) (lf 16308953267) (lf 16308953267)) (lf 6510272597) (lf 9445881521099734106302) (lf 116558433779736))) (node (node (node (lf 891803995751956615) (lf 17046683712) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 4362575901) (lf 140753863868424) (lf 4362575901) (lf 4362575901)) (lf 827427) (lf 3547567)) (node (node (lf 7822230220957885309060) (lf 9371954895824997842998) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 57729259986953) (lf 1107999865461932064) (lf 57729259986953) (lf 57729259986953)) (lf 7449976939) (lf 3359103)) (node (node (lf 1351843) (lf 140754333909014) (lf 1351843) (lf 1351843)) (node (lf 794705) (lf 9076861042636729712710) (lf 794705) (lf 794705)) (lf 16577880279) (lf 123158389325868)) (node (node (lf 101716973625493) (lf 1130537662727225452) (lf 101716973625493) (lf 101716973625493)) (lf 761883) (lf 3211529) (lf 98966515908636))) (node (node (node (lf 24740957888517) (lf 138552827412566) (lf 24740957888517) (lf 24740957888517)) (node (lf 4228309039) (lf 8707538824106122330132) (lf 4228309039) (lf 4228309039)) (lf 1925283) (lf 3391829)) (node (node (lf 963870386017198214) (lf 9372081008709192351820) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1044949476249747652) (lf 7674728330355460833316) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 130307833233612) (lf 918817891968114712)) (node (node (lf 12416508069) (lf 1062940781927301158) (lf 12416508069) (lf 12416508069)) (lf 5704818709) (lf 16443580601) (lf 139648916504640)) (node (node (lf 65424633258023) (lf 828743699054886920) (lf 65424633258023) (lf 65424633258023)) (lf 2056395) (lf 3391773) (lf 7822338307344378200092))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9371954881531346681884) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 135801968320663) (lf 1062931982679457800) (lf 135801968320663) (lf 135801968320663)) (lf 6510321741) (lf 3277089)) (node (node (lf 13758472331) (lf 963869282075574316) (lf 13758472331) (lf 13758472331)) (node (lf 35738222010401) (lf 1062930883167911956) (lf 35738222010401) (lf 35738222010401)) (lf 7852597349) (lf 3293529)) (node (node (lf 18143619768329) (lf 137998775795720) (lf 18143619768329) (lf 18143619768329)) (node (lf 15772262603) (lf 8707800041680603316260) (lf 15772262603) (lf 15772262603)) (lf 1040495) (lf 10469269532)) (node (node (lf 1515685) (lf 140748629696550) (lf 1515685) (lf 1515685)) (lf 117112149942421) (lf 140753999036600) (lf 1144024264971190339))) (node (node (node (lf 4630585349) (lf 13690830894) (lf 4630585349) (lf 4630585349)) (node (lf 12416639129) (lf 140748628738056) (lf 12416639129) (lf 12416639129)) (lf 16980353229) (lf 3522861)) (node (node (lf 7748434236364146507923) (lf 1135030259721961516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 46734412161093) (lf 1153022669743390742) (lf 46734412161093) (lf 46734412161093)) (lf 16443547813) (lf 3260777)) (node (node (lf 101165338640532) (lf 1130484879725854732) (lf 101165338640532) (lf 101165338640532)) (node (lf 100344827939109294114897932) (lf 8707755016679445807160) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 202317522337872) (lf 12215148598)) (node (node (lf 61026049777679) (lf 1130512371275055172) (lf 61026049777679) (lf 61026049777679)) (lf 135804116164807) (lf 9445872513900345000124) (lf 1135030264486920288))) (node (node (node (lf 4764803079) (lf 112162400469046) (lf 4764803079) (lf 4764803079)) (node (lf 1564861) (lf 1098987168514752520) (lf 1564861) (lf 1564861)) (lf 6510223393) (lf 3391803)) (node (node (lf 117108525703317) (lf 1144037459110920238) (lf 117108525703317) (lf 117108525703317)) (node (lf 1035937878814244998) (lf 1062950674377408544) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16040911015) (lf 3342711)) (node (node (lf 990878240020267148) (lf 1130494776001740822) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5436399631) (lf 1153030369411907652) (lf 5436399631) (lf 5436399631)) (lf 16443547861) (lf 15033172035)) (node (node (lf 64325255864371) (lf 140751448268880) (lf 64325255864371) (lf 64325255864371)) (lf 5839069209) (lf 17249067233) (lf 83567179038744))) (node (node (node (lf 1188989885655097350) (lf 138551887888456) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 4094009373) (lf 1153011673955860492) (lf 4094009373) (lf 4094009373)) (lf 1892581) (lf 3293511)) (node (node (lf 84023517546404981246148614) (lf 1008922871206674496) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4899512329) (lf 1099008059235991584) (lf 4899512329) (lf 4899512329)) (lf 1941613) (lf 3506559)) (node (node (lf 29140078338053) (lf 135248185573408) (lf 29140078338053) (lf 29140078338053)) (node (lf 14027432137) (lf 1153051260938453072) (lf 14027432137) (lf 14027432137)) (lf 16577650871) (lf 954862087988478004)) (node (node (lf 9002857885867424759972) (lf 140753326931995) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 104576584825608356753915930) (lf 3195149) (lf 116558702215196)))) (node (node (node (node (lf 1335429) (lf 524332) (lf 1335429) (lf 1335429)) (node (lf 9076626847213796245654) (lf 129749620097032) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8389369941) (lf 3260709)) (node (node (lf 112710479093893) (lf 112155286831148) (lf 112710479093893) (lf 112710479093893)) (node (lf 1441187619047702560) (lf 140747420729364) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 7315693605) (lf 3473755)) (node (node (lf 1677910025) (lf 138001863180296) (lf 1677910025) (lf 1677910025)) (node (lf 1679437) (lf 1153035864822644772) (lf 1679437) (lf 1679437)) (lf 139654017663206) (lf 89620667170844)) (node (node (lf 127555698213028) (lf 1130531062167699512) (lf 127555698213028) (lf 127555698213028)) (lf 1098999269653364932) (lf 2072827) (lf 1008918479804039244))) (node (node (node (lf 4630683653) (lf 16912449582) (lf 4630683653) (lf 4630683653)) (node (lf 1515701) (lf 140749836845064) (lf 1515701) (lf 1515701)) (lf 6510338135) (lf 3506479)) (node (node (lf 46731190542357) (lf 1008905279020367918) (lf 46731190542357) (lf 46731190542357)) (node (lf 117111747322053) (lf 8707908120375079010326) (lf 117111747322053) (lf 117111747322053)) (lf 7986815079) (lf 3375473)) (node (node (lf 1269787) (lf 140747891376140) (lf 1269787) (lf 1269787)) (node (lf 121510062301381) (lf 8707908139066776682552) (lf 121510062301381) (lf 121510062301381)) (lf 16443662515) (lf 13423108168)) (node (node (lf 3691421747) (lf 1130538759554515012) (lf 3691421747) (lf 3691421747)) (lf 135804653068439) (lf 14093884496544902529086) (lf 10200907800))) (node (node (node (lf 4765048839) (lf 138550679928886) (lf 4765048839) (lf 4765048839)) (node (lf 2056383) (lf 140751447654408) (lf 2056383) (lf 2056383)) (lf 123709958095056) (lf 3522875)) (node (node (lf 117108525670533) (lf 9298167918430513791028) (lf 117108525670533) (lf 117108525670533)) (node (lf 4899528773) (lf 1062957271447273504) (lf 4899528773) (lf 4899528773)) (lf 9076870068535266164902) (lf 3375485)) (node (node (lf 35736342732825) (lf 1130531059885998102) (lf 35736342732825) (lf 35736342732825)) (node (lf 12322920488879407022094) (lf 8707908145663846449220) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 2023543) (lf 17046683715)) (node (node (lf 31339638464533) (lf 1130534363923857512) (lf 31339638464533) (lf 31339638464533)) (lf 6510157849) (lf 3219847) (lf 1008889885857529880))) (node (node (node (lf 9597722763) (lf 123158993305676) (lf 9597722763) (lf 9597722763)) (node (lf 16980091061) (lf 9076861010750892507148) (lf 16980091061) (lf 16980091061)) (lf 1876131) (lf 3457357)) (node (node (lf 100615582834823) (lf 8265060189303468556360) (lf 100615582834823) (lf 100615582834823)) (node (lf 57729796874249) (lf 140753461166112) (lf 57729796874249) (lf 57729796874249)) (lf 8389500973) (lf 10201096216)) (node (node (lf 15369281669) (lf 140748495478820) (lf 15369281669) (lf 15369281669)) (node (lf 5839167571) (lf 9076870070726705397868) (lf 5839167571) (lf 5839167571)) (lf 16577896681) (lf 1135007172595253302)) (node (node (lf 9002857885867424645268) (lf 140754334629998) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2056413) (lf 3424531) (lf 139648446742556)))) (node (node (node (node (lf 1597575) (lf 14362001452) (lf 1597575) (lf 1597575)) (node (lf 31339772813337) (lf 891802890870751240) (lf 31339772813337) (lf 31339772813337)) (lf 8389369885) (lf 3260711)) (node (node (lf 9597698182) (lf 1135017065582231596) (lf 9597698182) (lf 9597698182)) (node (lf 581699) (lf 9076861015148939018260) (lf 581699) (lf 581699)) (lf 15906709733) (lf 3408225)) (node (node (lf 1677893641) (lf 138004279394312) (lf 1677893641) (lf 1677893641)) (node (lf 44535388872717) (lf 1153029267886997542) (lf 44535388872717) (lf 44535388872717)) (lf 17047609574) (lf 1008895937198424092)) (node (node (lf 24741897609229) (lf 1130533261190987832) (lf 24741897609229) (lf 24741897609229)) (lf 1098999269653250196) (lf 2072701) (lf 963886881576763476))) (node (node (node (lf 13221601413) (lf 112162266251316) (lf 13221601413) (lf 13221601413)) (node (lf 499763) (lf 1062957271447273480) (lf 499763) (lf 499763)) (lf 8523604055) (lf 3506485)) (node (node (lf 83418980840614172431630340) (lf 123151745286190) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8412634141899923931268) (lf 1153051257046138902) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7986798663) (lf 3539313)) (node (node (lf 1269907) (lf 140754333843470) (lf 1269907) (lf 1269907)) (node (lf 130306960629957) (lf 1153052358839484472) (lf 130306960629957) (lf 130306960629957)) (lf 2007157) (lf 13690830915)) (node (node (lf 12282405043) (lf 1130534361642156102) (lf 12282405043) (lf 12282405043)) (lf 1108007568553951382) (lf 141304358887647) (lf 10201071640))) (node (node (node (lf 11208417415) (lf 14362001472) (lf 11208417415) (lf 11208417415)) (node (lf 1548349) (lf 1108015258624950280) (lf 1548349) (lf 1548349)) (lf 140752589652176) (lf 3473729)) (node (node (lf 7822230220957885309074) (lf 9371846809433940754486) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 44535120453641) (lf 1107994367903711264) (lf 44535120453641) (lf 44535120453641)) (lf 1908965) (lf 3473789)) (node (node (lf 1297089471455658008) (lf 1130537656955863062) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 663629) (lf 1153035867104346182) (lf 663629) (lf 663629)) (lf 13798700558169410289718) (lf 112161125400620)) (node (node (lf 64324987297813) (lf 1071986464089030764) (lf 64324987297813) (lf 64324987297813)) (lf 778333) (lf 3514795) (lf 1143997876692058136))) (node (node (node (lf 7453250302387237781643) (lf 138552693194836) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362592311) (lf 1153022669206519822) (lf 4362592311) (lf 4362592311)) (lf 1892515) (lf 3457359)) (node (node (lf 963853893275631750) (lf 9371900864724097204300) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 128107132035271) (lf 7674674287159932289060) (lf 128107132035271) (lf 128107132035271)) (lf 139104127590605) (lf 83567380529176)) (node (node (lf 10847144912192639614982) (lf 1130512369261789222) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1744981) (lf 16577798329) (lf 116553870237760)) (node (node (lf 31339772698647) (lf 140747017928712) (lf 31339772698647) (lf 31339772698647)) (lf 2056415) (lf 3277079) (lf 918820090991345692)))) (node (node (node (node (lf 1089541) (lf 12080021550) (lf 1089541) (lf 1089541)) (node (lf 1405158271937331224) (lf 140748494503944) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 15101304989) (lf 3391789)) (node (node (lf 13959807116) (lf 963886874261880876) (lf 13959807116) (lf 13959807116)) (node (lf 1630403) (lf 8707601875600417259542) (lf 1630403) (lf 1630403)) (lf 16443613413) (lf 3539297)) (node (node (lf 3825475609) (lf 138005084798984) (lf 3825475609) (lf 3825475609)) (node (lf 100344237589254090412032012) (lf 9076861025044543668262) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7315726417) (lf 1335342)) (node (node (lf 11068532865973856059428) (lf 140749837656120) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 5839052823) (lf 114852565098911132447113276) (lf 1135024764781297750))) (node (node (node (lf 1105927) (lf 138550545711156) (lf 1105927) (lf 1105927)) (node (lf 516139) (lf 140750642249736) (lf 516139) (lf 516139)) (lf 17114587351) (lf 3211577)) (node (node (lf 117108257235091) (lf 1144026463994478638) (lf 117108257235091) (lf 117108257235091)) (node (lf 98531217821732469624815622) (lf 1107975676205760544) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577798375) (lf 3211639)) (node (node (lf 85837127663781805736280084) (lf 1130531059751780372) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8707800064226900869260) (lf 8707755023276515573828) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443662549) (lf 14362632278)) (node (node (lf 8929043885775664726162) (lf 140754334302278) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 5839167561) (lf 9445881521099733975230) (lf 117657945423896))) (node (node (node (lf 1188963496369373188) (lf 112163608428616) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8389140541) (lf 1153003977374351372) (lf 8389140541) (lf 8389140541)) (lf 942183) (lf 3195205)) (node (node (lf 1237015) (lf 954873077803057216) (lf 1237015) (lf 1237015)) (node (lf 5436416069) (lf 1062977062656868384) (lf 5436416069) (lf 5436416069)) (lf 16040960235) (lf 3383707)) (node (node (lf 1368227) (lf 138001863180320) (lf 1368227) (lf 1368227)) (node (lf 5436448841) (lf 1153055658313941062) (lf 5436448841) (lf 5436448841)) (lf 16577880247) (lf 138549404860460)) (node (node (lf 134702591025301) (lf 1108015258624950299) (lf 134702591025301) (lf 134702591025301)) (lf 778315) (lf 3227913) (lf 100066027552796))) (node (node (node (lf 42334217805837) (lf 139652339056726) (lf 42334217805837) (lf 42334217805837)) (node (lf 8523341879) (lf 738671705165398036) (lf 8523341879) (lf 8523341879)) (lf 1990819) (lf 3424597)) (node (node (lf 963870385950048390) (lf 9371954912317672259668) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127556839325892) (lf 1153029267752779812) (lf 127556839325892) (lf 127556839325892)) (lf 138554371817676) (lf 954852741401444376)) (node (node (lf 15637733541) (lf 1130533259983028262) (lf 15637733541) (lf 15637733541)) (lf 7852433429) (lf 17248886969) (lf 139646432993344)) (node (node (lf 65424633159703) (lf 1071938082556772360) (lf 65424633159703) (lf 65424633159703)) (lf 1663131) (lf 3473693) (lf 7896125283639350624284))))))
set_option maxRecDepth 524288 in
private def p20427 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x117422c8c8f83ee05da643c29d006e321a646cc7d18ea30ee0ad8c3a99170dd41db4c89852e07fc1d18c7f18eb31d43334c8786720ada642c0f302551af619584008ab7156c24044b7808e31f2073c10f096e039a350c6510d8d119636686a108c917de36586bc81cf011c14b839f057e198c33286cb0d5a176c2fb80e699072c2c2bc8b0e98db056c0228c3b897230ea034c4df09f9019e033800100d130ae14a80270559309626f851281f7048c07d465f960a31b432f8af7180f15fc587465f89820a7c09084d709b20b241cc865f0002007c013806715fa179415c865106ee1a241e8465f8242301c1bb8b0f0af22c2c1bd837f15fa309454845599856197a2aac55908be1552640c027077531b66368b0498ff056c25d81769867056c08681f71866019a636cc7f0aee2c040238b0d18fa198c36585db18d931fe580804715ee048403385e50ca219a463e8c7b98f62c3263ec297096e0e7415f4c7b8ae62c3a63cc6a909a531de0ef80d898eb1a4c30c4c73890a134a638c4c30ad611e428c4c6f983e1a8a636c0671573047455c43bb852a12441bd82ac87730ee41f983ba9727016c5c94c6b86e20eda634c37d05592e5614e8b9498cf010c073c0e70006019262ec1ff18b92996012802114c9319614b82bf01ca315c33243a3896e0e8c15f4c639892011c630c6a900ca084634985e2841f083c12682109833056460c4c5d82b6317262fc15b02ea30c40324c5d8966012c0bb4c5b853e0b0a62cc15b014204140fb817701ce185c62bc6ad0bed07be02a82c683d707bc12481ea98ab1064629c43b089d3146063842507251afe23285530d421b3435f488b84be096412d888a989f0fbc1f482830b7d03f60908117150103e607e801301f10e262b28388989b029406945038832113a27fc50308d213fa625c6d70c471ad431146278cba189a624c4b109a5311e587856d161531160c881aa988712a40b84c41870e1002368c1ab0da21b4c3154c3f89420ce42814b8d835616345c6461f8ca21aaa265c4cb0c3d2efe2508bbe82d30564014819b02d130f605280d88dc703440f444cb8da61b8222bc4cb02f1115622b83e908a9193e374863b848a1974327453584021b8c364863a829704d40a5437386e614d235cc6cd0d7130ee0fc8176987300542404c37852e013c15f46bb8c1e1ab435d4c3582be131c2404c3382ee30c628b85da985f16dc28a4c2d80c6182e3058c2b8d9a1772614c5170d45309e33186cb0bb519fe364867e970f162c5c345318902164c2988400984b00ec15c4c2384f20a2a610c25f0b310aae14a82aa983f1b2c3314c1d82b205a22ccc58b0b31306e2c582650b310b8614a848905c20aaa60cc1cf091600b40b54c1789120b942694c15843a184c365863c9827029406a4c1188420abc19e4c0f8b2210fc2b485be97f709e45fd4c0d84d213cc2ce43d988920a3c193c69b0d3a1962190c32107b20c9a2e7c58f0846150c2d545a9882613b45c340dd884e16a206bc0d7001a03722e6c03b0569001e00385cf0b990c36270830c859701641654c0b8b22156c2df83f30a69302622485b317061a52165c29f0762132416542b389360aca603c06907a22f942f04c05891605a21c4c2830b790e161c283890801300e1bb82b888b7155c22d84d2980310841a04bff8a9216125fec03b01b12fee12f828e97f300ec1c680d883c3129401e81e102e11a165f5863e8ba3174434283d081f7029407d45c18b221702320c6ad0c812fde14e815d007a00725fac37108012fce17a8be697e3128419b82ba97df2fbc26945f18d9a17c25f7cbeb0d492fb6254803d056d2fae366860a97d30bdc5f3c4c117c101de09c807697cb1ab43424be3853e0b125f0c29f058d2e4e14f8be08cef2e4c33b4be1899a0b1a5efc15f02f10d9605280f4819f0d9422740c1819e030400e40bf817e032c00e4149884a05225eec42107212f6e14f82ca97b32f242244bd7853e13341654bd582be13340bc4bd38b8e170c47445e98d8217a25e8c61d0ceb1b7c33a45f38d5a17ca5e7c58f0b512f36366865e97971b4c30f4bc9970a1a5a340c69d0d012f0609a8bc0978f13641814bc188562f022dec5910b792f162698bc38cbe1b343524bc184e2052a5dfc4df09f51b7636e8524977b18d436486d49777175c36c45d38da213bc2e986b10a512ee629386dd8dba1b7c35746b3974e13bc36b85250bab17543594ba784ce2e9a5dbcb830d9d2e062c6850717012e662c58b98976b2e8c1464bb38caa17f636985fc97632e8c145489784be096c44b4baf8caa18ce3698632975b0a7c2628bab80b20b1a5d4c4ef03412e9e20b84ef0b392e960988417027d2e8e5c2865497431f8c3dc8835173f09b40628290973b052c0a3826d01b12e6e113812a9733105c2cd4b97819a04b25cac4a50571145e36586128a2b145423885168cb71ba414585d98bb2196a318c5d90c612e365c685b297271ad43724b91844e03bc0954b8f83562e36372862d8d6a18b2314c6df0c512e2e052801c97130dc41c94b878a4a16743588b858da61b425c1c6df0db92e0613d84390b662dfe14786018dba1b7c32945d78bae1802149c35d086211220a4c135018e0522148c135029108d6149823505212df6098840b04ba054c09f4b7b8a16149a5bcc30706752dde10c82770521) (ReplayFast.packedGroup 6 0x169a2d2c58f0b49168e2c785a285930a7c16441bf82c606fa2d5c58f0b551b2e1358b98856f0a7415b46bd89923282355c283181d19f602d8bd48cd30a745f6466786660ada331c1c11899081617282048c9b12240bbc4b302b6039c0bb461b814a31da22dc3e7048a116c34841fb85ca07ea162c29f07320b122fcc02f03f517d62628be08bc71284643445b8d3a19321d4c6510c350ae61f583b2840b00bc60b8bc303f5077e2198c0882f330ec073cc2909a5039650c80e705e2039207dc6d30cf9039650c820515ea0114073820515ea12cc0ef829f01f6286422d8a9101ca2a741d483ad02f22bf42fc86a90d26178c55c806682f3039c55c8b0481cb28640bc820515ea039c259810f160a2bf407284d318e6121c5838b0b161e299415c806481cb286407d810f07321a8c35486cb0d2617d42f180650006039222dca1901f605e41cc8c830bca1944344866917550ae62f186930c3231742b88b0c840b06040bc41fb852a122463441df81f60e6450c80e709a22c0418082970962011c15f86670cc61a4c36586a90bb60b1c6418b0b1522312460b848315fa0a7401d82b882f303ec1cc8a1901ce2bdc09081df03f600fc022804315ea2a740af84cd07622c340bc81f1194e116a0fdcaf703be0a7c50c812101ce03ec10281fb07520ec41d68b0d095e2c1457e87830bf300ec073896b12d2134c6398483090e2c1c585838d05762fc435e41fb95ee077c07384d103f6016c0c741fb81f6039c57b81df14322a740fd8b0d0d5613245fc85f9095a12cc5848af502f215a428a4bf9943204843c1c6a90d26178c03346ab81ce134422bc15f031d081657b81df1432039c07d83991522320c2f285e30ca21a4c30c8205076201645868c3b08b62bd40f88bd4840b03ec1cc8a1915ee04845488c830bb61b2c2fa8a9d014203920efca190242039c07d839909a22c0418082970962011c15f8b050cce198c57e86930d961aa42ed84d318e601942418b07190e299207dca1901ce115c6018205161a12bc5fc8123014a1e0c02c818101f62bd40f8815b008a05dc30d86510d56077a3c1cbf901ce081458684af1806115c50c84d116020c040238c7d073a199c3c1869304521aa407d8c1709a60b1c0048afd09060ae45854bf988ae28640c08af5008a28641028b0d1522039c2578457190617943288bf8961f30fc2d08b0e840b300c22b820518822a4409180f89883115c50c80e70ae206045858af5090e12cc161c04509a60b0c6414c03953a2864087845718062bd4620806698c32ecc1444c4181ce12cc2f285e30ca21a4c355861909a631742438b0d0ae22c2a601c18108ad2f5e14b8c96960b009c6308c1688af039c2688457031d07ee1d081fa88af115c341c05b17ad0e2e1c58c408bf3039c58284d288af286457b812101ce13445808301008e17e454e8683161a081c57a845700cd1a0e02380e70962048463e839d0cce198c3c186930d961aa42ed868309a6305c03283d109062bf400f8c028bf328645808121073e31920fdc1fb021a116c32885f888b712bc22d42ad852a0ab2654c15b02ed323e0ad84b3191d319607384b1052e286402382bf0cc61b2c2ed80650006319222bc15b01ce12c42f285e30ca21a4c355861902ea31cc583850b1612130c612420780ae057c103845688b71aac363845a8bf317942fc8c66994f19442f2806697f31aac26984871755077e60b84d315fa121c58581df17f1320e0118c47822e01925d5cb0b0af62c3a582c487188d187e02a8bda858f121c62442c38c3e17920ffc55900c9039e64180e7059a2c14260829f17560b0c582857d161615dc586852b058e12e40ad804b074207fc2ab86c30d5a185c0bb4ca59862017a651c2cd17c12eae5d58a9c99430a7c02c83b105910b1e5828c8309820a7c07382cd058e2bd262cc04b18b10e9e21083928587328457a8af719060a7c07382cd160a28640228ca30012016454e81f705862c3425c83a105ce1a8462c8afd16162a4424d82b9871a0ae2161cca3002a002450c8b051906130414f80e7059a25ac4b482e715fa126c15c82b708420b0c1d383ab0aba100418384808587320c14f8b0501ce0b3416146a1808a12e43504ca39906039c1668be7160932865828c8309820a7c07382cd058d327e14f82c780b60b1a64ec11503a6301a641cb0101ce0b6c50c4c0783f2305461d45ed8d9617b232fc019012d191636f86450489039e582865f007e039c02d805915ea2a7450c8c070aee15f45868b0b021e07fc25c83a10a56155c36386510bf203a2309c6130d96176c0334c0780b2016c57a8a1915ee00fc54e8017186612e458684b5161214542b184d90587130416140e7960a197c60380e68cd3045c1bf83d081cf2bdc580803f1432320c09080e715ea31d454e8b010976286414b803f00ce17942f186510d2619a430c82bf18fe0e6463dc1f101f131d61cf8c7481cf2bdc02b8a9d160228640738c7a892f125c0344c8395ee2c0409580571905326e23c851298eb0a5c63a40e783f6039a63ac4bb18ea32660fb8c7e992f0e7c15f465f8cbe2862350cc3b0a56155c350861a872f159c1074395872a0fac1cb4c8d809e3232641caf518f612ec027839d03f231f433386930d8a155c2958c82992b0a7415c4c7598ea0afa649c425028d324636585f488bb)) (q (ReplayFast.packedGroup 6 0xb9c5eb407194ae30145998a97004629ec020811500be01c45b585dd17d606246648b1280e330145998a5714f6010454b8023022a017c2f086410bba2fac60c8b1319aa2d4401e84a900e208840e0817080e3295c53d8a97180a2ccc64f8b1f0082008c08a805f0bb6145c65485dd17d630645898cd516a217c45b282ef095200f40f98175034a068c10886a916de14144ef89e513c2278c269848716ea2dcc0b881e103b6333c03c807115d2095414385b90c8e19142f786230d9e1b840ce85990b5e15144554ccf94f62a5c6028b33193e2c7c52b80410046045402f85db0a2e32a42ee8beb18322c4c66a8b51013e17c6254803d14ae008c020811500be178432085dd0be2179c04e8ae914de04f40358081061e333c15d821519a1335652b8c0516662a5c0118a7b0082045402f82110d52334a050c5db19220282669c2e91609333e01e8ccf0b9933461bb80b8999f07041104c0594ae2a5c6028b6b193e2c7c178833f0966084435484d30916061c5894cb7895232da666c60b02d52ea617a82f9175114be29781be999717745f58cc998ca318a656c03705690eb61d68bda861b12a401e82ba80e701cc1864c9f993e060c5b54c9f96de131c53d8a57195a332416682dd193e2d72664ca57008205ec5898cc7804a018a662c02700c932b66568cbd82f62c4a656cb6f098e122c6188b5d00b6328c5b78a57098e122c01285dd17d605ac0e08181166631945b98c3116ba19f402d85e118832f94355cb6f14ae2f6c2898515073211e423486ab02420f441bb85c30a9930c610886a914ae0b746244b6f96de32b452b86a9042231025b7cb6f195a30c45b58cbd1626122c25684d2998731e4660c0210082018a65fc0a503ba036265eca5716de05ec58f8045197a176c28b8c3116d6142c54e4cbd995a32ee52b8c419882019a65cc02100c532de01e8c94996b176c659cc1f173932c602180210d5232be1088062995b295c61882f116d531e61088c78992f0bcc64b4cab82060192652c38d058e2dca650c18718522cca64ec49b05f2325a64cc03b1571325e01b866699272fcc5a84c8985da295a603c49b180d321e1738b5098ef295c012818b162531a602d8bf298cb07446344c3196de295c62f8c3114de00840c6818316662c7c25a8c65059a31dc53d81a702ea1864108805f069204345ae8ab518ff01645f34c7794ae30245ae8c0d05da2d92632c183163e295c6188a6f0042317c6324c75892a0aaa632cb6f096a295c03185db0a2e3192606c4c1181931a6249816a862f125418b4c658a1605d2631cb750af22dca342c6850439317e52b8045189b060c58f4c43896a05d2620ca57023a2ba2618c18d166630a45b78183163e12d452b804503122c4c6188175034e026453d4c3194ae00946524bd594ae2f54169803716a130a60908a568afb124c2be4c0f896a01140d38063186205d22bec57d16e5303617b81ee98130b6c52b4c0785ea0ada602c57f16e92f5652b82cd05ae0b4c5ea4c03809607dc6544bf9974e1a925f8c3e9076d2fbe0668b88814f03b40534bed888e2ba25efc3f3089d2f5e1be82ac97ab2d945a8849b0ccd2f0e1cf82d5057d199622383d48ba317443324ba997522d725d5cc1909162fba050c1f701412ea61a38b64974f2fac0b5464d83ee193231cc0c504da0d0e2148290839317742ed8beb0a2e05ac60e8175195209840e4819104fa08062f7863904010cfe0228c8285530cfc1f68342820b00bc15440e3898e2f7a050c0a1020a038a5cec04d17ad2e6629e8480972b188c32344e38d1a1a9a0b0c38d057501c6271807102c12c3e2b98454961b12f461242a986fa0aa2585c41d0b452c26125814a960f012c6474b058912134a580c1f102ed2bf65e686a5182d2bde24384d285c300ac170449189220ab257ac3f5089d2ae61c68b94862f0c5c1554a9d896605d2170c31705c12a4625082b68c0f021400e45eb8c0e17aa532c41f04da052a50cc5c708a91b7e20f81468da70fcc1c942c989820b22366c04518bd1b2616e8c628b53162c2d446c3826a2e72359c58b0d6505e625981788d83011460346b5809e31d2356c2691751199e14e8666858f0b6416346a183f21a8234ec04519391176025845c8d37013c64443a3852e0e8a349c04f19311a460ac8c048d1f162c606413f826204fa2cfc58b0b3d05ae0ac816a828304c40a041438262050a154c29505510afe14b82be82eb056c0ba45af8b1a16ba2dac58d0b6916c62c685b08cbb162c5d3459b8b16166a2cec58b0b3916ce2c685b28bf30b942fc46038cba180a325c69d0c9519e634e869a8ce31a7433c46518d3a19c22f2c6510bc91a1e34986868cdf1ad433740a38d92028a31ac6c90c69192636986488bdf1b4c2f7468b8dbe1a2a346c6ad0d85181e35686068c0b1b0430245e78d9a179a1f3c68f07cd1a2e34583e68c971a441f346498d1a0f9a122c6490489191e32582448bdf191c12240a38bde028a4b5c135192525a60278c7e896f0b6c25b41ef853e07ba2e6c15d18850dce2c9837282d3123c0b4430d85420c3206ec58f01b90ace14e85cc83c305740f04195853a0aca053c137014d05860b081948b7716442dd45bf8b2216fa0a2c1350289051e09a8146829b04d40a6417182ba05c215ac29d05690aee14e82ba89cb165427245a78b1e) (q (ReplayFast.packedGroup 6 0xc1418e4b738a72295a5b7c0cd07252dae21e85c508a1295e1328a570b352d9621e844e96bb141c2d94b51883a19ea599c30506992c7e57a8340962703340f44ae98a121b7255cc05906c91b7636e85b2956b1f8c428814f0f712a86625819e952f132462d46778cee0d2a53dc50d0b6529be056813e94af2ef40ec4a238b6619dc1a64a0580f2050a501cbb70d950f7e1ef832293cb03441484491892216d24f1c5450b4d15f603f857c93bf150c2d346ab8aa216c2340c3f3071d19ee21d84508afb0a9c323857d0641191e130840d00fe190e05981428c63106422845f58c6219ea2bec66f0bfd124634086e68703194436c430d87260e3c143c03b1521072620f814a831701645f1404b8316012c027804d1405012e0c58a23009628120c5c043008a011c5504185808a0b6c25d8065184e0afa071cc6503a21a12038c04100bd01be5b7807101c60e041cd8b5d00de12ec626406f830a062c0378b6f00e20e041cd8b5d061a038c049850513be278c0e485dd0bb62fac28b8c1d02d609840c1818d01322c7c5998a6f12d205d40e1819703ea11ca0c2c185152e062c1c0849509262d4464c8b728393124465d4185831601bc5b7807107020e6c5ae830d01c6295c4ef89e3092217d45998185163e12ec143857d0392311a2bec5f51666062c2be80e2850f2dbc038838107362d7407185f51666061458f84bb092201bc186828714ad17d6248818b00de0c340718a57022a332c032449196de01c41c0839b18122d720c5cb1316de01c41c0839b16ba038c0bf8b1f0976062c599806f061a295c16d84910d6a176c55a8517183e25a415f81f10bc30e6432f406f96de01c41c0839b16ba038c52b801f004a009c011802118ee2c4c5a88a9714de2ccc0ae817f053a01bc5ea8b1f0d6a2ad40288b8a87a712ec0ba438189b2038a186cc5f01c7295c0718b13061a011455c430d81c62c4c3238b5d16d62dbc262807100aa328c52b830d152e008c24882110d5217845f28bdb07320e6c0c3817b16662c7c61484b309a612245a882f307a62fb45b2430d8c8e2d745b784c500e201546518a570bea29bc010830d04221242186cb6b061a2d442448a570c8e2d742fa8a6f00422dbc262807100aa328c0718b130d52190c26984b3163e05f433e8b3303e21244614821d0bc207045f286ab0b090c3652b864716ba17d453780210702038c589803916d62dbc262807100aa328c1cd89e513c20bcc03185db0a2e2dd40c3817b0a2630bc5998b1f09c2323c1c58ab5061a304c214834087032dac3238b5d16de131403880551946295c080838116a2009c24480650bba17841088bcd17ca1aa41dd8b7301c62c4c0f18b6b16de131403880551946134c2598b1f02fa19f43558b328703295c5b7807100aa1314651810100ce17845f2839b05e62d945ed83990701191e0718b1316d6295c15e8a7b003e009c011802116a22a5c53784a90c8e329464a830d06660c02323cb6b14ae0b7435482110c8e019a53dc0e3162629ec55cc17b163d29ee5b58a5705ba038c58984910bb629ec28b8693030e2cca53dc07116d612c452b82dd0922176c60f82bf07322ad428b8a7b163e2a764b481f10cbf014432f80fe94f7038c65e464781c63284589449180c6295a0ccc48b004a17742ed8beb0a2e1a440b58a9d04c2064424840e394ae2dac0718b5d05ba011c01285f514de191c58f8c2d0331191e52b82dd03022ccc2dc848b186117d604c807081c701c4071809914dd038e5b784c500e201546518a57004a038c308821100ce30a45998181163e17c6022806281c72dbc0388b6b098a0154651848b14ae00940b581c103322c7c0c08b3318ca2dcc07185e10b73048403340e383022ccc0388b6f00aa038c2628ca3188106665b58a57004a1a440cb8199091605ac5b78071012614144ef89e3008a12446578618892312cc0228a9d195206bc13e8473835618b4323439b80aa17d20ffc1ff077507ee0118c830ab207ea1c0cbed07a50a1e0818cb500c909161c084908443009c36441f384221aa40d1c4b309a501c664f8b1f00e22d440d18a5714f60104013806304221aa40f08b6b0bba2f341dd8c6283c312cc60b41a58732316a0d1ca5700e2321a051c48b004a12cc02085dd0bb62fac28b869102d62a7465481af04c2068c0d280a18c8a18740d04071814229bc0518b6b193a2d9464480708147295c17880719976295c10886a900e22dac17880a280e317845f280a114de01c401d8a7b16de295c25e849b193a2d94644834716ba0bd464a837717ce316c02c8399156a043c1e840a180e200ec64f8b1f14f6295c0508b6b0966078455c8b73090e0bc466141e194ae02845b58a7b059a330410886a9014506d62398c9a8147327c58f84b300e200ec26984830916121c5898b7303c605c2050ca7b175201c452b80a116ba0b6c64f8b1f09760a5c24d8a7b00d6008401d80a902b601044ef89e3056e0c3c66085dd0bb6179c0038517183e020c040817512d22e7415f8267034606940da839b01460912050c49b00e22dbc25e803b05ea32541c380a107ea2f9c62d8059076d0286038849b00760bd464a8b6f097a27944f0838b18b610fc28a4071993e2c7c52b8a7b00822a5c0118c051666045402f85dd01422f3455a807108b212ec2598b5d16d6016464981db8046) (ReplayFast.packedGroup 6 0x246401082f31366011c17c89cb059a04dc09a809500ca084435482c713b60e3467d4095807a246409b81350202048406981dd1325017648c802100ba250401d806d1386016c48c802100ba250417c89cb09160bcc4d982cd026a02544ed82c70d4a32c43648beb12a20404331816a812b01744a0806d1386016c48c82f91396122c17989b3026e04d41c680d502021b2202ec06d1386016c48c82f91396122c17989b3022e1b2202dc0ab19d2016c49a80550145016e67480ab00b6254402c80a280b704bc4d580ab001201b44e1805b12320094010896d125212a4333405b80da270c04e80ab007e24644b1810700be176c648805b01be024c02e897d19d224a40358095034e275c2628c5b073203a40fb8993031a0bc44e5405b99d202ac02d80a3814626ca097cce905ce2462055c0ab139624644b182f10f7102ae03689c317d226cc4b187b901470b6c48c406d85c224a40368037053a30cc49a82fd12da24040978919004a01042f080ab12fa0c444c98bc300c617742ed80a317d6145c4e58c6518760c4e4ed856f13c10c4648c82ed00da0a741708929006e1784055897d123230cc49a804105fa25b40128901025e018c051818d139502ae09b813902be016c00e406d85fa25b44d5849500620a541a883f107fe0cec619893502b20b844948901025e04d409c891905c601040318ce50bba177c5e68beb0c0a024463a82ad02d600cc189831104c225041bc80b1016602ac003806d12c6068430e8157088a1a2a672c495006230b66168c1c85fb0bf467282e1125204e401a813705fa057400e829f1a250bf617e85e193661784619c2e1013224a217ec059123200fc4a88bc305fa25f40c489cb096630cc0c3899285fb246417e813702720b5c17189b31356016c5fb42fd85fa014c02d8d139a3224d22f0c34712690bf61708929027200d41a8813717ee057400e829f12c61ee40bf82fc85c3345c49a8bc305c2344c4be42e18bc20b8468dc18913950b8648c8021008a018c2ee8bcd0bc2345c49a835107fe0fc403c8341026e04e426882e113562fdc33480550601178648c80211a2e2404097896d0bc2272c1778d1b12fa011428e819900c5346e68b8d13126917862f0818312f917864b68d1b135617845e1c2ed1231178648c80450042345c49a80630bb6145c60f8ce905ea26cc25d896917860afc0f885e112a1346e48c802105c60c5c33081830bca17c44be4d19868e26ca68bc0930bdb01e41a8809e812b17b404a4d158012025a689c13900a6025a688c41704d6167238bcd110e1e1bac0aa87169a231cac687c14f0dd9343631186569a17158c1d94d09821e0e7c0c24d07845608360798567041934162e185a6864f0c9c1494d03844a07a266fc03919bd269617382db134934062ee805e99ff1284198806899fb011c15f4cfb83c6036a67cc4b1182d33ce2508cf299ef11c427e4cf5895e134a679c331056d33c60238cef82420192676c4710a0133ae653866099d31ee44b141038086040c02f4ce780d6020a672c139012d31f602384b1091231e403145d1873a174463e414180fe0502671c40b14dd33865e08033191d337e0f18cca99bb0c0c17d84c117b5336e219885c99b310942e4854319af09c42d348638856218a647c42b191d335606281ea99a3096c5b94ccf893e13ec23c854c9997129c0b84c9f8856327a664c563087e16fa661c0c712d517d613685f48723031c1c84cbd89de30a265dc0f1025532be2788c28994b13c4651c3571851328620f8b9e993f03146474c9b811a2f02649c5c908a9323e1388290991318042d84b8f811a051a2dac50d171e16d2643c19109e201fc0d046dd838619122fac0c502890d361b086dc835706ac2fa834c9907104c2ce40a183220282101c20300ae0d9263bc6450c3a067a631c54503cd31362b285be9743106433d47b98f7221425b9c1910341218e1388bce90c310f42e384508d1f104c347484584e20522319c25b0c661954145823f047a0684310c1d90c6a1882319cbcb0c6631323dccba110ca054c3dc87e3046604ac09680a50152031406180c7106a21842028845077a218a422c7330e5e03c4079801d108a021410a81af17822dcc4334c5f851608f40ec4c47860a0c8a5d0c8111742106c42f841f0fc601fc20e88670832218420187b904b61a3c36c85d70c8e050c41a80a9182708b40964ba19022304c5d0835106d2217c2788c29188d2e8660987b910222e84623c5c710d12e8613d810104b62d743708b85089e0fcc2e4886709de19742cc87e3174214dc29c8c5110c1304e408845506a20da442f84f1185221a455ac43d08a11ee655a87b902aa219460988670f72107c1388c471022096c62f85c510d209ec6184c5f8f72169c33d854310c60f044304c4d8342090c0ec4c47843620d44f1c5c913c5310624f8068985309ec28384390db9304e55a87b902aa21944088c2910d209ec12d84ef18261674617cc2f0d9d304e13d841310be02340e4826d106a086c14586531706304a614c41f0b8e10f412d845306a20da442f8c290b5130c61458653185f2e0c5ae4c298a1620925aec43916b9304e1b4841b089e10b45ae4c0984ca14e42cd4c0580b204aa5f6c3690836113a5f2c33d17c7128464a4bd585162ef65d1859c9753141c36e4b8b8b3a0e061c0831c96eb)))) (q (q (ReplayFast.packedGroup 6 0x2ba642c883d04b208d432a8b8515d22202299c53310990e4621283908b0f08cc2c3433b8b9a05c4251833a8a6734843e041bf8a6606fa1ffc4e707fd190e13186429aab08cc09546438822190a6a9c1310fd53546211838e811f10a4061808e9a63196c2634b959746308a401c1311a622e540a14373815a200a0cbc261032e07440e183729a9f09640ec408f811e051a6a6c8af042a22ca6a5c6531a932e0c6934d4784be1672298c4c90a6135160c882610bdd350e5e585ef0396067a6a0c4ef04d22e144f28b6b87ba16724f2c19104d2162c5e585ef038630ca453c9e511f613c445349e589da2daa333c21b13ca199a69fc56318d515a62b48c6a817309ec05c4d3d88ee11f42874d3b8a72103c0588a5685c313641704d3984b22e02401c0b1100531d66978bbb0c09277e10d8c610ccd18ee21189de8487090c0d6863a91bb09dc13d88dc8a8308a410544f7884e13dc2a085a297330a0c63a40dd884e03742d384f509ee2e6269bc4c1090134d62a185889a67150c2d14b95839e07145ca819c9a630984698414196e62fdc0a04ba584d62e92698c5fb0bfe191431185348c77082c0b981a88a6b090c0e1819c84ff09fc2a88535098d0dce31d86db0b3106f60de853f06e52e962fe8b85174a074c3654d2f84c61044059813e9a5b09dc14645478a8e1202695c3f5067934a6151829d071d349e13d8b5c9a4b096c0cf41a184b60682691c26f0a96108c2d547a98a0e1ea2690c0e110f52f761b882af17b9347e24f84fa817302e42d94d1d9896166268dc4a309f534661b88421055e0e3a238c47109f5345e2108b889a27109c682c26f0a8a34125fac42117e9340e2a285c30bbd33ee1ba84008c03180467ac25b051d33ce2a4842519e531361418c4c8b3f09a40d08c4b0b3d33ce0688b888b6b10e42da4cf197ee0682671cce30b3907f6140862903f933be13d828e99d706440ce4ce98dc22d72672cba3051d0c5618a803099c70f5c2d940af882202ba511c4391445335e208825d015f02bc09f4cb184d62e92648c4d9031d275e21289d6990709745c046bb8d7614ea640c25f0b3531d62b485c0989f097412d87f0987310dc48c4a7b8a9203340f549b38b86159462785a6877310e453d40b993661ba205ac0f105820ee2001c0b9000602d20fec1fd035130ce2778191033d30765c2859c9837105c135813f17761b2a604ccd117ef188c2ff4bd997660a3a371c26d0dc52f5e13c882c978701e46684bb586020cc417f4ba989b216225b7c4d90b091d763ad875d09012dae277889895d3264c4374a6f80122f6c18049e184f227824f2cbb30469278613b88b293b700dc15d49d781a205324e5c5650b09270e13b8bb49367176414649ab8c4633422fcc26d0bf1264e2768c8292fb03341ca496d855e0e524b1c32312a31944312494185022ba20efc58d03bd0de61688378816f00b405b4935808a33ba494c2db19e107ee17281fa8ab715242ad4919850229ea480c48719e90be624982f887230dc41c846ab82a2338a081c0230205199e1318a6e867f0bc419f431780520c5a331c2670281131e13f84c6806300c463a43d3809e0f4a302c40f181109161738c80805f00bc12243ad898a0eb2101c123040517e621289e4874710745b5404d809a0e8a2f0cbb11835058625281608bbf10ac66b45cd807a17322e8c4070b7f0d842244141882a05022d7c41518c205022b0c43306ba2ea22adc1b701a2340a0f4c26f019a152c0f444c7886e1aaa25bc43d050616fa222c08d198507f65c185b30b5e0f8c0fe8644829309b40a443ff84f62ba21f8c54916dd0f9e2b1858286fb10a40a543378ac2156a195c32b066e10021bcc02718f908ee11d823907cd0c4e012848b0d9102de1bf81d7016d058601d8160862300c424a82ac85fb131428742f983ae05aa17bc00917c10b8615783028273143c2b18a96825f07dc0bb410780a2025a074c031092a307200bc017187102ae17c8cf28147054c3d6409589120aaa036c2f319e5016e179805a80bb2f642ce405b866219a202bc4c7184900fe48c80571356016c166803f0bba2f342ed8c1f00ba26cc04a82fe807f01744d9804700ae26ac01f896d0062016c166806c812b320425b831280bb015c4d5803f12da00c402d82cd012a0174036c065023a258a02ec05d128200fc4b6806d1386016c17b89cb00ae26ac24a8031059a04d42ee8211179a2fac3548c81055a05ac67a89db06ee07044f080d7059615c4095409580da270c020809b1269017601f896d00b6015c4d5849500620b3408b8ceb17ad00fe02b89ab00b60b3403689c3007e00e448c894100ba26cc17b89cb022e33ac2fc405d807e246402380391282007c02d82cd022e018401f805b057a015c17f89ab007225041be8919022e011c00f82cd0bba2f34122805d13b500fe01f8d1a80bb15bc2e8806e807f246402b89ab0912057402d82cd026e04d409c802700ba26cc14f801d007e01640fd89511282043c03285dd179a0ab4640837719f6276a02ec05709a2016c15e82fe80af01b44e181350272015c4948333006e024202bc06d1386016c48c80951282045c02e896d027204dc5fb802105e626cc02382f9139612c416680650bb6145c60f8cfd173a0e644a8805712fa25a40f88187025a03e204ac05d12da00f403689c300b6) (ReplayFast.packedGroup 6 0x7c0c182e7144d01b6016806d1491007e5a98b17147e2d1c0bf8c0d15fe29e401280710c163192002c5730ade15dc00b8003059a00145a98189005a360451f8aff168e009435e80e303ee2aa2002c573059a0b9c16780050d7a2922002c01f0312001200fc5730ade0b9c52e40058ae6005c1bd82e7000a074400f8a08800b15cc50f40038ae6000c002808306560bb46348a2681072c74634832a800b000c2b980050655007e0888102800b000c2b98005138e0bb449140058ae615bc00180050252007c16686bd016e005c26b84bf022204e417680e502ba32dc33483770206074c54a8c5b053a020a09cc0050ae615bc0018129003e0b3435e80b7053a005c26b84bf143e057465b866906ee040c0e98a0118b6020e2ae83ab01061202081c1f7043a18f4081851708b904a65b482ed14b9007e00b857300060b3435e80b703ee135c0e88493003e32541bb810302220872081c63f0c7a1ae428b845e816f2ab41768a0881070c1c1c5401f803e00ec09480e2800b000c2b989c905da2492001c29d059a135c25f85730006303404180050b26165449b8139090235944f7815d02be0cc44b8898913d6066c0d38750800b020c00182cd0d7a005c2b78573000a27c44ad811118d2261c49181f70042038c0c4896e800b0b34001800500060b3425f82f68107000c64e8573010631a45344083993a15cc00b82cd00061af452f8111125e15bc538893103ee001400f803d01c6299a002c00509ae15bc25f8c95056e0cbc194838b0cc900161d58a968007000c2b98c9d01060dfc0c180050ae615bc19680170042011402f80210bba2fac63281890205020e16d8a6c800b0b6c58c400386fe15cc2b7832d09ae005c0c18c9d059a27d45138a490312040c0e8849300520e1c0b581f103ee18343078a090bd217cc0028195056e0ddc01d8a01000604f4509400580520c3c1988a590336339c1988a5903360ca41878923124a27dc0028a01007632541c583af0cbd001601480b7000a020a1c3cc1512d10dfe2b980170242047c509432d94ba0b6c5af432b86560b6c1768b568657293c16a8a488253048408c8a008207287c16d8b0280db0b9c5a3406b80d628fc16f8a4e80d70bb41738b4c805b0b3c16d8a3e802f005c166853b0aee15bc2b98b3909ae01ac01d803d15262be4517802d05b6184459482110d7a040c553406b859a28bc17682db165a2ca464b806d181a1af45358b3514ee2a9c0108041021e017c2ee8beb02d20caa00bc5770ae628bc2b985770a760f5455380171652043c2b78b3909ae13641bf8b25194e1a2200bc5730aee14ec2b783d5154e043c17a8129180e0c3c02184d7002e2cb464b806d181a29ac59a8a77004201ac03085dd0bce020c0cd832b83122be200bc573097e15bc2bb84d70a760f5417a8aa7021e04a460383510fa632544cf89a3002e0cb4566838a802f14ec26b82f50ae615bc2bb83d5154e043c0948c95097e301c3e983870842267c4d1801706562b361d58c5a802f135c25f8341152e2f9c183855d002d1f4e553810f0252325421086659712316a094cb39007600f40f5812915262be40eb87d286ff0ddc1bf8c9500762a4a1eac53b0aee15cc1ea8b2905ea1af21eac53b0aee15bc2b98b3909ae0f541bb837f152600ec26c8c9487ab15cc2bb83d50d121794566811d00cd0f5629d85770ae62f642ee8beb07aa29ac64e8b2d159a047433243d58ae615dc1ea8a7706922cdc5868189166a05a457c43d5959a04741ea844701362cb25ecc047159a04741ea8447165a3274535802100c12c96087839f07a114ee2b98577164a15bc59c8a2f048a19842f280270a76018c023804316522a9c26c86bc9643010c0324a3b897630da29dc5770ae628ec592445f8a76117c6014a2b96420b9c5154b7d96fa054c5ec4d898bfa1a5c1494c8984f610dc64483749b0f106c4304d858dc217f40a14a3b85ce28ba50bca3b03a228a250aca15059e285a6c1c3f907da0e3a6c0cd8102420b9c5924d81947e28bc167811114921af45044d7f88320e3c1f984508bc3096427785e0962706dc1118b129afb097c2778bbd19e935a62a28d689af7139c2b04d79842a0a2a260c4c118b5193e2c681910c9e2462494c2331751224e01289288ab7097444943b985020ee217cc26d0ab500b601682f88d57098c35543ad80b20eb22d7c2670b5d0176204805c9aef0ef443548b584f609e413b88b49aeb09a42cd4d738ad61612449c267112535866b0872a9ae32fec4184c1d84be307253dc23114f51e5e1e183c90f2d029e05e80a69adf2eec3474d6d877a21da250c3390941064e0c984e49ad709741ec439387f20fb41c94d6984de16aa126c24d048e079a6b3c42b0b5533be13d81de912709ac44949d784da275a1bac25f19dd029e1ba80a68a8f09ec2a3445782ba115a6b2c2b7001e12026b1c81710fa13cc43641b981160072053c1b9014d33b62338cec9ac3054c3844d5f848e17024edc5fd0cc5054642981530fc9028e05187b702a21f82051c1550145128625089da9abb1024203887099cb096c12f875e8a8f097c6728c8086fb02341be453f8a7e151a5d9c663176633d2265cb7309962462699c4231a65356e13d8882828301fc27881409883177c6208862893f127c27e4d59817e04b26abc919176e264a690c9e50dc1)) (q (ReplayFast.packedGroup 6 0xd241a2890301362452033c021009a020c1bc82dd0962056c16e86a90422257c08d806681070084026804302ba020c4ba8045021a31b428b86a305e212cc0adcc7303ee26b2086c9a70b2616444d7815b0762132435e84830ad60b345804083809a010c24482e9032a078c0868bcd0d4a134c0d1808305962612086c04d032a0ba4244810d04221aa40d181d2821b009c0268195021a074a0f1c2e9091212bc26986a50d462f3428b8c6d03a709144c1419585d212242c9858f094e065425784d30d4a1a8c3548bcd0a2e08446158c6d06ee15340f18939022a019a0cac4a705d212242ca83fd0b26094c1fb83ef0b1e05740e9829f090214c425584d30d4a1aa45e68211185606540efc37703c615320e9c2e90912009c4bb81a30d5208440864195930a251402281150279056e2ca83fd04a60fdc1f789af134e0a7c2984021809a056c0ca81d303be0084242848703ee2772010c02102421b220e9c1d3071a08720efc04d032a087c09081de843f02dc2c78485090e24b44ee833919d9077e026815b032a074c0ef82dd0f06068a0efc2dd0242337c4c18783058d074e0e98939004607dc0ef41d382420b7405b84ab0b22074c10f82dd004624f4646894509860d144a141d3824202dc2558221013a074a110c2dd0b22087e36486cd090a142c28a81f713b1087615e84a9007a134415d8cb703ff0d9c18041df92fe048424286c883a700840118926832b056c0268909016e0b646468921098606520adc0b702b6244c0d2c4c5032b04bc48e415b809a02dc0fb815b12ee26d402284850a3626dc26181951375056e05b84a9053a16541fe825307ee0fbc0ae8531098a056c4f6851b00dd056e05b84c502b627644c08485008a0656178817882b712a4152851b0a3a074c4e28c6d192e18644958211004204361788934809b01344c580b7021a13544c7410d8b2207dc4cb851b0a2a2662026c04d131a06244c78379121501362ca859302ba0a7c026898f093a34da026c97302ba010c4858045009a267414f810d098a266428d81f7132d043624484b912160a540ad85950b2616440ae84810946129c4cb899b19a614ac352846509ba14644cc404d853e16541fe859304a60fdc1f785910d7a0ec42648531059a15ac24184d703e205dc4c740438312010c4858973131e252402284b3009a2674086819513162c143548211021e04f20cac90b0312263c08684b30b2a0ff412983f707de057414e84a90a6226340ca83f702ba0a741f7859507fa094c2548531131a242c0c4898f058e266c1fb815d053a0fbc2ca83fd04a612a4298898d19be24ec0b8c0231a11043617482dd1316263426480b6809b010c4858973008a25240c4898f18ba186428b82110d460bc4480899b19be24ec0118caa80970c6c15540438312010c025804d12f6253c02284b918da043430c821103be26a40138065059a01c436081c103fe332c0b889d108ce069435041ff801200e449f82c518b1077e0c4897b021a17340e086c0809b010c02681f703be146c4bf41df83ee012c0228c6d0c32084428d8953021a1b040e085cd027a26b20e9c97912ea25dc02d897e809b010c02584af03ee074c4bf8947130212140ff84d30d46307c02681de83ff0b740efc1df12ed074e0fb84af008a30ec28b86a303a625544a98c7305ba077c4a641f78b2a163c68d41d3808a074c61d41df8b2a164417e404b8312245c4848907009604bc48e84c512260b6434d412f8b2a163c28d8d1b1235012e62e85170d4616542c9859102ba02dc4878cf912260a7c24084a31236146c287891c808706240258043122e2424483892109662c1c2648517016e1a8c60b890e80870a7c2ca83fd04a60fdc1f7815d025e25ec4a38985008604342648531016e129c4ba898303be04f2097c12f0992274c4ac8b0703a7043430c821105e2019a09ec2e9198904be022829f0b2a164c0ae80b70902120c253813d03ee12cc022812f09a6252c4ab81d30d4907de09e894f13522744086802703fd077e2ee81d3979a091209ec2f105ce26a2025c18904a2093c104813d016e04e402581f703a6245c484864d121d074e0fb81df03a507de2c98591129e25644a6894b010615ac1cc82bf18de33e20efc1f7021a077c3498b071361077e2c985910c2e186462b821118ce01941cc80270ad626ba0e9c97b128e25dc4ba810d0912088209ec189095604f44bd8909128e25dc16e8cb5021a0b74033419599661a8a09ec189027a130c4e9892112b226ec16e8b07021a184a09ec4ab00960624128824f0412133c09e81f7129a25540ca86a30a2e142c1e9413d87ee0fec1da84ab1952145c3518189027a12ac4d881d315ee26fc2b689b883a70bc4489413d895632a428b86a30c32084430b864118ae062409e8195920e253c16e8af712ba15b44ab413d827a0b3435a413d8b22163c09e8195123a273c08682dd18ce087c3dc88d51912235a0cac5910a120e7c46d413d873e22c209cc139121e0b6c4d34139859e0b9c489412981461f04088c859029e1faa081c519139d038e26483b10ad502de2ca859302ba0a742548480810712c4259897680e326c44d482d3122d01ae1b084ed00b900b628481de803f09a4277805c802f09bc20e89e2800b009c24682ac8007000c16685770ae636042b9800300d600b400280170ade) (q (ReplayFast.packedGroup 6 0x26446a1865488eb13bc38f823308fa11dc0af8163072e150439f82830e9a14442848c3913aa3484598446d8832218222ec27b0e990fde1148b6e866b1c240568722850f01b4384872318ea1d22106c06d0de61c0463a86ea80db172420e806d04e2218c22a814b066a1724431847d08de13f2036c06d0b92107433d845d0dda1ce41e0873e80db08cc2e4872300da1154007820d1a66150c69a80ab1afd0836384800f00361ce406d83f680db084c39185c9001e006c03682470c76036c096406d8426172423b846f001e00540b1872b042a1c9c106845506d60da45ed872f050e0aec036439781e60e5a22fc6e716b911762e4841d001e006c2a18cd901a60c6a225c5c916a10ff6131814f13bd0fee21f8d3e87ef02cc54943ef87de085c10a86f487df1bcc10c876481ab003c00d816302ba079c0f2854901a90fa624581a302ee1a940008ba687ab073c60c81190d090eee2778700875f0d5c59943ab8a962fba1d2c16d14610a1e20c85430b92168c18d82871afd0e8613c8bb286f7171c1bd439f88761724228438d84be2ef4147438789ce173a1c0c0a90bfa32c20f1c44903c60c721bfc863093e177a1bdc41f15690de61b584548693319429586090bee155a19bc43d0a290cbe1ab85a8865b159425b432b84f610dc24883a48653106c1b4845286371b4c318431781d603bc0dc40838106356218ac0830a7d037604180dc85ff020c19b40bf810602fa060c08301810bf60418c3485ef020c240401d81060072174c2e30629039e2598045091600940738ca905d2019410b8bf903450ba62458c7881cf12cc24580e685bb2fa40048c06833301140cc82a285a710fc2b185ba85a3009459042c786620a1a162c4330d9e1b645c186790b66147422442bf842a34b2156c3170ab232e2155c4ef109d0a8e0228cc68543351432a429d853a20620dcc083010e06e2044c0830112181a14fc15110dd0a763ec8153101d094e2a28cd484a31b6433c8292849f096410d828c848b10f42dd422188662462016c2810059069e5628aed034e29d210fc267015d08760988267040b0a0432741f789e225020a0c2670281078e337869883c3276c34b41df8a9225f20a6c37d0299076e29c8a8a83a70d5c6234179811a275a0adc14f0ccd053627e8862827309c40a6410d88522e3a081c6590cf20d7422440838106040a082c41f08a1020e14e829f02720694041847b08da0b6c17381db145601b40018579168a2d0c0ef810d02f2056c08284f903a62cfa086c47b08ea0a7c14e810d0f52143c5a041df8a560b9c16d829f053a0f0c1e486a1162a05fc57d8025092631940e886ba83b70a7414f8139034a15fc03641a585b60bc41738b3c82db0b3c16c8a3482b7150c0d2413982b604e414e829f059e0b940b68a4283a71e3c27687a682b704e4041847b08da0a7c0ad8399059e0f0c0bc8105034a1e3c27c87a709da29120d2c29d054635420cac2cd06d9056e09c808308f611b414f829d05460b3c0ca8179020a0e3c21184f902b629120cac29f02720b3c1728a43148e0a741518195071e0fa400183b2832b04e41bd873c82f31e5c3ce83bf0f3105b62bc806c82b71e2c27687a0821b10fc0864139853a283414e829f14620b6451a8189142a060c510818d1452047c03680030af228f450b81f9070d020e14e829f0272020c0ad82cf05b624340b6416f85ca290a0adc083053a0a7c09c815b122205b20adc083053a0a7c09c89a505ce056c5a3416d80da056e15082a308961134200408381060a7c14e815b14620b54519415b85be0b3c520408385ce020a071c0e3196104be6b78662822b105c1c08d10821b0a7c1518d0a8207040c3994105884234a2081c29f053a136417f40e39776344205bc5370152306a041c29f053a0bb416d8b3a80e3119c67b406380820bbc0314047808e0094616404f8a962c4a026c26909de10242ce402b891a00aa025c04b15320e8456b404b873e0e7454d4043844a2ffa01ecafd077500ae015804a8073011c011811500c900160bd8187000900be01c8cbe804312241748c2a800b010c0268021009e06244bd800513a601c401e8067005e24fa038c0051352009c4e98c6d0c3208440228067127e0454173806480cf337c2c2402f822a1a7436089d10382332a002c02f135202dc26189cf07ee00140ae83ef0b2a0ff4129829d0a6226c41a48933068a026c4e0402f800a0a940138067005e24d42ee8bcd00e2273424681db19be24fa038c5950b1e140466f830f020a24fa017c2a5005e019e16686bd00e100be4e88027048a011433085e500ca046c4b04005808a164c2c884670946129c0b784a902da27344e889a9004e00bc4d880710976001465481f10ad60e640908184805f26a44e880450b2a164c2c886bd07620b342b581f1000a32a425a8102800b009c30a8619179a0844017800500ca24fc1bb81011879013e0108189122d008602680430042019c484890f0912013c48980830002012448182cb124207e407181a3059a04bc1cd891c81c7248424484b30b26163c35286a3179a17dc07183990aae14ac1728205123e0ab448284a703bd038e02c81a517b5020e02789130966164c2c881e10d46145c61d8ca9124207c4071404f99f21224168804f02f2248425985910d46145c60f8ca9057e07c41cc8c71123a) (ReplayFast.packedGroup 6 0x1a8c3548beb0a2e0844348816b02ea01940e581d504fa0644087820080bf0bc450840398a3a2bb2011c039159601840118ae300722b2c02d8a1105e22a34245805f05862b1202fc03903022b2a02dc4b300970604562403980722b5c0118ae314220bc4546804b157e039c1ea8ac503e219f2025c02315c6284401c8ad705e22a340bd8ac509660cfc10886a915ee31cc578806f00b62b7428e8af315da16845df4039951a28440118ae305e20af4258805f159604b401c8bab0bb62afc28b8c1f19fa0e64025817b158a31ec4b4405f80462b8c5468a1100be01860c38abe80bf045c189405397262b12011ca1100a629d454680410046045c0c6818903062b2c55f81cf00aa2b741768061068e177456b8beb05ea05ac24784a3013d01565628a7500823274531805f0bba176c5f5851702d605a422c806f02ea33fc0d34053951a0614028805500a62a6c5088ad702e22b120c2cbf315ae129c55f8a1102fe2b14546811700460114684818505b62a6c1cc80650bb6145c54e44a7894e060c56244a7942212ac56b82f50592303456e818d15960bb425344ab868a026c56e434594220b5c04c82a3068a298c2ee8aed17d62c340b4806e89532844012805100aa2a6c6848ad6894f28440128045024201942ed8c1f073228ec5f98ad68333024c4b2896714220bbc28e81988947178c037449f8a3e01ba248c2711acd12363f686050fcd121621f848482db0b6c0b6448581e615a2104c26f04110e5e11583968247053c66b404f84de013a017c123005d0cb62e3832c88bb09846a141978336065a121c267100508f611e824283fb16340fe4237846e14d21f4c26918650e0614085b4849b170c31d41e58a8609c406385cf12da0e542f1811282c733941268c9f03b5057e23e84770a26142c577415d8b96000c0ae80150e1e1dec11781e482bb000c20f8291045e07040ae8abd02be2b0c0b18ac903ce15e42b68ae115da07e41f482cd05ca3264568424d84b60974386420982c6057463141ed84121caa0a6c47d08de05320f5c215035e353a097c25d16f903de2fe86970ba103563818ca30df5034e00b8002802b093406980150e12000c06a82470702053c07b825d025e171c0f6412f999207b207bc709002a0934069800301aa091c1c0814f025e000c2e3845d01ed04be001843b02ba33240f58329025d0e0606986ec849b08bc001412f8f2604bc3b042099a1e1c220f6cb810f5503de0ae81eb0921034e384825d01ee000c118845d0e9a1d240698ce881ef005421d85c70ac6123200dc1910a161b4432e40158e9203dc21e87090b8e313400a8d0f03da105c6be871a802b03dc2e3843d0006006c00a8c4d01fe08c409541ab8a1606aa07bc0030412093407b83810f3e1c043af8437093e08643b784850a9e09ec30085b0870303dc001820904260934384815d1a1e07ae20b854706ea14dc32a838103d503de00182090426093406a824702be005400d81630e06086407b8770849b09343a64491882e35f43b0424d8e1208243a482130006097413d824d0922034c370424d8e120824126874881a7105c0ae85fd170a166c688853709ce07ac054814300f2127406989930ead12761b48480849b084c001815f02c6057439f8437093a082c126871f0a6e280c48c449d8426005400d80ff025512462a785b1086e1cfa0f2c16302ba079c05b81e484131d24384825d0e9a09ec38d8bb10cb903de07b8208890b057c11284a7041d120e193823487df140c20c8680866b06bc69d428788123202106c25d18c2335a0f6c2770e4d0346136816302ba03440f641db84b2096c3a941398b1a064428481fc823f17142ef4113885604e2085c0d30ebe13b43ab40d389de13c43c840b18f4a13bc3ad40ad9ac21d12036c113023a047c4fe400f8226047408589f88007000c036849d015a003c20c88610efa34f4283877b08fa11bc3aa84fb09de2b92007c6f50ef61d94237800f003611fc2a680d903b61dd2056c0ad0162121424e800300da11f423784fb01a612a437840d3883e218412f84ef15d6034c57385990af61b6c56385d904360dd438140d389de057455d825f03a2120a058c0ad083e121412f849d10c21242056c485093a000c036846f001e006c23f80d3066a153410680ad050e1d9a056c3ef016202b438a43ef951614e439c43358036000c00780d307de000c19a86ec87df10644308d3d093a01b45478a8907de128c54243ef893a057453f84190006057c2bf85790ae62a045c48a8b07de129c0e8820f0ec5129e00a801b01ed128e23e846f0a3a146c5418a8706d213e2242c49d000601b4007801b0e021dac24280d30e3202b4251841910c21eac69e85071511128e24e806d050e1e6a242c06d083e2184242449d893a128c25384a98e46107c430821b04b2120e241845d0cb5129e251841f093a01b423e846f0ef61d5427d84ef10c21df469e8507023a294a251c49d0e12053c395449f8ef6053c38c449d80061bb20edc0b103b512463b28b810ed90836001820d0dfd123623e84770a2616ea242c76b1a721eaa241c45d16ba1d32240c41b163d11ee1ce8ad888af1d24277871a80071cac001845688eb08cc096445780da1d22001c06d08fa11bc2c5825f0e4608cc22b84d90e3613ec38f872f09de064413c800308ea1c9c10a85e11846))))) (q (q (q (ReplayFast.packedGroup 6 0xd6c09e870482fb1ee45c0878682f7103c2778c1d0dc105de074835106d204f43ca416981d210f42e383290e6d04f621c8297053204f20b1c05917c1047e14a829902d103a6067829505321cc41af80e902d21d2a074c0e90e16047c66c873a823f03a43858271083e0a44054814b00f2033c398835f052a0a6c14c840d063e19ac3368b830cfe349c1c1874f0a6e047a074c30f019e04ec20a80e90262058c3a7827b01cf163414d82990872039a0b1c3a30e9503a614a82990e621cdc385835f01d1033e396836b02ba1d3c22a85c90e96097c06787371326352436740cf86d611542e4874b02ba1d3c2c6872d05360a64067842d1a4e1b840b1870b0262105c32441638e5a05743a78d270dc22e1406783f506d611542e4874b011a1c7460884ef02c6351a0bac25f06ae142c2d44171829e08320b4c25f082605a20b5c18d060505a62768b8a82c7103c39d415f8d1e13cc36b866f064905761b58a18829b139c248413d9a4e141c33b41218dee1ddc4228710822b104c276838c819f106c067410b89da3442074c4ed0229039e325845e81bb09bc2a289b281ab12343ee40d384be270c64040d181122c2403b40c18176022205fc25b051502c62198878815b326c03888628157171c12240998d5e1ac45c18b8519c500ae35d816a8007000c01540278006009a04ac003062d022600180888107000c0dc40698006020a032c00301b9018e00182fe80c3000c05f405f8006030202dc00305ed0076001801c808f106c22783f5088a02345f2849c808b0a045c6403d883e314a01cc26d06f9000e001872a802b13bc0294003808a00f400180150e921d1412f84090072011a02bc27104990156128804c808f0c9c1474045800600f42e1815f0e3d00f602380450006015405685c300790156023816308ae1d2438f850b0e8a014e1ae8409170d011e37681550e8a000c023801586f60052023c5c5007a07b2001c74d008e1cac13d805500ae1bc400180530ac213c41dd8c9b0df5000e37880d300060eec136837d01a9015e395874d1a4e1ba42ec8d3d00ae141c02a827b08fa11bc0aa805301a6000c27d8ce504da0a2c1be811b0216294a02bc74d0a0e0154395874d1a7a015c069800304da057457740579a4e2e0437386e904b6097c12c86790bb208d41098057052610143ac8ce503b6150c06840578f4a08243b44055808e1cac02b871700aa1d3202bc0d3002901566418708808f1cac023870904ba01143a680ad1701011e022804700a71d3469e847d08ee11bc23f875d0a0e014c64d8ca50f19014e23e846f09f6172c0588b70808f1d3413d871b0ac213c422b8c9b0e690116069800319420052020c07f1812198a01ec271029900e613c871e806709a434784f3154100c636a86db0c6a176462f402f88120e32015c315004f10940608b88804b109c2d540238b922c2a010c02515c6008c56982e5004a008c017830300462b4c5088027004a2b8c01084b3095a016c5628aed1596015c090817b00de2afc04d8a75008204f401585dc8043008404d8a7480430094571802315a62844013803d15e21224018802106ee31e4508802515c6008c569804103f62a34660813d14c60404090810f00662b2c30d8a9a80630094571802315a612245e2402f805e00e456b802315a62844013802515c61aa4108804500622b72022c06100462b4c50880270d52084401c8ad7198229d40f784cd0be22b1201cc02315a62844013802518fa2b8a018c06314ea0e6c01c402f80462b4c0128ae3091231242698ad7004a2b8c259805280572fac3488bcd09e20252012ca1100be00940c48abe804b060c562804500462b4c013896512ce1254012802f0bba176c5e68beb0a2e307c018831101d205ac632840d038607340238add0056303456b83d312d228ec0c881f506de10d4182845a80572bc424c802315a600c4187851703060154034806f0056018604e8a6280ab2b1457681a71885011e0118ad300620c3c0c18ac5008a009c15682e914c601bc24b809915da303c53a402f83062b140118ad3004a009c49a402580460b9c56940239422008c55f802f03122b8a011c02f15c6011c56b82f518d22b1463f8a9b021e008c2548be68047008c0178ae3008e2b5c63482f519322bc4012806115ba01540c681d115950186011802f15c6011c56b8c69158a011417a8c9915e2009417680650bba2fac632805f831a2b2a023c047158a00bc0c18ae2808f008c0178ae305b600ec02f8add193a02ac531806f091e066c023405f805e2b8c1a3834514e9012e249802511260744666402f805e017c562402f80960b3401184b300c2039c2ee85db17d6307c0b882af02ea0bcc199833115ae298c0378b9d02d22a6c0178abe82eb01840118175157e07742e6417595ba05c40cc851f00de0ce404f417181ce0844354804b059a008c0b08af1090e068a073c04b059a039c1518abe81cf061c030c04b059a2b2c0738abf00c20b342dc40618966012c166802304221aa457b8cdf15e1017e02f8ad70962012c1668061159605f455f81711536043c5ce8c2705a105c6101802280c30484189817b157d017e02582f315ba00e402582f315ba015c24f404b8096084c268802319321612025cacb00c22b2c025805f00463264578848712ca259c2598a11004a01140d181770d4a) (ReplayFast.packedGroup 6 0x206a103c20707650ede283850b0fa10ed621885d08637141c418413d84b6097c44d413786ae04da07ec421027901b603680fc857f10c402e42538462094a0cbc58b032d094620c831a83df09e413d8830839b09e413d88be80e70d74039414d8436096405c4073877605340f78073104e0944418414d83de0edc0a68d5d039a101c20583d705ee1f942a183ff092107362038872829b0edc03981cd029a0edc0f7807304f222140178872829b0edc0f78073039a21cc21885bf0a16074434c825904ba175442087ef0a4a15140a641ef877601cc0f78827057e35741da8870857f1eec2e18cc9048e09341e5886a83df0eec03982bf07a207bc41743d18f62170c6648247049a0e1a15fc3bb00e60afc1e8434584f20d121e8c279080e00bc149881b0d3e176410f402f89da00ba15fc3bb00e60ce420382bf086216fc34f85d9043e2ddc40642bf8862112434f85d90d3217543da82bf0a1607443d9852504ba139c3d6842b1ad10eee1db88228773170c16943b780e6214c218840708921a642ea8137101d0ed6218825f03a10d16279802e843f09e467a41378a1604da0d0c21f11c504de278852480e704dc0aa80a30f761ec403983450f8501ce0aa87bb00e62f043e280790f5e0ee40c886e1179613c40d043af84b6308a0b4c25f02d104de09b829590b6208c0fbc50b002a203a09bc07319b6208c429885d03ee203a039c58f0b8610fc16980a308562f046478ce100e604dc14a430b89da22aa0c9c30b03250eae2ba83b687370d74016436386c600b21c7c43f1731081e10383b4823331fc1d940fd81fa27ec08c8a0a837f14bc0df8584870f0f2c414437f87d60c4c55c83b286ef0bc41728a328697108c1d543458a1603a219fc3710766016463540b79a3202dc5ee4339887e170c626433590aa20cc69787e08667102c20287f88663102c20287e6864b21e418fc3cb0f8904de09b8cfa863b13b46a34317961a063a18ac6590cf21742189c3eb17e10c46272805a857f096415f42c381e20b0a17fc3cb10a90bde202840710d50bd62b885de85e714e443542e986e210841f842d187921ee2162c01d016a15d415642c381da0072158c2c105f50ab665d801c853714e405481af042a295a14cc21706690366009800901b10a5e1c38524852b09c4681824d01b10a462858c4484a3101c0e542458a160eba120c5370705080e29582028477197411ccc4b0d5908d65db8604842310242248bc90d1d0836693887e84132e0443f406580ca1192003c065000d080e03286be840309e441541fb995a0acc36f41f1970a162c6a381f1184107d612f8279051219542c58d7d09de06442f081f187ba11720f7c25f03350056134801483db09dc42541e38cba2e8c05f41e1985e19720eec21b024309ec09041db84f62dfc48c41d584b62e0204cc099058a14820e8c27907b107362868cee83970d742838cee80bb13bc134835d00b9069e0b28d2482ef07842e840e984be16a2073c2b119b901960bb806501ce102c074850b0e41066e218806a830b152468c417780ca039c0a9872c811f25445b94065811e01943a341219a9602fa08fcbaf03d50196032870a81d30d740bb4065823e1d2c0328121030a03a43bb83cb0ded061609081850336068e5e08c8f018203c46aa418581d201963a7811f02421d2c0c281a70b860b4c43184c504e2170c169806509be0dfa0c2c5c310c60a5414b8bc109422d1a0bec0891781048608f81210e9609c412685430b9e1dfc27388450e0a0f3c1e281550f0e1e8c68c879508620612090c377023e1d2c0be80e90241061614a8299080e0d840f1417d830a0f141e78543084a05f41b8838f03460abc39841a381d21dcc1aa8507080e05da09ec2af06ce360c19e411f827a047c0d186ef07961cea0d1c1a3030a1bba0d1c74f0396068c1e786ee83971bbc1e28740834717e41bb84090b16118c23083990ac600842a986c50d0e0f4421887250e5a0a4c14d82990d2a1a7c34585d90482093a0bbc1770525047e396811f03961cec20487370c72068a0e5c4450e6d04f609e81cd0e6e10242198355039507363a083c5011a069c66186ee839713b414a829b05320c7433786d7047616720d3c741077a1cea0cdc779077a1dda09ec19b0812069c6618079011a04f20d3c19b034e1cea069c21501a5069e0d381b9818a304a0d3c4330812162c14d82990e4a18143678b830d1609045ae40a7818a029c2fa808901e204920d1c29505361c9430285390daa19fc1c180a908e9066e37783cf07961cec0cd827b0e59066e21984090b160a6c14c819b0ca6195432c868b170a19e411c859b0a6e1cc43968d1902aa16fc39b419b8bf21c943968155049d06660c88044830b0554396417d81d21de208fc361023d05de34a8675052e0a64218834a82d32e54347415f81d603bc044413d852a0a6438e815f0e6d03a61ae813c81cf1d1c047c08f0e59033e33986030cc5023e07480cf030a039c20f8ca110c205dc22a85c9111605f40cc8047811e011a073c16901cd06660cc879481cf05dc22a85c9019e1d3c07381990e25039e098827b0336105c0734185830a068c0d3841b06d22d943a741a781d2033c3c08795087a171c31883cd0f11068e06781990e61066e0cc8784830b03a437e83690836033c37c8b65030906661ad813c830b)) (q (ReplayFast.packedGroup 6 0x11a42708097073208f40728b1b16c22d8c0ac84b90916080a04bc03f0a6603e45378ab3153e0aec0eb838b14f9003e1ad83ac8017088c047810104520c5c0b583010582027c04b800b003203d41fd831317fa1b0c0078373150d0cf61148007114e023c0808223067a06d41ca8353846e21bc1a983ad949a0bc45b0439d8a6603e45558aaf05de281a1cac229067a00fc00383850a6603e455b43858b22158c21f816b0b020c0425284c500b615342708384867b0b4c18bc53301f22aac557851d15610bf645b88e9032200ca146c8cf11122334457816911950a0e0058d14848b228c1df88a0848323941af88e0847b0d5c437423791e622ec477817511c1088e00384fe842f09740ed41d98432086c46441cf89c6154a0e2c41507f903ae0758b9a836306443fa41a78322011404989410bda132a0ceccdd00b20bea0b9c22b1909056e1338c86824f099c278807f048a2f445b94007800e216207dc5430729037610b88d2800f2064003847f024e03ec06e815b1a2621ba0adc9e11aa6044441e87eb105a21341fe83db054103ee08881ce81bb0374003883d043611fc00387eb189e354c0888283051a20f4329865502b618a41ed882d04f206446a2850b035a06a40b985650a8101f61b3809e800f03ec047847f084e001c03e41398596161203ec8dd189e354c441882d109a163428481d9032204e4137861d0ca61abc03d82131ad215142738cd11a4a149403c816506a2079c04f81ad012611ca03dc28b184609ec46340078f8203ec047842708fe20b4003883d044606dc03d8c8510f501ee1378191110630e43708bcb034d001e41688831ab61d0c3f58d53189e001c43d807b0ca60a2c1098c8480f7352444140078322142421b8c39040a011437086e50dd206c45e5862d0bb206a414580490386071c0e2823700f601f4003851514b6287466f89fe81f71f0407d808f084e170c2b183b91992091c5e78b0d0b0d03ee04784271a0a03ec416884d107a06bc10a819104f211fc6a987c1189e02fc32986450b8608cc4d040fb811e109c682883d050621ec416827908fe1fac3e0808f189e08f414582130b8615941c4848909ee313428281b510ea0fd4208836f01660e740498c450c56067407d80790136109c19e82410682173417e8316873b084c0c88279084e0e7431586b1035205cc105820f049202545e7809f09ce0d44292439d8bfa190c03c809f06ce0efc432423d907a0a0c43d882d032209e423f8d530f82194c32a86290a1606a40b985c30aca0e241158c4d047a083c1d68d45137a0e744f944898b8613dc12685431a6609241238c0b09ea018c02d85bd097a16020d3cd690a8a139c0d381e68483109c27a8b790b460a9412044878b8614f4605447f84e20df4093886e8843064410f8d0d1a49049e0938818881b08640fe41d983b22132093c12709e21032093c30f011e121c187842108fe049a243c30f011e170c1388c410c760b4c43d83c110e911fe2e1838918821faa210c14f084910366518882824f04444f08126839f0754441419d832218ac31685fd1796195c0a1819d039e0eba047c86f011e21620fec27b1a61057e0af8bc0811f023c652881883b309ec4168819107a142412d8191042a07f4329828a82bf08cc0af812a824f20645d987ea811f023c42c40c99986031c0af8126811f023c4168175110102b61188b96811f0edc1ab8305015a231c454825b09e20324403841500fe023c19140c989e22f04422807911fe2dcc2068962815b02b440c825d082a01fc27881d30ce620b43138b72815b206412d84f10b8603243f5842b1782323c5cf80ad0bbe01e4054883d109a14dc6688215035e1882064c7f508562f046478b9f108a02b42ef8079015222bc46088b31a9a14dc20681af03b210840e94007800e340205ec0bd01920072056c0ad10c630941c4428d97ae0a3223ec0a9140911be279846f0d1d11de279868f00fe11be4d586d688cb1b7436744619a4e1f121e8c4f10af90246048809e876f1eec3db84610b2e0f44209831d0dae19bc1db87af0f5a01fc0e943b788c2104c18e86cf17060edc3e08d270b2e0f442328413063a1b5c2ea866f08de0d441b585290f720b945ba446f883e2d943e8446582ea1eda230c7bb0f821194230445d88ba1952232c7b7194a1eba230c7c507461f0a18ac5d5026d0a8613c8215035e0a8418a4459882a13c423043b78f8211642e483a3076d118e5a482e714950ede28a83b715dd0e960d283a488c3198c03f85ff0cde074a22cc7c30f761edc12f89930db617645fd87b08157158c0554435976e013207bc3c501ee01cc43643b58ca618a4622431584b609e414440f788b2055418a8073086a116407b83c502aa101c1da8697170a0c74100824f08c2340c443821f11591186452821f118903de22c807301ed0c56218831481ef05541e280f687bf0d841ef817681ef03dc3f48663102d0f7e27883de88bf07bc1274457903a087c418443580e610d422b445b9706088221ac43508b301cc1e2885688af0f1443f442589e2109221ac40702aa072a212c25b176608fc1f8442384f633d2210c6510c6d0ffe12d87d8802b142c00a41ab86c210c418281aa87e3198c03f8cf081ef10c407b43dd8f620f3c41243d58f8a0f3c43443d38bf21fba1e8c4ed09e21f2a1ddc4ed09e2) (q (ReplayFast.packedGroup 6 0x11ba021c67d040d00be0a987e8805b0f2c40a40258812102c3f6401f803e04bc012885710da09e4203802d008621f4276802f063a054c36b87e90c4617d45e188168087327c3f481530282205a016c0f70f7d009600f812f10ae00e407a87e8803f04bc00f802500e600b4053804302a605440ba87ec808709e40cb402d86ba01cc1188279088215141a581b105ee10c40218133005a1fbc3f2813d053900b613c802d02661fba021c0a700e50096021803902a6110401287ed002a0a72012c35d086200e413785451a2600940b387ee8087010c17480e5014e064a072c27904de151468980250862139c07e8879103a0d74072407b8fb201343f6404380f6010c218814906ba00b40e8825f1109052620581850bf206aa021c07b008605220c9c0f5035505260c2832702910616204840510ed052610f8bfb103501ee13785451a26009427380fd064a03d41e9401f803e04ba021c43f0ac60fec0c2837100f60cfc1d9836517ce010a00fc01f029207dc42d417f87920d9c3dc41498326028c118817f108609f42208149053e15140d8885d027a203a0d8c5c307cd05262a2826f1a2600946bd885c803f052442d843106ba007c407414982921f840d888530282203a0d8c1490fc2102c689839b10b905260538148832f03d40cb41ab81021fb20cbc7e5005e1fb2058c7e710f202c410b4193993e052601c8072825f207c097804f1046054c3ed8149014e20a41de882a809f065c0978193105e09bc126834b009e208c40488311056208445a8601098d064e0d5819282ff15141378231036e159c1cb81e702fe16120c9c193104620bc3ed8809084a209c68981cb106106ae0978c9f105d067e2a482310dc606ec4eb8cf305f209b40ef824d1a4607942f1807109b235ca0c9c40b080a1fca0bcc19300b504be40f87b102f204bc0518197105d04be07b85451a2603dc41187db070e07bc09780a912da0f720bcc0f702f20e1a0cbc2bf1011065601c8128830f102c1cd41818f8e05ae140813c82cf139c4a04159832206aa0abc35d026504f6219850909e20d3209dc40b1b1104ce0a98d6a8223096c67540f584ba054c07a40fd84f2158207ac40b014310c405040e584b610141ec40dd809a2e8c10f40a186ba074204bc55f0379023e12d81da810310241938bfa80f7152468b400b80162162013c2af004e3042005c83d000e002c4404027860e0aa468f80fc8017002c013807b06fa043412482470152023c10a821b010222343e484451a0e228445186050a72103c1b786d50cfe09141c18895054a0282040c21b00160434054837d048e092409d8bd704b20c3c27780970c0a1b5c31180dd001e0fa4668813302ce055c2f5808081bb181436a867f081e14e410d8d4d0f9e341c461836f07060efc15287b901430d9c5e34097843621d422287c0801f0644277858b001d023e5eb825905161954416881909de06440f8407b804e2f5c12c829d00f613bc047400f801e070c0cb80a0811f354c2c5882d0fd6064420b8243032e003a03dcbd704b20a2c32a84ef03c606c40f8402797ae09641478655170a1814013881900f6086c6a088c1088a1f3a03dc81903ea20b2013c25917ae0a3c32a8d53004e2e943f889e50fe9009e5eb881903c607d43fa400f8b1631dc0e38d1d033d002e0058007001e233446588d103e6328a007c00b000e172c04784ff114e27a44f380270436224447288b711d623a400782610d1e06441408464804f001c4538027113223ec472813d117a073403d8191006b07c432a4027800e229c44082650826167436d85d900f62162007c89105fa2392006c00d001203fa005c08f0016027400384ff114e003c0c6818309b2009c2b28195041d003e00388a709fe023c005800f030e00d40138ccb1395003e00388a709fe023c005809d001e009c0b58097046d009e06e823d158d003e00384ff114e023c080800b013a084c0c0822901ca03d4088857b000e0a34453856300de0e6404780790b5a2ba40078027110221bc0a28159047e2784209859f11210446453803f036a0e141a940f5887e158c1098007114e0b4c2e0857b04ea0a34013c08f000e2ba41a98111110221bc18082c1010a104c132802717aa03d2072c39d01c9073e0e7837708c5073e16f82eb05da28d2005c08f040621bc003888109da002c111818d09b21ee41af836d039e2caa11ec0dd023a28b2101c00b011e088c003818d0306136445382030aca083c1b68195846e31fc0ca8a2d16560b5c5934203800e229c04780dd158d07ce27688ce83b3292c16c8a4083af00ec15b400b8016088c00388a7011e0654516811d158d03760ec80dd119505ae00388a7011e06540b541cf907a046c10d82411499065641e821b10b105ae5978b2b05de28b207acbd31196234c14c88e6812f15942c2830302c201b2005c2230302061c005809b000e229c04785ad045203d42bd857500de065408080e5012e0e640a28159023a29520acc4af0a56073c4804145823a294207ac007114e023c1b68101059a03946648563087e091c04b8111028a0dfc0a5409794e62b7c55d8a0f14c22b0404b8cc081cb14cc07c8aa3153e281c55782a3012f122c0f9400b8452061c0c08213000e229c0478101044616442d6833d0af615d4146806f001e08dc0b58301001613142db851309b6) (ReplayFast.packedGroup 6 0xdf41238249021a02a464d8445003e00c4405881b102a14e430286d5077a18d440b81eb1a0e2032018c025088a326c1be8257021a02a4046804f012601740268049002a14e40188213004a1114024817f07921ee4012808d19361114214801f0256041c1848341199e06d200ac015025d017643b882f08620d7413c850b052218bc31486710d5e0f241a78b7b0f720af426881fe809f01f43dc81670792012600a8828807708d4693402f8a160c6a012c025086200ec017840b003e203c1ae81770892214c34b85fd009e0cd201dc0250076216c220829d004a011600a882280770094218802f08820a74024809300760544093882280770114012802f06ba007c0b284890b862154059805d0f720d9c54a8bc7046600ec0958065814a036a02ec48907922152022c04901260094220829d086221742838199104500be3f08025804a055c012802f02a605aa017c02502ae04dc01785ad02a606b40a9840b01b900be0a9840b03de071a012c0250fca1f6402480930fb609e40ac4025805e0174012819e805f10c40174025804a0cc2017c07b005e012404980450fde110414e801f02ca096c19c83b901621f6c2828277042a0ed4611402f8092024c02287ef005e019403dc0fd0fb5019624483bd0fcd01161ae8441053a1c1c12d801f02ca09ec2838a2307ca01143ed405d8fde07543ec404980f6020c3f0880f081601240278853019e0262027c823030e017442e404980f61f8400f883304c6102c4078083088e208c024815109e201fc0ad80e50c4a013c2eb865102860c8405482a501f5012603d8823088e110c3f0801f1066098c098880f0e52020c02280cd011d01160c88509050208841028941008a1b940d781b309d613a431685d50352149c02484b300ca1854654405d88620174244885a819b0054244804e80f70334041807b0282055c03d814102d7109407a88268283007c0dc825902de1f643f287db06c205ac0e883e107c610bc15087e9090a1f7a03dc07b081605042d680dd02af03d440440dd81ba0a4a0a0c40b02ad01ee3ec87db043e194c32a8b83170a08840a0807a838f0c9c67a4025891200920a0c4890fdd03360418441053a054c06681510fb605ac0a08441053a096c0a9801f02ca308c10a80b10aca121401783c30f720fdc2a180fc819b110c0a9801f02ca110414e80830fb6071c329865517062e1448c80cd00f5071e12d8c23042608540588b9b190a0254017807d07861ee20b7c40b080e1f9206ec6970d3e2e142ec804d043e115c244882e819b12240474099901e214c03f83de81070374041801f0666362419a408381ba007c220829d02ca020c0e380991046088406686e102a217f40b7807900fa0b420e3c0dd0fc1020e0478441053a007c0b280dd0fc2026441180cd02a20f241de87b9005e10fc2b18082819b191c5fb815a810702d403e80cd010e020c1618c8a8373202c41b84250fb9037606e81b882af07bc2188156837306e40d6c331033e06b4149419f833e0a4a0dcc01f0fba04de07a812e81bb02640dc8151077a00bc0a987db02a605ac00f816508820a7407e813706721adc06e80b0837302641de83c9005e1ee403e80cd010e0b0c6aa41ad8d2e1a7c2fe85d91a5e205410f8828833f1f6434f85d9043e1f6a0b7c7e10c8602620b2c83302a61f720a0c3150cad044e12c811281bb176406e4113842a07f2088c21504ee02fa06ec215075d007e00f803381ba01cc07b8033088204a42fc81b081bb00cc00f844103290336045807c803f06e400f40c5818a13c404e8b66818b0d84438401f838200cc00f83bd015a0262058c84302a61f7a047c08f10b902663f3815310a9023e0a987ee809f216c0a987ec805f00bc42b4033808200cc201804f1a0a0262027c033080a102c0e0801f085e013c020808f0133357431c8024811f026404780c50226094c0cf807902ca044442a408f8fc2023c3f740998fb2067c40a40338382007c02781c701320ef405881c1003e0f0c04c804f038e06442178041019a152453d839302ca00cc13c825b07b21084088835109ce01e418c8c011afa21c2019c85b10a200cc4b68852816321dc42a82791af9026604c81c703820104118801f009e09bc1268d03077a0f0c0b787e68133070400f804f038e02c41e18041046211042e580990a92160c494854f10a203740a040b18382007c1de8041193e071c118842f009e02c453d8d2303d2059427381ad0842217410e87e0816302c442a40dd991221a204cc3bd10f221dc06e84ef0a120a041348098838f070400f8041015a070e1de881482df15140b785c31a26162426c88df074223b2088c21f1a1a04420dec3bd102d06ee185889c836f1b2c6ba87d8836b13640958139176906c63de83bd0f7d00b615f802c8083070402041ab902e075443f41a586ce3042099c1330f5d05be137824c82db0e940d2816d02dd065e23584670ad5064e13383f081bb013440a4041803e04bc02083c50f6e1ebc06e87c28083007c0978041032610bc1e287ad0f8a085c3db41818faa06043eb4193803e17e41e283bd0f790106137812f1a06344c2a285c301ee169427387bb0f6e1ebc02087ac82d71f640b587ee82cf0f2443b41498ba601320a0c88506c6219a07ec0fd0fb104ce15f87c281fb00543f640e5832208e402640a780f2)))) (q (q (ReplayFast.packedGroup 6 0x17f45c281b71a22181429b84e7102a0e9c23e848080bf09ec40d8813185e042a02dc543061a34ca02bc47500ca355202ac00f03c5014e4388ca51109013e155880c809b13c4429404980062192023c683031d01161dd8852808313bc276888e80770dec442403380062202016c003105900860c88380802b2164001c0210006054c0aa80150f5a010400a80210006055401c87b30042000c0aa8015005a010402380330f7e1ebc01d87bd008a1ee41ac8cbc8077000c023803b0065011e010806b002a000c0aa87c280670054010800302aa00ca016c041002a00840018155088204a4035808d0059000e41180470006336c024880f086a2462024c04900aa0082024c06b10b5011e001885c8067000c3e24021800600844188433002a1ec4097882304b2086c05c8003005d008602680210866005401980470fba085c4194047809a011c01084330092013c3f0404d802a00cc0268833004210cc0ed825b101501360268047004210cc0248041078a0f3c42b804510a1013e355845b0bf501360238021002a00cc02683cb1071013621983cb10aa0126286814c808f005401080330f6610cc00a804f0f6d008600a804100061f1402388790042221402487ef078a21fc05b83d48093000c0238879002a1f1402083c510fe01141ea40218006005402487ef08160082024c003008e21e400a803310821f14138885d005e117c1ae86570baa0a5a023c01500060c7a022c08d06ce0212010c03300061f14420885d03de0ff2001c0210006110400a81950081000e00a8003008a05543d94045800620ca010c003025e008400a8033008a020441f4045800604bc0108015006609e4405835d026e096c21887dd07b2015c20288388043000c00a80331065000e0238101000611040948047004204ec3554021809a000c01087ed08120122010c047000601142e184f71426014c31d8d330492091c27a84871992018c02d87e9004216f4262847a80a704040e080d7022e2a3a026c0030fc1011e0018015011e0262001c05f000605540208083002a01ac3e1808d04b213bc02686db0bb2011c3da802d0f7e0e3c2828052805b005402083bd07861ef401387b88007017c03d80a1008200b400180a3086210241008103049d028e1e2807a805b0284016807b8142165c03d40a18082028c02b800310fa0f1405040a380be028410d806b030a120a050c01500d61f0a02fc0410142028c001c563087e04d42c8837117ea0ecc1838309067e000c02f84c51abe0d0a051c2ff0131028642b83c5013300543db408f8f5a03d43d84085834a0c245ee82af0562017a041c0150f5d009e1b3802680f700540994065801a0192039c36705c101ae64d8040809f09640ed4041802a01143d88015009e010402287b30f6e096403987bf085e1eec203836103a1013e00a8073008a06c40278015008a01543dd87b70f62015c0ba87c2809f0054022804f0f761ebc3d887c503de04f202ac0150145013e02281810f99012612c80a10fb500660088018808f09640414045820203da015c4930055006600c80d080630da402340258a12069a00fc0a501fd005600a880f002a011400f801510b5007e0128bc100f200c42038015003e20cc13084f103a619cc3138b73104500c600a803110a500560128015003e202c12c803110260124027881700aa206c0cd881280ab21146478ce11782205404280c107920b0c408808f0255013e00f880b04b210bc027806b1035013e42281c280930054024881b0062204c0ba88088093009400a8845191e33845e088150176021406083c90f720ef440b808f055900566aa801f004a012403d8055002a03b407880891986013c43b868f0db6176404c404f809203cc00f807b00aa005412d80b10a7202cc0b484750152013c41040b3803e012403d8055002a02c4079821502ea2082058c03100f6015400f8049002a03cc12d884f04ee085423a8233015213fc417804f09e202fc0c889951322117204cc0f30222212200ac015107d023e64780bb19c202d416282f480f701540188025003e012403d8037818e0e444b58037010a0b0c092407b90e220dc6ae886b04663214096829b108d015601281a30091013e08f80828093009402480c708e9012601882f7009e0094024807b00aa023c43e83451055015602a8355085e08446b6407b9aee21b2024c447003e00c40248025009e0bdc047887d00f61b6c2ec86d70baa19bc6b1887d003e20ec43685ad04b613fc0a48525010612b4425856500de15543468b750d4e305a047c86d0b862f04431807906aa0c1427383230ce6189c668882a8093013c02a83bd009221da041c2771af101560188025191e2f0403c85c310c6139c21582710b4e14dc054801f18820e241de883910920854319404f80aa013a02ec4ef11f90156012807f018e25ac422805d0062007c22080830b9613fc57584f300a9020e41b886d10e6211c0d7821504fe037c092407f8456032203dc68f050e0bcc41b405d804a00c4220804f018e21144b585cb09fe0154277809d088e2d9a02ac0c510e1013e018835d009e21ac6578878809f0d741de886d195e21fa018c02519360a54018802506fa091c1248c9b088a007c0c2804f1016206c40a853901a6203468381bc809f00942228c9b030a00c41be825700aa02844174031804a) (q (ReplayFast.packedGroup 6 0x26c03b857301750016113800d0009007e5988b1114a62d6c0258b6c801b00940014005844e03f40b98b9b003e0014159818b016d00165cd822701fa05cc065818b016e2a44002800c803f089c07e817301d62e4400f80610a2a000c07284d509ae025c27f8178803f0b2407e84d509ae007c27f80450025007e164800301fa02ac26885c902fa115405d85150166203c1a880f509ce148c35885fd003e00b400388530c8e20ca00fcb41022228e2006c00d002304340848a44801b29440888b58800300ac0018083000200dc1b5812d0256007c052800d05f6033407f849b02c20044028803d012100de0008083006e007e09580fd00b2007a01bc08301fa000402d84ff007e031c01b403f89fe00fc28a808f002602b402a80b316b60444529403f89fe000c2368037811e004a000c0010105006600c8a37023a294200cc04902122d3a009c2b300cd0016026880e8003000c225808f0002026c001836b089613fc09580f101fa10ec002841f020a00dc06181fb058600641fc804300ca063c66f8585076201ac522810d14a10016001844b09fe00fc000836b00c60a1409580ed01e210ec0098419015a01a45d0837104e6010c032818f037e001403a8400802703f4159801300cf01ac522810b146d004e009867d0596019c0c7406b8092044459f40018006112c27f80fd08760e6462a8455017e010c01282b300d606242b98579011e01bc0008a4d00922d2a000c07b022e289450d800114a901ee5168119164501ae06880fc80cb2fa42b983b280b7000c2e4801708aa0de404e80e5025603f45e0806480af09741ff40358b162e145b585ee80671f140408d87010500b63fc80b50fed00ae1198082804300844134029810a103c003402589b2040a010c87310a6204c21c825b0049006e20780290a5a00aa00ac7db0fde00843ef400b89e203da003c8550016001c41c807b002a006c10a821b10921ef4225815f00a5006e40a800b024221e200ac00710722054005887910ee20a4007c4ef04f6064401a81f1001e1b841f18918801720a4285885500f6171c21e815d065221ac06780e9074621da003c8551052205400b887700f6002c43c80070fce107c01c826d0296029c435400b80f6171c21e8815002e21dc194800b10d611dc3f3400b80f6002c43c843d083e09b40a5809d08a5002e00b80070fce00e440a8ca510d5001e43b806b1029000e00a80c9000e00cc00a805b09de00b413c800b0036103c1c680030539002e01c800a803701ec00a800b0bf2006a001c00300ad01c613582690fb1008e0cb8571004601c427e84790ad502ee1f680f2814702ec051404985ce012208ec2e50091046e1ad804882330b8c024411785da0122089c3c70091044616d8048821b0b64024410b859e0122084c2f10091028e1b480a281cf08cc6484017802e001a007c269001d002600480e68157126c0eb40638156002c055806281a30acc06840d798d60dc408c40ab8156171c2b1867b01ae05745d68312820f0f34024403d86d602fc01e8c5101860aec0ce410386d604ac09680cd0606058409c40d78876035a010c551004103f6096806d010503460e783030091033e1af8048819b0c040678048816f05b402440b5854e012203ec4ef0069018e00a800700c600e40664063802a006e02b805b000700b40c880070066000c068817500361acc11d806301260d6c03c807d0093214405b886901fa209405a804881fb0e8c02440f78b5e08fc0c940b7816e097407b40b78fc602dc44b80f78f722e0205bc049193603ec42880e50fc603dc05b808281ef09ec07b81c5043605c447640fb8b922f0404e845481ef005c41a40f5883a008c5e7853d04960c42079c3f508a102d66c380b481cb17242a18d3304a235fc163845481bb0474526407580ea0952000c4b90001035e15c845081ab131c2848bb8806b09e40c88035075d034e0ed8884819f033c17682eb05aa290a068c50b0059033e0ec82f105b62d52064c0c9000e00ca064c0c9005903360168033019305d403140c58fca053c429405f80be03061ab87e4817f0fac5ef40bb97c6127205cc1090236281a009cbe718fe004c004812b024a08c406d40b7883a005c1cf8054816b219c0ba885e8167141c28588b881630fb457a40a3883634ac5f640a1994200e4041409989de09a413b821917a90256233847080bb06ec278805c811f0eec40984ef10e1021612f8bd4800307e429583490aae000436383a91875000e0018bd6800f000c003408380060eda040c0030f8101ee001887480c7000c437405f80060edc0a7835710a5016e001881880ab0154005405780061faa005c00300150156029886108320cb402b405380be014c20e85c908aa11441a8836906d60fcc02d805500c601ec3dc884110e60f4443c407b88b223e447b83bf11e1018e22a836b06d2329442f886b077e21b202ac7ef00aa32943ff4055994a1fec1df87fc80a7017c0318053110a2104098825b03de0154418405380be018c029806b10f9014e035843704b620fc0898053109e355404a882f093a139c012406b84f60782031c7ef00c61fb46938cbd0dc20d6c5c287e300e60352031cca50fc9017e40b805f083a172422a836908a20fcc1b5805b102a0efc408405f903a1f6412e805f08360da422783f31036202c20b8d270dc2) (ReplayFast.packedGroup 5 0x13bc13d84370fb6064448c84cb0dc22f2c5c2803507d2167400d8c20803b007400040238fda206c4428039194a21c200fc01f002e0e64000810101f2008c3f6884f00720864070808f09fe2a92011c3990002040407c801f002e000c011841f007217e4532808f09fe001c04e840f16ca22d41c680b90109008e12f8399020203e43ef821901c2103455385c70fdd007e0008213044a007c12f80230bf200143ef840d0fdd008e00b80010006001c2078023083e00e4430808f116a00a2011c7d901321f7a00fc01700021fb400ec5f9001d00260048017003a007c0548001045e01b200fc001029e156c00f827704320a2432a85fd0045007e000814f0006008c2fe8655003d008e000814f0ab6048c658813f000e20bc1eb800501a5007e00f881b109e108c1968884803f0dd4071804f065a35c200ec80f002e216c00e885d0cba10dc3678b831232208a00ec001002b0014007400980020024007c3c1000d00361e08000801300241098003073200341b584d9178e0c042e680468013000c0008009001e0dac089400f8006003c19b8502801f00141cc8001001a01cc27f808f005e04045298b31021e08a407c8ab0801b044c000400980060e6407285430006172400284d900e62ea42c082290045001623680028003000c00080050012028464d8d870f8a00343d787b3001e1f0a006c0050f6d002600287b7001200143d787b3001a1f0c019800f801e1ec2006c00300020da46494009800a002400b87c2801300143db87af0f5a0004001865d0d9e2e0c6c38460800b000c0008005014202b4001841b06d2314c0048481013e0a0c05184d9002e0c0404a861e8013000c003800900f2021c00e841b06d2314c6c3818900ae1344609822d030600bc05480bd025603bc06f8015041a1fa437085fd00190056003836f00ae007c00687d90fb61f7c3f7801501aa15441a3832a803f17fc2ea852701ce046a00ec00306d2361c20d8c5310ae203c3f0885d04ce104460988230152361461c4009810e000c1b480cd182608b460280bc800b000c000841b06d202c40028c5300120cec26c80cd0d06039a002c00306d211546c38bed0836314c0188055000a13040c6818901660cdc095812d014a007404580db0af2172440783ef10b630fc277801e803b000c6c380b306d22fb4216809f0126208c407819910b90016001841b06d2314c066818b1aa900060008005000602840418227004a2e6c60981730316005c01f400d828610440034005800600041968083000200141138003172203ac5cd817301fa014c03f8089018600340e482b5003a062c1248247049602dc0c1820b161e))) (q (ReplayFast.packedGroup 4 0x51c532836b001e2fb427f800d0002040400d8011028a15cc06b80d917d2004a008c00f000610ec5f684ff089e0dac04e8017028e0034268801100322e4c0fd866903ae063c1b8846702c60eaa00bc0030876113c1b5800f17da13fc031801d003e006c00b805c803f0004062808f029e328c3f7401d80060dac1a884ff0002216c02080710036031405985a88037283c084804902222b7c56782dd15a9005e02b8b80801b003400184550002000c1b58107000d003e2258002801b2e8400140098012005c006800f002a216c00a883f1036006c0ee80008037005401d8002802b03ec001400f8002003c00a87ee801f1f8400087dd043604843ec400d802e0024000800d0fb21f843ee821b00fa1f6a006c597002e0004006888b0036023c00785ad04f610dc01084131aae021410d881e801f165c00b801b011e0034000800f000a00840ba883080370034001841f00020da45b2801b1082207410d807d1061006e006827b0b2e222c000801b1016086c618401b811a165c000801b004e003a00dc4ef001a046c614400d8b2e0004407800d04d2001c002885d0a0e0cbc429808d004e044a00bc0090006005c00d880f0fc2216c20f803914ca09a4429809d16ca217421b8d571045006e00b81c10012000c00f832d0046097c00e87d90fde) (q (ReplayFast.packedGroup 3 0x20aa001c00d0012215c0008009001a001c0078003002610f42e3832d065207b400580170ffe04541d18804802f003400481ed000205c410c884a8017227c40088d911ea08640054013801a00240038001001e06aa003c00d0012000c20f8861002a0044003881710fa05ec10640118012003442b400f90ae053c3f4400d80020404001800d001e004420d841f089a13fc047801300be0372009c0030832107c20d840300022b6c009885b00e2167436c85d706ae223c0d087f68027000c20c841f0836100c0008057000e004c2ce86d90bae02bc060401386ae21c2008c00f000610ec5f6808f000610ec227809d002e) (ReplayFast.packedGroup 1 0x600140008009001a001c007801100ae0822003c00d0012205c0088001000617e400680091076086c00a887d00fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20427 : (runProg 6 (evenMask 217) (s20427,get4 s20427 0) p20427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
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
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h15 h39 h44 h56 h64 h68 h72 h79 h80 h84 h88 h103 h108 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u87 := (R u88 (R u84 (R u72 Z1233 72) 84) 88)
  have u86 := (R u88 (R u84 (R u72 Z1239 72) 84) 88)
  have u96 := (R u88 (R u84 (R u72 Z1244 72) 84) 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s20427 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5172,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1383,(R (R Z6763 u64 64) u68 68),Z1383,Z1383⟩,(R u109 Z2328 109),Z3456⟩,⟨⟨(R Z269 u8 8),(R (R Z5305 u15 15) u79 79),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u29 Z1568 29),(R Z7191 u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2521 113),Z3722⟩,⟨⟨Z565,Z5935,Z565,Z565⟩,⟨(R (R Z1869 u68 68) u108 108),Z7531,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,(R Z2785 u86 86),Z4114⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z6436,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,Z2156,(R u124 (R Z3099 u108 108) 124),Z4555⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5223 u15 15) u79 79) u87 87),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z6808 u68 68),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u109 Z2360 109),Z3530⟩,⟨⟨(R u1 Z408 1),(R Z5489 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7323,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2554 113),Z3767⟩,⟨⟨(R u44 Z585 44),(R Z6024 u68 68),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1947,Z7688,Z1947,Z1947⟩,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R (R Z4199 u15 15) u79 79) u87 87)⟩,⟨⟨(R Z1119 u24 24),(R Z6531 u64 64),(R Z1119 u24 24),(R Z1119 u24 24)⟩,(R u44 Z2199 44),Z3195,Z4688⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5246 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1475 29),(R Z6848 u68 68),(R u29 Z1475 29),(R u29 Z1475 29)⟩,Z2435,Z3585⟩,⟨⟨Z492,(R Z5567 u87 87),Z492,Z492⟩,⟨Z1800,(R Z7418 u80 80),Z1800,Z1800⟩,(R u113 Z2604 113),Z3854⟩,⟨⟨Z695,Z6214,Z695,Z695⟩,⟨Z1974,Z7737,Z1974,Z1974⟩,(R u124 Z2983 124),(R (R Z4231 u15 15) u79 79)⟩,⟨⟨Z1307,Z6608,Z1307,Z1307⟩,(R u44 Z2246 44),Z3263,(R (R Z4932 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5270 u15 15) u79 79),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u29 Z1505 29),(R Z6941 u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2497 49),Z3641⟩,⟨⟨Z522,(R Z5712 u96 96),Z522,Z522⟩,⟨Z1830,(R Z7475 u80 80),Z1830,Z1830⟩,(R u113 Z2719 113),Z3882⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6328 u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u56 Z2044 56),Z7803,(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u124 Z3030 124),(R Z4366 u86 86)⟩,⟨⟨Z1351,Z6682,Z1351,Z1351⟩,(R u45 Z2304 45),Z3355,(R (R (R Z5062 u15 15) u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5208 u15 15) u79 79) u86 86) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1407,(R (R Z6778 u64 64) u68 68),Z1407,Z1407⟩,(R u45 Z2332 45),Z3488⟩,⟨⟨(R u72 Z284 72),(R Z5438 u86 86),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R Z1627 u24 24),(R Z7198 u80 80),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u49 Z2525 49),Z3732⟩,⟨⟨Z571,(R Z5980 u68 68),Z571,Z571⟩,⟨(R u109 Z1906 109),Z7542,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u56 Z2796 56),(R (R Z4122 u15 15) u79 79)⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R Z6448 u64 64),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,Z2179,(R u124 (R Z3104 u108 108) 124),Z4595⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5228 u15 15) u79 79) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u124 (R u84 Z1448 84) 124),(R Z6829 u68 68),(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,(R u109 Z2364 109),Z3536⟩,⟨⟨Z459,(R Z5502 u86 86),Z459,Z459⟩,⟨Z1734,(R Z7361 u64 64),Z1734,Z1734⟩,(R u113 Z2558 113),Z3799⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z6082,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1951,(R Z7704 u64 64),Z1951,Z1951⟩,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R (R Z4209 u15 15) u79 79) u96 96)⟩,⟨⟨(R Z1170 u24 24),Z6548,(R Z1170 u24 24),(R Z1170 u24 24)⟩,Z2230,Z3208,Z4708⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5251 u15 15) u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1485 93),(R (R Z6855 u64 64) u68 68),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2459 u64 64),Z3593⟩,⟨⟨Z499,Z5593,Z499,Z499⟩,⟨Z1815,(R Z7440 u80 80),Z1815,Z1815⟩,(R u113 Z2615 113),Z3861⟩,⟨⟨(R Z720 u80 80),Z6252,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u39 Z1996 39),Z7742,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z2988 124),(R (R Z4246 u15 15) u79 79)⟩,⟨⟨Z1315,(R Z6628 u64 64),Z1315,Z1315⟩,(R u44 Z2253 44),(R u124 Z3302 124),(R Z4961 u86 86)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(R (R Z5276 u15 15) u79 79),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨(R u29 Z1509 29),(R Z6970 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2507 113),Z3651⟩,⟨⟨(R Z537 u15 15),(R Z5745 u96 96),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1834,(R Z7481 u80 80),Z1834,Z1834⟩,(R u56 Z2738 56),Z3886⟩,⟨⟨(R Z906 u20 20),Z6370,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u72 Z2071 72),(R Z7816 u64 64),(R u72 Z2071 72),(R u72 Z2071 72)⟩,Z3044,Z4450⟩,⟨⟨Z1356,(R Z6687 u64 64),Z1356,Z1356⟩,(R u109 Z2313 109),Z3375,(R (R Z5067 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5212 u15 15) u79 79) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1411,(R (R Z6791 u68 68) u80 80),Z1411,Z1411⟩,(R u45 Z2336 45),Z3495⟩,⟨⟨(R Z298 u86 86),(R (R Z5459 u86 86) u96 96),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R (R Z1631 u24 24) u64 64),Z7207,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,(R u49 Z2530 49),Z3739⟩,⟨⟨(R u44 Z575 44),(R Z5994 u68 68),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨Z1925,Z7557,Z1925,Z1925⟩,(R (R Z2835 u87 87) u120 120),(R Z4147 u96 96)⟩,⟨⟨(R u29 Z1044 29),Z6513,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R Z2184 u108 108),(R u109 (R u93 Z3147 93) 109),Z4614⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5234 u15 15) u79 79) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u124 Z1455 124),(R Z6839 u68 68),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u45 (R u39 Z2384 39) 45),Z3543⟩,⟨⟨Z475,(R Z5526 u87 87),Z475,Z475⟩,⟨Z1751,Z7388,Z1751,Z1751⟩,(R u49 Z2578 49),Z3827⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z6100 u64 64),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1962,Z7723,Z1962,Z1962⟩,(R u113 Z2933 113),(R (R Z4215 u15 15) u79 79)⟩,⟨⟨(R u29 Z1260 29),Z6580,(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2235,(R Z3234 u64 64),(R (R (R Z4923 u15 15) u79 79) u87 87)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5258 u15 15) u79 79) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1495 93),(R Z6869 u68 68),(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R Z2484 u80 80) u108 108),Z3613⟩,⟨⟨Z504,Z5646,Z504,Z504⟩,⟨Z1821,(R Z7449 u80 80),Z1821,Z1821⟩,Z2628,Z3874⟩,⟨⟨Z790,Z6274,Z790,Z790⟩,⟨Z2030,Z7761,Z2030,Z2030⟩,Z3018,(R (R Z4314 u86 86) u87 87)⟩,⟨⟨Z1322,Z6664,Z1322,Z1322⟩,(R (R u44 Z2266 44) u60 60),Z3324,(R Z4978 u87 87)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5283 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1536 93),(R Z7035 u64 64),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2511 113),Z3677⟩,⟨⟨Z547,Z5760,Z547,Z547⟩,⟨(R u44 Z1838 44),(R Z7486 u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u56 Z2750 56),(R Z4062 u86 86)⟩,⟨⟨(R Z934 u86 86),(R Z6400 u64 64),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u109 Z2110 109),(R Z7845 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3082 124),Z4510⟩,⟨⟨Z1360,(R Z6706 u64 64),Z1360,Z1360⟩,(R u109 Z2317 109),Z3413,(R Z5097 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5217 u15 15) u79 79) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1419,(R Z6798 u68 68),Z1419,Z1419⟩,(R u109 Z2356 109),Z3505⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z5476 u86 86),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7298 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2550 113),Z3761⟩,⟨⟨(R u44 Z581 44),(R Z6010 u68 68),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1940,(R Z7604 u64 64),Z1940,Z1940⟩,(R (R Z2839 u87 87) u103 103),Z4182⟩,⟨⟨Z1112,Z6520,Z1112,Z1112⟩,Z2189,(R Z3180 u64 64),Z4656⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5240 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1471 29),(R Z6844 u68 68),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u45 (R u39 Z2396 39) 45),Z3574⟩,⟨⟨Z485,(R (R Z5541 u87 87) u96 96),Z485,Z485⟩,⟨Z1762,(R Z7403 u80 80),Z1762,Z1762⟩,(R u49 Z2590 49),Z3843⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z6184,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1969,(R Z7731 u64 64),Z1969,Z1969⟩,Z2965,(R (R Z4226 u15 15) u79 79)⟩,⟨⟨(R u93 Z1286 93),Z6592,(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R Z2239 u108 108),Z3246,(R (R Z4927 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5263 u15 15) u79 79) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1501 29),(R (R Z6877 u64 64) u68 68),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2490 49),Z3618⟩,⟨⟨Z509,Z5687,Z509,Z509⟩,⟨(R u44 Z1826 44),(R (R Z7460 u64 64) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u124 (R u84 Z2674 84) 124),Z3878⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6288,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u39 Z2035 39),Z7782,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R Z3024 u60 60),(R Z4342 u86 86)⟩,⟨⟨Z1330,Z6676,Z1330,Z1330⟩,(R u45 Z2299 45),Z3339,(R (R (R Z5058 u15 15) u79 79) u86 86)⟩⟩,⟨⟨⟨Z247,(R (R Z5297 u15 15) u79 79),Z247,Z247⟩,⟨(R u29 Z1555 29),(R Z7136 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2515 113),Z3686⟩,⟨⟨(R Z561 u79 79),Z5806,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1856,(R Z7521 u64 64),Z1856,Z1856⟩,(R Z2781 u120 120),Z4083⟩,⟨⟨(R Z988 u87 87),Z6420,(R Z988 u87 87),(R Z988 u87 87)⟩,Z2145,(R u124 Z3089 124),(R Z4531 u96 96)⟩,⟨⟨Z1369,(R Z6748 u68 68),Z1369,Z1369⟩,(R u109 Z2322 109),Z3430,(R Z5141 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5173,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1394,(R Z6766 u68 68),Z1394,Z1394⟩,Z2329,Z3458⟩,⟨⟨(R Z270 u8 8),(R (R Z5306 u15 15) u79 79),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1592 93),(R Z7194 u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2522,Z3725⟩,⟨⟨Z567,(R Z5960 u68 68),Z567,Z567⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z7538 u64 64),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,(R (R Z2786 u86 86) u120 120),Z4118⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z6440,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,Z2161,(R u124 (R Z3101 u108 108) 124),Z4568⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5224 u15 15) u79 79) u87 87) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1442,(R Z6809 u68 68),Z1442,Z1442⟩,(R u109 Z2361 109),Z3531⟩,⟨⟨Z429,(R Z5494 u86 86),Z429,Z429⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7327,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2555 113),Z3793⟩,⟨⟨Z594,(R (R Z6026 u64 64) u68 68),Z594,Z594⟩,⟨Z1948,Z7692,Z1948,Z1948⟩,(R u56 (R Z2863 u24 24) 56),(R (R Z4202 u15 15) u79 79)⟩,⟨⟨Z1160,(R Z6532 u64 64),Z1160,Z1160⟩,Z2209,Z3205,Z4691⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5247 u15 15) u79 79) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1477 29),(R Z6850 u68 68),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u44 Z2442 44),Z3586⟩,⟨⟨Z496,(R Z5572 u87 87),Z496,Z496⟩,⟨(R Z1812 u103 103),(R Z7419 u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2612 113),Z3855⟩,⟨⟨Z696,Z6220,Z696,Z696⟩,⟨Z1976,Z7738,Z1976,Z1976⟩,(R u124 Z2984 124),(R (R Z4233 u15 15) u79 79)⟩,⟨⟨Z1309,Z6610,Z1309,Z1309⟩,(R u44 Z2247 44),(R u124 Z3291 124),(R (R Z4935 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z5271 u15 15) u79 79),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u29 Z1506 29),(R Z6944 u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2502 49),Z3642⟩,⟨⟨(R Z533 u15 15),(R Z5718 u96 96),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1831,(R Z7477 u80 80),Z1831,Z1831⟩,(R u113 Z2720 113),Z3883⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6330 u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u56 Z2047 56),Z7809,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u124 Z3031 124),Z4422⟩,⟨⟨Z1353,Z6683,Z1353,Z1353⟩,(R u45 Z2305 45),Z3357,(R (R Z5063 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5209 u15 15) u79 79) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1408,(R (R Z6782 u68 68) u80 80),Z1408,Z1408⟩,(R u45 Z2333 45),Z3489⟩,⟨⟨(R u72 Z286 72),(R Z5441 u86 86),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z7199 u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u49 Z2526 49),Z3733⟩,⟨⟨(R u44 Z572 44),(R Z5988 u68 68),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u109 Z1917 109),Z7543,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u56 (R u39 Z2797 39) 56),(R (R Z4123 u15 15) u79 79)⟩,⟨⟨(R u84 Z1030 84),Z6496,(R u84 Z1030 84),(R u84 Z1030 84)⟩,Z2180,(R u45 (R u29 Z3115 29) 45),Z4600⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5229 u15 15) u79 79) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u124 Z1449 124),(R Z6830 u68 68),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u109 Z2365 109),Z3538⟩,⟨⟨Z469,(R Z5508 u86 86),Z469,Z469⟩,⟨Z1735,Z7372,Z1735,Z1735⟩,Z2575,Z3800⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z6084,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨Z1956,Z7707,Z1956,Z1956⟩,(R u49 Z2895 49),(R (R (R Z4210 u15 15) u79 79) u96 96)⟩,⟨⟨(R Z1172 u24 24),Z6550,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2232,Z3209,Z4730⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5252 u15 15) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1486 93),(R Z6857 u68 68),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2469,Z3594⟩,⟨⟨Z500,(R Z5603 u96 96),Z500,Z500⟩,⟨(R Z1817 u103 103),(R Z7442 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u113 Z2616 113),Z3866⟩,⟨⟨(R Z721 u80 80),Z6256,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u39 Z1998 39),Z7743,(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2991,(R (R Z4247 u15 15) u79 79)⟩,⟨⟨Z1316,Z6654,Z1316,Z1316⟩,(R u44 Z2255 44),(R (R Z3314 u96 96) u120 120),(R Z4964 u86 86)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5278 u15 15) u79 79),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1510 29),(R Z6991 u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2508 113),Z3671⟩,⟨⟨Z541,(R Z5746 u96 96),Z541,Z541⟩,⟨(R u44 Z1835 44),(R (R Z7482 u64 64) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u56 Z2747 56),Z4050⟩,⟨⟨(R Z907 u20 20),Z6372,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u72 Z2074 72),Z7835,(R u72 Z2074 72),(R u72 Z2074 72)⟩,Z3051,Z4462⟩,⟨⟨Z1357,(R Z6688 u64 64),Z1357,Z1357⟩,(R u109 Z2314 109),Z3376,(R (R Z5068 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5213 u15 15) u79 79) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1413,(R (R (R Z6792 u64 64) u68 68) u80 80),Z1413,Z1413⟩,(R u45 Z2337 45),Z3498⟩,⟨⟨Z300,(R (R Z5462 u86 86) u96 96),Z300,Z300⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z7247 u64 64),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,(R u49 Z2531 49),Z3756⟩,⟨⟨(R u44 Z578 44),(R Z5996 u68 68),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1935,Z7559,Z1935,Z1935⟩,(R (R (R Z2836 u87 87) u103 103) u120 120),Z4151⟩,⟨⟨(R u93 Z1088 93),Z6514,(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R Z2185 u108 108),(R u109 (R u93 Z3150 93) 109),Z4618⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5236 u15 15) u79 79) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z6840 u68 68),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,(R u45 Z2385 45),Z3564⟩,⟨⟨Z478,(R Z5527 u87 87),Z478,Z478⟩,⟨Z1759,Z7389,Z1759,Z1759⟩,(R u49 Z2579 49),Z3829⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z6148,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1963,Z7725,Z1963,Z1963⟩,(R u113 Z2934 113),(R (R Z4216 u15 15) u79 79)⟩,⟨⟨(R u29 Z1261 29),Z6582,(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R Z2236 u108 108),(R Z3235 u64 64),(R (R Z4924 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5259 u15 15) u79 79) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1498 93),(R Z6874 u68 68),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R Z2485 u80 80),Z3614⟩,⟨⟨Z506,(R Z5658 u96 96),Z506,Z506⟩,⟨Z1822,(R Z7451 u80 80),Z1822,Z1822⟩,(R (R Z2652 u20 20) u60 60),Z3875⟩,⟨⟨Z793,Z6276,Z793,Z793⟩,⟨(R u39 Z2031 39),(R Z7767 u64 64),(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R Z3020 u60 60),(R Z4318 u86 86)⟩,⟨⟨Z1323,Z6668,Z1323,Z1323⟩,(R (R u44 Z2267 44) u60 60),Z3331,Z4981⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5284 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z7077 u80 80),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,(R u113 Z2512 113),Z3679⟩,⟨⟨Z548,Z5781,Z548,Z548⟩,⟨Z1845,(R (R Z7488 u64 64) u80 80),Z1845,Z1845⟩,Z2754,Z4070⟩,⟨⟨Z936,Z6408,Z936,Z936⟩,⟨(R u109 Z2115 109),Z7846,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3083 124),(R Z4519 u96 96)⟩,⟨⟨Z1362,(R Z6711 u64 64),Z1362,Z1362⟩,(R u109 Z2318 109),Z3417,(R Z5108 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5220 u15 15) u79 79) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1425,(R Z6801 u68 68),Z1425,Z1425⟩,(R u109 Z2357 109),Z3506⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z5479 u86 86),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7305 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2551 113),Z3762⟩,⟨⟨Z582,(R Z6012 u68 68),Z582,Z582⟩,⟨Z1943,Z7607,Z1943,Z1943⟩,(R u56 Z2841 56),(R (R (R Z4194 u15 15) u79 79) u86 86)⟩,⟨⟨Z1114,Z6524,Z1114,Z1114⟩,(R u44 Z2191 44),(R Z3181 u64 64),Z4666⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5241 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u29 Z1472 29),(R Z6845 u68 68),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u109 Z2409 109),Z3575⟩,⟨⟨Z486,(R Z5546 u87 87),Z486,Z486⟩,⟨Z1763,(R Z7406 u80 80),Z1763,Z1763⟩,(R u49 Z2591 49),Z3847⟩,⟨⟨Z671,Z6192,Z671,Z671⟩,⟨Z1971,Z7733,Z1971,Z1971⟩,(R Z2970 u60 60),(R (R Z4227 u15 15) u79 79)⟩,⟨⟨(R u93 Z1287 93),Z6596,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2240 u108 108),Z3258,(R (R Z4928 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5266 u15 15) u79 79) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1502 29),(R Z6878 u68 68),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2492 49),Z3619⟩,⟨⟨Z510,Z5697,Z510,Z510⟩,⟨(R u44 Z1827 44),(R Z7463 u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2681,Z3879⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6290 u64 64),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z7787,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,(R u124 Z3026 124),(R Z4350 u86 86)⟩,⟨⟨Z1342,Z6678,Z1342,Z1342⟩,(R u45 Z2300 45),Z3351,(R (R (R Z5059 u15 15) u79 79) u87 87)⟩⟩,⟨⟨⟨Z255,(R (R Z5298 u15 15) u79 79),Z255,Z255⟩,⟨(R u29 Z1557 29),Z7165,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2516 113),Z3688⟩,⟨⟨Z562,Z5809,Z562,Z562⟩,⟨(R (R Z1866 u68 68) u108 108),Z7522,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,(R (R Z2782 u86 86) u120 120),Z4086⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z6428,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,(R u44 Z2150 44),(R u124 Z3091 124),(R Z4546 u96 96)⟩,⟨⟨Z1370,(R (R Z6749 u68 68) u80 80),Z1370,Z1370⟩,(R u109 Z2323 109),Z3451,Z5148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5181,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1396,(R Z6770 u68 68),Z1396,Z1396⟩,(R u45 Z2330 45),Z3471⟩,⟨⟨(R u72 Z275 72),(R (R Z5312 u15 15) u79 79),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z7196 u80 80),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,(R u49 Z2523 49),Z3729⟩,⟨⟨Z568,(R Z5964 u68 68),Z568,Z568⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7540,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2787,Z4119⟩,⟨⟨(R u84 Z1024 84),Z6444,(R u84 Z1024 84),(R u84 Z1024 84)⟩,Z2170,(R u124 (R Z3102 u108 108) 124),Z4583⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5225 u15 15) u79 79) u87 87),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u124 Z1443 124),(R Z6813 u68 68),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u109 Z2362 109),Z3533⟩,⟨⟨(R u65 Z434 65),(R Z5497 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1712,Z7348,Z1712,Z1712⟩,(R u113 Z2556 113),Z3794⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z6028 u64 64) u68 68),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨Z1949,(R Z7696 u64 64),Z1949,Z1949⟩,(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R Z4203 u15 15) u79 79)⟩,⟨⟨Z1165,Z6534,Z1165,Z1165⟩,Z2215,Z3206,Z4702⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5248 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1483 29),(R Z6851 u68 68),(R u29 Z1483 29),(R u29 Z1483 29)⟩,Z2444,Z3589⟩,⟨⟨Z497,(R Z5575 u87 87),Z497,Z497⟩,⟨(R Z1813 u103 103),(R Z7421 u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2613 113),Z3856⟩,⟨⟨(R Z718 u80 80),Z6228,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u39 Z1983 39),Z7739,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z2985 124),(R (R Z4234 u15 15) u79 79)⟩,⟨⟨Z1310,Z6612,Z1310,Z1310⟩,(R u44 Z2249 44),Z3293,(R (R Z4936 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5272 u15 15) u79 79),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u29 Z1507 29),Z6951,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2505 49),Z3647⟩,⟨⟨(R Z534 u15 15),(R Z5720 u96 96),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u44 Z1832 44),(R Z7479 u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2731,Z3884⟩,⟨⟨Z883,(R Z6341 u80 80),Z883,Z883⟩,⟨Z2067,Z7810,Z2067,Z2067⟩,(R u124 Z3032 124),(R Z4426 u96 96)⟩,⟨⟨Z1354,Z6684,Z1354,Z1354⟩,(R u45 Z2310 45),Z3359,(R (R Z5064 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5210 u15 15) u79 79) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1409,(R (R Z6783 u68 68) u80 80),Z1409,Z1409⟩,(R u45 Z2334 45),Z3491⟩,⟨⟨(R u72 Z288 72),(R Z5449 u86 86),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1629 u64 64),(R Z7200 u80 80),(R Z1629 u64 64),(R Z1629 u64 64)⟩,(R u49 Z2528 49),Z3735⟩,⟨⟨Z573,(R Z5990 u68 68),Z573,Z573⟩,⟨(R Z1920 u103 103),Z7544,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u39 Z2807 39),(R Z4130 u86 86)⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z6500,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,Z2182,(R u45 (R u29 Z3121 29) 45),Z4602⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5230 u15 15) u79 79) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1453 84),(R Z6834 u68 68),(R u84 Z1453 84),(R u84 Z1453 84)⟩,Z2382,Z3540⟩,⟨⟨Z471,(R Z5515 u87 87),Z471,Z471⟩,⟨Z1736,(R Z7376 u64 64),Z1736,Z1736⟩,(R u49 Z2576 49),Z3823⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z6092,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨Z1957,(R Z7711 u64 64),Z1957,Z1957⟩,(R u49 Z2902 49),(R (R (R Z4211 u15 15) u79 79) u96 96)⟩,⟨⟨Z1254,Z6552,Z1254,Z1254⟩,Z2233,Z3211,(R (R Z4904 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5253 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1489 93),(R Z6858 u68 68),(R u93 Z1489 93),(R u93 Z1489 93)⟩,Z2475,Z3595⟩,⟨⟨Z501,Z5620,Z501,Z501⟩,⟨Z1818,(R (R Z7443 u64 64) u80 80),Z1818,Z1818⟩,(R u113 Z2617 113),Z3868⟩,⟨⟨Z722,Z6260,Z722,Z722⟩,⟨(R u39 Z2001 39),(R Z7747 u64 64),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2997,(R (R Z4250 u15 15) u79 79)⟩,⟨⟨Z1318,Z6656,Z1318,Z1318⟩,(R u44 Z2257 44),Z3319,(R (R Z4968 u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5279 u15 15) u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1532 93),(R Z7008 u64 64),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2509 113),Z3674⟩,⟨⟨Z542,Z5754,Z542,Z542⟩,⟨(R u44 Z1836 44),(R Z7484 u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u56 Z2748 56),(R (R Z4054 u15 15) u79 79)⟩,⟨⟨(R u84 Z924 84),Z6382,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z2077 u103 103) u120 120),Z7843,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u124 Z3079 124),Z4466⟩,⟨⟨Z1358,Z6696,Z1358,Z1358⟩,(R u109 Z2315 109),Z3382,(R (R Z5071 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5215 u15 15) u79 79) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1414,(R Z6796 u68 68),Z1414,Z1414⟩,(R u45 Z2338 45),Z3500⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z5468 u86 86),(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7271 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2532 49),Z3758⟩,⟨⟨Z579,(R Z6000 u68 68),Z579,Z579⟩,⟨Z1936,Z7588,Z1936,Z1936⟩,(R (R (R Z2837 u87 87) u103 103) u120 120),Z4162⟩,⟨⟨(R (R Z1091 u86 86) u87 87),Z6515,(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,(R Z2186 u108 108),(R u109 (R u93 Z3151 93) 109),Z4619⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5237 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1468 29),(R Z6842 u68 68),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 (R u39 Z2393 39) 45),Z3566⟩,⟨⟨Z482,(R Z5531 u87 87),Z482,Z482⟩,⟨Z1760,Z7390,Z1760,Z1760⟩,(R u49 Z2588 49),Z3830⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6150,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1966,(R Z7726 u64 64),Z1966,Z1966⟩,Z2942,(R (R Z4218 u15 15) u79 79)⟩,⟨⟨(R u29 Z1266 29),Z6584,(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R Z2237 u108 108),Z3237,(R (R Z4925 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5261 u15 15) u79 79) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1499 93),(R Z6875 u68 68),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R Z2486 u80 80) u108 108),Z3615⟩,⟨⟨Z507,Z5670,Z507,Z507⟩,⟨(R u44 Z1823 44),(R Z7456 u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u124 (R u84 Z2663 84) 124),Z3876⟩,⟨⟨Z796,Z6280,Z796,Z796⟩,⟨(R u39 Z2032 39),Z7770,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R Z3022 u60 60),(R (R Z4326 u86 86) u96 96)⟩,⟨⟨Z1325,Z6673,Z1325,Z1325⟩,(R (R u44 Z2268 44) u60 60),Z3335,(R Z5003 u96 96)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5293 u15 15) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1553,(R Z7080 u80 80),Z1553,Z1553⟩,(R u113 Z2513 113),Z3680⟩,⟨⟨(R Z559 u79 79),Z5796,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1847,Z7493,Z1847,Z1847⟩,Z2768,(R Z4078 u96 96)⟩,⟨⟨(R Z959 u20 20),Z6412,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z2122 109),(R Z7848 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3085 124),(R Z4526 u96 96)⟩,⟨⟨Z1365,(R (R Z6730 u64 64) u68 68),Z1365,Z1365⟩,(R u109 Z2319 109),Z3422,(R Z5110 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5221 u15 15) u79 79) u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z6802 u68 68),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2358 109),Z3527⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z5480 u86 86),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7312,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2552 113),Z3763⟩,⟨⟨(R u44 Z583 44),(R Z6016 u68 68),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1945,(R Z7611 u64 64),Z1945,Z1945⟩,(R u56 Z2846 56),(R (R (R Z4195 u15 15) u79 79) u86 86)⟩,⟨⟨(R Z1116 u24 24),Z6528,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u44 Z2197 44),(R Z3182 u64 64),Z4676⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5242 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u29 Z1473 29),(R Z6846 u68 68),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u109 Z2411 109),Z3581⟩,⟨⟨Z488,(R Z5554 u87 87),Z488,Z488⟩,⟨Z1765,(R Z7407 u80 80),Z1765,Z1765⟩,(R u113 Z2602 113),Z3850⟩,⟨⟨Z682,Z6204,Z682,Z682⟩,⟨Z1972,Z7735,Z1972,Z1972⟩,(R u124 Z2973 124),(R (R Z4228 u15 15) u79 79)⟩,⟨⟨(R u93 Z1293 93),(R Z6599 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u44 Z2243 44),Z3259,(R (R Z4930 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R (R Z5267 u15 15) u79 79) u96 96),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u29 Z1503 29),(R (R Z6882 u64 64) u68 68),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2494 49),Z3620⟩,⟨⟨Z511,Z5701,Z511,Z511⟩,⟨Z1828,(R Z7466 u80 80),Z1828,Z1828⟩,(R u49 Z2682 49),Z3880⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z6292 u64 64),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z7789,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u124 Z3028 124),(R Z4352 u86 86)⟩,⟨⟨Z1347,Z6680,Z1347,Z1347⟩,(R u45 Z2301 45),Z3352,(R (R Z5060 u15 15) u79 79)⟩⟩,⟨⟨⟨Z264,(R (R Z5301 u15 15) u79 79),Z264,Z264⟩,⟨(R u29 Z1564 29),Z7183,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2517 113),Z3708⟩,⟨⟨(R Z563 u79 79),Z5816,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R Z1867 u68 68),Z7523,(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R (R Z2783 u86 86) u120 120),Z4087⟩,⟨⟨(R u84 Z1017 84),Z6430,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u44 Z2151 44),(R u124 Z3093 124),(R Z4550 u96 96)⟩,⟨⟨Z1375,(R Z6753 u68 68),Z1375,Z1375⟩,(R u109 Z2325 109),Z3452,Z5158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5186,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1406,(R Z6774 u68 68),Z1406,Z1406⟩,(R u45 Z2331 45),Z3472⟩,⟨⟨(R u72 Z277 72),(R Z5437 u86 86),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1618,(R Z7197 u80 80),Z1618,Z1618⟩,(R u49 Z2524 49),Z3730⟩,⟨⟨Z570,(R Z5968 u68 68),Z570,Z570⟩,⟨(R u109 Z1905 109),Z7541,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u56 (R u39 Z2795 39) 56),(R (R Z4121 u15 15) u79 79)⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),(R Z6446 u64 64),(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,Z2171,(R u124 (R Z3103 u108 108) 124),Z4587⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5226 u15 15) u79 79) u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1447 84),(R (R Z6817 u64 64) u68 68),(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u109 Z2363 109),Z3534⟩,⟨⟨Z455,(R Z5501 u86 86),Z455,Z455⟩,⟨Z1723,(R Z7352 u64 64),Z1723,Z1723⟩,(R u113 Z2557 113),Z3797⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z6036,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1950,Z7700,Z1950,Z1950⟩,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z4206 u15 15) u79 79)⟩,⟨⟨Z1167,Z6536,Z1167,Z1167⟩,Z2229,Z3207,Z4704⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5249 u15 15) u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1484 93),(R Z6853 u68 68),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u44 Z2453 44),Z3591⟩,⟨⟨Z498,(R Z5580 u87 87),Z498,Z498⟩,⟨(R Z1814 u103 103),(R Z7439 u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2614 113),Z3857⟩,⟨⟨(R Z719 u80 80),Z6244,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u39 Z1984 39),(R Z7740 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z2986 124),(R (R Z4235 u15 15) u79 79)⟩,⟨⟨Z1311,(R Z6626 u64 64),Z1311,Z1311⟩,(R u44 Z2251 44),(R u124 Z3296 124),(R (R Z4955 u86 86) u96 96)⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (R Z5275 u15 15) u79 79),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R u29 Z1508 29),(R Z6958 u64 64),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2506 113),Z3649⟩,⟨⟨Z536,(R Z5733 u96 96),Z536,Z536⟩,⟨(R u44 Z1833 44),(R Z7480 u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2734,Z3885⟩,⟨⟨Z900,(R Z6343 u80 80),Z900,Z900⟩,⟨(R u72 Z2069 72),(R Z7811 u64 64),(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R u124 Z3035 124),Z4442⟩,⟨⟨Z1355,(R Z6685 u64 64),Z1355,Z1355⟩,(R u45 Z2312 45),Z3373,(R (R Z5066 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z5211 u15 15) u79 79) u86 86) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1410,(R (R Z6788 u68 68) u80 80),Z1410,Z1410⟩,(R u45 Z2335 45),Z3493⟩,⟨⟨Z291,(R (R Z5455 u86 86) u96 96),Z291,Z291⟩,⟨(R (R Z1630 u24 24) u64 64),(R (R Z7201 u64 64) u80 80),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,(R u49 Z2529 49),Z3738⟩,⟨⟨(R u44 Z574 44),(R Z5992 u68 68),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1924,(R Z7545 u64 64),Z1924,Z1924⟩,(R (R Z2834 u103 103) u120 120),(R Z4146 u96 96)⟩,⟨⟨(R u84 (R Z1039 u68 68) 84),Z6512,(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,(R Z2183 u108 108),(R u109 (R u93 Z3141 93) 109),Z4604⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5233 u15 15) u79 79) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z6838 u64 64) u68 68),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,(R u45 Z2383 45),Z3542⟩,⟨⟨Z472,(R Z5516 u87 87),Z472,Z472⟩,⟨Z1749,Z7383,Z1749,Z1749⟩,(R u49 Z2577 49),Z3826⟩,⟨⟨Z618,(R Z6098 u64 64),Z618,Z618⟩,⟨Z1961,Z7718,Z1961,Z1961⟩,(R u113 Z2928 113),(R (R Z4214 u15 15) u79 79)⟩,⟨⟨(R u29 Z1255 29),Z6564,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2234,(R Z3233 u64 64),(R (R (R Z4922 u15 15) u79 79) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5256 u15 15) u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1492 93),(R (R Z6862 u64 64) u68 68),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R (R Z2483 u80 80) u108 108),Z3596⟩,⟨⟨Z503,Z5645,Z503,Z503⟩,⟨(R u44 Z1820 44),(R Z7448 u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2626,Z3873⟩,⟨⟨Z789,Z6272,Z789,Z789⟩,⟨(R u39 Z2002 39),Z7754,(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z2999,(R (R Z4251 u15 15) u79 79)⟩,⟨⟨Z1321,Z6660,Z1321,Z1321⟩,(R u44 Z2260 44),Z3320,(R Z4974 u87 87)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5280 u15 15) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1533 93),Z7029,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2510 113),Z3675⟩,⟨⟨Z546,Z5756,Z546,Z546⟩,⟨Z1837,(R (R Z7485 u64 64) u80 80),Z1837,Z1837⟩,(R u56 Z2749 56),(R (R Z4055 u15 15) u79 79)⟩,⟨⟨(R u84 Z925 84),(R Z6398 u64 64),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u45 Z2084 45),Z7844,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3080 124),Z4506⟩,⟨⟨Z1359,(R Z6700 u64 64),Z1359,Z1359⟩,(R u109 Z2316 109),Z3405,(R (R Z5072 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5216 u15 15) u79 79) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1416,(R Z6797 u68 68),Z1416,Z1416⟩,(R u45 Z2339 45),Z3503⟩,⟨⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R Z5471 u86 86),(R (R (R Z352 u79 79) u87 87) u103 103),(R (R (R Z352 u79 79) u87 87) u103 103)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7285,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2549 113),Z3759⟩,⟨⟨(R u44 Z580 44),(R Z6008 u68 68),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1937,(R Z7596 u64 64),Z1937,Z1937⟩,(R (R (R Z2838 u87 87) u103 103) u120 120),Z4170⟩,⟨⟨Z1101,Z6516,Z1101,Z1101⟩,(R Z2188 u108 108),Z3158,Z4652⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5238 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1469 29),(R Z6843 u68 68),(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u45 Z2394 45),Z3569⟩,⟨⟨Z483,(R (R Z5537 u87 87) u96 96),Z483,Z483⟩,⟨Z1761,(R Z7391 u64 64),Z1761,Z1761⟩,(R u49 Z2589 49),Z3832⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6168 u64 64),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1967,(R Z7729 u64 64),Z1967,Z1967⟩,Z2946,(R (R Z4219 u15 15) u79 79)⟩,⟨⟨(R u93 Z1281 93),Z6588,(R u93 Z1281 93),(R u93 Z1281 93)⟩,(R Z2238 u108 108),Z3245,(R (R (R Z4926 u15 15) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5262 u15 15) u79 79) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1500,(R Z6876 u68 68),Z1500,Z1500⟩,(R (R Z2487 u80 80) u108 108),Z3617⟩,⟨⟨Z508,Z5671,Z508,Z508⟩,⟨Z1825,(R Z7459 u80 80),Z1825,Z1825⟩,(R u124 (R u84 Z2669 84) 124),Z3877⟩,⟨⟨(R (R Z799 u8 8) u15 15),Z6284,(R (R Z799 u8 8) u15 15),(R (R Z799 u8 8) u15 15)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z7775 u64 64),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,(R Z3023 u60 60),(R Z4334 u86 86)⟩,⟨⟨Z1327,Z6674,Z1327,Z1327⟩,(R u45 Z2297 45),Z3337,(R Z5011 u96 96)⟩⟩,⟨⟨⟨Z244,(R (R Z5296 u15 15) u79 79),Z244,Z244⟩,⟨(R u29 Z1554 29),(R Z7127 u64 64),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2514 113),Z3684⟩,⟨⟨(R Z560 u79 79),Z5801,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1850,Z7514,Z1850,Z1850⟩,Z2777,(R Z4079 u96 96)⟩,⟨⟨(R Z960 u20 20),Z6416,(R Z960 u20 20),(R Z960 u20 20)⟩,Z2136,(R u124 Z3087 124),(R Z4527 u96 96)⟩,⟨⟨Z1368,(R (R Z6747 u64 64) u68 68),Z1368,Z1368⟩,(R u109 Z2320 109),Z3427,(R Z5139 u96 96)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z5222 u15 15) u79 79) u87 87),Z35,Z35⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z6805 u64 64) u68 68),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R u109 Z2359 109),Z3528⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),(R Z5488 u86 86),(R (R u72 (R Z401 u68 68) 72) u80 80),(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7315,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2553 113),Z3764⟩,⟨⟨(R u44 Z584 44),(R Z6020 u68 68),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1946,Z7625,Z1946,Z1946⟩,(R u56 Z2852 56),(R (R (R Z4198 u15 15) u79 79) u87 87)⟩,⟨⟨(R Z1117 u24 24),(R Z6530 u64 64),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u44 Z2198 44),Z3183,Z4686⟩⟩,⟨⟨⟨Z88,(R (R Z5245 u15 15) u79 79),Z88,Z88⟩,⟨(R u29 Z1474 29),(R (R Z6847 u64 64) u68 68),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2420 109),Z3582⟩,⟨⟨Z489,(R Z5558 u87 87),Z489,Z489⟩,⟨Z1789,(R Z7409 u80 80),Z1789,Z1789⟩,(R u113 Z2603 113),Z3852⟩,⟨⟨Z694,Z6212,Z694,Z694⟩,⟨Z1973,Z7736,Z1973,Z1973⟩,(R u124 Z2975 124),(R (R Z4230 u15 15) u79 79)⟩,⟨⟨Z1304,(R Z6600 u64 64),Z1304,Z1304⟩,(R u44 Z2244 44),Z3260,(R (R Z4931 u15 15) u79 79)⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(R (R Z5268 u15 15) u79 79),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R u29 Z1504 29),(R Z6931 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2496 49),Z3633⟩,⟨⟨Z512,(R Z5710 u96 96),Z512,Z512⟩,⟨(R u44 Z1829 44),(R Z7474 u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u113 Z2708 113),Z3881⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6312 u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u56 Z2042 56),(R Z7795 u64 64),(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u124 Z3029 124),(R Z4362 u86 86)⟩,⟨⟨Z1349,Z6681,Z1349,Z1349⟩,(R u45 Z2303 45),Z3353,(R (R Z5061 u15 15) u79 79)⟩⟩,⟨⟨⟨Z267,(R (R Z5302 u15 15) u79 79),Z267,Z267⟩,⟨(R u29 Z1566 29),(R Z7188 u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2519 113),Z3710⟩,⟨⟨(R Z564 u79 79),Z5846,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z7530 u64 64),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,(R (R Z2784 u86 86) u120 120),Z4094⟩,⟨⟨(R u84 Z1019 84),Z6432,(R u84 Z1019 84),(R u84 Z1019 84)⟩,(R u44 Z2152 44),(R u124 Z3096 124),(R Z4551 u96 96)⟩,⟨⟨Z1380,(R Z6760 u68 68),Z1380,Z1380⟩,(R u109 Z2326 109),Z3455,Z5159⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20427 ok20427)
