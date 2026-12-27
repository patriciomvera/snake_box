import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s29043 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12886237248) (lf 57349) (lf 57349)) (node (lf 3691405331) (lf 7527136367765052981292) (lf 3691405331) (lf 3691405331)) (node (lf 135804250415303) (lf 1107970730014720014) (lf 135804250415303) (lf 135804250415303)) (node (lf 112434528969722038816768052) (lf 5534689832924518449166) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1122439) (lf 918833290969448500) (lf 1122439) (lf 1122439)) (node (lf 16711622837) (lf 8265006135112823734324) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401457348688) (lf 107762541953072) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1121531563521933496) (lf 14496727060) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 100065692762246) (lf 1080987066810892384) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115624304824) (lf 918844280784126024) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257831) (lf 135250333057104) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 972886382303821862) (lf 3522845) (lf 3522845))) (node (node (lf 15637717129) (lf 12885590080) (lf 15637717129) (lf 15637717129)) (node (lf 1679437) (lf 9298276037806919712880) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167116) (lf 891813890416492552) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3539287) (lf 972886384317087812) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1597579) (lf 14362894422) (lf 1597579) (lf 1597579)) (node (lf 101716973740197) (lf 9371864818334892130348) (lf 101716973740197) (lf 101716973740197)) (node (lf 1117015867454570696) (lf 1130534358286712852) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 69827109511283) (lf 1071934784022380558) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 5167489029) (lf 105564055699520) (lf 5167489029) (lf 5167489029)) (node (lf 1466539) (lf 1116991671688134708) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 12349300816) (lf 1990885) (lf 1990885)) (node (lf 114852565098911132447113276) (lf 7305793441184017317910) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1843393) (lf 112161729380396) (lf 1843393) (lf 1843393)) (node (lf 125907571875973) (lf 1144026463994495052) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789404873) (lf 15570526312) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457327) (lf 107757508788272) (lf 3457327) (lf 3457327))) (node (node (lf 1417261) (lf 13690847308) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 1062934733338279944) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507192090799) (lf 118756383260680) (lf 132507192090799) (lf 132507192090799)) (node (lf 3342691) (lf 9076843027138708570180) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11074084997) (lf 810742501865848876) (lf 11074084997) (lf 11074084997)) (node (lf 9002839869819446395028) (lf 9372062976718496792620) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728715) (lf 1130534358420930582) (lf 1728715) (lf 1728715)) (node (lf 140204444672215) (lf 747678907372978196) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 95667109314694) (lf 1144024267454660680) (lf 95667109314694) (lf 95667109314694)) (node (lf 8389107757) (lf 100061195911222) (lf 8389107757) (lf 8389107757)) (node (lf 7047258181) (lf 1071964473856475204) (lf 7047258181) (lf 7047258181)) (node (lf 1148555360443547838) (lf 127553416003606) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 12148121765) (lf 117659421818926) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 131948912214094) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 16846323828) (lf 16040960235) (lf 16040960235)) (node (lf 3522875) (lf 655408) (lf 3522875) (lf 3522875))) (node (node (lf 1062952877763674252) (lf 15033172052) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62127843434569) (lf 891797947766325260) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 7231790286609372577804) (lf 62129856913489) (lf 62129856913489)) (node (lf 3277173) (lf 127556637229126) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4764917767) (lf 1135001675037114412) (lf 4764917767) (lf 4764917767)) (node (lf 135802505322663) (lf 1008901980485697582) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305037) (lf 1107975678689460260) (lf 15101305037) (lf 15101305037)) (node (lf 9372058511608756486326) (lf 882786896194338836) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 434197) (lf 117660831105102) (lf 434197) (lf 434197)) (node (lf 12953575607) (lf 105558754050112) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 1130534361642156102) (lf 16443547813) (lf 16443547813)) (node (lf 3227913) (lf 108862657576996) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120685952352403462) (lf 138550545711156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147913) (lf 1117015860944044116) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091627) (lf 81372987424776) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342663) (lf 129754720993360) (lf 3342663) (lf 3342663))) (node (node (lf 105015105872015) (lf 139654083887216) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135043605) (lf 698140415144149006) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 8560172032700990390284) (lf 7986913395) (lf 7986913395)) (node (lf 3359103) (lf 15838576720) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13423370312) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16308936883) (lf 8265006130714777223212) (lf 16308936883) (lf 16308936883)) (node (lf 122609976533143) (lf 738675560972320788) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664576181) (lf 747675608838094862) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1646729) (lf 963869287243235380) (lf 1646729) (lf 1646729)) (node (lf 516147) (lf 8855337974269622157364) (lf 516147) (lf 516147)) (node (lf 193520556802128) (lf 10402529328) (lf 193520556802128) (lf 193520556802128)) (node (lf 1121530463204868280) (lf 134150351650836) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 117659959222406) (lf 1135030264486920288) (lf 117659959222406) (lf 117659959222406)) (node (lf 680003) (lf 109956800561224) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 127557845606504) (lf 16577781959) (lf 16577781959)) (node (lf 3260709) (lf 1044953871946678310) (lf 3260709) (lf 3260709))) (node (node (lf 127554490237064) (lf 136352327729216) (lf 127554490237064) (lf 127554490237064)) (node (lf 59928820162573) (lf 10402881584) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298226494919463764140) (lf 1062950676256882696) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3375457) (lf 108864805060676) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1089541) (lf 16107462768) (lf 1089541) (lf 1089541)) (node (lf 134702322573461) (lf 1116987273641574444) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007709) (lf 10403086356) (lf 1007709) (lf 1007709)) (node (lf 69827109511255) (lf 130851414065166) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 13758472331) (lf 1135014321366990912) (lf 13758472331) (lf 13758472331)) (node (lf 2056363) (lf 9298167918430513791028) (lf 2056363) (lf 2056363)) (node (lf 1990887) (lf 130854233006190) (lf 1990887) (lf 1990887)) (node (lf 1139548161054572732) (lf 107762206408726) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 319523) (lf 123156845821996) (lf 319523) (lf 319523)) (node (lf 1026930679425286276) (lf 1117004865827668044) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803301) (lf 1130537662727225452) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309873) (lf 1071964470836232240) (lf 3309873) (lf 3309873))) (node (node (lf 59926672416805) (lf 131955086458956) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097415308) (lf 16845438984) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203773485231) (lf 1098953083654373384) (lf 140203773485231) (lf 140203773485231)) (node (lf 3309929) (lf 118760544010310) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13221601413) (lf 918828892922937388) (lf 13221601413) (lf 13221601413)) (node (lf 65424633258023) (lf 7379517380278345973806) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956932425629850) (lf 16845553686) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775308983) (lf 891794094777827348) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1155209) (lf 112161125466188) (lf 1155209) (lf 1155209)) (node (lf 16980123837) (lf 1008906378532257846) (lf 16980123837) (lf 16980123837)) (node (lf 7315693605) (lf 1107993270875504708) (lf 7315693605) (lf 7315693605)) (node (lf 3195139) (lf 135249997512726) (lf 3195139) (lf 3195139))) (node (node (lf 15369412773) (lf 138550143057966) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874311) (lf 1080981565829988430) (lf 57729796874311) (lf 57729796874311)) (node (lf 9224444023324234301610) (lf 630578717843881992) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440961) (lf 15838576688) (lf 3440961) (lf 3440961))) (node (node (lf 26941189316623) (lf 17046683732) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192781) (lf 118757658820620) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722695729) (lf 828752500785184780) (lf 62129722695729) (lf 62129722695729)) (node (lf 3424633) (lf 135253218738246) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13355786375) (lf 900827139535339566) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651925142) (lf 1144009971320078382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 101166211096614) (lf 1826911) (lf 1826911)) (node (lf 206716307144808) (lf 107762072190996) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 98966046916740) (lf 138551552344142) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114325175) (lf 1135012667535769664) (lf 17114325175) (lf 17114325175)) (node (lf 7986815079) (lf 13288824902) (lf 7986815079) (lf 7986815079)) (node (lf 3244301) (lf 8707908128071660404772) (lf 3244301) (lf 3244301))) (node (node (lf 15503646887) (lf 112162400469046) (lf 15503646887) (lf 15503646887)) (node (lf 128107668906121) (lf 1135039055815114836) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639725) (lf 82472499068936) (lf 139104127639725) (lf 139104127639725)) (node (lf 3359055) (lf 127557845844072) (lf 3359055) (lf 3359055))) (node (node (lf 1071961176664260774) (lf 7379481350381815316524) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544308434414017740820) (lf 101165472792590) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443662515) (lf 8707754992490189996044) (lf 16443662515) (lf 16443662515)) (node (lf 3506559) (lf 1071984269159415912) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335429) (lf 1335374) (lf 1335429) (lf 1335429)) (node (lf 8929043885775664726162) (lf 9371810775139363586092) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 882790749048438804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 1107986672933322766) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13624254603) (lf 1144013272338382900) (lf 13624254603) (lf 13624254603)) (node (lf 1548467) (lf 98961684283444) (lf 1548467) (lf 1548467)) (node (lf 843877) (lf 129752774836272) (lf 843877) (lf 843877)) (node (lf 1007723) (lf 972868789043773462) (lf 1007723) (lf 1007723))) (node (node (lf 18790645768) (lf 1135043456478969976) (lf 18790645768) (lf 18790645768)) (node (lf 1728707) (lf 1135017065582329928) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 138005085618292) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 129753513033766) (lf 3211559) (lf 3211559))) (node (node (lf 1400875) (lf 13422411848) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 698139315229851656) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826572574767) (lf 8707745983091911983112) (lf 69826572574767) (lf 69826572574767)) (node (lf 3490145) (lf 1071964470836330564) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630585349) (lf 16912769148) (lf 4630585349) (lf 4630585349)) (node (lf 134702591025317) (lf 1080958476085788716) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810643) (lf 85222217875478) (lf 1810643) (lf 1810643)) (node (lf 69826975162455) (lf 7231799298206673846292) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 112711552835717) (lf 109964249645128) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362575925) (lf 9371810780636921724982) (lf 4362575925) (lf 4362575925)) (node (lf 1925315) (lf 1130512371275055172) (lf 1925315) (lf 1925315)) (node (lf 14093884496544902529118) (lf 118757322784790) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1368227) (lf 139649520484396) (lf 1368227) (lf 1368227)) (node (lf 98531217785703672605851654) (lf 9298122895628379537484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 1130537662861443182) (lf 15638241481) (lf 15638241481)) (node (lf 3391797) (lf 1044943972181000240) (lf 3391797) (lf 3391797))) (node (node (lf 90673421238059478307651596) (lf 688206) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028331806735) (lf 666609718919331852) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080995317913796782) (lf 8707908112678497615880) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3244397) (lf 1098987168514834502) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1105927) (lf 94568939421740) (lf 1105927) (lf 1105927)) (node (lf 11437512784544503480342) (lf 8265006131814288850990) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8389402717) (lf 882795697320525860) (lf 8389402717) (lf 8389402717)) (node (lf 140204310323415) (lf 9932505108) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14161191059) (lf 1080976071694614604) (lf 14161191059) (lf 14161191059)) (node (lf 1135012671898681516) (lf 9298167919530025418806) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15906709733) (lf 16845930564) (lf 15906709733) (lf 15906709733)) (node (lf 3416479) (lf 11006246948) (lf 3416479) (lf 3416479))) (node (node (lf 125905692565637) (lf 109963242962996) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 1144037459110920270) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930637) (lf 78074452492296) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195205) (lf 107764488208452) (lf 3195205) (lf 3195205))) (node (node (lf 61026049810471) (lf 138552827412566) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396716473473078771784) (lf 1130534357749841932) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 13577312605488510795824) (lf 101164465389580) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3219847) (lf 135254426697808) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11208417415) (lf 107214061289518) (lf 11208417415) (lf 11208417415)) (node (lf 106115288719541) (lf 8855446057362144362542) (lf 106115288719541) (lf 106115288719541)) (node (lf 6376054863) (lf 118758397141030) (lf 6376054863) (lf 6376054863)) (node (lf 136905775456473) (lf 108861583835156) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 98966046916740) (lf 138549404860500) (lf 98966046916740) (lf 98966046916740)) (node (lf 1441187619047702576) (lf 8855401031261475225664) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449927751) (lf 16846094416) (lf 7449927751) (lf 7449927751)) (node (lf 3408153) (lf 101166210220070) (lf 3408153) (lf 3408153))) (node (node (lf 12416508069) (lf 123157516910646) (lf 12416508069) (lf 12416508069)) (node (lf 1044953874296258696) (lf 9298239994716249522262) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 132507057823917) (lf 747672310303211528) (lf 132507057823917) (lf 132507057823917)) (node (lf 3244369) (lf 1099005864776204392) (lf 3244369) (lf 3244369))) (node (node (lf 35737416622125) (lf 8855220876281263800364) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426780905495) (lf 1130512367651176462) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 1071933684510752780) (lf 2007157) (lf 2007157)) (node (lf 11544059948) (lf 15973679214) (lf 11544059948) (lf 11544059948))))) (node (node (node (node (lf 1335431) (lf 1335380) (lf 1335431) (lf 1335431)) (node (lf 11363464594523139899412) (lf 9298059827641410191404) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 136904298930377) (lf 85222083919892) (lf 136904298930377) (lf 136904298930377)) (node (lf 1117027414004498612) (lf 972886380693209102) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1155085) (lf 963870386754863158) (lf 1155085) (lf 1155085)) (node (lf 1564851) (lf 1144013269854961716) (lf 1564851) (lf 1564851)) (node (lf 876647) (lf 1269808) (lf 876647) (lf 876647)) (node (lf 2056427) (lf 118757322522646) (lf 2056427) (lf 2056427))) (node (node (lf 156136825323532) (lf 98967589650476) (lf 156136825323532) (lf 156136825323532)) (node (lf 97926681079912863791333380) (lf 112155823816780) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757368004680) (lf 1130533264412213352) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375405) (lf 134152767569968) (lf 3375405) (lf 3375405))) (node (node (lf 15772000427) (lf 131954818023496) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629957) (lf 882790748243132424) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438291535) (lf 972886380290555912) (lf 69826438291535) (lf 69826438291535)) (node (lf 3195235) (lf 1044953873959944260) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2483200005) (lf 17046683715) (lf 2483200005) (lf 2483200005)) (node (lf 134702322458773) (lf 9298167914032467279916) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827027) (lf 1130512368188047382) (lf 1827027) (lf 1827027)) (node (lf 140204444672243) (lf 8559964871516177481748) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1215997189164187654) (lf 1080973874818842696) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 4094074925) (lf 9371846809433940754486) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 138003206406212) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 115457101795695841518534718) (lf 10066984982) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10773132750418740527108) (lf 109962840309806) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 963880284776317062) (lf 9372062994310682837068) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16712016073) (lf 16846274670) (lf 16712016073) (lf 16712016073)) (node (lf 3359035) (lf 14496170032) (lf 3359035) (lf 3359035))) (node (node (lf 130303739076749) (lf 16643981390) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523156041) (lf 747682759690207244) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974385) (lf 130851011411976) (lf 1974385) (lf 1974385)) (node (lf 3285391) (lf 1108004268877463622) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 1080958479508570156) (lf 4764803079) (lf 4764803079)) (node (lf 135802102669479) (lf 9298059828740921819182) (lf 135802102669479) (lf 135802102669479)) (node (lf 761941) (lf 1044925283906158628) (lf 761941) (lf 761941)) (node (lf 9372063017957968363702) (lf 118759605043220) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1220629) (lf 1135019269370642508) (lf 1220629) (lf 1220629)) (node (lf 8523358271) (lf 918839882334961728) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 138003206422598) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 8560172045895129923620) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 117659824472116) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595147973) (lf 1080981565829988436) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792233005) (lf 7305577260705321746440) (lf 68726792233005) (lf 68726792233005)) (node (lf 3162439) (lf 13154844740) (lf 3162439) (lf 3162439))) (node (node (lf 91277957943850287122169870) (lf 138553498501216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309215443) (lf 1130538755796418572) (lf 16309215443) (lf 16309215443)) (node (lf 132507124990184) (lf 882806691430170636) (lf 132507124990184) (lf 132507124990184)) (node (lf 3441021) (lf 1099005860212703312) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1122313) (lf 1135002774548742190) (lf 1122313) (lf 1122313)) (node (lf 136902151184567) (lf 9372026949020989390894) (lf 136902151184567) (lf 136902151184567)) (node (lf 17114603743) (lf 1098969578946330662) (lf 17114603743) (lf 17114603743)) (node (lf 136905641238713) (lf 1107966880113098772) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3691175943) (lf 1008923977362178134) (lf 3691175943) (lf 3691175943)) (node (lf 175926223028272) (lf 9298239982621621616704) (lf 175926223028272) (lf 175926223028272)) (node (lf 6912794663) (lf 130852286480464) (lf 6912794663) (lf 6912794663)) (node (lf 3391773) (lf 1098979475289178150) (lf 3391773) (lf 3391773))) (node (node (lf 15637880999) (lf 139650191573046) (lf 15637880999) (lf 15637880999)) (node (lf 15772262603) (lf 9372026976508780085344) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590605) (lf 118756382998536) (lf 139104127590605) (lf 139104127590605)) (node (lf 3539285) (lf 15839199340) (lf 3539285) (lf 3539285))) (node (node (lf 1369155862660497452) (lf 7896017206044386557996) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 135804250415315) (lf 1044920335231418382) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867061) (lf 1062968268711362572) (lf 68727597867061) (lf 68727597867061)) (node (lf 12080930868) (lf 135255500439656) (lf 12080930868) (lf 12080930868)))))) (node (node (node (node (node (lf 90117) (lf 12885450816) (lf 90117) (lf 90117)) (node (lf 92487031301390908245950482) (lf 864785691690139692) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441649815) (lf 1130538755930636302) (lf 119311441649815) (lf 119311441649815)) (node (lf 112434676557187076642734132) (lf 81373390077966) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1122437) (lf 918841538447507508) (lf 1122437) (lf 1122437)) (node (lf 16711688377) (lf 7527172400960118521908) (lf 16711688377) (lf 16711688377)) (node (lf 193520556818524) (lf 138001863180336) (lf 193520556818524) (lf 193520556818524)) (node (lf 1121531563521802424) (lf 8707908119275567382548) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 117657878806662) (lf 1080987068958376032) (lf 117657878806662) (lf 117657878806662)) (node (lf 565315) (lf 8855355999663247949896) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 138005219033168) (lf 16577847527) (lf 16577847527)) (node (lf 3178789) (lf 118758396526630) (lf 3178789) (lf 3178789))) (node (node (lf 15637880969) (lf 117660629778496) (lf 15637880969) (lf 15637880969)) (node (lf 42336231399437) (lf 9372063014101892137072) (lf 42336231399437) (lf 42336231399437)) (node (lf 9298240007368016167084) (lf 101164197216264) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3391835) (lf 8707755023276515573828) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (node (lf 134702591025331) (lf 94563637772332) (lf 134702591025331) (lf 134702591025331)) (node (lf 136354476007624) (lf 1098963531162615828) (lf 136354476007624) (lf 136354476007624)) (node (lf 66528440377431) (lf 9530114062) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 5167751181) (lf 1080971125838446656) (lf 5167751181) (lf 5167751181)) (node (lf 1466523) (lf 1135006070466052148) (lf 1466523) (lf 1466523)) (node (lf 1876163) (lf 14497022107) (lf 1876163) (lf 1876163)) (node (lf 139104664527037) (lf 882787995705966614) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1835200) (lf 11543363628) (lf 1835200) (lf 1835200)) (node (lf 1026932878649893058) (lf 963882476215369804) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16175145191) (lf 16846225512) (lf 16175145191) (lf 16175145191)) (node (lf 3178801) (lf 118760409694256) (lf 3178801) (lf 3178801))) (node (node (lf 24741897609229) (lf 13690896460) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 1130533257969762312) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203907735783) (lf 1044909887320621064) (lf 140203907735783) (lf 140203907735783)) (node (lf 3178857) (lf 127556503011396) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221568645) (lf 819749701120606252) (lf 13221568645) (lf 13221568645)) (node (lf 9002857884217955877012) (lf 9372080991117006307372) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1728667) (lf 1107970730551590934) (lf 1728667) (lf 1728667)) (node (lf 140204444672183) (lf 91269397528596) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 9597722761) (lf 1144024269602144328) (lf 9597722761) (lf 9597722761)) (node (lf 1024061) (lf 963870381587415094) (lf 1024061) (lf 1024061)) (node (lf 7047258149) (lf 1130534361507938372) (lf 7047258149) (lf 7047258149)) (node (lf 1148555359906676926) (lf 129752439291926) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 11611185285) (lf 123156980039726) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 136347495596110) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726091) (lf 16510050422) (lf 15906726091) (lf 15906726091)) (node (lf 3350935) (lf 127557845188656) (lf 3350935) (lf 3350935))) (node (node (lf 1062952877763625100) (lf 16107044948) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62128917192783) (lf 1130512367516958732) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856913457) (lf 666609716033650700) (lf 62129856913457) (lf 62129856913457)) (node (lf 3342709) (lf 129755660517446) (lf 3342709) (lf 3342709)))) (node (node (node (lf 4765048839) (lf 1135014320024813612) (lf 4765048839) (lf 4765048839)) (node (lf 135801968320663) (lf 1080959575597367342) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980386013) (lf 11007123492) (lf 16980386013) (lf 16980386013)) (node (lf 2039929) (lf 972885281584218132) (lf 2039929) (lf 2039929))) (node (node (lf 696341) (lf 123158389325902) (lf 696341) (lf 696341)) (node (lf 12953575599) (lf 963875879145553984) (lf 12953575599) (lf 12953575599)) (node (lf 15369543845) (lf 1130537660177088582) (lf 15369543845) (lf 15369543845)) (node (lf 3293449) (lf 11006509092) (lf 3293449) (lf 3293449))) (node (node (lf 12282355879) (lf 139650057355316) (lf 12282355879) (lf 12282355879)) (node (lf 128107668906181) (lf 1135030259721961556) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507057873101) (lf 6124994647185017716744) (lf 132507057873101) (lf 132507057873101)) (node (lf 3391821) (lf 130854232637520) (lf 3391821) (lf 3391821))) (node (node (lf 131404458746023) (lf 138555109113976) (lf 131404458746023) (lf 131404458746023)) (node (lf 12544308438262509879364) (lf 738675560569667598) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986896947) (lf 107761535320076) (lf 7986896947) (lf 7986896947)) (node (lf 3383707) (lf 15972810832) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 13691543628) (lf 1106053) (lf 1106053)) (node (lf 12282388627) (lf 8855301941074556616748) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 747682760227078164) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028069) (lf 91268994875406) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1006739467) (lf 1080971125033140276) (lf 1006739467) (lf 1006739467)) (node (lf 417835) (lf 9298059832039456702516) (lf 417835) (lf 417835)) (node (lf 15101321433) (lf 16844980272) (lf 15101321433) (lf 15101321433)) (node (lf 1024123) (lf 135249863294996) (lf 1024123) (lf 1024123))) (node (node (lf 963870385950048390) (lf 1117024657037197347) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1614019) (lf 1080973869248528456) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 138004548747372) (lf 16577781927) (lf 16577781927)) (node (lf 3309861) (lf 1108004266729979942) (lf 3309861) (lf 3309861))) (node (node (lf 1044936279761125512) (lf 138551351017536) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 59929625468997) (lf 129752774959212) (lf 59929625468997) (lf 59929625468997)) (node (lf 9298240007367613317292) (lf 12349145096) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3408225) (lf 118760409792580) (lf 3408225) (lf 3408225)))) (node (node (node (lf 872488965) (lf 16107724912) (lf 872488965) (lf 872488965)) (node (lf 103916265447589) (lf 1135001672419491884) (lf 103916265447589) (lf 103916265447589)) (node (lf 778323) (lf 16845537300) (lf 778323) (lf 778323)) (node (lf 69827109511223) (lf 6051207677487115059220) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 11610988677) (lf 918844280247222307) (lf 11610988677) (lf 11610988677)) (node (lf 2056347) (lf 9372080995515052818484) (lf 2056347) (lf 2056347)) (node (lf 1892547) (lf 135252279517302) (lf 1892547) (lf 1892547)) (node (lf 1139548160517701820) (lf 891795194960723990) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 352291) (lf 131952938975276) (lf 352291) (lf 352291)) (node (lf 1026932878448541828) (lf 1144026463994544204) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789388489) (lf 15838961772) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326257) (lf 13153894448) (lf 3326257) (lf 3326257))) (node (node (lf 59926672416781) (lf 136353133035596) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523139655) (lf 698136016963354636) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203773452463) (lf 9127460872) (lf 140203773452463) (lf 140203773452463)) (node (lf 3342697) (lf 1044943972181082182) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11074183301) (lf 918841537910636588) (lf 11074183301) (lf 11074183301)) (node (lf 65424633159703) (lf 819750794927980590) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 747687708499165220) (lf 1810525) (lf 1810525)) (node (lf 140204310421719) (lf 81369229557780) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9530605704) (lf 112163272949836) (lf 9530605704) (lf 9530605704)) (node (lf 12685058221) (lf 1144014369366638646) (lf 12685058221) (lf 12685058221)) (node (lf 7852564549) (lf 1130538759554515012) (lf 7852564549) (lf 7852564549)) (node (lf 3219847) (lf 828753601907441700) (lf 3219847) (lf 3219847))) (node (node (lf 15369281669) (lf 139649654702126) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453641) (lf 1144031961552699470) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941613) (lf 630578719991365640) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 15972810800) (lf 3506497) (lf 3506497))) (node (node (lf 61026184060967) (lf 123159664394326) (lf 61026184060967) (lf 61026184060967)) (node (lf 12396644407632502292552) (lf 1044920335097200652) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 62129722499121) (lf 7305649320498383061004) (lf 62129722499121) (lf 62129722499121)) (node (lf 3449251) (lf 127557845188688) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10134610055) (lf 918829992434565166) (lf 10134610055) (lf 10134610055)) (node (lf 9076626847213796245654) (lf 1008901980485746734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338135) (lf 882796796832153638) (lf 6510338135) (lf 6510338135)) (node (lf 136905775554793) (lf 891794095449096212) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10000416900) (lf 123158389325908) (lf 10000416900) (lf 10000416900)) (node (lf 17114325167) (lf 1144019866924728384) (lf 17114325167) (lf 17114325167)) (node (lf 7047274567) (lf 13288562758) (lf 7047274567) (lf 7047274567)) (node (lf 3162383) (lf 127554355527716) (lf 3162383) (lf 3162383))) (node (node (lf 100617059360903) (lf 12214452278) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044953874296258756) (lf 1144046255204073556) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 130307900154029) (lf 8707601867903835865096) (lf 130307900154029) (lf 130307900154029)) (node (lf 3408207) (lf 134154915610740) (lf 3408207) (lf 3408207))) (node (node (lf 1071952929991475342) (lf 7527055302971760164908) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308438262509764628) (lf 882790748645785614) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577880275) (lf 108861046964236) (lf 16577880275) (lf 16577880275)) (node (lf 3539327) (lf 1108013066178445416) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597573) (lf 639043) (lf 1597573) (lf 1597573)) (node (lf 1482805) (lf 7527172396562072010796) (lf 1482805) (lf 1482805)) (node (lf 123709622509769) (lf 1130511268542185492) (lf 123709622509769) (lf 123709622509769)) (node (lf 1135043461982863588) (lf 8781532962685419290638) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11476787339) (lf 900827140072210486) (lf 11476787339) (lf 11476787339)) (node (lf 1548459) (lf 963869282075787316) (lf 1548459) (lf 1548459)) (node (lf 876645) (lf 130852286480432) (lf 876645) (lf 876645)) (node (lf 2072827) (lf 91269531746326) (lf 2072827) (lf 2072827))) (node (node (lf 1269907) (lf 1144052854756982908) (lf 1269907) (lf 1269907)) (node (lf 1613893) (lf 1144024264971288648) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 1769595) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227943) (lf 130853024677926) (lf 3227943) (lf 3227943))) (node (node (lf 3154485291) (lf 13422461000) (lf 3154485291) (lf 3154485291)) (node (lf 130305886871749) (lf 738675560167014408) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129856700463) (lf 9002893888271801679880) (lf 62129856700463) (lf 62129856700463)) (node (lf 3514795) (lf 1098986069003206724) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 16912449603) (lf 1409392645) (lf 1409392645)) (node (lf 134702591025301) (lf 1144008871808499756) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810635) (lf 882790749182656534) (lf 1810635) (lf 1810635)) (node (lf 69826975162423) (lf 7305586274501646270484) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 918828891447050372) (lf 109964249694280) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4362575917) (lf 900819986267308086) (lf 4362575917) (lf 4362575917)) (node (lf 1925283) (lf 107762542051396) (lf 1925283) (lf 1925283)) (node (lf 14093884496544902529086) (lf 1044917583902015510) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1400995) (lf 98967723868206) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 9371909871923351961676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803273) (lf 1108016360619688046) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424565) (lf 1062958370958917680) (lf 3424565) (lf 3424565))) (node (node (lf 130303739125925) (lf 14362001486) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197523471) (lf 698140415009931276) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144046262788374702) (lf 127552476479496) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3309933) (lf 1107994367903793222) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1006706695) (lf 107213927120940) (lf 1006706695) (lf 1006706695)) (node (lf 101717107957927) (lf 9371810776238875213870) (lf 101717107957927) (lf 101717107957927)) (node (lf 794717) (lf 891802896575283236) (lf 794717) (lf 794717)) (node (lf 140204310323383) (lf 882806691967041556) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12013723795) (lf 1080976073842098252) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 9371954895824997842998) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 108862053679174) (lf 16443580645) (lf 16443580645)) (node (lf 3449251) (lf 1062950678135930916) (lf 3449251) (lf 3449251))) (node (node (lf 8412526040113556504708) (lf 112162266251316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 1144046255204073550) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930605) (lf 5534689829625983565832) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227973) (lf 1044942878038360132) (lf 3227973) (lf 3227973))) (node (node (lf 34637770711055) (lf 139652339056726) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396716473473078755400) (lf 1098963530625744908) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192107241) (lf 891789696731316236) (lf 132507192107241) (lf 132507192107241)) (node (lf 3375485) (lf 1769552) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13355901063) (lf 95668451049518) (lf 13355901063) (lf 13355901063)) (node (lf 12416639157) (lf 9150593962542034059310) (lf 12416639157) (lf 12416639157)) (node (lf 8523604055) (lf 1044926383417786406) (lf 8523604055) (lf 8523604055)) (node (lf 136905775456441) (lf 118757188567060) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12080816260) (lf 138551552344148) (lf 12080816260) (lf 12080816260)) (node (lf 1441187619047702576) (lf 9371909865326282195008) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449927719) (lf 127553751547984) (lf 7449927719) (lf 7449927719)) (node (lf 3424537) (lf 91264834207782) (lf 3424537) (lf 3424537))) (node (node (lf 11208532105) (lf 131953610063926) (lf 11208532105) (lf 11208532105)) (node (lf 1044953874296242312) (lf 9298276023513268551766) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 139104396091597) (lf 8707610875103090622472) (lf 139104396091597) (lf 139104396091597)) (node (lf 3293521) (lf 1108013064030961768) (lf 3293521) (lf 3293521))) (node (node (lf 62125695688749) (lf 9371729710346070769708) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104422856248672326) (lf 85221681266702) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727597867123) (lf 1098955282677628940) (lf 68727597867123) (lf 68727597867123)) (node (lf 13087637548) (lf 16376332404) (lf 13087637548) (lf 13087637548))))) (node (node (node (node (lf 1597575) (lf 688195) (lf 1597575) (lf 1597575)) (node (lf 11363716799950764785700) (lf 9371846803936382615596) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 123159866687688) (lf 118757658886164) (lf 123159866687688) (lf 123159866687688)) (node (lf 1135041812513980596) (lf 8560181040999756775438) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3020005387) (lf 1116992774085738550) (lf 3020005387) (lf 3020005387)) (node (lf 1564843) (lf 963869282075836468) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 2056240) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2072701) (lf 10066722838) (lf 2072701) (lf 2072701))) (node (node (lf 156136825651220) (lf 100067101294636) (lf 156136825651220) (lf 156136825651220)) (node (lf 97926681115941660810297348) (lf 963882476215320652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196226605860044872) (lf 1071984265065775208) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3391789) (lf 135252279214128) (lf 3391789) (lf 3391789))) (node (node (lf 11745452171) (lf 136352864600136) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 891797947497889800) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438094895) (lf 8707754990291166740488) (lf 69826438094895) (lf 69826438094895)) (node (lf 3228003) (lf 1062968272469459012) (lf 3228003) (lf 3228003)))) (node (node (node (lf 4630683653) (lf 17047249022) (lf 4630683653) (lf 4630683653)) (node (lf 6936804533563976614036) (lf 9150666019036560490540) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1827019) (lf 85222218137622) (lf 1827019) (lf 1827019)) (node (lf 136905775538391) (lf 82473304375316) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 9961593105863866925062) (lf 1117002669690388552) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 499765) (lf 918834384776822838) (lf 499765) (lf 499765)) (node (lf 1876069) (lf 1044942876092203076) (lf 1876069) (lf 1876069)) (node (lf 140204310388927) (lf 1044953870872936470) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10773348923200854310916) (lf 112161863598126) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1035937878814244998) (lf 9372081008709192351820) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9150666052579048063176) (lf 1108019659154571380) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391803) (lf 127550328799280) (lf 3391803) (lf 3391803))) (node (node (lf 846771849111306380) (lf 16912449614) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412365) (lf 85221546786828) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946281) (lf 134149546344456) (lf 62129856946281) (lf 62129856946281)) (node (lf 3408241) (lf 14497136710) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2617368583) (lf 1080971124496269356) (lf 2617368583) (lf 2617368583)) (node (lf 100617327796375) (lf 9371846805035894243374) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369933) (lf 1062939682415673380) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957968232630) (lf 1071957876316946452) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 172051) (lf 1144026466477916236) (lf 172051) (lf 172051)) (node (lf 4228309039) (lf 7896125303430559924288) (lf 4228309039) (lf 4228309039)) (node (lf 15906676933) (lf 1044943975603830854) (lf 15906676933) (lf 15906676933)) (node (lf 3383707) (lf 107763145932836) (lf 3383707) (lf 3383707))) (node (node (lf 10846928735012479320070) (lf 123157382692916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 110514274869385) (lf 1135024762163740756) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016382146554406048989228) (lf 666607517010395144) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3211591) (lf 108863999836230) (lf 3211591) (lf 3211591))) (node (node (lf 96218744414351) (lf 139653010145376) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 10403020812) (lf 14430134419) (lf 14430134419)) (node (lf 16175186156) (lf 101164465651724) (lf 16175186156) (lf 16175186156)) (node (lf 3473789) (lf 1108013059601662032) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4899020807) (lf 1144009973803499566) (lf 4899020807) (lf 4899020807)) (node (lf 16711622839) (lf 819754093865517108) (lf 16711622839) (lf 16711622839)) (node (lf 17114587351) (lf 1107976778201088038) (lf 17114587351) (lf 17114587351)) (node (lf 136905641107641) (lf 9932767252) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5838921751) (lf 1117010366271782998) (lf 5838921751) (lf 5838921751)) (node (lf 175926223011888) (lf 9372062987713613070400) (lf 175926223011888) (lf 175926223011888)) (node (lf 16040927463) (lf 138004682096720) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 882796791798988838) (lf 3440925) (lf 3440925))) (node (node (lf 15637733513) (lf 109964048269376) (lf 15637733513) (lf 15637733513)) (node (lf 13758980235) (lf 9298276029010826690656) (lf 13758980235) (lf 13758980235)) (node (lf 139104127590573) (lf 1071931485487235080) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359063) (lf 15973417070) (lf 3359063) (lf 3359063))) (node (node (lf 1369155863667154990) (lf 9371756731943835041836) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 119311441748119) (lf 1062934733740933134) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528305913909) (lf 8707908114877520871436) (lf 66528305913909) (lf 66528305913909)) (node (lf 13087703092) (lf 130857722298476) (lf 13087703092) (lf 13087703092)))))) (node (node (node (node (node (lf 90119) (lf 13087801408) (lf 90119) (lf 90119)) (node (lf 12282405043) (lf 864785692092792876) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415255) (lf 16845488142) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104933028083) (lf 82472901722126) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13490004101) (lf 98966985932852) (lf 13490004101) (lf 13490004101)) (node (lf 1116998273120780468) (lf 900818886755680308) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1585320401457348688) (lf 108862053597232) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9187586568371679461560) (lf 127553281785876) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 117659959222418) (lf 1117015865977405536) (lf 117659959222418) (lf 117659959222418)) (node (lf 581699) (lf 9298077857433082495048) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 1269840) (lf 16040911047) (lf 16040911047)) (node (lf 3195173) (lf 1071947978161913894) (lf 3195173) (lf 3195173))) (node (node (lf 101166211170440) (lf 123158187999296) (lf 101166211170440) (lf 101166211170440)) (node (lf 59928820162629) (lf 9372081028500401651824) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855504637150434525356) (lf 118759604944904) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3473755) (lf 9002902928456405270596) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597587) (lf 15033172035) (lf 1597587) (lf 1597587)) (node (lf 99517816152213) (lf 963864884029276204) (lf 99517816152213) (lf 99517816152213)) (node (lf 778333) (lf 1107970730417373204) (lf 778333) (lf 778333)) (node (lf 66528440377399) (lf 127552879132686) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 9887797121270128132100) (lf 1116998271643877440) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056371) (lf 9371909858729212428340) (lf 2056371) (lf 2056371)) (node (lf 1876131) (lf 127555698122856) (lf 1876131) (lf 1876131)) (node (lf 1139548161054703836) (lf 8560172038198548529174) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1335331) (lf 11543412780) (lf 1335331) (lf 1335331)) (node (lf 918844288368394372) (lf 1008918473160163404) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16712016103) (lf 1071986464089030764) (lf 16712016103) (lf 16712016103)) (node (lf 3211569) (lf 1044942872669356080) (lf 3211569) (lf 3211569))) (node (node (lf 59926403964941) (lf 117661435084876) (lf 59926403964941) (lf 59926403964941)) (node (lf 1062970472097464460) (lf 1071941932593037320) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507192058031) (lf 1062924286098538504) (lf 132507192058031) (lf 132507192058031)) (node (lf 3211625) (lf 129755526299716) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10000375941) (lf 900814494413422636) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424645268) (lf 7379508373079091216430) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056395) (lf 1130538756467507222) (lf 2056395) (lf 2056395)) (node (lf 136905775440087) (lf 101165002260500) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1171597) (lf 112161125417036) (lf 1171597) (lf 1171597)) (node (lf 12953559221) (lf 1135007169977630774) (lf 12953559221) (lf 12953559221)) (node (lf 7852630117) (lf 1098986071620747332) (lf 7852630117) (lf 7852630117)) (node (lf 9408965512754617893054) (lf 130851950936086) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15369347237) (lf 131953073193006) (lf 15369347237) (lf 15369347237)) (node (lf 57729259987013) (lf 138546787287118) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943819) (lf 16846340214) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 1769520) (lf 3375425) (lf 3375425))) (node (node (lf 1433647) (lf 16643981396) (lf 1433647) (lf 1433647)) (node (lf 53331750395977) (lf 85221547048972) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856716849) (lf 81373255860236) (lf 62129856716849) (lf 62129856716849)) (node (lf 3252619) (lf 130855172161606) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10134560903) (lf 1144008874291871788) (lf 10134560903) (lf 10134560903)) (node (lf 7010591510958326464662) (lf 1116988373153202222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353229) (lf 16845668388) (lf 16980353229) (lf 16980353229)) (node (lf 66528440393833) (lf 8560172037099036901396) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5704687637) (lf 131954482479182) (lf 5704687637) (lf 5704687637)) (node (lf 17114341567) (lf 1008911876090347584) (lf 17114341567) (lf 17114341567)) (node (lf 1892455) (lf 1107994370387132486) (lf 1892455) (lf 1892455)) (node (lf 3326217) (lf 1044953871812460580) (lf 3326217) (lf 3326217))) (node (node (lf 11745419399) (lf 105565330604086) (lf 11745419399) (lf 11745419399)) (node (lf 119310502109321) (lf 1144037459110920276) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507057873069) (lf 7305586267904576503816) (lf 132507057873069) (lf 132507057873069)) (node (lf 3440973) (lf 134152767570000) (lf 3440973) (lf 3440973))) (node (node (lf 131403384938639) (lf 139654620758136) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544200348022960848916) (lf 747682759824424974) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577896691) (lf 891789697402585100) (lf 16577896691) (lf 16577896691)) (node (lf 3408255) (lf 16375513168) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138821) (lf 13690830915) (lf 1138821) (lf 1138821)) (node (lf 16308953267) (lf 9150449846254446313516) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571270) (lf 85222083657748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028021) (lf 78070694674446) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9597722763) (lf 1116991674574110772) (lf 9597722763) (lf 9597722763)) (node (lf 11585104751533025017898) (lf 9371846808334429126708) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 15101305049) (lf 16846094384) (lf 15101305049) (lf 15101305049)) (node (lf 1040507) (lf 90170020102166) (lf 1040507) (lf 1040507))) (node (node (lf 1543675913) (lf 1135039060579942512) (lf 1543675913) (lf 1543675913)) (node (lf 1630403) (lf 1117002666804363336) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 130856380489838) (lf 15503777959) (lf 15503777959)) (node (lf 3326245) (lf 8707908129171172032550) (lf 3326245) (lf 3326245))) (node (node (lf 127555698213000) (lf 139650862661696) (lf 127555698213000) (lf 127555698213000)) (node (lf 59928551661581) (lf 130852286586990) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 882780299124572168) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 1044942872669454404) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409359877) (lf 16644333688) (lf 1409359877) (lf 1409359877)) (node (lf 134702859493557) (lf 1144008871808450604) (lf 134702859493557) (lf 134702859493557)) (node (lf 12765696389844770111562) (lf 738675561106538518) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 66528440148023) (lf 6124994653782087483412) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 13758472325) (lf 918844288233209928) (lf 13758472325) (lf 13758472325)) (node (lf 9224227824150015983770) (lf 7527136373262611120182) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892515) (lf 2056376) (lf 1892515) (lf 1892515)) (node (lf 9335178535360133824700) (lf 8560181045397803286550) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 417827) (lf 136350985551916) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 8855401037858544992332) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 16846258284) (lf 16175145189) (lf 16175145189)) (node (lf 3277107) (lf 108857020432432) (lf 3277107) (lf 3277107))) (node (node (lf 59926403915789) (lf 138552156323916) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806791) (lf 1130481581190922252) (lf 61028331806791) (lf 61028331806791)) (node (lf 1144046262788374758) (lf 1044953869933412360) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3391851) (lf 1062958370958999622) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221666949) (lf 94568939372588) (lf 13221666949) (lf 13221666949)) (node (lf 11437512784544503578662) (lf 7896026214343152943150) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321749) (lf 90170355744804) (lf 6510321749) (lf 6510321749)) (node (lf 140204310421687) (lf 118757188304916) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10134659219) (lf 1008918477656555596) (lf 10134659219) (lf 10134659219)) (node (lf 16980091061) (lf 9150548930943806783542) (lf 16980091061) (lf 16980091061)) (node (lf 7852564517) (lf 13154607172) (lf 7852564517) (lf 7852564517)) (node (lf 3293443) (lf 101166076002340) (lf 3293443) (lf 3293443))) (node (node (lf 99517413499013) (lf 100067638165556) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 1080987063388209230) (lf 57729259986953) (lf 57729259986953)) (node (lf 68726792478797) (lf 8559919828922833928200) (lf 68726792478797) (lf 68726792478797)) (node (lf 3522881) (lf 16509747248) (lf 3522881) (lf 3522881))) (node (node (lf 61026184060943) (lf 131955757547606) (lf 61026184060943) (lf 61026184060943)) (node (lf 12396716465226540220488) (lf 1062934733606715404) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129454063665) (lf 90169349013516) (lf 62129454063665) (lf 62129454063665)) (node (lf 3539321) (lf 129756868477008) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11208351879) (lf 918841538044854318) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651826838) (lf 1080959575597416494) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338127) (lf 891803996086911014) (lf 6510338127) (lf 6510338127)) (node (lf 136905775554777) (lf 972886381095862292) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12080816274) (lf 131954482479188) (lf 12080816274) (lf 12080816274)) (node (lf 1144019871287656622) (lf 963875879145603136) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7047274535) (lf 16845946950) (lf 7047274535) (lf 7047274535)) (node (lf 3244303) (lf 129753378816036) (lf 3244303) (lf 3244303))) (node (node (lf 127005875364007) (lf 12214501430) (lf 127005875364007) (lf 127005875364007)) (node (lf 972888033719779464) (lf 1144052852273938516) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139104396091621) (lf 90169080578056) (lf 139104396091621) (lf 139104396091621)) (node (lf 3178833) (lf 135254427238518) (lf 3178833) (lf 3178833))) (node (node (lf 1071961176664260750) (lf 783720898397323308) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 1130511268139532302) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 118756651696140) (lf 16577880243) (lf 16577880243)) (node (lf 1335363) (lf 15571026024) (lf 1335363) (lf 1335363))))) (node (node (node (node (lf 1138823) (lf 1597518) (lf 1138823) (lf 1138823)) (node (lf 64324987412517) (lf 900814489111822380) (lf 64324987412517) (lf 64324987412517)) (node (lf 136904298930391) (lf 891797948303196180) (lf 136904298930391) (lf 136904298930391)) (node (lf 9298276040563618513076) (lf 107761669537806) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13624270987) (lf 918834390481076278) (lf 13624270987) (lf 13624270987)) (node (lf 1548443) (lf 1008905279020580916) (lf 1548443) (lf 1548443)) (node (lf 942181) (lf 138004682096688) (lf 942181) (lf 942181)) (node (lf 2089211) (lf 101165136478230) (lf 2089211) (lf 2089211))) (node (node (lf 1269899) (lf 1144052856904466556) (lf 1269899) (lf 1269899)) (node (lf 46734412161093) (lf 9298239987019668127816) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196226605860044900) (lf 2056408) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309863) (lf 12348686384) (lf 3309863) (lf 3309863))) (node (node (lf 11745468587) (lf 117661166649416) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 747682759421771784) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324303) (lf 107761266884616) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539297) (lf 1107993268392165444) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2483134469) (lf 16913031292) (lf 2483134469) (lf 2483134469)) (node (lf 103915996881045) (lf 9150548925446248644652) (lf 103915996881045) (lf 103915996881045)) (node (lf 2056413) (lf 1130511268676403222) (lf 2056413) (lf 2056413)) (node (lf 69826975031351) (lf 675621313334919188) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1171471) (lf 1008916280780783688) (lf 1171471) (lf 1171471)) (node (lf 532541) (lf 8855337975369133785142) (lf 532541) (lf 532541)) (node (lf 1990851) (lf 138001863278660) (lf 1990851) (lf 1990851)) (node (lf 14093884496544902398014) (lf 1062931982679932950) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1466531) (lf 100067235512366) (lf 1466531) (lf 1466531)) (node (lf 98531217821735768159698950) (lf 9150666036628746534988) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712081641) (lf 1130538762373087342) (lf 16712081641) (lf 16712081641)) (node (lf 3506485) (lf 1071965570347876400) (lf 3506485) (lf 3506485))) (node (node (lf 103915460010125) (lf 15033172046) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465414) (lf 1130485979237498892) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788341934) (lf 9003074032256896827400) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3342701) (lf 13288210502) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1543577607) (lf 1008900885470511148) (lf 1543577607) (lf 1543577607)) (node (lf 105015777091751) (lf 7527172397661583638574) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241820749) (lf 1130512369127571492) (lf 6241820749) (lf 6241820749)) (node (lf 140204310192311) (lf 891813891221798932) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14161207443) (lf 1117004870861127756) (lf 14161207443) (lf 14161207443)) (node (lf 4362592311) (lf 7527172407557188288576) (lf 4362592311) (lf 4362592311)) (node (lf 15638241477) (lf 138001997496390) (lf 15638241477) (lf 15638241477)) (node (lf 3482023) (lf 12349374500) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 12080234548) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 1135043453861691470) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722466349) (lf 6124985639985762959368) (lf 62129722466349) (lf 62129722466349)) (node (lf 3293509) (lf 1062957276547874884) (lf 3293509) (lf 3293509))) (node (node (lf 61026049777679) (lf 131956428636256) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 1130537656284774412) (lf 1728595) (lf 1728595)) (node (lf 132507124990184) (lf 76971183046668) (lf 132507124990184) (lf 132507124990184)) (node (lf 3391869) (lf 1062977062656868432) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13356032135) (lf 1080959579020197934) (lf 13356032135) (lf 13356032135)) (node (lf 136901614297269) (lf 9298167915131978907694) (lf 136901614297269) (lf 136901614297269)) (node (lf 8523604047) (lf 1062940781927301158) (lf 8523604047) (lf 8523604047)) (node (lf 136905775325369) (lf 1044916484390387732) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1237015) (lf 139648916504660) (lf 1237015) (lf 1237015)) (node (lf 175926223028284) (lf 9298167925027583557696) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986798663) (lf 129752774836304) (lf 7986798663) (lf 7986798663)) (node (lf 3490073) (lf 11140464678) (lf 3490073) (lf 3490073))) (node (node (lf 15637733541) (lf 136351656640566) (lf 15637733541) (lf 15637733541)) (node (lf 5302231115) (lf 9372081014206750490710) (lf 5302231115) (lf 5302231115)) (node (lf 139104396091565) (lf 91268592222216) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391829) (lf 15570763880) (lf 3391829) (lf 3391829))) (node (node (lf 62126769446959) (lf 7527082324569524437036) (lf 62126769446959) (lf 62126769446959)) (node (lf 12618104422856248672278) (lf 137998239399950) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528306159701) (lf 9395896332) (lf 66528306159701) (lf 66528306159701)) (node (lf 11678277678) (lf 129757942218856) (lf 11678277678) (lf 11678277678))))) (node (node (node (node (lf 1204363) (lf 1597524) (lf 1204363) (lf 1204363)) (node (lf 11363716799950764785684) (lf 918828887621337132) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 136354476007638) (lf 1044920335634071572) (lf 136354476007638) (lf 136354476007638)) (node (lf 1135043461982748852) (lf 108861181181966) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5167489035) (lf 1144014371850010678) (lf 5167489035) (lf 5167489035)) (node (lf 1564827) (lf 1008905279020630068) (lf 1564827) (lf 1564827)) (node (lf 1892581) (lf 107764488822852) (lf 1892581) (lf 1892581)) (node (lf 14020088513050675216444) (lf 118759605059606) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 156136825651212) (lf 105564659515436) (lf 156136825651212) (lf 156136825651212)) (node (lf 97926681115943859833552900) (lf 1080976068271784012) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196226605860028488) (lf 1099005862830047336) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3457325) (lf 1507376) (lf 3457325) (lf 3457325))) (node (node (lf 15772016811) (lf 138551887888456) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 85221278613512) (lf 130305886822541) (lf 130305886822541)) (node (lf 110620845065368920025317422) (lf 9002902895471056437256) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3260771) (lf 14497120324) (lf 3260771) (lf 3260771)))) (node (node (node (lf 4630814725) (lf 783720904101576748) (lf 4630814725) (lf 4630814725)) (node (lf 9002857885867424759972) (lf 9298239971626505338924) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056415) (lf 1044920335768289302) (lf 2056415) (lf 2056415)) (node (lf 136905775538359) (lf 90169885884436) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 11745222795) (lf 1117002671837872200) (lf 11745222795) (lf 11745222795)) (node (lf 8389107765) (lf 918834385179476022) (lf 8389107765) (lf 8389107765)) (node (lf 7315726437) (lf 1062957274601717828) (lf 7315726437) (lf 7315726437)) (node (lf 1148555360443678942) (lf 14496743446) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10773348927598900822020) (lf 11677581358) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466154191170060422) (lf 117653516222542) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976939) (lf 1130538762775740532) (lf 7449976939) (lf 7449976939)) (node (lf 3473723) (lf 129749620490288) (lf 3473723) (lf 3473723))) (node (node (lf 1062952877763674276) (lf 17046683726) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62127843434573) (lf 101165472776204) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946257) (lf 135249057988616) (lf 62129856946257) (lf 62129856946257)) (node (lf 3457393) (lf 8707908146763358076998) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4764852231) (lf 1116987276527599660) (lf 4764852231) (lf 4764852231)) (node (lf 135801968418983) (lf 8855355985369596788782) (lf 135801968418983) (lf 135801968418983)) (node (lf 761933) (lf 1071946881670430756) (lf 761933) (lf 761933)) (node (lf 9150697582724241866934) (lf 12349243412) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5704425491) (lf 13086916686) (lf 5704425491) (lf 5704425491)) (node (lf 8523341879) (lf 8855355995265201438784) (lf 8523341879) (lf 8523341879)) (node (lf 15906676901) (lf 1062958374113345606) (lf 15906676901) (lf 15906676901)) (node (lf 3178761) (lf 8560181053094384680996) (lf 3178761) (lf 3178761))) (node (node (lf 10847144907794593103878) (lf 131953475846196) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107668906183) (lf 1144031961552699476) (lf 128107668906183) (lf 128107668906183)) (node (lf 110016824881924623630434348) (lf 8559955857719852957704) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3227975) (lf 13289062470) (lf 3227975) (lf 3227975))) (node (node (lf 131403384971431) (lf 136355548954736) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309182611) (lf 16845471756) (lf 16309182611) (lf 16309182611)) (node (lf 16175186152) (lf 1062950676525318156) (lf 16175186152) (lf 16175186152)) (node (lf 3506557) (lf 15570108496) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4899020805) (lf 819754099167117364) (lf 4899020805) (lf 4899020805)) (node (lf 12953526453) (lf 864790090139303988) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 11141341222) (lf 1843297) (lf 1843297)) (node (lf 136904835801273) (lf 1044953870738718740) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 118209782145171) (lf 1117010368419266646) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575609) (lf 9372081002112122585152) (lf 12953575609) (lf 12953575609)) (node (lf 16577798375) (lf 134150821412944) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 107763280150566) (lf 3473693) (lf 3473693))) (node (node (lf 12416491657) (lf 112163071557696) (lf 12416491657) (lf 12416491657)) (node (lf 15772246155) (lf 9372063005305799114848) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 9127198728) (lf 130307497500845) (lf 130307497500845)) (node (lf 3424599) (lf 16376070260) (lf 3424599) (lf 3424599))) (node (node (lf 1466419) (lf 819749695416352812) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 1071941932995690510) (lf 122610110881991) (lf 122610110881991)) (node (lf 68727329169461) (lf 127552744914956) (lf 68727329169461) (lf 68727329169461)) (node (lf 12215148598) (lf 135255768875116) (lf 12215148598) (lf 12215148598)))))) (node (node (node (node (node (lf 548871) (lf 13423108168) (lf 548871) (lf 548871)) (node (lf 12148170899) (lf 7896071249239915102252) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 698140415546802196) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641320629) (lf 6125057700878335901710) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13490004101) (lf 107214463991860) (lf 13490004101) (lf 13490004101)) (node (lf 516157) (lf 900818887158333492) (lf 516157) (lf 516157)) (node (lf 193520556818512) (lf 138001997414448) (lf 193520556818512) (lf 193520556818512)) (node (lf 1121531562716496056) (lf 129752305074196) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 963870385950048390) (lf 1135030262339436640) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 614467) (lf 9371864833728054919240) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 2056272) (lf 16040911015) (lf 16040911015)) (node (lf 3227941) (lf 11140726822) (lf 3227941) (lf 3227941))) (node (node (lf 127555698213028) (lf 131954281152576) (lf 127555698213028) (lf 127555698213028)) (node (lf 44535388872717) (lf 90170356359204) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007368015970476) (lf 1044936277747367944) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3318163) (lf 9076689904751377694788) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 15033983072) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702322573477) (lf 1080958476085739564) (lf 134702322573477) (lf 134702322573477)) (node (lf 761939) (lf 1130538756333289492) (lf 761939) (lf 761939)) (node (lf 69827109511271) (lf 129751902421006) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 11610988683) (lf 1135012670153392192) (lf 11610988683) (lf 11610988683)) (node (lf 1400987) (lf 9150593965840568942644) (lf 1400987) (lf 1400987)) (node (lf 1925351) (lf 129754721378412) (lf 1925351) (lf 1925351)) (node (lf 1139548161054703804) (lf 8707745990788493377558) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 303139) (lf 117659287601196) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 1080976068271833164) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257865) (lf 1130534364192292972) (lf 15638257865) (lf 15638257865)) (node (lf 3244337) (lf 1062957271447273520) (lf 3244337) (lf 3244337))) (node (node (lf 26941055082509) (lf 123158993305676) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 10402988040) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735727) (lf 1071931485487497224) (lf 140203907735727) (lf 140203907735727)) (node (lf 3228009) (lf 130855037943876) (lf 3228009) (lf 3228009)))) (node (node (node (lf 11074117765) (lf 900827139401121836) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 7084369475098456277038) (lf 1499191) (lf 1499191)) (node (lf 1663131) (lf 10403102742) (lf 1663131) (lf 1663131)) (node (lf 136905775440055) (lf 882786895388868628) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1171593) (lf 112163272900684) (lf 1171593) (lf 1171593)) (node (lf 12953559213) (lf 963870381587464246) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 1130537660042870852) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 134150485868566) (lf 3187075) (lf 3187075))) (node (node (lf 12148056197) (lf 136351119769646) (lf 12148056197) (lf 12148056197)) (node (lf 40136939708425) (lf 139646433132622) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943787) (lf 6051162634893771505672) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 15570108464) (lf 3408193) (lf 3408193))) (node (node (lf 26941189349415) (lf 16912449620) (lf 26941189349415) (lf 26941189349415)) (node (lf 62127843418185) (lf 137998105182220) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695761) (lf 82472767504396) (lf 62129722695761) (lf 62129722695761)) (node (lf 3342711) (lf 134153707094086) (lf 3342711) (lf 3342711)))) (node (node (node (lf 11208302727) (lf 900815593925050414) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651925158) (lf 1135002771931119662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138553499295948) (lf 91269867372582) (lf 138553499295948) (lf 138553499295948)) (node (lf 206716307161204) (lf 8707745989688981749780) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5704687637) (lf 136352529055822) (lf 5704687637) (lf 5704687637)) (node (lf 12819292335) (lf 1080969471202017344) (lf 12819292335) (lf 12819292335)) (node (lf 7449944167) (lf 1130538759688732742) (lf 7449944167) (lf 7449944167)) (node (lf 3195149) (lf 14496858148) (lf 3195149) (lf 3195149))) (node (node (lf 15503581351) (lf 109963377180726) (lf 15503581351) (lf 15503581351)) (node (lf 128106595131529) (lf 1117024657037197396) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127639757) (lf 8707538817509052563464) (lf 139104127639757) (lf 139104127639757)) (node (lf 3457357) (lf 1507408) (lf 3457357) (lf 3457357))) (node (node (lf 855780147877691534) (lf 139654889193596) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308438262509879316) (lf 85221681004558) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443662547) (lf 8560181039900245147660) (lf 16443662547) (lf 16443662547)) (node (lf 3441023) (lf 16509747280) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204357) (lf 13691805772) (lf 1204357) (lf 1204357)) (node (lf 16308920467) (lf 9298023798844391161900) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061571222) (lf 101165472841748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641205941) (lf 9529851918) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11476770955) (lf 1135006073083625524) (lf 11476770955) (lf 11476770955)) (node (lf 1564861) (lf 918833285667848244) (lf 1564861) (lf 1564861)) (node (lf 123709958095064) (lf 127553751547952) (lf 123709958095064) (lf 123709958095064)) (node (lf 1007731) (lf 7305658333195195957270) (lf 1007731) (lf 1007731))) (node (node (lf 18790662164) (lf 1144046259834699888) (lf 18790662164) (lf 18790662164)) (node (lf 1663171) (lf 1080973869248577608) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 138004682965102) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 127554489745446) (lf 3162407) (lf 3162407))) (node (node (lf 127555698196616) (lf 112163608428616) (lf 127555698196616) (lf 127555698196616)) (node (lf 100344827939109294114947140) (lf 698134917183275016) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574799) (lf 972885280778911752) (lf 69826572574799) (lf 69826572574799)) (node (lf 3473761) (lf 1062957271447371844) (lf 3473761) (lf 3473761)))) (node (node (node (lf 2483101701) (lf 16912449571) (lf 2483101701) (lf 2483101701)) (node (lf 101716973625493) (lf 1008900880974118956) (lf 101716973625493) (lf 101716973625493)) (node (lf 1827037) (lf 747682760361295894) (lf 1827037) (lf 1827037)) (node (lf 69826975260759) (lf 675621311187435540) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 13758734477) (lf 109962102161480) (lf 13758734477) (lf 13758734477)) (node (lf 1548349) (lf 864791189248278582) (lf 1548349) (lf 1548349)) (node (lf 1990891) (lf 891820488761327684) (lf 1990891) (lf 1990891)) (node (lf 2089087) (lf 108861718052886) (lf 2089087) (lf 2089087))) (node (node (lf 1351843) (lf 138550008840236) (lf 1351843) (lf 1351843)) (node (lf 47834058006599) (lf 9150548943038434689100) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016101) (lf 1099009161364930670) (lf 16712016101) (lf 16712016101)) (node (lf 3309875) (lf 118760543928368) (lf 3309875) (lf 3309875))) (node (node (lf 90673421238059478307651620) (lf 139651667968076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535523106831) (lf 698139315498287116) (lf 44535523106831) (lf 44535523106831)) (node (lf 9372026984762366017710) (lf 14496628744) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3195245) (lf 1071965570347958342) (lf 3195245) (lf 3195245)))) (node (node (node (lf 13221798021) (lf 107213927071788) (lf 13221798021) (lf 13221798021)) (node (lf 11437512780695877238806) (lf 9371765740242601426990) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321741) (lf 101166076878884) (lf 6510321741) (lf 6510321741)) (node (lf 135805995245751) (lf 1098959680723877908) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12013707411) (lf 1008918479804039244) (lf 12013707411) (lf 12013707411)) (node (lf 16980091053) (lf 9371909859828724056118) (lf 16980091053) (lf 16980091053)) (node (lf 6778560549) (lf 13154345028) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 891802890870849572) (lf 3350935) (lf 3350935))) (node (node (lf 125906229502117) (lf 105565196386356) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 1135030259721961550) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792478765) (lf 8707493781512778776584) (lf 68726792478765) (lf 68726792478765)) (node (lf 3547567) (lf 891820490707484740) (lf 3547567) (lf 3547567))) (node (node (lf 25841409253391) (lf 136353804124246) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716473473078771788) (lf 1071941932861472780) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 13577312605488510992464) (lf 828753600296828940) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3187075) (lf 130856380121168) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13355835527) (lf 95668451000366) (lf 13355835527) (lf 13355835527)) (node (lf 9076653868811560468630) (lf 1135002771931168814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523620447) (lf 91269867634726) (lf 8523620447) (lf 8523620447)) (node (lf 136905775554745) (lf 8560181044298291658772) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 98966046916740) (lf 136350381572180) (lf 98966046916740) (lf 98966046916740)) (node (lf 1581121) (lf 1080969471202066496) (lf 1581121) (lf 1581121)) (node (lf 7986864231) (lf 14496784464) (lf 7986864231) (lf 7986864231)) (node (lf 3375385) (lf 130852890460196) (lf 3375385) (lf 3375385))) (node (node (lf 8486322024707295297670) (lf 117659958689846) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044945627757707400) (lf 9298167937122211463254) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057823949) (lf 7305658325498614562824) (lf 132507057823949) (lf 132507057823949)) (node (lf 3211601) (lf 1769656) (lf 3211601) (lf 3211601))) (node (node (lf 1071961176664227982) (lf 8264925065921484406828) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426781003847) (lf 891797947900542990) (lf 65426781003847) (lf 65426781003847)) (node (lf 9224480056519836713138) (lf 1062926485121794060) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 136350381572163) (lf 15839461484) (lf 136350381572163) (lf 136350381572163))))) (node (node (node (node (lf 1204359) (lf 688163) (lf 1204359) (lf 1204359)) (node (lf 64324987297813) (lf 8855337969871575646252) (lf 64324987297813) (lf 64324987297813)) (node (lf 136903762043081) (lf 1130512368053829652) (lf 136903762043081) (lf 136903762043081)) (node (lf 1135043461982863540) (lf 891790796914212878) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 7453250302387237781643) (lf 100066497560630) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056381) (lf 1116991671688085556) (lf 2056381) (lf 2056381)) (node (lf 827427) (lf 135250333057072) (lf 827427) (lf 827427)) (node (lf 2056435) (lf 82468741185558) (lf 2056435) (lf 2056435))) (node (node (lf 156134677839884) (lf 95669054717996) (lf 156134677839884) (lf 156134677839884)) (node (lf 97926090784102505085681668) (lf 9372081006510169096264) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282160193960349040712) (lf 1062977065811017832) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326247) (lf 129754720993328) (lf 3326247) (lf 3326247))) (node (node (lf 11611234443) (lf 123158724870216) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871693) (lf 85221278351368) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324271) (lf 891787498379329544) (lf 69826438324271) (lf 69826438324271)) (node (lf 3162467) (lf 13153992772) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4630618117) (lf 17046986878) (lf 4630618117) (lf 4630618117)) (node (lf 134702859460773) (lf 9371909854331165917228) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810587) (lf 891797948437413910) (lf 1810587) (lf 1810587)) (node (lf 113038991888536552793096246) (lf 972859992816402452) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 43433863536651) (lf 1080973872671359048) (lf 43433863536651) (lf 43433863536651)) (node (lf 8389140541) (lf 9298059833138968330294) (lf 8389140541) (lf 8389140541)) (node (lf 1990819) (lf 118760410406980) (lf 1990819) (lf 1990819)) (node (lf 14093884496544365527102) (lf 1098960780235767830) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1351717) (lf 105564793733166) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 9372026965513663807564) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16175145161) (lf 15973179502) (lf 16175145161) (lf 16175145161)) (node (lf 3359031) (lf 13288128560) (lf 3359031) (lf 3359031))) (node (node (lf 130304812884133) (lf 16107044942) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465358) (lf 738675560435449868) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144045712696983726) (lf 129751499767816) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3244399) (lf 1044953874094161990) (lf 3244399) (lf 3244399)))) (node (node (node (lf 2617319431) (lf 1008913530458210348) (lf 2617319431) (lf 2617319431)) (node (lf 101717107859607) (lf 8855337970971087274030) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369941) (lf 118758262923300) (lf 8389369941) (lf 8389369941)) (node (lf 9372063017957968363734) (lf 101165002522644) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 7748434236364146507923) (lf 1135019267223158860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592303) (lf 8855337980866691924032) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 118760544624710) (lf 15638241445) (lf 15638241445)) (node (lf 3514795) (lf 7305793448880598712356) (lf 3514795) (lf 3514795))) (node (node (lf 30239724199943) (lf 12080283700) (lf 30239724199943) (lf 30239724199943)) (node (lf 119310502125765) (lf 1144052852273938510) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792429645) (lf 7231790284410349322248) (lf 68726792429645) (lf 68726792429645)) (node (lf 3342661) (lf 1107993272821661764) (lf 3342661) (lf 3342661))) (node (node (lf 91277957943850287122169894) (lf 136354475212896) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5839167571) (lf 1107970729880502284) (lf 5839167571) (lf 5839167571)) (node (lf 132507124990184) (lf 9395634188) (lf 132507124990184) (lf 132507124990184)) (node (lf 3416479) (lf 1071984262045827152) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7305658333200028598407) (lf 1080971124630487086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953526455) (lf 9371954891426951331886) (lf 12953526455) (lf 12953526455)) (node (lf 15101321431) (lf 1071947981182058534) (lf 15101321431) (lf 15101321431)) (node (lf 136905641238745) (lf 1062930883168305172) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3691175955) (lf 139651063988308) (lf 3691175955) (lf 3691175955)) (node (lf 1441187619047702576) (lf 9150666030031676768320) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986798631) (lf 138004547862608) (lf 7986798631) (lf 7986798631)) (node (lf 3375389) (lf 882806693175001126) (lf 3375389) (lf 3375389))) (node (node (lf 12416508041) (lf 138550679928886) (lf 12416508041) (lf 12416508041)) (node (lf 7181279307) (lf 9298240000213807661152) (lf 7181279307) (lf 7181279307)) (node (lf 132507057627309) (lf 74772159791112) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424597) (lf 1071986466035187820) (lf 3424597) (lf 3424597))) (node (node (lf 62126769446957) (lf 810742496564248620) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748167) (lf 118757658837006) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867093) (lf 1044953870201847820) (lf 68727597867093) (lf 68727597867093)) (node (lf 13087653934) (lf 130857453863016) (lf 13087653934) (lf 13087653934))))) (node (node (node (node (lf 1335435) (lf 14362632278) (lf 1335435) (lf 1335435)) (node (lf 11363716799950764670996) (lf 8855355984270085161004) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 136354006221000) (lf 1071941933398343700) (lf 136354006221000) (lf 136354006221000)) (node (lf 2023543) (lf 1044913185855504398) (lf 2023543) (lf 2023543))) (node (node (lf 3020005381) (lf 107215269249088) (lf 3020005381) (lf 3020005381)) (node (lf 2056383) (lf 1080962874132299828) (lf 2056383) (lf 2056383)) (node (lf 1925349) (lf 108864000450630) (lf 1925349) (lf 1925349)) (node (lf 14020088513050138345532) (lf 12349259798) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1279072875734794252) (lf 109962706092076) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 112713432342661) (lf 1135019264605536332) (lf 112713432342661) (lf 112713432342661)) (node (lf 136905372803303) (lf 1108013062084804712) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359023) (lf 891820483057057840) (lf 3359023) (lf 3359023))) (node (node (lf 8633859947400709554314) (lf 139651399532616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472097464516) (lf 1044920334828765192) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203907735787) (lf 108860778528776) (lf 140203907735787) (lf 140203907735787)) (node (lf 3309923) (lf 8707908145663846449220) (lf 3309923) (lf 3309923)))) (node (node (node (lf 10000343173) (lf 878297596391964716) (lf 10000343173) (lf 10000343173)) (node (lf 9002857885867424759956) (lf 9372026947921477763116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1826971) (lf 1071941933532561430) (lf 1826971) (lf 1826971)) (node (lf 140204444672231) (lf 828753600833699860) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 11745222791) (lf 1135017070347386952) (lf 11745222791) (lf 11745222791)) (node (lf 499757) (lf 8855355989767643299894) (lf 499757) (lf 499757)) (node (lf 7852597349) (lf 1130533261996294212) (lf 7852597349) (lf 7852597349)) (node (lf 1148555360443678910) (lf 8707908120375079010326) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88255274414894044026257412) (lf 11677630510) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575395639430) (lf 123151745450062) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 109412288176133265261412394) (lf 16375832692) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506491) (lf 130849266335792) (lf 3506491) (lf 3506491))) (node (node (lf 1062944631225090188) (lf 14362001492) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412361) (lf 882790748511567884) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946225) (lf 5534689831825006821388) (lf 62129856946225) (lf 62129856946225)) (node (lf 3482023) (lf 9076843028238220197958) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2617434119) (lf 1116999921515298860) (lf 2617434119) (lf 2617434119)) (node (lf 105015642742935) (lf 95663149400110) (lf 105015642742935) (lf 105015642742935)) (node (lf 1024093) (lf 1098968479434702884) (lf 1024093) (lf 1024093)) (node (lf 9372063017957162926262) (lf 7305793440084505690132) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 172037) (lf 117658683621454) (lf 172037) (lf 172037)) (node (lf 8523341871) (lf 9150503900445091135552) (lf 8523341871) (lf 8523341871)) (node (lf 16443547845) (lf 1071965573368102982) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 8707755005684329529380) (lf 3211529) (lf 3211529))) (node (node (lf 10847144912192639614982) (lf 136351522422836) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119310502125705) (lf 1080987063388209236) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016824881924623227781164) (lf 9076464691784659927048) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3293511) (lf 127555697705040) (lf 3293511) (lf 3293511))) (node (node (lf 131403384971407) (lf 138554572243056) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089988771729391762) (lf 698139315632504846) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16175169768) (lf 972885281047347212) (lf 16175169768) (lf 16175169768)) (node (lf 3539325) (lf 1071986461069115472) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1188989884648439812) (lf 864790095440904244) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 136902151184565) (lf 7896071253637961613364) (lf 136902151184565) (lf 136902151184565)) (node (lf 1585320401457348688) (lf 16845684774) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1121531563521933528) (lf 1098997066267262996) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 118209782145159) (lf 1135024764781297750) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559225) (lf 918844280381472840) (lf 12953559225) (lf 12953559225)) (node (lf 15638257863) (lf 138005084799056) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 891803991053746214) (lf 3490077) (lf 3490077))) (node (node (lf 15637880997) (lf 12885540928) (lf 15637880997) (lf 15637880997)) (node (lf 1053954476615417994) (lf 9372081019704308629600) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127393965) (lf 882806691161735176) (lf 139104127393965) (lf 139104127393965)) (node (lf 3490135) (lf 891820483728162884) (lf 3490135) (lf 3490135))) (node (node (lf 3691421747) (lf 7896026213243641315372) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881943) (lf 1130534357884059662) (lf 122610110881943) (lf 122610110881943)) (node (lf 112434676557187077582258228) (lf 129751768203276) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (node (lf 13087719478) (lf 135255903092846) (lf 13087719478) (lf 13087719478)))))))
set_option maxRecDepth 524288 in
private def p29043 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x45ae25785b086c30c3427f836106751f1e89280ba8c6f18dc3e38716a2d30b1c0dd432986160ca23aec3310ddb02ec376875ca2cf127c2d8516582ba07ec872d0e50e1d458e14981e6a2b30c2c0249158a2c314f42ad512389fe0c341ae9122a2bf12ac2568026a2bb0c1412584f5228644d689a875ea2b70c34268804906b245661ce8326a2af0e6c1ca8448a2a313548a845e98c7212e2130c5e90559097612e8261055945562e9914c8f8f1d0c3e347998fa21e6424d51538466186289fc4d5227d45461ac853aa29f0c0c018831aa29b15042d8514b8ba613ec2d8514987da091c083513f861644fa878c5d30b611d468788750a28f04a427b824b02bd451627f830d06ba0cea89fc04d227d450e09484f902bd45063eb878b090144fe1b18328a27b07240ae513b838a030289cc75f226a05723cbc00b00361e5a89bc00b002e03aa89ac7870e2944ce21d839e87ff12bc2db43fb87fe0fec2245131a1a21e8a897c1cb02b9422603a9088a25b179426f84b8a257137c870512986161e5a857c24b215d13d627a83f10665449e3c386e284db1424034833c84d709ac14c826ca15f04a485751258e261bb63e286eca247100c19e5121801e002c080511f8016040a857c4ed00be057a30ec5e50cde197219bc30d066d0916037833a8483091414882408213100419b41058212005c08246178c8642ba2c5c61d0942185a2c3c58b093e161a3edc7db0e3b1efc38e511d89d6146288dc4e302a5446626f8614a22f0b9c1325115819a040a3d5c7430f55444e27584ed1dfd04ee0938035035a04ea888c0cd01dd443e2a085888cbf179430c465b8cb612a432f510d9e7a3cfc2dd8f3aa21704c40b7c50b02dd44261719080a20f0c2c230832a8e831fac146874f0e8144160998197004d43a602c90e8a20707142d85101803212e287fc4f906630c1419850fd860a018c19947098e121f063dc87c0a1f7081415650f98262141c25c50f78b6a1b7287ac0d507f60f7a86ec34b21b943ce03f87058e0a43c63e886de8e4f1f1439350ef8a2e0574876c5b50f451dce3c38772a1cb1f3c39150dda1ba439403f50eba1a21db2874c3050662439e03f875921cb1f3c36e50e3832a079a3bbc7cb0eed1eee34587baa1c30c2c1b280430651437e25c86970bd6112286ec30502521c3c3ac815f0c5a0cca86dc3630a754366093905f027d1f5616b82f28da31f5436890d78f16120a86ac2b505e91f263ec86670da71b4c3e4431986060c626e0c035007a3702869c70321a31f3c3ac50cf886e111c1d050cd824e04ea865c1e70b61431634b90c4a1930c0c260834f0631431e3748706a18b179c22450c38d2a11ec32a86c0a18314cc2ef50a985ae42a285fc2c10ab21a7a3a5c7910f261d2a85ec69505ca1b0a355c4650d5503ce34986a90d56179426c84b881db03b400780f28d97013419246c980121b2c36450bb8a8a0dfa19fc073067d42e634a86390d8210e42f750b7890a1adc85ac7e10f111bce3e586f2867f0c342058509067d42ce26a8322a163130c09d50af85d21afa856c20d055942ae1028266a1530adc17b50a78f9e1e8a852c0cd020d1b1634a86c4a1470c2c097804f004d42861ac9090a13f136c1cc832aa13b06540dd509b97fe2ff42245099a12a1e9284bc4e3009e0c9a3aac7870ea942563e88704a127084c142509189fe423a067c0cf05591c36025823901dd1b3e367870c812f045404b4339861a0ce2847c30d06754236282850d03d142261869088a11715042d650898a1a0cea843c13102dd421606981008ed31da43f18788a10712bc30a5081832a07b283fc30d067d41f68318484a0f70c34286833ea0f304c4286816ea0ef15dc1d15075832a15d40e046e98f8a1ba2839c7e30ed11ec63e287b0a0e31794309506f88c20e82836c46320d70b34834c6930d55419e3e88750800f001c00084c70ab60c643d887c50ea51dee3f1877aa0cb1be43c5471b8fae1c6a831d0130f15418629b83728eff1e4c3bf477d8da61df282fc7550f0e1c2a82ec465074d416e163903aa0b314e41b950578e661f2c37d46bf8d2a1afa82ac7510fa21e92829c5f9057a1a72828c5410b05413e39987cb0fb141360ca81e8a09713f429d5049895212bc2d65047893a127c2d650458dae1f72821c0990a9640ea3dec5030cb11b5636a87bca0430afc81050418fc21f4a81fc68d08ea163c3585037857640da81ec133026a0ab281dc1950381402e346858f201540e634982cf0afe1ab280bc68b202d40de345845f0bf21a7281ad01905e940ce3a386f98fae1be2818d01905e540be0a0902d859606ea815c7470e631f5c3985029861e0c44224502787ae0fd2812c2212039408e186850500e60cea810c45f0aa61a7a80fc205203b065416582aca037117c08d5019a0261d1a36dc6db0ef60fd2524c2d705aa292280bc45f0d391e5e26f83288e9b1c0c2dac7cf0e1d16ce2d984a70b691b6636c874c8d8f1b1c3cb849a8e431efc390471f8fc61c7a80ac0cd004d1eee2e8869f0f76404e3eb87d48fc31f8c3f0501181320702807c29104cd403616581bca0170b6423a86b720130bdc803c7e10fc61d12802c46d13711b5e36b86fe9be337bc6ea85bf1be10bee1e1846d09090be617d828705f1400e2299001856a046a244c379073d121e2448425090d) (q (ReplayFast.packedGroup 6 0x1cbe07d91428e4300bc879920283b313b402b9139231e07fc16d81d90e421cba907c4ed0986173428b520d88f21b028d3c06f214d1c661f091a68dc71b8c38a41d3842604f20e7c4c3005e13b402986df0dba42542da8793027a1efc89c918f03fe0ae40e781d30e721c640d851bfa12a46fa8b5c4a922d547b627191eca37f46fc09e520b80920c92904c3570651481e26f832aa40b102483f520389864742900c4e3009e0caa85dc3fd012242ea8ffc72703f147f6275834d005e47ee26187aaa3f3151c0cf51f7895e127c30c51f58986139c2e191c723a147ce01591f180a601fa8f7c40306ae1f8a8f6c04f06511eae3d5807e87fb0ff41fb8448a3d70e0418c51e9845e03a2898c4e70b820eb4898442d86360c6422a83d707221d9c216512f89e644ba8f3c073212147961c091e3899e0c628bec4cf22f94756278802b23a947861bc8548a3bf1d5c372807ea3bb01248edc4d50651476603f90f702b9475e27891d5875a43a28e9c5cd0692145a898d131066102ee02d80baa3a300d40d390cca39f10bc20751cd893a423a8e5c2cb2075472605783a2a38f42543d28516a1ff0ebc87f4ed980c613e4897436180d20d821d4c4ed1db10e8e1d184330751471627c806303960eb43e351c383ca470628390869dbb3b7486d51bf842603b28dec6050971457617083008edb00dc1c3876c8edf120c39d878a8edb0f343b7876d20ce43448ae46ed80ba45b40e686eca377081411d51b9894e16028dbc547011f023c0cf50218a0640828dac47d024546ce17482aca363118c35251af8df2400a8d6c4db065544560329114a357141483f505380b6414a76cd1530b9a3b628d4c461073d436e01b90daa34f132c18d51a5932a03ec4b340bb811602ea0b0c4f9039205828d1c28f04dd468602184d5064d02ee0e480baa2e313f43359170a33f124418c500b8ee21d4a28ec1f72015146e28e84910a354676034833898ab314c62a8448a3130a84137517d870e0c628aec31909220cc282ac06502053b7682a912c9db343b48964ed79db23b741a78ed6a2a7016c8c4513989da0572896c4c10a2d4496282833ca1ff13ac2e6833121d60f42877d1352285403e8078300a1bb134429d50db870e432276cc34906863b623e3c7c721fd42fe26d8326a16314bc33886770bde12e2829d19b09f207243e35021a092195a7b4c4fb211502ee05d912502b91f1e3b0870f02b905863e381608fc7143419e47d789ee43723e8c45309051f2e27690ee8f8b13c489c47bf80a646223dcc5bf22f91eb602b913c8f430c2c896479f8cf6454a3cec06322b913d618284f48f3719947b44793824e42c23c8c68b217d1e1e26a90da8d431a2c350413f824e04fa09cc127027104f6093813c862f0c0c18b431d86060c720b0c12902c1056e094815a86670c14199415d82520572359c68d0d651ae634686b88d6b1a3435a46b18d1a1ac23c2c68b20411d3e34590528d3b1a2c34e4335860a0cd234fc68b0d3d1ade34686b68e031d3c38047438f261e4237ac7930de91cae3a1872a8dcb1d0c37240098f0e00223afc7870ebd1d9e3df87668e671f2c399453f8fae14fa39dc7d70e751cb63eb872c8ec71f5c3b147378fc61cda366c7b90d991dc63e287708dcf1f44373453f8f5a14fa24dc7a109351e0e3cf849a8e7f1e7424d473d8f36126a216c78508591cee3c1842c851b1cfc146472f8e7a0a32396c73b0519080e39782028d9b1cb410140098d9a00228cdc4f900c60ebc19851998a0a0cda8b6c05d22d9450e0319142848b0c34122511b825e446a09dc4c9027543d618890f4a1ff018c87f4dc18072370285dc30f21751aae34986aa8d970c2c365509f8616427a859c30b2165035e08980d68bdf1a5c2f7419f8266067a35ec6950d791b0634a86c08d871a54361437f861e0dfa0a9c12f02a50c96185832486570c2c19545498d321522354c6930d511a9e34986a68d4b1a4c352433d861a0cf2108c13504210f7e18883de8d5b1a4c35650178586405a193c30b064d0c8e1858322a1870ba4861507980ea41e284bc30b212d40e623290389c0f01740318e0683870a8414d8266837f06fc14981c2a32f0d6c847515980d2423a8a4c069214f1414847426d86be0c34200826ca03f15042c0415f89d6057c853911c8eb3136c8ac471785ce407a37fc6ff051a1e4c39f470f8e861c5a0afc129060a1c3c3ac815f22920cca8c1c37b0749094e12982aca1df04a40e585c321dd44c689885168213142408447758fae1dd2337c66f2305465681982f0a327142c12c861c86370c0c18d51918cf6107a8c7c12902bd44e6094916d03aa44e20b7c0710262098c0b7512f825244ba8c6c49d231744dc847518989da44f28c3c06f20fd461626084e70b86145a8a0d1410ee9460e2f284df22a54606016807ea2ff1ea4371c7870dc601fa83dc07520f51eae37287ab0a2d448e3d586e48e531b8c0fc87870e5142de0399122867713fc186834106751f3e23790b68f5f1f443d746eb8f9e1baa3dbc7c50f6d45f60d584c7071a45828bdd0e503f145e606081c503f145de00e80c0a2cb04a48b247398fc61ce4146515189fe45428bac2cb048544f6094913ca2e701fc27c83050dca1b8c3a187870ec21c5419980fb228545c62f28656a2df13442a085d30b0945b627883b30661) (ReplayFast.packedGroup 6 0x4b740f485bf03962f2c43b81810a6e2e3c1a3886897430c3421b8447074e0a9c14e8bcd1a4a32f466e8ba103d231d40e580a310d92e86278803702e605d45d08d17068e016403f85c3224644b241fc14b052a0a9c0e08113053a045441f8cf518b6212496c81e90262009c1858b8b06162f349748cbca5b3316c96d81150182044c08a92e502621fcc0134c5b98b64b645e64cf5907e052c14a82a70382111c089829d086e04541d3830b004e04c40f48c9125ca4b6c62d8cf51799316e0d381ab18b54b9697281cd039231da972c447087e10dc2218be50396426a648c115018120fe0a58295054e07042238113053a10dc08a8c911776324c62692e5035a0e9c1858027026207a463392db03aa03045f3414b852a0a9c0e08447022610dc08a814b19222eec5cb8c4d035a4b9441f83a6a5cb31340d68849071232225cbcbbb1922111c0898437022a04bc8518027074e3204186838d098e00dc64292e5115a0c640448757172e1b9497352e5868a0d1c6478181172d476663581c917d533d65dc8bab176e07240d492da8297052c2238113086e04541c181a903562edc09790a3004e0e9c5df830d17822e2c5e285cb0686234c4568ca7811214dc1b74bfb822a03040e291d887070a5415381c10705212608981151092212c0134b8b97160e241c28bbe97172f141c68cb28707044c08a87f3070520fe18583838fe2009a0a5c295054e07046538447022610dc08a8bcd0706009c09784a518b6069c41f8cbd109a052c1d2832682970a5415381c1088e10dc0a583a51091052e25984ad096e044c08a8089029621641de8cf486b70d6c1ac8188907f0a5415381c1025e316c5e681a7088e10dc18983a725d221223b5c08903110e0e14a82a70382329c63a8bcd0b1a0454185830d197a337401b84f900c60e0c62d81a7099e43343b58702870731d41868cdd00c613e41858cbd006e04541c18d1703022e841a3807f0dba1dae2da913d02ba44ec5fd438398ea0c3466e806309f20c2c65e803717160a9c14e834509824b943aa875f06360c6486d8331066611541c183d708e21cec3b583b7016a07240f380a3107d4b9627c87a923a633d2653c447022610dc08a8131004e0c2c1d392e5179a4bac62d8171194d4bae1858cbd034e212c974c38719e94b9e02c807ea5cb10dc223830b074e4b7c21b844706160e9c0d4884b25ca2efc1c28bc4a5cb0c2c97052e38616333296fc30b25be06ac42592e1871a0e2465952dfa5ae2eda96ecbcf179a12f414a82a703822eec089829d022a2ee40f481cb25b606a45db812f2146009c5df830d1782018c1a287caa5b7044c08a883f107a009a96cc1a9176d4b5e0b88bbca5ab028c08e414b8a6e06240978027029612e2969c5a5211d158e2b1856f09714b461dd844f014604743b392c6a59f1a642a28448a59b114c91c52cb84724ad2964c30b061e0e7a963c44f07214b162b6856109714b0e304861109714b062379229216a120a579c46b08de2bca95fc4a9093a186295ec37306da13fc83f522985ba48a295dd06509054ae683284849b473e346d183471f5536061a183511b014ade1eb83e6a4af0a4c147816524ad4ad62708152a56719040f7c47b0d8107ae0f7829b03d51e46227907d0f214ac62b9839ea55f169c95552ad89ae054a955c2eb0d854aa62319068a54f16340aa82e303d14a96228874ea5470f6c06b52a1859241a294fc431081d4a1e94387d8a53b11ec85e524d81b2493294dc45b0d3d1d06346862b03fe1d0435a52998bd60f7a3e4c7c9202d48be333922f0d694a5e32186c0a52b1644359529382c607a210dc1ff043511fe226847ea45311bc91441b1832607cc0d852918fc24952947c45b0f21413e2fe904ea51b0a2410e528b8a6a063a1c8c37507214a2630686a8a50f1ddc1f3528580121e0a7f9c58b1fe54a0e3268653250315c42b284b8a4a711cc929527f85b21ad292ac47524a949f63ef9230a4f70af42fe869ca4f31dfc1fa525d88c60b3c23c82e920d21b04361856924b949161679244a4e302ac9385277828208ea93ac5010a7549ce2c886b6a4e3029c013526f82820612936c43b074949ae0ca80c0a4d3136c1945031a0621a72179c2f324cf406434f526588820e92931c2cf24c3118c354504f857a413c34e524588c6491292fc5a705d607a403681eca4bb140c079525b8fc21ada92cc16b24af02fc0f347798e021de23e6c6d90f9949562c786b6a4a718a435a52518586117c2a5869ea49f050411e524d8be208fa925c375076d492606c8240a48f01b4013521b8942486a922c57520d1490e3a1847ea48315dc05781c0846708cc2c547db8aa61e143ed81aea47f0b7c49c523da18a186291dc59b0d6d48e6070811aa09f413c10e5237853606f291ac4570bee1a72919c475245548c62fb9016a45f1b4c3f3522d8c6a1ad2915c2dd245318ac35a52278572115405180e7023d1d9e3b386fc8eff1dfc3f452258c3e1ad2911c7d90da619a2910c37f0891487e37c86f0a43b06ec0cc8580a43712bc2c04e8f814624aa6b7c16303cd359651380a31639358e039833880c33a3c6b2806300c2358a6b2ce8f1ade017c6b24e8f80aa015c02c8e8ea433133c8e8501580d6405290bc0cd2145485627c815ca42743cc8e852118cc6146a8bbc06d2385042e03591770215))) (q (q (ReplayFast.packedGroup 6 0x13ac02c91fd21d23b8c1d68cbd875e31745f18bfb0182079462547b98a22111c21f84370886315439091f500ae014c02a8cdf18da2fbc61b91c304ae063a0a3ccaf23fa3142003c02b0a22111c0898437022a428c1d0836f028e32bc65984eb21d247541d78cc117d61ee400341478056051c66984eb00b24b7a0a3c12f022604541c38edd115a13ac013814700962a0c0708c1498372e9c0028c9925d214442238113086e04541868cfd19de4bdc62b812f2146009c65b83a106e6012c1c38cbd18354bde39091f500ae014c6868c7110d22fda67ec00519322e9c974851119fa177297ac30d0226045409790a3004e012c9778c1125e734940868c32a5e312bc2c452ef861a4bc43d2906725de436c0868d2518754bc68c2912d09ca13a496b8d3299fb16e4975830d0056044c08a85410a0a4bb436f912720ce1ea4631812f09ba428c97784b9199a436c896871909d233f42f28d00a5df044c08a812f2146009c0258c1921b63042976c02b23e601fc02b80551a4a30bc4348be0a5d7069c90187210e0e014c02a872703f207146928c9117c14ba62dc8bc9178a4b7418692e7176e130c01792e10dbe449c83390950f5204f49078bb902624ba428b8bbf09ce13a41ab8bcf22be100489252e98b72146c3318213176e00bc2618295086e0c6c8c2912d0bf62f3c27284e917a615048af80f30b154b8603f805525c14b9e96e830d02260454097802700962ebc08692e19a4a2eca96ec113022a2f0496e84eb00b2428c5df803125bf45fc89652dd976e2f048fec05923f94b6e03187caa5b30ecc37652d7880241fa8c9c4012325457e5eb8c610e4247d402b80531a6631ec4348c00a1cb01641994d378a8243e2692c1130806040a68bc4c1098632040278c4c99eb05340dd4b8b97161aa266ec3670651335e089811522bd32f60718b0098b7129c2c4400599320014695414b81160292002c14b000a020c5d34bdb81c628725c5c4d30cee14ea002c00517b5287e02c8115018207945dc89eb89f22fea003ccbb18b631aa002c005035601e40a5800707122e2c679804f0b923b8c90187070e4e07e40e28c910195001e4f58447086e0e940028079000e052c0148295054e070408a80cb143e33cc66991a7068203040f28c6f18b7015c2768bfa943f06ac50f4ba186820d548d38cda93eb038c60a49eb888e10dc1d280050356052c14a82a7038227ac4fa8a1f8b96177c50f49f580b20cb403c8113022a33cc2e491fd069a3b8c50990a306dd27ae02c8389171633cc02785c923fa3b8a002c007029627ac26491d10e0e1ba40d5802913ea02940029213068201e406591a71a0a0d2c6744b9799ae0d2c67749f5899200a41c492e113ea0d041ac921300b2334a4fac381216527ae0d5814b052a0a9c0e08447022610dc08a8c632146012c0a3817f074e27ac4fa80e1181d27ae1c68c9c90d304543dcc1e501810e0e03c80ca800f0e0c0e2814b000e00a443485bf0f722e3c0218041177e316c5db84c703f2433484a87248f7316fc0d581f90e4a1ebc84a87b9027627ac0278043172527ae5cc804118a121a60418ba4800f0a9c14e838303d207140a58029000e316c43484c9219a1c1c39381f90b7e34da003c2a7053a0e0c0f481ed0296012c08a8113214607140148007172e16fc4f58ba1035607e439287af0f7231d6608810d18663274616c25722412e865df8347174127ae2df81150226428c03f86df0dc2419c39381f903562efc2638b8b0631001e08a8113214627ac08a81132146001c5cb4bcd84ae327a003c1710b7e14f45de8c9d03560e340034b9782e232a24f5c05906822e845cb89eb19bd2e861a089eb17812e5e2df81ab03f21c943d787b9195e27ae286824490d3316c5db8c5d0b7e07e439287af0f7231443d9c04d18121eae089810d189e30b412b810087070a5415381c10706316c3d985bf10d227ac5c987ab09e6312a3d5c38310d227ac5c98295054e07040a587b30b7e316c01487ab210e2e5c0bc8c4e972f00a42df8b930f56063c62c8257185a01545cb807f06a60434628804d18112e5e27384bd0b7e111c21f843708861b8489387270f5220fc28b8be306820d341228c548f571394286850118a6316402c84bd069a1eaa4f5c9eb052a0a9c0e083830f6614f462d85bf099204ec38387b10ab60e24393883f022a03045f949eb90d20a5415381c102960e0c3d98c5b00522edc5c784c9219a1c0c2da89eb17722e4602b912e93d716fc5db84c90052433484a87a513d62f2c0bc8bbc93d7139c28b8353069a2efc5e08bc9009a47bc43bcbaf021a2eca434c083029520fe0e681f88f67316c5e78447086e0e9467c838912410e0e0a58295054e07042238113086e0454851804b074e0e0c6608bcf183e0e340d5814701c227d21c1c437088e045408990a3074e052c14a82a7038216fc0258041022a044c8518029028e0e0c0d587b3173220fc63584f3839613cc02b81f921ca057241fc1150226428c0b88c9c8f6706ac1c684c70f7227ac4fa87b303961d5418c831d01ce302c5c8817506a630721c1c5bf0a7a01045c7838325ae2ee21c1c115039613cc02b815d0e261edc2ce80c117560ec45e2414b852a0a9c0e0844702260a7421b8115029620fc097813721462e5c01383a7061a0e0c5d081ab25be2f3c5df8bc11772) (ReplayFast.packedGroup 6 0x428c60a81bb18aa069c24b883f19be15042e984fb1716160a41fc1150b8a20fc0fc913b17dd125e0158725212a038409c40dd9932001c19d86e701ba125c5e04a55875a2f3a24bc0591932044c08a8497176e428c8418bbf00fe1b7c37090670ee20c645c78491179e43a44fac3af143e2eaa24bc059000a134464c82a7052a04dc01781bb00fe1b7c36e86e120ce43443b891e3177e2e3c5e785410ba645bc2c184971772466c27c8bfb1755037664c800706761b9c0028447054e0a5421b802b14aa04dc43b81bb01ba0e84657916f23aa330206ec0dd1932295414a82a7026e06ec19d89f51092032c0268a1d17b6297460a49f586160a5415381370376326419d8113022a27d401380cb10a233a40758a5c93eb0a5415381370376326419d804d063e285406589f514bb00ac08a805923aa484c03f84910dbe425409c80c117f6039c6058c1f02c6470a52acc99000e0cec3738005088e0a9c14a843f086e110c52a81bb18aa016401584d123aa01fc62e86dd0a82174c8b790d10b06433c24b8a5c94ab3264003833b0dce29545c9c17f193d2956015805921ce3264003833b0dce00ac52a4b8f8b8a0eb41e64a5580b205d40bf8c69233613e45fd8be881bb00ac64c8005000e0cec37381a714aa1b7c36e90d1171e05fc64f805901b92e3e223843f086e110c62a8c4f02f2297602c8c4b233613e45fd8be2892f0c2c27d8113052a10dc08a813121f2009c18f92dd0a7503768ea830520ce06840158447022610dc08a90a3074245bc6608319092e132c6978b9b183e026c06e4a559932001c19d86e713d2016402b8c6d02f2327a4f4c02b00fd22ae61b810d18291eb662e817f19511b9e2238113086e04545e58b9f19e6336c015834b060a01643d686e7034e316409790a307420dbc65d88ab115a026c013804b183a037418bc6df00fd037683386c901ba0c5a373cbcb173e33cc66d87ad0696111c0898437022a1b9c62c812f21460e841b78a13115a009c025814d183a038454146e78f5a01641a5802b022a475403f92131a361b7c24886e702962fe45fd80c103ca31ca3d6c059069600ac0898115070e32ec8518c59034e01fc90986e109221c9c87483af077a45e45fc433b800e0cec3d68b9f13d20454089830d0262009c0268c1d021a30f48f78d0893d3326400387ad173e0cec65d811502260c34098802700522f2c679887718b205c4652487786a245f23d6c33b02f21eb23dcccb706a233ba3d6d09106ba0a5414e8301086e10fc247812286771eb419d87ad061a111c0898437022a21dc3dc90a3074247d23dcc0050f5a21dc2e9854109a2111c1538295086e06ec3dc83a10b0921de43b8b95173a2e3c3d68c99054e044c14a829d022a07a45d281cb0b8a2954851835903762e4c0d389e894ab2e745c78447086e0e845cc838714aa14dc52e487799321eb41868447086e42845dc805710ee4b9c1d0908300fe1b742da912f23ea2f3a973c87721422ee402b8c990f5a044c08a90a306b232f45fb8bcf179301fc87b912e90ef42845e287ad06a22efc5e4913f216e21da850c7ad06764282970cc6f06a231aa96fccf906a233028fac00509a20a9c0898295022a4b7a850cc990f5a0014268830d088e0a9c0898295086e045485083a123ea4b7e2a085d30b0a06ec0978143004d4b7630286a8a3eb00ac8fa805700fe1b742da912f228a34328fad1f5022a044c186812f004e012c96bcc0b021a30bc85b8c70a3eb00ac8fa8c6f18d6312c8bed21920be45f28fac02b00ae01fc36f86dd212a16d48978c5d24323302850d0a10f591ee61ac8cbc8f5b0cb40038c99022604545e58b9f19e631cc015805723ea346c3d68cbb214631640658ba1242612445fd47ad80ae00ac1c3835100fe1b7c36e90670b6a0c6424887ad02ba1ee45fc51f580ae00ac08981150b8a072c89787130e2a1c9c89381f900fe069c1a88c59214632ea8afcc2d1879431e0f48c90a10700ac0188bbe99fb420c2c140a5a18e029260dc74d02b92e2e14a843717152fde017802b176d2e6e02592ca960716d43d68bf8800f2c0c003834117ee2e741a48cbd17352fde0038b0306820d541a68cbd19a52c0e0038113022a2c0c8518bcd979a0d4c1aa8cb2979b2e741a78b989607001c64c8ba7022604541a98355069a32cc6778bc519f23b8c669830b0b86069c90187070e4e07e40e58c6f026247bc0138c3b009a043460c48b79a1a461465b47b397ee01546928be08e4330dc5e68100800f32645d3800717922f142e692dd25ce2edc261802f25c2449c3d4851709ca13a496b915e800f32645d387210f6622dc00347b3888e10dc08a81130e42428c1d0800509ba04bc60d830d004e1ecc2a081430b0922de2e68d048f73071464847b3888e10dc08a81130e42428c1d08c99174e306c28887b30b9a1ee465b8373070e2c0a3dccc99174e1c843d985cd25e91ece08a8113214633bc67c8cb30b864bba390cc99174e1c843dc87b3240647d497b870b25d6449c2e692ed19f11ece64c8ba70e421ee41868c1b0a22044c08a8c571dc6173467e8c5d09ce3b746288357116e009c3d9818899fb32647718c57174e1c843dc92ed0dbe419c86d8c5106ae32f68d380ca8e4300ac08a84eb00b243a43908ee323aa32f260dcc99174e001408a85b925d200ac60d80070f72)) (q (ReplayFast.packedGroup 6 0x31e463784bf22610e0e0028d65070601b4373907d0cde2ee46368c7723aa31ba337c005070601b43738d6520fa1f5c0358b9b210600ac0168bbb17822ecc5e78baf25b612fc5de866f17a52e6e276800500a201fc36e85b522722e6c0e58c85173f27d48744b9b800a0144276807f0dba16d48c7824721a20a74035843f19be30fc686879d066634cc1f68ca90cea1b0c32d47d7800a01446478bcb18e6346c0158bc88dcf2f5c6958541000a0e0c035806d1aca2e6c5cf86e719b631cc61e879d189e347a373cd6507062e6c002805100161f5c38a91270dce01fa3ebcd6507062f5c5cd8b9f1a561504002806b00da453462787d718da30dc8578ce48faf00141c1806b00da01445d987d7005601fc36e90d1186217346378c3b0f3a3402618cc3109ea325a5cdcb9b19e60d346694bd79a561504002838300d601b46b2805117ae310c05f90f6988700141c1806d0032006c03c8d2b097213740c44bd78b72140c3eb8cdb178231b461b8cd319ca00ac1aa86e3215d1f5e5d9802b0fae42846398c3d0f3a347a3ebc4e5069a47f403f86dd224e43443d4851b0a2e198c25f8bd7185e30ec3eb8c4297af13d46308d3b195608c495f4bb397962ecc5dc8bd7069a1e7287bc005001643dc373c02b0dce2ef287bc00500a235941c1806d00d633a487b90a118e645cc61e50f7895234ac2dc8541000a014421f829d069a13ac03f91270f5216dc28b86c1097e179469f50f381e610fc14e86c0a1cf130418c50c782ca16c283ed07d069a42861a58cf2a0fb336c1aa8cd2a0bf2f8c8b68c5c93d727ac6428be7191e324c2738edd876643a26b2c00500f22f12677cc7318ee46146354bc580de032a05ccbf3178a31bc677808b039202e2677c07f23e61b9a66bd07d0d3d161e14a84370b0e161426c86a89923044c08a84b10966009a634c0c90009313e28185b097b746fc36f40b981721b725dfd0f702b52ede3a690cc9757044c08a813100ea009a5d2c4cf007a1bae87990cc81731bac05c4ba186aa13b48fd4b9f817e00125cec06f19212e6e1a58ba09733402c18c4b95897a145a5c7c06d01812e2e6448cf914bb44bc6374a55887e287e14e86c29427117c161869e93eb32241d68c8493d7323c1a68c84918b21c41d883af19bd22be22f869e90e3111c21f843708862fcc84d83ad17dd21261a490fe908b1c043ef869e8ebb072c8bd912e8dcf044c0168bf723d22eba01bc5c31171001e01e84cf10e24862002c007000a00dc0bb8ca0806f001c0028131108a326408981150dce05ec0b98037061a1d7201bc8491976316466d8387006e069c26790cd068621c682f83189093111c21f843708861734424887121b63b743ab84eb0d9e480c62a4871995e3144275886da406130c8e3484986920d3c65746e7800e00140bb8bbc892f47fc383433b995e0eb4660408581ce04f2002c497010a0a9c4388d05000e3264002829d03ce1b9c19d92e5107a212401a81a710da480c383870b0dd21d5445790db23b122be26d804301120c9c1c0814b17de010c66b919690db2fe40e48c729093312c0e48be2907b15048a5433b99321b9c14e82a703ce021414a88710376001c19d84ad107a069c0518c5310d6465c867433b800e0cec422c113022a0c2c0218026867734140428007088e044c21b811507420cec3ae46e7810a001c5e0808319ae022484740859a0a001c64c82a702260a7408a86e7092e079c0428bb917560ebc0e4886f0ebb020c0134085853a0a9c24b81e7088e1b9c14a8871037634140038c99000a10dc4368845074227ac1c388490eba069c0428a128ebb312c7038be309f20ebc04581c90eb921260898115004e21244fa88c4908b0a7415381e710da044c08a8043004e022442288af13eb069c1d78be290db0d0c4f5804310d927ae6288beb18d6069c1d781c913d921b61a09268907f0a9c14e90c68dcf125c2588295054e21c40dd80050946111c21b830b074216142dc8d0519320a740f386e7107e4b948b7886c90e334140038c99000a111c1538113053a10dc08a812f214601041d08cd7004e0cec24b81e70dce20fc972914d0b72174c436c86d18e62f946358349075e01743b6486d89f207245f583431dba2fe241fc86d10e20e1c1d78bea8dcf2ee45d583af039221c224bc0c7000d0cee186800719322f046578387018e0c3463682a7053a079c5f781c910d9001e0038d04827330640868c3a81bb13e48744007974e287c06e8c99000e0cec3738005092e0ee409c8729070e2f044fa8a548e5332bc02c83ad075e33045f585410ba613ec2d881e513d631aa09cc0dd174e287c24b83bd077232641c0800706761b9c0028447054e044c14a843f053a10dc22181150616428c0dd916f14aa1ca462a8cdf034e20fc1d8872517de4254060813903d204c401380e1009a3052394c447087e10dc221811500b20eb41d78c5d2136069c060807f038a1ca252aca551781287e089811517ee428c8414497974e0cec24b8bc1069643a42788bcf143e032a24bc0dd070e33345d3802b193203741c0800706761b9c00282a702260a5408a90a3037645bc24b8d650b8a0f1c62e8cdf00b243a42489212892f0e042688537064503765d380051932001c19d86e709a2111c1538113052a10fc21b8443022a03741a0834b06a22e5c5e08caf227e) (ReplayFast.packedGroup 6 0x457a042c0010706073c65d833b061a2eac0238c59099e011460e8075006201fc36f9067212a021418d433b839e32ec0188d2b022a336c02c833b18b206e402380b3070201fc67986df20ce0c64062849117f210b61d790e8867701640e78cbb03f6011460e84cf00b200c4695807f0dbe1b746529067212a434438c813d1a3a342410984d90cf618642f28d1f09ea457a0fdc1cf197607662678031022a01fc5d286df0342419c8f580b2839f34ac0a3c4db00921a3a000c3831a5604540a38001005200c4017866e8003051c0008383039e07640fd830d1756012465941d980a201d40ec41cf828e00040e7833b00a207660378c8903b231ba19dc1cf028e07ee6378057191213b45fd81d997e61b8c3df41cf870600041868bab008a051c60c8001070613040a381cf0dbe419c84a831b00ea0c345d58047098202120e7c30d1756011402384c10b0e01d403f81cf10d233e48c28c88839f014c5f9414780020e0c0a3833b001601240228047039e07642e6842d10d231d42608587230a44b428d8c5d183e13a43318d331952096488581c50cbe1d4c3ab87270d9e07ec09e82ef2125197e8c287191a5e464c45b458780161e943d49067212a449c18d807f00aa02146038c2d181d021604287aa885b17340248047008a0c34695858718a230445f584c300a601fc36f9127212a1ea409e8517042e13a42738cc5199210b466045878b9a002c02380450b0e1d5c83386e50f4a01fc896805300aa13a45f08c0104c644822c3c5cd0b0e1b7c03f80530f65161e260831b212a161c3d4912700fe014c5f1808517bd161e84a84c1063634ac896851b09d2198c2c38c09184a04f410985fb1846136432f4587a25a13a48c2909509820c6c1868d2b0e32021462e8c6118be10b62a085e509b243e20ecc383028e0cec0248047008a31346408d17181a03145f3805300fe1b7c8339095010a0c6a0e7c33b0016051c00081cf00fe015c02a8c2f1a4a31c20e7c3830676011c02280490022051c0008099224e1ea421681d900ae073a0ecd1270f521b7c833830d1a56319c6358cef181617342a085050e3244b463c84e909b231ec2f284b8839f130c36f9095027a1e4c15c91270f521b742da920f174244e45c485c10326073c0ec442d98a2313462584c10b9a13b428b433b828e000418683831a56044c08a8bab06760e041ce842d0b0e01fc36f86dd20ce16d437390c918a231ac09787bf004e01bc3e24587822604540288057004e04bc625442d8706051c19d8001061a2eac2168d2b073a0e0436f912720ce1ea437390c9241e31aa19dc001061a2eac0a38383022a02cc0d0833b0f261c2c893842d80fe015c02980c517c90cee6958115016606e41868bab189a312c2e6805709da01fc36e91270b6a1ea43df9139225a0cea0a3c001061a0e0c03c8d2b005200c4017802d17561b1c0a3433b8f8a07145ce414798a2304426e81b902a608bc0c64001870634ac0008541067610b40148031005e00b43db85cd0b0e0e740a38c1109ba06e40a9822f1939161e08a85868f6f27d4695466f93d6161e05981b90f6d10b633785871a56334c02c807f0dbe419c216838121ce27aa216c05900fe1b7c84a90671a56026408a80b3034206e43c9842d0f6f46b4628466f8b0e19bc36f807f00b21c8602980c517dd19be2e680991a56111c21f84370886045483390950e4219bc8648381016606840dc8793085a3152390cd2b0d8f136c347c39d065519be6958147195e04dc27590e9018a0ebc3e245879a56150405580ad008e011402480990b0e1b7c03f805900ae01546368c37185a327a2c3cd2b212a161c608814718a216e4261813d0b0a085c26c8cc48b0f425483384c1063610b460a808518a510b6260830300b213ac03f90e90dba449c86887a9066610b43478691170e049c363433b9a560454642805909d60cec03f86df224e419c84a87a90cde1b9c0598d170a2e16e42c346e787020e7464490c9190119be69581a103721e4c626433b822a1eda000c38302260cec098866f00021f5c66f84e70b861b9c8c287a9224e01fc02880550e411b9e6958113022a32bc1858049004e1b9c02891fa8faf0264695811500b213ac874807f0dbe1b748939067212a43443d4833317362e345cf842d19821f5c1ce8793034202ca216c47109d613048e9842d06312e7e5c6847109d6026402480471982317426091e323a610b61ba842c973734ac2e183ad230a47f44fa8049008e051a4fac9eb022a02cc0dc8ee293d70e746594001826234ac0898115000200a40018031005e00b43eb85c30dce4b643e2806d004e0c2c0a38c1103724b2c66284bf226232ca373c447087e10dc221811518aa1b9c65747d7822a33043738c5c8f8b04545f586e717c519be19d83831a5604546428c9309d619bc4f587b780521eda337cc85026201b45cf8113022a00a401880270616320219dc3831a560454337805709da0cec6428c930f8a2f9c2ce89f521d21ede018802f19023134373c39d037202ca2cec057001600a45fd433b8cde0e0c19d8cdf088e10fc21b844319f2414c062909a867713b402b8d2b022a072c2e1912f0f961d743898715092613040d087b7224e167403f802901660e7419d8cb28cdf0e0c03c8d2b18ce31b463b80590b8647f462584dd0372011c0c681530462)))) (q (q (q (ReplayFast.packedGroup 6 0x17a2023c0470372054a1c1c39307321122128c4d91a6d093e1288289049d0cee02b9138866703ec4ba42a38a8214142d641fb89d2199428c41d9842e04f20e7c06322610576005908e82731e5c84740b9815e1602000c0b90001037626d90e08173020463440b180c61672042c4f900c616d4881815c80a303240c2400180022e9a001c03d099e4332000c00300a22e5c695800300a20d040008079039e1d6489f8005019601ac09c834b115501b61d98cd280a301e40288bc5000901460628d2b061a02145d58001054e0a740f380dd00060d0400091e7061a02145d58c9925ca0a7415381e700060d04695875905464b843dc92df021209bc682835117d630cc66483b10496292a001c0031932021400080b10172334c0fd817518a600bc1998cdf0b8a01440ec8cae80a304c46958113022a0c2c1ce80270166014403681a100fe2fbc37081cd23fd0cce05c80031a56000405881fb02ea314c2808131010a13442a085d303b232bc185839d09720e0c2c041d98e4207620fdc003017200045c980b9000631b402b8c99016234ac0008c53005e01fc36e85b5225e337c2a085d309f60314153829d219502e605880c5061a02145d580b900ae014c5f240b9853a0c340428bab054e079c64c8115022607ec013812f192202c40008d2b22b613fc87880b883f702c40008d2b22b60c340428bab19320a9c14e811500a201bc0f380dd25ca02e40dc817f01660e0464e803100fe1b7c36e90670b6a0c64248815d18f9037627f91548173037405c8cb3171600c437140dd822a3174660802f174a01fc0d086df0166419c8f240b9822a171405c81a101660e0406e912f0e261c543b89127079a01fc1d8803117d503766258c6b005e477c8f140b98eba312c5d28c6a816301e40028bc5010a32640018005017202c40288019003634ac00084d100f22f04015807f0dba16d4065806d18da44bc66f85410ba613ec19940b980a2006c6698bab00de02e465040b18702001403c81fb178a00140288003193200046958bc1016200ac03f86dd0dc216d43b880dc83f7433c001800106b233a206ec05119be171489783cd18da01b4462400380020374015800317ee05fc5de40039a56000404280dd005e00c40018c9909a207ec7718c5106160e7406287c520a60ebc3768c4b18ba04c428085410ba60cce2d683330b0107ee6958001010a03740188c99022a06e40ba80b3073a27ac6359053018a2faa06ec44301ba01641968c99010a00040fd8175018a01fc36e90d120be0cec43888c522da33e219dc05900fe1b7c8338d2b022a43a433784f1034202cc1c0839d23c633020fdc0c503f60cb48748871118a0cec637444381ba34ac00084d10a82174c2218581015e160a221c00109f634ac2e9854101ba016404284d1054e0a7408a8383088601fc36f90670b6203140f390f909ea02cc0ba838125c6478c18c8be31dc6124421644f59a5603740d081b906160004631805900fe1b7c84a832d1a5643345d2849119661ca48744443803644021c1c4fb0ba6150425a84b709e90cce2a08295086e43ca06ec0051a56000406e833300da13ec2a085d300b201fc36e85b50b62071490a8c7c866713ec2a085d3054e0a7486584fb0ba61504863800481bb016464c800101ba0ccc24884f1179e484c3d64333888e10fc21b844321d20ccc84d83af19f10cce1d683b317e5037602c807f0dba16d4002806d01ba0ccc1d68a5c8667016403f86dd21a2001403681fb066601ac2da8c770e5e30fa0fdc4f109f231da06ec0dd21d213c463b40b18032006c26885410ba613ec25c853b0b5a10fc14e86390d81021664c8029000202141c180b103f6197c0bc8c9f19522fa42788edc8cdf1b7c36e909521a20cc424884f1219a317232fc00b0b0f031400240b180020e0c280800b000a34ac26885410ba602c21c1c383010a002c0028d2b000213442c3800b000a01246358c6d068e00a463b883f09e23b745f24383810a002c0028d2b000213440fd83830b0f15042e984fb0163161c058459d89f21f1a2c3c5410022004c27ac295086e43cc2d6438382aa00a4005883f06762fbc5f991c517f90cee02b815500fe1b742da90d1225e2e2c8cd8cde83f7002c0028049039f073c1a3835119a5073e657834b1965021600580050002073c8a284ff008a0124005808500921ee402b8047005234ac03f86df0dba419c2da912f03f60c6462b8d0d07022e940d0916e83f7011c6958491099e057462e81c50022004c2688295086e15042e985af21e602c62c080b10b0502160428c10839f00040e781fb02f2328a0fdc00b2289073e000800b000a011496b4085a5e632da000c0791a560e0c00083410eb22f3400083831a560d043ac8cbb06a233ca000c3830002323c0e78cbb00620214639833b19b607ec27c805700fe167458186dc83f700040428c7300ae0e0c0e78cbb006201e469581fb00fe316436f84dd0372054c833818d045e08c460e87191a390cee000808518e6015c1c18c8f039e32ec0188d2b022a0cec005806f03f62fe403f8c590dbe1b740dc90670b6a02cc89e8381233d0cee18680010706044c08a833b18b204bc023802686770e0c042800118e6015c0e78cbb006201fc36f909520ce133c0fd831b027a01140728c1c810b00041c1833b061a2eac0428ca500aa) (ReplayFast.packedGroup 6 0xffa10ac27b0e5106be38d872d042a06ba221c2cf088544e616792dca2630b3c156511b84f6099a885c145037d31362968c4ca20706ec2a084dd0b0129c615d8a711ac9440604a837ea1ff17ec5b150f78a9606fa879c2bb01c2347668e8a5ca1e30b9482150e985b22d32867c20d04cd432e0b182e72099336e16c8cdaa18f0f742f750b587ba035a850cdab1cf6043475c509b8d2e083c1564cc188e633020e8c1ff03a134266b290450e312d366428a5c94ef04bc098818694c309e418047b794c21edc53b4a7181ce3422530cb4d14e2163c5304b4d8b222d32849c7e521071be452e41d18d1a18ac0e8507d85b20bd282fc5730d4940962329024a0af14dc2ef4ecd830e3b340c650538bca1962827c2e320870a0c18050258af2182c352501b88ca1aac35485670af246f2807c2e104ee0c025bcc0e70bf608725a8c4ff09711ede5a88b788dfb0a4413441b183621bf43db4f6d8a72063265bc2e10c86403a655ccab0df5077e0ef8cb69d9b010495a47359d9a374237ac6f50e6933f626c8cfc9ed7082c1564edd8b663dea76ac4d7037d3b3638087df206d374622f8a5c9adf406c76a8217202d359615d845901ce046a69dc45f01ce413a699c747186534be161845f0df2404c24890430d3d349617a85f1193d347e16e92549a3b1bec39982189a37124404c83a29a2f064439c4d0d85c60c02684d0570439315e22f86038fba1b5c52e45ff88be0b0c62b8490892b180c24a85fe9a030b6492a4ba18b522e82679c537031d1e063808780916f0d0445b4cef8be24922672c0fb1395337e285865c99b7303435b4cd3826604c40f446c588f61b12664cf171d9a06b46e84cc589ba160a660c6350d712f2634b8bc899770b349444cb7812647e2659c3db089132be15982f699571bcc0874ca98be2036495b48cd919a233c0134ca585d24a5a651c073020d09260c3818f00ce421a0cfc19f0559056616f871f0491055e0ac81572509074616d87e10e6e074439c4ca18a661a2264fd019202d327622c80e307d5325e0718c4299270b6c16f8ad299230b941804c8f8a6a177a62bc70118ad322616f89da990b40cc17a4c81a43e044263dc45918f531f622c82b518f7038c08d4c798542089c0de4c77a46e0c0262ac69305962ee40de843704621ab2612c2db18490886165822118a931d607192b698e70cac9008049037531c625584b10b5931be009802501d5184616586110af61a9a636c5750bad31ae161901a98cf14040c74c6187b218ec303890298bf0b749484c5d868a365a5fec2c317f931666be8e51021a3a6a600c2c308be300238ec71d0921315e3ef86a098ab06cc1564c538fc21c9a628c6130479313629184b898970a840dd4c438586406c380927c987f0b7c9294b4d8b362d325a8c59316a1089611282ac987b1f7436b872e9877063c0c38067221530de03391c08c1f0bac307445b88b60e2434f4c3385aa0bd2618c19903791c263848600985f081c066823a985b49544da455f8aea19ba2aed195022d124e2af84930ab93096315929483a307443594bd3828206fa307c5ab0b522f4a0a4c60f02920902611c577037d307e2b986aa983b11d491d4c1b80be306a607c16304cd30365ce87ea981714d42eb4c09826a2f5a603c38d1ea1300634f904509212ff680986f908be124434f80990a96472a5fdc42f24d92fe614c823a85171a640cc82ac849309240eb41d1851607441264bf7a0261a7a5f9c113040e40725f7c45f0586046c38ed045202d1bf638e86fc97d717c43334be98a8206f25f3c49d22cd2f9607d810e97c703ec74f4be185420a4c11e4903841217ba42bc85510ae12e2480c901120612e25ebc207004d2f4e165901d207a082425c4b9f8ca62e7a5e7cbbd0016010c83f8370833f0de41bd819e979b40cc17c4bcb828206225e4c20905592f16104824297831ec43834bb985962ee22f5c5eb09712ef61b9836b00d241fa5ddc1950596000481281ba977306f45d9c22105592eae30087c10e7d2e862d584b8973f193425c4b9d8db20bd25cdc5512535191e0a4818e8c7b18f432384b8972f05040c74b95832a06f22d2c5a10b4a12e23edc2c30fb51db61a1876c82c3018c0b047cf8d1a1f3a0e7c349039d2e4e2768b94971b0afc9684b8b869244c25c4c4eb23a50ea61a783a8970f0b7c93941fb897e07ea0ecc4cd03b121de017887696070eec9634a5d857648e24fac2cb249d1a4602d913c840704b4101453f8d2214fa366c12d0d9927ae15f87b68e4f0b74393466f859a19ba248c2c3092122de01e91e29157018c90a471988ae49ea01dc03b0e3121a62829204907f01349044109861a04223f1cf6d0cca3daa023c4dd008d1f5e1868baa8fa30b2495447c786ce46823e2c0750fc51efe027911a8f73113c1e484848f6f117496a47b388ba0bd481992d48f5b114c15d848320ca4b323d5d0970eb206ea3a9c2c308be1be4809811b249a405a397c45701c60b0c08d472982c6445a393c47324591c8623c82e90d811c4e230848e8ddb11bc241416782ce169482646e788d61f42124c7e10d66092439c46e383ea1f52363c483216a1ad2347c2e71add19be30686a68cbf0a8414885e9828206f22cec1e903da023492344f5856e48d2248c45f0239110e2bf86aa87df0bac2d386be879b0fbc39d43998c7e)) (q (ReplayFast.packedGroup 6 0x14642dc86630a7e07ec2fa803106060cec0fa81c700ae44bc276918f02524b4436f912720ce439c1bb914e8beb1a5c34a8ccb0f7a330a29fc6950b6634c21bbc6930d2a17ec2fb85f50f060ddc29f87e5184a2bf413e8aaa976b1a5c34982312325042e0858c9a9727138c34b8693045f08c430d410b80ae4bfc2768cad02fe44bc0858cfb0b9a2e4c118822f1a62308425f802d175b145c89192d09727015c897915317fe138c18584ed231e091c34c8445055610f421a8695025e2ed469a90df19c22f0c4f48bd1008e349c5c987a321a243f407d8c4100d62eb25e1c6dd224e43443d490fd0a360fb4331865a976b015c897915317fe4bbc34b86930c3e42bc2878c4100de2eb45e889e9224e1ea40fd851b1a62198c2704bad80ae011c0468d2721462e4c06687a91842449c8c0410ba5fe454c977833b038a13b402b918f195a1a5c34985031786305c4f48c0302161d840fd8afb176a011c5e38bad17a92ed634b869319ee34a45d6c5cd2422138257dc4e30d321a4c11881411a522f541ce858882174bfc65684ed00ae463c8a992ef0a062f0c19d81c5182e300c85789e9048e1a543d190d121fa0fb431686350b66042c140814104fa29040f88afa821732b40bf8bb50216309c5d64bb5976a309e02385de9807015c4f482471806340c5ec85cd00fe00b4613822f008e3ff45c987a321a243f41f680fb25f6311260bc4ed0d2e1a4c34a86dd224e43443d490fd0b6616e428d85170cc618b425f8c171a792f0e97785030a0a454c34b869317e2339c66a90af0b9a30e45e191270f5207ec28d8ce30cc6305e11884e0978701ac02b89e900fe2f0c016808d242e305a3b0c5c917251b963b086e525a14c0601892d0a5ff32b40bf8d22a5fb16fc3ae52fb80d6429297cc6970d2a195c32c83ed048e43ba45ec6291a89224e45e862b112543be87790fc96a31a6434b830d16a14bde27f818ca5eb01cc20183570671358e2018d62992b1a6434a85050b6d321e2e08c870a0a3252979c17d19594bc628185b6a5df1a6434b812f0616138c25c52ed838a16da975cd27230a32fa058c1cb0161331e26084bf198d2e661c284c717320f4a3a6c4f90d221d3400152e985921aa2973c1a921994b9613f8d0c99af0f242a88cd6a5c716f429e81ad0ab54b860718cab18f54b7e2c887cea5bb15dc2ed52db8582154c66b460f8d2a183a944c2cd08c64a2296cc0e318d6436683286e6899b133c86c413f8072133409f52d79b5e3eec1a58fd2a5ab3eec7ce83431fa533760218cdca5a3015c03f50fd89f243f27b2cee31eca085c72b52cd8df231aa606cc0d24fd2c9e5188559164d4b2e21c848ea1b3436418e4c77858e31da963c0af037d19ce33886731edd4ae695c8118a42b0b1490a8300a2671184899848ea56f0b243535141889a11ac8a092b6a4cf07dc6574b9d973a1e523c7c2b703ee154c9338cae8ba3174436ac6d50f1d4aa61648c1ea5370bac35f529789fe0cda8f0c56723c14a5615882f4a52311ac24152878e3217f4943528585be1b1a424c05d1091283e15a8a0ea2db0b3c8b64c1d85be30720ecc03903b1431e15d92cc841f083c863486980e621a293ec2a70002152c14a81c099a700bc771415f80c6057a2ceccd30b391d0616e8740a16314948584cd788a2335a523c2dd148d492615a9248a137044c84d527b93ca325c4e4521988de48642415237880648da936d26d0165293e16c82d705aa293a6c7cd8f069e36b2939c2c10d3949b600e80eaa4b70afc08e524f85a60ab2134c28f04d1283e15f8a0e97ef0adc5fb524d802a002c0595249990a0472923c46f08d6274a921cf211aee0d1c796523b8df21cba91cd045251d40463a984910542404291bc073067948b628684b8a43f0b3435647e9a4861fa290cd25b0f11485614c828f0479034606880eaa3f304bc8fc5213a4020dba907c2d90f9d283e1618a0ea41341e40c6520586a63e2a3d9c2bf0f6547fe3a9878aa3f70ad408e51f9826606f28fad1ed074547ce2a580009bdf06a40d38deea3df425c19186cb09be090263cc2cb18f147ae16692c30d591b1e23786c6873f11941cf51e989424bc28f2c56d0ae60caa8eac12f23a9478e4f5891ca3bf02b401351d9894a12cc2c44c5b893a316a603cc071ec147560988184a3a71be44f551c79f523f2c1a68da0a38b136c1914bb385d21934867422b84562eca8d9c695040a46ca8e1c33d09520f7a8e0c451089e26b25ebd03d17ae0ab28dfd01905f146f6254849d0c253146097813518a140c615b903098a312dc2528c509d3313d415b90349c9b404c9474d799d3235e40868e4ca35b1d0c24351a1896a12ac32e519f93d640cc6575167896a128c30c50f7851e1b020d8c0a30aaa06c2457c2c30df2404c24888af013243da538c5fb14e143fe22e8a5c99cb33944b844e189c21852554d16721fe2aa28b3c5f922cd084613b827d0421466e13d816303861a3a8c9c4e10c3545f626e815282930a040a4517b8b8e3d028bcc47b0d8517ae81485eb089145ce09a80230032040c137516d8af6182c3534cc185ba33028b3c5f71539457e1648a6185c229828adc1d51de94556158821c967f1c6459f51458c7645128a5c63b0c8a4a028a2c6450ac5437e28490dea27b039495b513b83260ae4396471b893a137412443ff8952) (ReplayFast.packedGroup 6 0xc444f4869308c632549448ca70ec2112423b812110124af4064906f1076203c40e87fb100a1154658c2bb21d1329e21f848e992b321c25584a3061a0c2c57e853a991b118c645c479091d27a641a890113d1321e186830b06d6320e480880898bb3174469855910b531762a88553109531167998ecf035a374a620c2e321c530f626492e69873118c61ac477091d309e0d480028e9b06a43a64c25868a3c8a610d1ad0fb9305e1628c90899b00f42664c138946004c5e190f1058a054a5ffc30f06162ffc08d4c0381c60c3c1858c7b17ff046415f809920ee218a5f6c461259102ee3ac80bb0f971f2c186830f0622240457f848b091a0d0c6748ced08912406186830b25a91f2e186830b25aa0956185848b091a3344666902881771d6418680bb04aa0d443e583431b3e0d3c1a1830d120206047e0490186862fb4480830d1e6d2fb61868ee09203031c064834f06860c3401e84cf1202060c70d8de70116069c05291d092030c347ae4255817609543ac890101922fb45f8c3471b552fb61868fb4920b0d4c62e49018eb2009400d8013061600844758315119a0e8c441c54b120909563ac830d0616121c3c586f9202624046358491202e284c01980990996152c1d182550eae1b3c09d8ee31ba2220c0a0884b03563cb4921834503023cea05dc30b1f2e0c341858f890eb20c2c1a583491b2a3e8c064817b018e378c77e8f2b1c2a13e41d780ba97b30d0c6cf4bd586a20d2c7c447bd8f7a31aa5e8c205059649da5e3d23913d52f0e16390f0825b1e2c243412b825604b43964bb591f2121a5d6c2c525c92e4e0fa90a89713038c73947598f4627a447580e30eb2009400980eb1cf527a63ac89e915ff122c2468d051a0e40a24f4c7591fa5241661e8a1291fb0b1442bc20504e21d4a3d1c759090e215c3d1830b0f161be48098491142602642a583a290af215c47e878b12031be48098491071a284a47ec759090d1e8e3ac848710ae1e2c3d188ca91f348ec3c548578eb2215a470c30d0616329a42bc30b1f2d1d6640482c308be2bfc3ac885711c2105c20c88f9120223aa470c81d15fe215c47082c308be325c47e890187ae31ec07188e78df61ddc1f248e188262e4a42bcaff08be215c1c083bb15f61e2c470841713d2325c46e485795fe117c42b878b1202238420b88e690af0c2c37c84910132404c5c48a128eb31f2c42b875911d6117c480878b2026284c18586f9092202642a583a311952406241846d11b91d663ac88ca90af1f2c4048aff0586117c25884ab09460c3425a830b0f461e2c5d688e7082e23844678c7b0e021f7c509854b0746472442b8553120214cc064836e91cf2eb422f8c97120a120c23688e691c323842414bad95fe10643ac8c9711a92e4e4828c9711d51d6623087589713152c1d1872f11952bfe186830b15fb02241b648e188da11ac4704afb8586116e37c901308b61242555caab118e0f244724aab87760f0c46949e991aa0eec47347cb870e0e1460047bda08a284a3d1c6f9202631ac1f090168f0717c406c8bee8edb12343b0c69508f240a23acc30f06164b241d0854b0e2b026460046918cf2185212ac3e10639094e12a82528ab71274253858489331a4424c855a8dd7016401786ea8beb130c28b45ad8582154c228869e800f0e1c003453f83564bf228dc3c907862bfa18dc03d0635146623192e889db0b0c81a8a1289c30ebc1d68bfe86770cec18c443d89da17345d6437787622fc219dc75125a10aae34c86930ba6160202ec05d075e1db2118c6970d2a142c12c8658845f348c3328d40838f1a6434b830d245901ae0358171195901ae0358c7e82171a5c34a8675021501ae979806b1751042e28484010cad01ae6568bb525fe01ac2da87a302160d340e38c9b0ec21c54893805713d213b434c8693198e145c2dc822f03f62f541188d28845f4bfc03585b50f46042c1a684ed0a2e16e488e866300ae32b40e38c9b0f961d8438a912713d21d7c87e83ed0d2a08bc155865b0a0609cc975804717a10aae34c86931ffa2f64118c1b9198908be34c86950b5a4be469a41c7993632b497f806b0e2a449c2da87a302160d345c9875f21fa0fb402b89e90ec24bfc0e3822f0cc64bfc656869504e62bec32d84bf0cca2e24681422f845e2e2425f8bd5008e34a2117ccf7008e2f1a0e3d2ff223a146c25f85cd19fd042e03585b50f464bfc2768cad0d2e1a4c08581c709c608bc97784e3061604bc15584bf1a21071e64684ed0d2a32e41a9912d230a1d842dc8d0f19b20a8c685410b80d616d43d18715224e4bfc2768cad025e042c118830b09c64bbc1558057097a12fc0e38ce31a520d544f483570eb22f52155c2ab06aa145c2e68c8685571a6422282ab087a10d46458cd519fe437c2828d0319f619942e18514846332b4085806b0b6a1e8c38a912725fe331c118835506a632d2118c4ed0a2e4c0464185cd196901ae02b92ff00d60d041aa834d1916454c8978cfb19aa469c5fa41c7897e33fa085c6970d2608c433d84e080d732b45da8cad25fe042c64d81c70f52449c980805725fe042c64d87a9224e1e8c868912f22a613b48c78247067607146618bed06ee42bc61a806b192a32c487e83ed214a01fc0168c1286ef330c34c869525e2332a0e3ccc700ae44bc276918f048e0cec0e287610a2e))) (q (q (ReplayFast.packedGroup 6 0xc043ff82710ff522c647288c7078a22c2472c3bb077e22b21cfc39f19cd23567cb8bf11f6922fe7af8f51068a3d6a451c30d06160f14445cf3b1e420d14796488781c623da1e6c03b113e20ea1dac3cd0769218e907880490bf0b1444347a3835237323acc2dd0f9d160e46790c6874f0a0c13e9166873f00ec64a839f0076227c2c6891508de114c3e78485050e1e2c37c88f3023504fe6ca813f1b3d0e7e3ac803b861e0c2c01d8583104e0e9c42f8465073e0e842bf80991a061e8a42fc583104e00ec427c0bb19891e8e22984830f161be408e82bf10b60f0c427458398e20e9c2308bed23e61d821d3c03b105620541de880e84231874360403b80760844638890100260c3c18580210b061e8c1d391a901651e8e231888b052a41a22c1c03b0422209c3f989e9061e0c2c1cf84870f161be44f5880e8077084425884a30b06152c638803b104e0004445403b807646d209fc3451b6500ee6388695120204844138b89007604fc2a5841d08f60004814413f807604841088827259204fa01dcc710242209c5c48901094612d421787a30c2600ea3d1cc710242209c5c482110daa0b9421786c10c3e114c23292b70be2340c240878b0f1a1be4369866710be27ac46a46d58962128c6ff8584874f1a5423c848d0962128c2c1830f061640a41d38d2b0b9f317448688630aaa23621dbc121104d04fe25884a30b0a4a8409f4085810a1c0c6134211a0ba048c45182c7032a31c4175905d104e0edc2c684b109460c3418582110f460dbc2e780af018a079c0bc81751d9e16045ca45cf8a220b1c0e0854b090e1b542e747a3818e0b1c0ca87a284230b1c0ca82eb104e2e2425584a30a76084448280c70f47032483b81e684231a5401284b50f463b3c68282110559228e25884ab0b611e8e3d188be807700ec7f2488b88c61d821dbcc7120ba209c2c684b1095616c4472846d032a0bac22980bb090224343c4878b0eae0b3c83986f90ec6234c1ba83b7016a079c83b8099023a2c0c15a82bb0a96228c4458c551d9d41de06581730375417657f8900a08711e434a801b000a410a2e8c5d1090d411603581bca087123481450359f2e3ed41a28fdca067036404c81189f570afc0d5811c83630afc0d84f2381c63a0248ac0bb12292bf6237883a92030c341858afd12013b3e164830092030c444138901117222c41e18fd29c370a1c63d4b8d8aaa2e326ffc4650b05379e15b8b9a9ba70ad46194dc58df2431a6d1c2b525c12e268da82e505062e241804d3d858a22a2482c30d061624146d18345069a3632482c30d06163dfc4828faa9a6b0bbc0914d3198f6038c6404ccb8682332a484c2eb121134a68e9878a9a4f0eec242489f913e344617791b498df419463d48e9817623a23fdcd0319ee1fea609c2c92085227e40282e5113e4acc012801b02061bf46094b89859227a244fc89f1a2231bc5c4881c9a2311f447084229a1f0b1413f8c90982712ac29a8c13050617742d382489a170b9485e86bf08f64682681c46d102933de2408835a0ca431a37ec2e904f2190c37e8a608eb320541df8c950eb220d2454c27f0601227e6738cf7113e0efc64a8759115133fe07d92e099ef4aa44f44ce799ce203a674c1ff21e5305e1388c1699cf0eec40a4bf997f20c02671c2cf0aea1a9a64ac465192933666b2877907cd332e2118900997302241b74391877a0e425ffc575254124262d381ec91d715d45ca47db832607cc3ed48cb84fa305a459c2eb2099221e138915c88cf0b142334853859a08fa3e1c5f720611d5e187830b0afe02bc82e465f8cbe27d2367d033023512567cb838d1be9119e1028271047d0c6e15b8c32827f02ec46c84b10946004c18580210166162443180a313d6378c6ff86f9070a04b201dc31b08ce1a6c23184650076108c331875710a6068448483e111d622cc46580e1078a221c24a87c30d9e04fa484c30b198e332c07188b3078a3e5a429c46508c6038c47588b31196214c1e288e393d6233e83284868eaf0c6c2328025002603ac186830b004239c473487570166371465c88b5915a028c4234757861639a41868e710636119423182cf0d4e15d473d8343116a22b41e488b880770c6c233846508c6009400980eb089600ec3ab82cf0d4e15d473d830b1cd20c34738846508c6233c1c38dc5018a242470183af11c5233e55588ce8eaf39ec1858e69002600840598dc5070e233c42582bf02361be43c5848308da231a01dc31b08c6332c2328cc706820c2c5ff84871f2e1e2c1f0803b0df21d5c86389eb0d9e221c429813f827e05047714ccb81c623aa5ffc3bb17fd331e07188ca97ff038c46e4909802600840598575155639ea233c025002603ac18d830b08ce39a4479c0bb01c623ca233c025002603ac22580bb11e60f842468467121239ec5ff8cc5921a0f0c4744bff81762ffc37c878b090611b44744cc385be486265cc3431cf50c6e012801306160c6c8148295199a1aa40758c2907c232d605d88f286370c2c668802500260c6c1f080eb18550c6e1858cd1099632d465c830b19a201ac632803d06361d5c367813c99730c34676830b19a20d0c6834cb580d6319401280130426085c0778c2a990f038c95c431199060c4429b8c86994f41a435282cd0c313256187830b256127a605d88348623240400d830f0616) (ReplayFast.packedGroup 6 0x17d41098d2d0b7233f20afc6930d2a2c5c3158ab682171a5c34984d90c25033602a8ced1936004c1a684eb00d6319426185110d2e019488e85f5045e170c2e48d3904a234b2032c34d00d6319402c802f22fd001e6a28cad021605dc02a8ced18fe32b464d81c700ca33440038d0680cb01940358c65098614448958d41045e07ec0af87a5019a42540ec8c2a838f01540a58cec8217351402a8ced1892042c63f879d02970d24683410b82ee32b202accad1a2a01540858d23216e44fc6248c2b030604345d4410b80aa34540858d45195a01ac6328511098613a40e3814b1856076484a87a51a0e0d545d4912b045e14542e68c9a829701ac63280551a2a20fc24e84db0d9634b41c081d317ba00d40d6813b048a1c1c60286e90295074e0e38d0706aa03245d441c780d6319426180551a2a042c6a28cad088a10d41558c49038e0764615883f09b61b2c1d280c9175203b401781d2838f1c0c84a85b50f4a42bc0fd8c7f1a8204c426f81c683b301ac63280390d2e1a4c09e81d90426350433d91188557345402a810b1a8a32b40358c65246e100c24e9191107e350461581fb2132076202ac6ed17521d2c0358c6519a2133c01e8d1519361d8469190b71892015403f8ba50dbe06a48338d2d06320e0468a8cad0cfa13fc34c869309a214ec0bc82ab0b1216e463f8d3903421d723b0c6ed1752341c64d874b00d6319466884cf007a34540858d4509d210f42e6912d18fe1ea43e29127080601fc02a8c488ddb1d2c6688d071936001e0358c65000e1bb23a5ccd10e96348c1a78d068e9733443a58ba906a2341a3a5c1831959042e656810b1a291bb60648bdc8233038c08c46c585ca1b122c3c2a1052608ea28dced71dc512c600980a923bd128e00984dd1a6d0ece007911e8623004c5d98ba0861f0e041e283bb0a362c2a186c30d061e37b41c28dde861f0e241c68f8a861b3f346fc83871f350c2e314927e84ab1ddc3b240bb88a601b6376805d8e961d5a01dd1af0f1500de5ce8482804b0ecc7f14013802600da010c2df0037166c90c40138ec200ec25884a3061e0c2c188848d0916004c814869311d2006c06285db04aa0e842c4401b807602ea009c025002603ac3b085b9061a006c18580210b0e01b447488dd01c632549228bdf182a304460c80b300ba2eba3b0c03b0fee00dc188848d0916287c3b04037806e048a3fbc02500261fdc188848d091603ac3fd80e310391fee6158c2920511fde3fb803710091fde41384530fee243c47682b50ff51fde4138453101e11bc16c84830f121e2c3f086f924aa1fda407c453110e400c37c8afd21ad202623c86bc8ff731bc37647f798fa23723abc2b520f9173e17486c2879b05fc0df403793d220844238121104e0f3457e84850f1241cc3f085cf006e00ec3ab883b101e2e1c3fb9109016a202440a43cd908e2084090882717120f3442f87fa8b9f173c41548478242114c41348218b9e00dc090882715561d5c42748098b1e492a3ffc27121551fce2378b868fd30b7c96f47cb85ca3b3a3b6ce0f22b63d2a36ac2e320991b4629a85dc8bab1fa491445cf93d200dc01d85750bb51386141928a896b14cc34343cd8076342a1d3c2e50d7d00de3f980370242209c187830b079a0e841d183a7089611942a5889f15fa32d4241878b0df2404c5098c02895714cc2ee43cd8242209c04c8d0308a60afc95d811c874f0c3c18583a10daa0e8a1cfc2bf18f500de0908827073e22c418583a7079a3e3c1868fad006e0e7c01d84ab096a13840c1828304ee36946858659068e230c4498ffc89c30e9c7b083cd824212c42518585006e14d41cf8ccb0026008405988b51be900de25884a3006e13842c24037874e0e7c01d830d06163eb47ef8f8f1faa0d1427080371e790e9e2e783cd0a9600ec1d385c922190e9e2e7839f0076152c2ea86d1120a0f34090882705de0c3418588d311460e9c7718173222623b418a8f911efe3bec03181cb22c9173e2a5803b0bb6152c1cf84ab0946173c29d92b70cee320a1e6c39f09c200ec7eb830b1f1a0f3479d46d1908e22b42aa88b8879b16fc46988b9062a23b21cfc30d06160e7c65c43a78352172442d439f879a23841d3830b061a0db40c08ee30962128c2c2839e892b06b40d38f3c873f004c18580211fc202cc24a839f1be90e9e1b484b1094623842c283cd074e173c7f043a78962128c2c2801b00420b2495b83a70da20c0417180c08da3004c01080b30195138601d85dc879b04846738826876f1b4434f439f835a212a1bbc2a9208902ee05d84e119f60ecc5fa40bb80760c34670837719a901b601d830d118a21c40368cf8807700ec05d8c9513d102ee05d839f076d02ee05d876d08be0f3446c476d88ba02ee402839f104e0c4405d8afe84ab0c4424680c50ed902ee05d82548edb006c0029029052e0aa403581ba879b0e7c41383110916123401d801b002600843499245205202cc0024255873e209c188858d0f960954404841310760b641e687e50df21f3c1c38cc720010f3635b8473104102ee3ff803b073e209c92283cd0176218c188838500021db205dc0bb11b1218e188830b199a1db23ffc39f104e004c01080b320860c423e7c2d924910f361cf882715fe0c421cfc9e9073e0f342c6845310c60b24229839f079a16343e782d305ba)) (q (ReplayFast.packedGroup 6 0x3aa078c4a50d21039e044853a81630bfc17e82ff05c61fd43f880e705c21ff4011801905ca20dc080874103e620a425684b714ee02c429a8659105a03c43158e108e830b843fe82e502620bf477884ad14ee3a5478c824b1e3619ac82940b1896612dc53b80c7016103c6011801101d2129409884b7025e007c0e48e3f1df2216c30a92a901663b2c0d38dce81cf039c07888308dff16343b681cd0396382a078c0f10d160bfc17182e105ca0b4c3f887f9106e1ff43fa846f03fe1bfc35b913b0fc91bfe2cd881081e31d0419e882281cf17c4008801f05fe0a3c35484650166008c07882e305c20b9416987f10dfe224444e887b11b623d415c81ff0326489c05180e70dee2ec439c46ff8ff21a3415c880b10321ff43fa922703fe064c37f47418fe2223417f882d0be2146417182e105ca0b4c14788230d52112c3d1846f0e8221f431586c68e830ae42fd88730e82225a3d1c8910bf623d23a0c1930e810bfe17f87a31082129425b86930c2a22346a0484185060bfc14b83008f470bfc14b88a905fe0a5c349827d18a108f611e878304751a4625b861285ff00440998019026a007c17f82c9055a0004002854b0d5602ca17fc7a30d2204cc00c813505fe223a3d1c691117a1e8c433885910c2117c1628841025e218c42e833d10aa228c3c582fb1099218e16284a5096e198c43186151ef9219e53b82c5094a12dc29a861510ce3df245ec133003204d4447cc6905591e8e34888c3019204bc44787a31bae223e09781ad03563b42348c8bd118612940988133096e04d409782ad06020a0c0c4827d0d2204bc64c8c631a7e06a4433488d910a244444785fb11e1221646288850bee2232461c001118640f2463ced31e2e069c6ee48c58bf217f447748c3917a0b1403c87f90242230c483845301c2320452e48c38ff2230622f86038c06284a45ec131025e0bfc0c248bb826604d416391f923e60ab245cc57f059e47e245ac0190046040a458c8af1a65228e80986f9057a35ba450c2d9106d221e16a8892900f221c38c433d867a038c19e861b81c2221219ec1210c360cf444288a1057620c44028c6b106e1be43af874718661ff230dc023002203a43fc833d0c3617f4418461b894a12dc19e861b1d110cf64518415083220644038019095a0cf425280110652008c07788b100f2038c45648b18ff20aec69848ad915a22c473583511cbd22c61a3834b1cc122b66ac8d570686356a451c023002203a43fc80e108c630d400c8023103e040c72c8e3701f609ec3fe489f90e21fe40708023002221c40748e5c91270aec5a648878fbe1b6494a48718022008c09a812f01d608ea433c85d10c721042fc886090b70384420454988f24aba219c56108661b0c217843b20d20a4c2a44433851e0a6c83484330a91213e328880e877b0ef4925484b89fe461a423c163215507b60f6843503cd20ee0e3875b09f60daa415c2e3058a0c02413c1f1233d06760ce91e08fab07c43ea482181e61b0240ec6510c96071a39dc2d90d63494c803875687571a341d583ad0e761f9435842f3856e0bca251c1952102079c81d84a303751b3e15a86cf0ead205606c92cc901f11ec35e480585b21fee158845f16991fde16686a88fd711e423186c101e61b0a3c9c2b5190a31ea3b2c45901ce336202bc02f00ae2edc8c741b3836606dc156433b80620d4419d4761859e44e48b690690ad2071a079c50320d21504079475f8c861c823aec06f06711d6e2a08505038d1d2e20c85330cfd1c3e22684828e0f120c23689bc8ddb0adc91a901906351ba632e91b30cad1b96024814706561b7e26f86ac8123150c048837e8027004c80a463d802647aa312c0131811188e0098bd68c1f004c8a245f58026452a2e1c013203516960098ba08b3b004c307456380262e7a25cc0132505126e009859c8733004c1cc4435802634da128c01304a10ede00992808633004c2d242ab802618f2154c01325890a7e00985628463004c961422f802649c20fdc01324b9076600990b083a7004c88241cf802643e2079c01301e5071e00984b8804f004c013415f858a2fe20aac069232d052e228846f076d049e22b92868217010c19240cd8fd61b6461940b1802647546264085933a2544684899280cb39343a3405588be4922003c05519da01940038d23195a060c5d4834b1a0d01960038d23195a03340098cad00aa33b40038d2300ca049c34c86970d2a02c469c84fb1936021425c810b1181049e33e8d1482170fb434b86950cae22f445d408589f601ac632869909aa13442968cd1010a34b2058c0130b1a05540038d2300aa33b434c82a90d2e0a7c34a8c9b03d2072c058886714b6163c6268a56819b05e463f4065800e348c02a8ced195a01ac6328179030631fc5d490fd005e1b92003cd1500aa33b40a58cad000e19d41188c7f00d63194261805519da4be42818d39039e341a003c05519da001c5d4834d00d631940178d4509d6130c2888305024e1a4c34a80cd18fe019488e8663045e057c123810b228643bc69687110e1e18a4311909509362c5c2a7879282bf0154676834d00d6319401784eb09861a540af81d30c5a071c87290d32199074e87786291571071e0d08511045e198c1a6806b18ca00bc27584c3060a049c349862d0c4a43943ad875f212a1e643d4813d0a9e) (ReplayFast.packedGroup 6 0x1a4412185f102664034358827d205e02642a580090bfe229a00fc8410342007a3b5c5370ed5207e45285f910fd206617b88af0e8d02c6099812f22d202c23ddc553078611443dd481181160292405c477082a1c4a400c69505d240f20a2c14517291ffe2ee85410bbd05360a686248083063402081868ffb097c12d82ac8ff3082c9514585895e161224bcc3d0352125a216c34b08591c762f8871c8feb134c26886a4820f003c005810682770e24264813b17824b8a3f8c113045e49f2251d0d9218d05ae173819503ce05ac34982cf094608bc0898f6a89470b3c34982e7032a49f485684a28fdf39640868d84892b12546ea41b380d606ca08cc45902310c2e237830a872f0b1c686437785c21ffa048c397012106be14b837682af0ae40d741298252055a0acc68d02b11c6e268871a844301ac110422b80d608aa3f6c279196d1e8e23d881d0d811bfe23d82c905ca1962335c20d0bdd196641090bc84cb0b9495940b9859e0992019c0af1845007e3f88133026a007c16391f90a960004019878f05fa02e2078c6ff1c52072478940b9858e227a019c2c723f2152c099812f037602646008830803f1fc400f812f23f20b3c099900d0065007e07887f1026604bc400866b051e0b4c0dd8099003e02e445c86590cae21aa00fc133025e06ec04c854b0aea15dc32b801e8cd7152c0008133026a1e3c33580b88f1f1a4c89840b98f1e02e2335c54b026604bc2ba8577003e19ac43c8c01013206ec3c7c2cb006519ae2ba813305ae195c04c902f0065007e099800900220064011801f11ae23346008a1301321f7436b902f0f4503c607887f1026204cc0978801058e19ac62040f18fe204cc09a812f01e21a4c16788b923f206ec405854b01321174000924f249103c615a812f001220c441188af08be1d1c3c582f51142204407882fb105119b617582ac8cd703140dd465d856a22c205cc4b3094a04cc09781bb017247e2052c035014a433232cc1f511a2195e22e92488cab164c7a5462f82621bfc43a886f0b1e21ea073c4ad094a29dc07391d485ff22ec05842658aea47e2078c131026603c2116c2cf11d5080e944833c82070ad422e811a81e30bac42a403390621fe46848818801320c40048033082a1e3a019c00901e220c40198103026204d4097865704ca080c14782670caa20da101c12f0cae080c421889d178e21cc44a4203856a0b54619862f10c1040e41881030ff900ce41881030ffa20c4078803282071fbc078c10301e2187c004833d04ea08b2081c1030ffa20c2081c0f10c3e040c0048477094a004401184b7026a04bc075861321ee090a081c8a1109903c607880091062040c101422d88ee006401181010249040e19e82b50022008c07581030be208b44308d431a8a0b4c81e4103867a04d40978243051e4acc081833c84071e3c4184125a53e123a078c0f105020cf2081c45f08ee0ad4252801100461c4c19580eb0cda040c16c86cf10c204941f08f9c824b23245e388508207236c5e3886481e312b425b80f10cb209cc3fe82ff11e2244c22c86ce81e3002417780110046195414280f101d619b4420403385960992004c103106219ac23c881f0a9220b422f868b056a12b40988125003212dc09a812f003e1cd442387ed0fea0b5c43082f5249213b42f885f30e8a1d1c37c8c6b01b200cc06d82430cda0a3c3f886c1034a06b404d907f0182197439c8ee11c0e00241238202903f207c423c45f056a211c3ef88850d39211e38082ff18d5207e099812f108e124404c902d103d211e38087df1426152c099812f201a207e41487f1102b07dc8df87848ffb221417f8bee8f1f206464b882c8cdb04d409791748cd720c40818479095a00440118135025e0cf4652866b0cda1b043fe861d01d6090c165885908be20a43c787f08ffb040c23c8ca510620cf442c82b50022008c09780eb1a4a0902336c28f067a11e46528859056a00440118135025e03ac69282428cd7040c23c833d0022008c09787fd051e0b2c360866b01d619b2335c011004604bc43991d901d619ac14082408cd719ac2ef47fd867a0a04438466d8cea19b4120463184e6211a317c5f10e8e20541204265826a04bc11e41038c5e0cf425681310032008c25b81350c62198413a8871051e040c132465785b20ad422f86568c6318bc19e8631056a207c450883705ea1d143f087270ff91fbe19e86b190e20b2c420465790c233bc3674631826209d4358462f856a049443e883705b2195c3f7891111f611cc3c988050eae13b44308745098a1f8435b927f0a7a18c43178baa8d6322d41354657906e0b6432b86b111fd195e41b82d9096e12b432b82b5026204d4097845f0e76218436785f10bf203644448243051e45ca43ec83705b21d5c3a287e110fa494c44c923311bd21f647d8727113521ce23c871290cf418c94848639d36092c7a64807900e0a2469d4861993e0bd2333c62d0ccd213615a884d05e921766d78ebd021a3a0242dc46520bd216616a87fc90ab169c0f44841816221043f8812310aa2136426874690ab0acc17a82f905ae22840fb87f50a9220a2426c6f918fa2062420c0b1100107560ea81cd1de51f3606381888f47431c44047418cce1f3417c461b86da060c1b542ff81c6186a058c0b105fe0a3c09a812f04fa08ec348c0110046))))) (q (q (q (ReplayFast.packedGroup 6 0x243e2c88cc28d8b16c4362490d8c9e433a483c8f90b611eae84b87ab037918be27b862e91f7167c47d48918b923f823b6c8911d3d03c6078876c89cf3d047f18eb91bea3f747838ee32406139c0e58c1a920b11b4925490183a606ea47fc52d004d090e26c824289f339840868ea2866b13e419a41af835e0b1c5dc830091f70b9425648f983322fa20f7c5b3189e07ba47bd2bf0d4d23d62298c8691db23b453248f389a23b52478c2a101ae074a453d14d114d23be1ec838291db29a49608a4a91d745dc0c648e9832e025a453c8a70b6123964a48933254a251a335c3d90cd523861ae835f241116060e088d30b011fe607e87f88cd7193c33548b5831a22d40c2436b86d60dc4021920691bf12748dc40cf8226033a46ed21d037d236e0a08be1205d23662ee87ff0b6d235e7398da1021a3ac2469c1c109ba06ea30dd09b0c3523460ff80e10439233647c870e9193010c1b848c588f64aba461c2d905aa25e245ec2d505ae292a45dc0e31655203e4079023081922e68f681be916b135c29d45bb9fba16ec7f048a9822632ca453c199038119b634a81950cd9158e27b84cf0c5d132e7ed8fd91cea3e341f084cb0bc2158a452c5452201228e62786c2914303fc07e801e913f043475b489d8862473a30dc57d0ad6009a1f3c5f707cd08960358224824f0b6416f8a4681cb0394093413f8c3604fa2f7c3d90bdd226e00e83db244122662bd8618912f082c3c74895889a113c4d1447f88da0eec23f425386fe48f20f4c2530f6204cc0f440ef802e002c0774891821a39722aec0e10ab9223e5e68c7c911b11643f84889a0123072307c57519c645b4302860e838f071c94d47698ed20ef2442c0d5194522062bd8569004d21fe2fd80e522a9097612e85ed19bd0c0e262830282b316440c981590fa5216616b885886070c0c8b0487d8df2404243dc46d136521e608c8b5a8f830b6416a8ace8c03131430087c10e7d1ec634b90ac8e7b0b644e943038f621cf2094c30302511cf6181873c8f330c0c3cc473f86061cfa364c3030d9121d620c8ca090e30b1c530486f81c2038c54d486b88c2219e20c8c8a90cb0dac2848bbc90b30b5452647bb85821eea42aca35178e2cba233c46718d5214e13e8b968dd32f243744839840a1d4a419c5f7244648c2414c7852032499a31fc63f101120961678318847b0b2c0a082050479206e16c81f520122e1a409c747172520360a088ae900748d4831870e8f430f0c2c7920e8edf0f0c96d47438c1a485231ec2b7019a48aa184c45f0dee1f4c7d58a12860f34a43dc430581324922181c3030f42200a181c82508a60c24183830310661a2c409876e860720e431e8839104a114c3a18309060a0c1c3b783031a2633ac1ab842304ca106a31ec825101a121c3c587750c7a206a406c469096620a4406483990722094237845306120c1c346876e90a314ac2ef484f877e1202294c6810a5219ac013484d8c8a18ec013484784e220aa421c1ff14e110ce2cf8432904b1d0c41247798ef23272420c199032e4882130c5330d0e0984860481388da204a41dc5a3109d20de22888670e9d0c0e1818309060e333c3b748318be240e2416c67b0d51185613a861490531d0c41283bb1025208e2cd86b888cf03642334057835a015a410c6050265207e22e8892903b0c94191800b23990f8e19191c509be1a9212ac38f04aa0f8a400c1f7179a27aa3f8c2b5232a29723f5c2eb06311e8e3a387568e871d0c3d0c7a110351d962fd87648f430c0c184876188b2038c4738c7c8eb74a3417847438242200a384c77918f51bfe36c87568d6312942ee46918aa2284a31ec4590c79196617483188c7b0c0c18480e307c90fae16290fa87d30fa421383ea8c5f092c02b461b8c363e8c1a38fc08c370d4c1a68f888c2b0814429460f8266302a09ac19512120fbc062863f0c7204d40e045f5856203846428116824f1c6409387dd08561d0c38745eb88c619ec33a86a9051e48322e1c4630d5912566f784948b4b2aa45538b610bfa2dea259c2e505921194259415b81c2038c543405b8392016c0ad4563842e1c2409e44b989b2150c013416b89861452004c00902d512de00487f08967002432c44b180121bfa256c0090f451296004875a876f002440e4399801220ea079c00901e50cf60048760863300243f54311801212c217fc0090621004e0048012855700245a842a9801218f214fc0090bd50986004860e846300242fa422f8012170a101c0090b4907ee004856283b3002425c41c780120e6209ac009076d04ce004831882630024155412f80120aa2073c009053d02e60048230816300241174061801207ea02fc00903b1014600487a0804f00240e3401f8012009a00cc05f228d004613086a880130024058801f026204bc64d82ff05fa0142004c1230012080c42080b9095a1294097813102660b3c0dd80c9031214ec07391f908c600640a38011091e186c011c47720fd004600c8841001204bc09982cf0376008c10180b901ce007c8fc854b000204d43c78121018a12b425281310192062429d801104e604040a3834106ba018400f8841034204bc6be8ed1174a3caa008c4b3095a0a1440082e70b6e18bc7a540098242129425b8691067a185400f8009114e21fc40f8011004603a40708e4e8d2304d442082cb025e) (q (ReplayFast.packedGroup 6 0x2a9c4d0409b814224ec8da80a10232121408c83bd03260b04228868b236a02844d0846d135e11ec17290bd11f6430c360858d0976187c4d5896905b6120c3e487890f1617cc38f87390df2404c100925b0d3e026c04f854f035604a40eb43bd814224ec8da80a1077a0b7c35786a71341121613289ae877b26bc490830f88f61b2485e411981420b7c228801b134102860508119236a0ef418783bb04ca26f2187c11901420eec4dd830f01410ef61dd89bb077a116e1dd83c5992e26c21dec44f15f61e2c8028482861f11bc227845b090503de4f3928f12610286050830f023225144a482c314f902868da80a104ca0c3c08c844f01ee1214096c46d08de26f207bc44f0f16404c46481d4816f166c4db40a18bde0c3c0968119090e1e2c80980b708da028205bc9b70d2226ea050c341090e1e34379878b20261e2483983c50a56277c4bb882f138e164c1de80e311ea02dc05080f68a571a445da89c2878b26ec5da89b0861f04648da830f078a14ac132894a8a570f14243878b202625244a588e5251e11ec85e88fb120e245a1e2c44f08de12143c58a470ec623b41628271040a1d4c4a4430f825a0f148da8119025a14ac243878b20260c3c16286eb11a309f464846eb93ca279c91889c8861f121c3c5901311a20c3c18b46c98dd623ea295c4870f121f848da8119089e307436484870f121f8460e878b0df214ac1ff43c5882e3f4a096d1b5023221441e2812d148f1be44a489eb14ee245c4f9c2c513db09fc43e43ffa18e25521e2c4870f1646d4428826502320ffc1628d3d04fe0a641e2875313cd0f1624387890fc20f143c543ff84ca0ffc18b4907829e22ba187c8fb0dd60e3c947830e8dd715c429685de8bdf46d408c885f0ec6217c86184870f16404c3c487e1089e1bac60e85ee91db24d42ea89468ec7121c3c5901311c91bae4f289e70e9e258a364c96b0baa26e22f7c95513761d3c4dc452b84e20b141e243ff890e1e243f08c1d0b0625521e2c6f9183a14ac43e89ba8733130c1a686ea83ab279c34889e080e301c408041cb920e075470681cb1c1101de065807701610e3e2c18960861f160c48c42298c1a09fc3414119a36a0ffc18781190452113c1c783c5133e0b2491f86c72432187c2c685dd0bb6147c0978c610c0a03b40ad85ef1d020a6433e8300871f0ffc8da830f023208a4243878b0df20e3c1cc85830baf0a2c2af89628733121c3c586f90f121f8422782df183a48642c6852b0a6a31b21c7c94b090e113c1c785750f161be4581858d0bad0e3e243878b0ec61be422789ed16060dd42c685d70a960e641c745d78cde4adc2eb80ed0d9219dc74046c981c624fa1ffc11907fe0f141dd89908a5727ac49143ff82322142187c119061e08a422785b31fc60ffc4f08a8512950ffe22788c9156625121ccc939062a24fa0a8c0b1110207040df819903a6054401343178b06258a145c9eb126106c642f893281f327ac49540f7821e044407c80f70d920c5a08cc229023206c420b839907920eec5a98a63168211bc3878a690f1106c68da844f045204641dd81b1137a0a2c23784830f161be44f682df148e4862145c2c917fe338c2ba84370bb6177c2c683ff0a4214ac90c85b70c320b4c63c828a83630f241dd89b6823308a408c8417073206c4227846f090a1e243f085b311922bfc5598ff0919311bc24287890fc230743f489b6836329e40d843998a664304255856d07fe0e6425288c9065506c647689f303622d4a53cca790aea430253cc9bd129627ce2d989e10b263fc2476c9f314f1046611491b511da08a422784870f161be408c8a471607486414382df18f624fa08cc4870f161be43c490731fa626f44a58119148f1634468c5370bb904667f188d1016a272452381190a0e026446c8369019523b616484870f121f844768afe94d31f8458148ed8b663f8c227900f11d927b64f589ec93e729a45c689f2836306c45164b0988da2412559cab312792c0e60e89b691db23b4542c7e915092bfe4db8945183a2782476c8ed1567163c4a54a858b2626f2483cf3f1e0a07247104229845246d423d82e50d8242f428190c304ca241c1e283bb061e2c345848ab30172210c5424907a36a0994114885188fa108c7e94229a36a088e23d82e50d82192c85e850310a211ec17286c10c9612c421b90bd0a0609941648693044507be0f78907028247da111c1ef229a127c2a392b70c320ab411382290446057a428c8fb025e214257ec88117d64ada482c44f1a4d23461dd8904846b0aec4684225846a08923a1c27f0e851dbe236876e87d70b841f5451d85661472567c2cf20e92ae60ca868e8c630b9c31843ab88ea0eaa430c2b510c10e662a08398887b0d5421e4ab78696475a543c0bb135d225605d879313911a9e49d8895003626ba05cc433059a2a1c05c84310d4e15b409783b712052aae3c98b44955324dc942898c88b70b0c22d878a954f166c2299218950f0b3405c86a894fb335c236893c94ef160c4994a65832e06641bf46118c220eda526ca5d129d29065208bc71671291e7118f0703923d02521c2cb10f928a65148bc716a928fe16b8037856a00da50fcae9192e2b824f4c0e314f91f5615987d48bab11bc2ea4915947e154452149139f5e3f5c1a28f9090fb404c43e491180860caa43ed25110f9) (ReplayFast.packedGroup 6 0x88e23e8123089e11f44a089bf05be038c90c86c70b1a187c255841b04451d1623e915f02451b26923844f0d92274c373878b0df2404c52e89e701ee26344f989628d93113c36486e70f121e2c3f086f90e4e29744f5847f12ee253448d89f312c911fe37c89eb0e8a262c48e847f14991d16438871f90be1c7a364c983089e120c3c586f914ba27ac49382c713a227b44ac44858a6a1a1a23fc275148506c63a2801b089e491c0d886c909061e243c586f910aa11fc242828a90ab1f8496088c88d9321544f241b1a48e113c47284830f161be40d8898d089e121436441b1a48e239424187890fc21eb44838629187e06c4554490788fa048c42f841d153603b479148e5939e1b9c3c586f914ba262442f895e8e8b006c3a2865b020a491c47289e513a625e407d88f58c5a3b22472c44f10aa4b0424187890fc223264b78c3f126921564e786e70f121f8439389748e8b006c3a2844f248e2154241878b0df20a2a42ac44f10aa120c3c4878b0fc21be44f588c5187e245a462c9eb124d215642a86e70f161be44f5892c90ab21545b9479188da2d2a3a2c01b248e113c3a289e7131a1eb424182c712c61e443c54745889e120c3c4878b0fc21be48098a5d118a232461f893712921d1447248c9930627443a28958918b26244f1874512bd1e46138887c8e8b09c452143098e8a0c246574759a0ca0bea04fca8712f9006e8da8151003609944d7801b08a623140a889a9013e268417d858f0f161d6437c8969119e457c464401b803623140a8809e803723d400d88c502a226a44d789ab1342121c236878b0f1a046437c86d3058a241c4d6879111f9241e80987851a5e248247ec921073e268a462c01b118a05444d7801b11fa0b8c0a88907182626b2483c46f119a268a47ec15111ea006c46289ae91eb23d40a8845311d923d642f815108de0462476c9ab258225a2471c78b0df2233e52e895291931e2c47e89ac912b155457c48518112032a417c78b16111eee13e8d0c8f2b0b9c87d476985b227923b1c0bd017e007a36ac1630cdf4624347464b84f6058c0448f6c82a305448da44ad8c1e1e2c3ca84ad0db2230c86a44ad8df2262c5fe8a4c828b0bac23d92ab0b5212b4360864b0b560b3c440814488ff25e44c682d51129116e4f5891a835f27ac5088c7d146505460a8826508b6006c17181af060e27841e48d3d062d0c1e23782e3060e457c69e847f0c8917be37c871e88ff113c3c4878b0fc21be452e895d129a347c1ff430793be1ee45d6878b1b8a25820d7c15104ca116c00d812d175a099422781af0c1e08b638f86f90cdd06be4b090c70df21e2c48289ba82db0b24686822d0aea05fc2ef415188b6006c3b1844f02a205b40d783070792121c3c586f905161c7c13e87ca860f03e437c878b138611fc4db41af93be24bc1e488e282db05440b682e3058e065418386930daa06bc1e484870f1a1b4c3c887bb062d06be4f081af0bdd1b564ee89e5079206bc2c1895e860f277c1e4838f041709f4415416d82da430c4f0828b0792233a0b6c0b508da430c4de4151889e11bc0b6820b0baa05449608973060e246a2eac69308de0b8c22782c7032a175496087ad0f7625322eac44f13ba25d41e487590b1e26e2105c44f13be25dc2ea89e282db11bc22780b509061e243c587e10df227ac07c871f0c62187c81f892282a32774183892c816b0b8c22782c7032a211c3e48009016a02fc25b878f0f62082c0a8816d0daa16343d6848312ba1da44aa47c98f5a25823ddc82b17e631542a5857b00022eec5e480b1017e07b23c8c2e308f642f436085ab0c3e192c57e47638036231422d844f0ec627944f3848505161c1e37c878b0e0d1d8e227846f0dd619143c586f913d61c7c49692c110be246a38fca5d13d62462375c46f05c6113c0ca86450f121e2c3f086f914ba1bac38f882b0ec625dc91489e28ec715d462a471f929a48a44af46eb8dd6211c4b046c990be1b22375c009018a2b3a364ca5d13d627ea22dc45b00362eb41328bc70d4e24c448c846f218e1be43c5890512451a9e1638d2f0cdf1e2c0968645889e120a22dc01b08b619145e3892b079230843484645858e19bc375445b8036231400d86a708b62f1c39a8919058a24c4322892308de081413891ff1209116e163866f08b51a9e34d801b0d4e29043648a288dd7113c241848708da0f244db445b88b6121a364c46f07761e4449646a7a00a0b1c3378905137119be697878a8ca3164c0f987ba8bab0f242ea4645889e248c496891b07761752308c559170917be4ee89c312ba210c4b941af88f60b9436086510c9612c421b8611110206640d741ef88f60b9436086510c9642f413282c9110207bc95b4485859215d44e48485137a11b41dd88f50a5702645e944859392258c421900f12f10ef6041818884531be41cf4223845208060768e8083af1834630866f04fe04bc29a86450d0102862ba8c8e813741941cf401b803602848da809b089626bc25891c08137006c05091b5090a028404d81d70036026c05091b5135a027c4d7822310a1075e4d089ab13520bec3b7878b1242404c952880d12a5027e4d483c31341006e04d80a11276114c16f801b05be2c742c892188137028449d91b50142026c04f89a108da26bc23d90bd0b4626b405c81198f5a254a04fc0a105be))) (q (q (ReplayFast.packedGroup 6 0x19044044307994a10e4321827910e2185c2d1859f0dfa14a41d992b5090a1384044841a81f30ddc52e405d884e1b6a01dd1b5006f017401d80f9006e006c23e8105134a09d475e8d0f083909d607d8968823303840718a8e81f311f402e80f790be048a02ec453006e006c4d288e3252100ee01d8037135d00ee02e80f7007600dc00d8119013e2afc556803708a61e8455d409f88de0b7431a80f9084e1b1a01dc275061603dc04f8037071e0c1c06c8453252200ec4be438f88a625f46588952861703dc02e8037071e114c94887890f161f8437c83b50c520c2c81f8ad8876b2b7c63e8b28871f2b7439d8b3484eb03dc02e8037003604665968adb08a61e8458d40f7806e006c08c89a5006e11bc07b842701f225a207bd29101ee25a208cc05d006e0e3c4d4845325221e243c587e10df21fcc46788471275027e229805d006e046494889a90f121e2c3f086f90e4e1fcc46789691276211c04f411988de00dc00d8275166103e639380fb01f102ee3f3877d204d0176229801b006e046402e92910f161be480180bb11750176599846f164601743874275919a2c8a08cc38f006e0464229827525221e2c37c88cf0abe23f213ac45325221e243c587e10df2233c4be89af135a0b1413a872712d109d613a8838823300dc229809f023223b44d74119806e006c923885f02310e3e00d803713490116022926c86ef0384655431781f62592145c0fb0c6a409a12ec53504f617742ef87ff0ada04c4340860504a23b32127c1310d0108b68af8bad0c1a09fc3a192010a6a1a2420d88e1197106c64a281f7122d00de6888036835f313c2d8850706ed037e2c18aee813b09c48dd4037813a006c01b84ad140e175c4f54037806e037c04e801b035e113c23584830f161be4172847d036208b475e80fb10be116a116cd3d083906c6162900f020906be04e801b10f61b243224135868247c2094cb2716d1037e04e801b01be113c35340df90f60c5c22785ee813b027406f91b4823b1a541758bf3032a0b2c484925f017a12dc0588cf50c45037e01b82cb11a1027600d81b105160274094844f08d6120c3c586f9006e006c08e80de825300dc00d811d10f6113c11683b4823b065416382e50d2a169c4598a550d7e04d412e866c813b0a2c227801b006e047423584830f161be404e80df820a11fc1e480df01f63ae206fca5d12990276227846b09061e2c37c82c705ca32441ff83bb013a0e3c5ff8ce3085e42f436085a30c390276227846b09061e3437983bb14ee1e2c80986f90f121cdc16190170d3e15342ab809d178606ba04ec8370be6253407d862d17ca037c248824f01b60274094422d8f161be4116428ba36a217c14541b18362113c2ea45d78df220bc571428b80360a2a2c1c5fb227906c653f81b10b050a2e227811d0516175623584830f161be4526447f94ba2572145c2c7201d06be52e895e823b047443d8644823b1e2c37c90c712b102d628186e880db08141398141047632a44fa403780da02d400d8037023a113c23584830f161be417781ae823b28dc3c889eb0df21e2c3878b5c806f113c08e828b08d6120c3c586f9056a31ec01b82d515950a2e3e0847e823b113c14589d308d6120c3c586f9147e175434982b5023a02644a5927d0e2d1756227846b09061e2c51f82cb13ce34bc4a5447f8f262d72145c44f08fe11ac145848288ff113c5528a5d0df21e2c5848b4a876b1ee44828b4880db01b405a4317920a1c3c59e406d889e01b2183c60d0c2903e631a927881ef314c3c440b581ee11f405a80f9024507560a088db2066090207cc01b01f20752145c78b0df229744b141d5820a113c92389d309061e2c80986f913c20f2418b828b03aa0c1c0a08742860f25e407d865b11ea279207cc9e10792217c18b40b581ee006c23e812308de113c23f84830f121e2c3f086f920261c9c05a897313d60f243f48691123624d44bb83070ba902d6227846f09061e2c80986f90f1241cc3f08a5d13d603e41e483b50d22175c05a89228baf113c23784830f16404c3c487e10df2297407c869107921fa44a4915f128e494c70d893e81f31be407c895d058e211c138894510fa30fc4ef915f13b911fe237847f08de113c2eb89cd0f721e2c37c88470459175e22789cd07921fa44a043b58d1a0dd42c783b5207d11fe227847f0d3627344b783c90fd24b044a08307139d11fe22784830f16404c4e6869113a108b652e895884471c9c49a8c3f12e906c61dd8ae281ef006c0d880f7044608b423f84ad8dce1e2c37c91e288ff2bcc50389eb0df21e2c2eb422d889e183c4c186e70f1611fc2564223844608b2353c5ef0dcd08b65d6844f045917be2f7878a84472eb430786a713a21b9c3c5838f0df20eec1ff40f7836211f409182230dce1e2c37c89eb0dd603dc0b6893081ef1e2c80980f7058e34bc4f346eb8dce1e2c37c89eb0f121f8422787270dd61c7c48d46eb858e34bc37542238036274c00d9247089e088c164816d1a1a4aec2278a5d13d628d44fc92c104e227fa111d247089e088c24186c98f161be44624223889e088c4e792c112dd088e1639247108e19143c58d2f0f9106c60d8801b0445175e3878aec8447113c364822313a61b9c3c586f914ba175a111c44f0e8a088c37387890f161f8437c872714ba27ac4a6855f1235) (ReplayFast.packedGroup 6 0x39a04dc46f0896026c8ff8482813711bc225892f133a26ec1df809b090104ae22589e7133e04ac37c878b025a213c4de412b8e5e272205bc26500360a2c05b844b0256243c236412b803627844e4872f01c6233437d870108561ddc3ef83e50b5a284c18989310a96472205bc44b0a8d00868da8287003602dc95488cb004227944f1846f119a2712010c8cb016e006c9548453004216e40ea82b905be4a1466186270c42165c09542b9857224c20eac12d09061e2c80986f90f121f8493985f103aa4b0460e846712d5075609682c110062722010c9e7004226ea05bc0b70aae02dc22984b1016e0f1400d81d50aea271480288cc8aeb325c492856b815e09f424241d588a624bc4dd80af05f61e2c37c827d17a607542be856b237a41c436243c5816e0f142abc9dd13be325c4e144b18a8e243c93d43c588a612c44dd83c5137112c63b782fb0137026c4e340b78036119425880b70aae006c23284b108a6243c22189308aaf006c23284b10aae02de4f082df08a602dc90c4557825a114c15f890f090631bc4e4454793be243c4f3449b91d61772238c29b051e4902236c9b708da23344e1444b88a211344e3443f887e07d40f8892a887f261c0f9891c886f4aa401d428792660a1c8da8d0f129611bc01b828b1292233449f44178e1e24fa143d1b5050e251c01b92a9082d0a1e8da8947006e0a1c20bc43f12910a1e229894508ca105c4a5846f09061e2c37c893f1296114c63d82871566486220bd2e90962105c2f88941086e24fa21fcc97127d105e4a283c312790fd60c3804122f9098620b826087e70f0c2c981f30ba10eae07d862d07e90c0e07d862d0db61e220d7c1af0a8e0faa0cfc3ab07e5052e222819e825711bc22984830f16404c90c868d0586052c34e812b060510de0719140885f02bc2bb91f5006510a60a0865c876b15bc2ef430f81c62d0215cc2cb0aee49040cc92dd055316dc27d85de8517119465d423588be1fc2117c5950b321e62108d14d093a41420f7c2912345075e6c78da0832700341da416d8b4a3df2004c193088600220a2c28b0efe3302004c19302460024167814104fa0c0490a8c770536182481788810192319c93740a18a06009a02ec437087e0aa452a40098142048c00482e3182500264ad805d0012048c050819302da08bc4b882dd13aa269c4da845d03ad017600480a1032605144b889d7136a01744e540098142064c0ca81c5059e1a4c00480bf096e126c0c9812301420b8c0ca8009017e12dc3c781fd059e0ffc05881bb026e269c22e90f28143064c09181ef014203b44ad80e1178616cc4ed894313aa16441418e5a83df048c21481ef12b6064c10889431926064c117868d17fe112c2ba82cf12e207fc15c422f846a2df2108cbff085e0b3c2ba88f719c60c3c3e582e5042107be4ad842903de250c4eb89710576074437b90ff134d07be4ed84290326048c0f78ce512b608bc4d344298326048c167900e8573038415d90f3023604dc37b8d1703790a36044818c843f0ac410f82f483af424c92a41a3a552048a0c9c1a303ae064c116c2cd183d075e0eb8928843b0b643c941d78326068c10e812303ae08b2145c473051508764eb819302460ae4166821d0dee10a431587bb05720b743f08943051a26d2214c1930246217c4b842b98326068c15c80b913b50ae60c9812310be339415f92e113810a3623a8822846b2b4c4218b6484074afc147805197f60e8c02886c0832724a44ad81a30246080c11a828d25520b244ed8193209e250a146c2c921e108d610181a302464aa44ad821d0df61ccc11a89c10bf6275a0c9c1ff05720b743468193051a1b5c10e4203840625c202ec0fb00b908a60828e9e8347068c4ea405d81c22f94316847101f2017437741a39252068c4ed842912e226d41148d1e8853068c4ed84290aae18c430f89b5207e08a64e082290fc9155e091842905c6304c4eb81a313b626d42c7895b0aae0a2453889c08aaf276c4da847512b61adc3f286f91aca2702214c1a313b6250c2c881f30b663d2a117c45d01f108761cf89eb1649068e494821d045e27041cf80e30df61bcc2c1847b0966068a117cd351309087607b81a30406256c232812309624ba42f8897101c208d437a85828407048c164900e8347155c4d3415785aa0acc178874701c207fc39886f90236045c10c821d085206b40d18156838f07ec352419d85d640940e3822f0522129c101819d004d129e30290b8838f129c2d581c68acf1be43a3926683f7159c2bc81fa8b073394087449b92861e544ad42a981e61b02150c2e70da9082614c81ed854208240f640b9907602e20a7c2cf032a06f481d82eb0d2a2fcc0a7849b0b5616a42ce84370551157e15d8b788aaf24a41c889b48a9b0f5c3b243e787ae0f9a18cc2cd063114a60828e9a89c30b9c0b1827b0262433a0ecc47905d21c8436181d90c9a194c2cf85df11e6009a256c2e90e421b0c0ec864d0ca6167c47f85de890b050481788db0f06161a23fc1fb0e4104be304812e87930f2419b445ba38a42cc2ef444f8b4618fa10fd02b043d0e4622e8555014627ac3b3839088730b3c2bd84d30d590f263ae83c8884f17147bd43ff832a0b9c44b43c98a0a42240f543bb86e613fc1b643b5801603021c7c3871e81090e46e82a104850dde2fc88608617)) (q (ReplayFast.packedGroup 6 0x4cc3d882c702ce0a1c10685a1205e2ae445281630bbe05fc29b8181219e445c8d3801302460f94246848b053d0f9696b815b1cb90f0e2b8910a876b031455c405585b2015219ed01f09a2062217dc195220640ea16fc00d0016017406042db89a2407a164c463091d0a1e34b8699004d088e15a919518f90826231833c83af0bac90641d5918e06a40d58dc8834700c4260843c8337006c61689da82db006c5a78b3f152904b609687e31ee104b62f8879b0fc63dca01dc1d700763f2c1a88f9880770d5490240378036162c0b640218aa61544500401b8336006c2378021119a00dc4ab4021807600848da92a9006e2582010c037003611bc010848112c1008601b895d0042114c01d846b12320afc4aa82fb0f161be463d8956803700dc00d8962823717c42384037806e11bc3d640e5815e416a01bc45300361c1c863402180360084143894b08de431c37c878b082d008601b846f0042046c24080e51ba21bdc3f08c1d1361046e01b8021007611f4229811b12c2243c0d1895c82370b7c23790c711261bdc37c87e10f161fcc38789c313024aa44e34037803604b44e480210036258c226870f21061e2a00dd1b50036082401d8037058e02a4221811b08a625744b08d2f0f160bec4aa411b806e082401d80af032a0b1c0e0854b0886114c15d90c7108a046a01bc03b03aa12cc23d803703362564104803b03aa067401b846525d217c43e5819b0dce1e2c3c687750da611c455085f10cce09dc53d4037806e07560cd81d504ca0b2416d83b50446066c4fc876f1525088e0ea826504460b240cd82db119a114c1da92910f16404c2d689f6876b0994111801b119a2a7a16dc4a10593075413282c90236114425190c70df21c043c587df05f616b451242c983aa099400d82c908a2039441a929116b10b262518b7083ab066c0ea801b0a3e075416482db176a066c243878b20261e144fb42db8336006c5da8a9e859312840eac01b03aa046c07283b507861cd45a141d5823611440ea900519ed082600d820905920b6c143803b0042110c355854b12ba25541f9891885b7082401bc03705b612ca104c02104120f94132896112b24b644ab43e592c2257c64b895684130824132811b218e1c043ef86f90f161144251801b139a1e1417d826517862892104c11b003608221dac7351a122d9a104d0c70e021f7c37c878b0e6a3424228802116ce0bec1f2411b803603844ef82bb0235075661092a48037006c132819b08fa00ec18381d50412147200dc19b086e006a16dc4690f59006e1da82db003625621dac2db0036274439a89ce849f09ec127401ba53a006c47d852d07690e464bf83911239147e4ae83c312a909a614882688a3b0a0c29a8c8f0bba0fd4283824907ea1c6c0a9800b210d138607089e88407080c42d44b18b461772241c57f239111ae057857f059e40ea16dc4a308d6120c16d84a30943066c4b0448383361206466895685b700ec95491b4841315dc6474127824e294c16d8ab0829f1a54175805d17e6053c3b1854b0af60824000901c87cf115c1f343c584f60f1210dc2b1043511c622c8c7488db1284270405d815601721ffc11307fd0086109802083d30b9c0f4446788ae1f0a225c1131135004634b8010888f1254771411b88a626ec3ac811a8857156444a441b85ae25221f7c55316750f9654b871916850f161758643181d07562d383ef0c7207521dfc1f712610eae28e89b0874f0b644de41b1887e06c2181cdc3042e37ca160cf6103523c5215ccc5f0fa50a2e2ad90dc8297111c0a5427f8a9600041c1426185aa25da0f6c915144102a634a82eb17e60b2c05780a924fa19b2054c2cb032a02bc054805d0382234c0f6801e833711f4091821304160082054c19b017a0dec054809683db02fc0f6422388d621ea0fdc553180106be846918682a30d2c7db412b8862499205bc6770481027e3b68d8a8137149c298802680bb06541658cf4804346d4143802100ba026c1628a60813700ec8da828700420174145827f02a2027c05b812b08a24a443c5901307da041423e8be3123625e493992850be2187c04d409f92ee027c4f340b7816e112c2a3890f25b227220a8cd0f00b902de4b9809f13c1017601d805d2552112c94887890ef60fb423e841d08d6054442f80b682a3278c4e383d707563dbc138897680bb0b1402e8151040a09c40d7845123fe4a420d7c05d0076114c9488547035e1e243c587e10df21dd461f89c9073e31d44188930835f277448789e482a305444e4809f12d9054623586e707ae1e243f0877b044627941d5897880bb0b1402e845125221e2c42b80b787da11f420e810525b225b407d8ebc80bb00ec16280b700ba112c4e392910f161dd4036844b25221e2c37c89c7073e24ba02ec2e50d2a0b14232805d254206bc0fd83a6816f0fb423e841d007611ac08280b70896278c4e3897725220f5c18140b788ca110c9508ebd0a9603ec4b9891b07e625aa04dc6810d0614cc20d4021804246d405b809a825711c469e40b7886e21ec4e888cd137d026e14391b5004200ec4e6809b13a202dc2b58926816f026c4e886511365026e162809b0886249a04dc6ab1366152c1f9402180420e040a84021a36a0a1c01080b700360a2c132827f058a34f414c847104c204ac00d8261013507562ed85dd0a3e) (ReplayFast.packedGroup 6 0x141c21a84a70b6d041e09f818907ea45f433a810705f238bc71a8e311c72068c71642f99ab2354c6aa879d1abd08663e291250312002c8be41119a62038408886f10de61be43988749022e040c10c82f9034e28720b5d245039e46c4944856d0ac2093c61b83f50bd605f40768419059216e4064816b02b623642728105234a38bc71c8dbf10da38aa0b5c0c9059210648cc807908c6073c35482af10b646c48e2856d251203b428c92450cc616e412e8083020a30dc0a983f50a3619d42f58dc10c3a236427285810bfa222c265816b09861e9484a813d24060c0a2c0c86f1306044437886f91a62040c2c046019d663a8c1a28eaa8bfb175407d8275077225aa2fdc34f1cbd073e302860b0cf6491494487ff0bbe073c1fa45f3a36200222d4c60b10410b9e23985a8829b001c40a891f0bf61f943a38b9312720b9c0ca8ab90c9a02f44c8814d1a02196c2f9899e8bf70adc37c8c7b132517ce3af899a8a7b17347fa406585b20192126c15b18d62a2a0e8c32d0be60fc475d83491d6106460d78575183a050a0b2c62b05ba1a340ff87e10e6e074439c86b3049a15d40c892a6813b0b1404e414f8bc214f43198600823b01bc8d540a992ba17ec5c085fd16cd025e02e869505d62fcc3b1819503ce053c05482cb023a025c0b2814d896e0532328c2c3103117ce7e88feb06923ee20a8d1c702a217cc6cc4649831e49d40c245d58baa0d3c1a48ea08bf717e42fd8b688b43168442f846e8b43168432e433f84ee058c328885f05c60c041cb829105261ca43479293067e031c281818d030a1efc26b815307662434202864902660db445a465d8012059a328c121001219440b3465b8e6a2542329c4630011194634d865104f2217c076858b02421644329844d01c23a22329c27910be1a6c2c8858b01da038c744465185ce0c041488c0e83ab0754664464d85ce4962325c2e70cdd0e1e1c390db20160f4a322c4cf027918fe070895c8c4f39b43138e7c8b770c8c8e286de87df0fbc46a8bd91b290df61be85bb0b7a17047fa4639956a2b5c58782d5044518d67a18c251e5d189e1a28e628c43148c47f461d8c3a18847ed83431f4118861a483451f2918767d98f87069e3efa30acf511eb60d1c6c140118d5241a400888988c2316447f9460f81c611320acc55302b21a7a032c2b300ca0bd2121c2cb037e090c0dd460d84e62f42164c477082a0b22301cec11b66043474245f3869236b20a8c35502a117be1af919c8baf3c0478583f11d2117567598ead06863a922e8cf551ec20e1c6ee45ad87fa470a13ac275134916065918abd0c6a2caa2aecb59051a2d9a2acc4df0b850df67fd8ff70b8e3f8a153c2a71081025e0cb80a7012e0df42c043e7856a1572174c479053606540cc88a324190a3614689c31b461cec63e80e3054a27842a686fb05d225743bb831907ce277a146c009051a0ad42ac85aba46a17dc3ec877708e101b6165806c8b5318a42d3c2d9181915f623187f6879f169c1e781f50af9169e0f981f70619105e7a4917b1e8d0ae615c8784842b471445c40bb81760334944892e819b002420b40bb9256033415b892708e6206c48b8205042a18c407a861f01762492066c92712360adc0668726817711cc05d927e87df01e45ea88d483db07b42d3855507dd169e3088b36854b03ec4b9423b854a01ac11d421983fe038410c40e5801203940b3854b08be169c5d6860308dd169e0ca82c7015e06ec93e80e500120b8c18082210b4b11bc0b385a18e6a11922cec10d1d0d164e26a84db0bbd053616582ad0c46053405585928b2f15443de459582ce114c34884808b270a44625458f815e0e8c8f692c688ab0cdc3e292f686eb0d442c7425586ea115418a83b904a9006e00d87b68013006c0044591803616922c7c01b1731161e00d8ce48b07006c644457f803621222bec01b13dd15d600d89428ad7006c53a43cb80360f2a2acc01b16ed0f4e00d83d287a3006c1e8454780362b42293c01b1649147e00d89c08a3b006c56444c1803629aa259c01b16c5128e00d89ca8943006c5b744878036265a240c01b134d11f600d897088df006c4ad446b80362612232c01b13ad114e00d89d488a3006c57a444d80362a7221ec01b1501105e00d8a3887cb006c49443cf803628221e2c01b145d0ef600d83ce876b006c5a7433d80362b92186c01b14a10bfe00d8a72851b006c5af41af803626d20b3c01b13b1050e00d89da810f006c5bf4085810a0224146816321960ed40b38085010e06548178ab905ce0cf40bf8763242606bc07687f8810f050c043833c851b02140b1828d0286021c0c2428d85ce058c1da90cb02ce0bec1488267222e02143258ab9051a23cc17f80bd11424082146c163051902161da90cb02ce0bec1638291032a40bc55c816305ce469c1de808509f623cc16d853b064e06fc1e28215223619c40c09111061a105c08c88ac810b0ed40b390cb05f62ae40b18085036e1f32042c3b5037e425c0ca902f07ca2ae486591a7027e021221bc48b0891105e5838ad51506201458243bda1960ed40b38143037e058c80f84d107790cf619e81be87e7398473a83451cd5059e0b182e7076a49f40ca90cb078604cc3d88167036e174c0c483e5818e2ae2106c0ed0ff2107a0b3cab9017a0ed40df814305ce49f40ca90cb0786)))) (q (q (q (ReplayFast.packedGroup 6 0x2f40ca8303090601040048653059e1a4c07682df0c4a007c00980d108920dfc2a185c3047206f208ac48b001100461678299040e004204ac653059e1aa404a8115018201bc00b8653060604540048483059e1a4c062848b24fa41a42b4837f089243141ef8413044f0fbc03041158082194c1678115014e065c0dd878f0d52089c00840958082002432982cf05360a7417680a7012a234c24586a9218a40bc30c42ed802e064c00480c100de04841818483053a04fc18a830505d90c56329843900120b3c349847920d215a441e837f0d7a11241db9298860b0c5414e830501d61832178c0e305e10c160048653060604fc21c848300821a4c30c91f70bce0dfc21b4017803a005c060423988820dfc06b823923ed0c0e1678443062a137c639830506060caa182c653059e0c1218ac653059e1aa2182c0af0dc90b26090800884130b3c0bf809b0ad230c2020c65300120b3c8b69263088641a41828009059e194c020882d0262498c33c928901da0b2401d80c902fa06ec13d808301020414478403b80760dcc03040418012110c167926322da08249228040860b481c0a3891118e60c0e006800b24d6032a020c0092512194c29283030d0e142c28480ed00820dac19582f700c10c0e1649289083203b403085bb05ee467422a42f9878e018217bc111023218fc1e3903485e32bbc5ac8b6b0e762d9a175c55d15dd040e4d48103130d047e1c48c0681bf26a44ae863f08ba0aec08f86fb0e661ddc06f85f50d9e0a245c1855f16d5037e57b80df15e10b5685f8559064d097622083db11d2007a127c32f00c1088e07080e313ed086e4e38bc71249080e62282031b9606a46f44203834e06ac76f41f591de039a0ecc4230c21074630a8d811afe0d2c7a7415186e2054403041c78b260ca20ced2d700c1056e2e88dd9070a376a09fc36f027e01820abc31500c105361408e9482670b749174117a0d603b2030c11700c225ea08bc121090d0186030898f02ae04cc24381170632264c1698792822f055c22181170b7205341778939132606c44a882d71119018608b80611002247a030c157059e0e042438133104a0a6c3d592610be201844b3845d022e056c3a386f90e6247ec04c81bb026e086c0ce81f5071e3caa0cec14d028229120adc1570266121c0308dd312cd055e08b814d02b6055c6f387df0db22e4c49c415782ae263a0adc117029a29640fa841b04b9055e15a811703b20b5c0fa82f70e8e404c4ce88291426247c2a5858e826707444cf411782ae045c099814d090e1d7c5248223132504ce0ab814d03a204ca08bc157029a074408b813394b62c4c16b8222822f093c0ab8487033a323420f90c3056a0bc43a386f905aa10cc05c81c702b627ac08b81330132307c2b9820285ab0bbc31c424f9336055c0ce824f04bb088c588424f82ae119c4c9419d85ae07620abc14d049e09744cd815714ae2c5416b81f1056e067450b415782ae07660a6893882af055c16b81f103b22672126c479095907664cd81d91d3228520ecc99b090e117c1268967060a0762126c37708be0ad461984ed24921d1c2a5809917a609320abc99b029a074452d8b1705ae07c415b8a1b06ee055c546425d83a2267c243875f12ce0ad412e841505a90976243875f12ce11e4098825d05ab264c67f899484bb1904407840e849f26640a681c703e224e20e3c487248a247a0cec25d02af079c0a088b112cd05360e8899f049e121c23c854905d626640fb814d133a118c18c86c112a2187c400898f033a266c3a081570be2071c4b3414d890e20a416a814c84bb2c541bb8a88849f07444cf82eb090e093c412891e849f093c3a3899d056a121c2a48999186605360a68966849f1be41278a19012e2a2c6b28b10849f247c04b86f91ba22542126c6f9049908f62bb85de83cf09cc11e41d185b21e4c4c9414f85b20adc3fd879309da218431e85a7029e336a0e7ce891d161994742416b90c63bd2099ca831aca2c02098c4312595049623b812481e703cc368411185f20fca079c0f30011041e070860e81e7041c29a8c8f0ada15cc098860501e612941b540f3820e14d42318c8f02621a8c07986870ada181421a8111018e15cc164928923320c8c076816b0266056c437863503a2175c7db8fa91c320ea47c041338c4e04cc10c416b84f60412099c27b234904c60838111018e14d464684630d5219fc344828f0526140c0bb81e711b1044664781070ac215b429a82c9251204448cc80ed02a2056c099867f026204148d28e3682674a2408381110a6a0b248cc815102b603b4647856d248a18142d4843504ba062408291a522fa064c10c41118a6a041c164924525120dc41b9907b0f7e0d6a083c1070ba619dc8d8410788c6073c3548293055e0a3c20c885b236247142b0856d251214641649245049e05ac0998107020a044217cc4a71cde0d0c732411188320f2417c813f00f209d418188bf077217f45718ac302222a4a253c3490bf50c0e041867502ee083c3b181e685f3175430041078832073c8d882c902d60f242b68561049e118c3548293051e216c8e2928901da49140ad91a505f2079c063810685f345dc08282199c5e38d471c8e330afe38020b5c1cf236215b42b0824f08c61aa414782910832216c8e2928901da0b24922816b043204fc0ad91a5020e) (ReplayFast.packedGroup 6 0x3e2104c51f049a25b492289c708be152410489570e6a07fc4e290f3089e14d409b82488413147c126896d248a10a44e34207828222c206dc055124a05340f880da829b01444e482d9029a1ecc4d1414d80a2272416c822d0ae6216c4ab80ed0be203842fa8e87035a087a028c51f0a9224fc16b81f1029a081c219919f1346216c1168c1f0ae64afc4ab828f07ce026402842078a3e152449f81f105ae06844e3845f0436268c3ea82f30e8e152c37c8d1b249206b482b91ed1da1053628f8549127e07c416b875f00e603cc4b689bf020a271c07d8235029a255a0f1c055124a0eac4e140558022271c16c81e3138e1bfc3ef8a130a9614ac02a40db938e081c492845f056e0b643468817100a32bc81882f306121d1c262854f0fc21be463584911362036c0d284750e72053c35a86b70bc61b342cc873e840f271c15b82d9040e24fc44489b0840f271c16c8195040e271c16c89a304362014328814112ad081e057902f03c71fec4ab41e18fb60f92050c5e5014102d605a86c283bb2d5c2a48a6680ff0d0403f41db8682145a0e9c341079507461a083d2837b0d041e8407d86820cc2030c07d00c106e61a98060836f0f0403041b5877201820d9c35100c106c61a7806080f701ec030419f869a01820cec34b00c105c61a4806082df0d1c0304165868a01820aac34300c1054e1aa80608267144c030412d85763472093c2ef036104561a783868223482c10a410380620dd207ec5d305b503ae527812681d312bc23640df852e08ea067c4d519b902fe2be8008817b0c6400440b38ca6487a055d2890011026e239819e812b0a1c14f40938022249c0fb888f137d01d61d9911080e701d420a847b091e01d4185841508f619042188461113a103403990a700ea190420a85390cfe1d7c0929121240e022482c408da112061a03ac265024501ae21f81b1126d008e099842500461a72027c2c308be119423e814308de1d3c011c1650fa5007e0d484c9039207e439287230f5e16d424c401d97960a1200bc04f09c60cac035804f0fae005c28681550196007483c807502ea02bc188839d07361efc04691b707d6007c1ed907e803f455c0118122803b138c0278017003a0cac2868155073a032a00ec0170a1a0554065801d00d6138c02781750fae42240b88017003e078c0ee83570a1a055404a822502a606d406780e8803b01ac271804f02ea1f5c00b8163003e21a400e809322ae101c4424093802e14340aa80ca803b01ac271804f02ea1f5c00b8163003e078c0ee850d02aa01d403580cb210a0404156801d036a02ca00fc50d02aa01d42ec837d08a6441c065801f065602361be83950135007e188832a802f05d400b81e5003e17641be845309c6013c8448357220e008c247401f8a1a461c900801703b60784035804f0fae138c28680df0ec6007c0a981b70c35007e10382252545005e00f8017009e42241ab81710a1a05540758094803f41e4286801f01fa461a00fc04f0fae41e4055825b02de4804035908906ae05c4286807502ea007c04680930ffa02f43df82370d0a04b405f9183230e037e2038409070502fe2308464817b02340d982c72306118409140ab83c2097c83c40238a1a01d4011409b8bb2114c83f8477115101060418081003d00fe05889008023002405e8443248a1a4c167865300820044064848b0d5241a42b480bf225600fc0dd808900c2107c225870d0102050417b8067a57e423a01fc693059e194c00492450082004406480bd0916110c35490690ad202fc04d912b0be2152c93e812100f2299417490c5110200fc20980aa807f0a9c1ea81950b6629944d48061083e112c1fe83f90a1e019c0e9803f02220c3c12a83b914da2dac2cd8912817f0da40c08083010206ec0e9844b083d026e04d8011059e194c00486a920d215ec0648041248a02fc3f582e922d606ec0a08618817f026c167865300121aa4834801101920104922908b0b664afc0ca902e813700440448041059e194c00480bd0d5241a42458011019249f43498443013606ec53290c511020a9c063841f07fa0fe428780670106097204dc01102fa026a05ec0090022194c1678443091e11dc041808900c2467416a92d481570bc4640810281373d9c2138f1c812b1fbc74e405d8b9617147bb40118ca60c0c008803b08720104004924500ba13fc29d8095257a41ec03991370156026c46b40ab859e050493782090c122f1204dc095002201743298303007610e40049245008213fc29d92bd00e6120c42591371af2032c04c907b0592323416781a120d21aa415181b922e2037c2e28db91f4e3ffc7778ec50ac63c4a04ac01100ef194c61a800880bb0c0c008801386da0672008c0090022194c167906901961aa42a5800109161a4c0488449008215ec86286190ad2009c87a830300261434280813e80272f2c04d84ff083e22a403b40118022045404a80bf096e02f40ca83030906010432982cf01560174469903b0ad2094c35440118026025405f84b7017a002409081950606010400f83ff037a0a1400881050826100c0e880608023194c16780c511a61aa400890b50c3106f604a80bf017a007c08a84b7059e065418184830082194c349862303c206f4225837f083e11241ee809b81362f2a0dec095032a0b3c2b485e88027045404a80bf096e)) (q (ReplayFast.packedGroup 6 0x85c02d82a3021a39da02dc10302f20a7485b82170476135c0c184d5007a3b8c07f84d30a6214bc25d8c3d03521c2c3aa805b063a107c200831507c2227a18ace411c6a18bc73c42178476135c08181831dc603fc26884d31b4a36a46ad81a9042e0f8402d84cc853b060c26a8531053908ee11d84d702063b8c07f818309aa00f429884d104ee30f438185b5062909de13b8f8e862b03fc0bc8183020613542968531016702cc298852d0206135407f8179062a3bec0b78efe862b2e441748be7038a22ac7da42e985d23e42059cd8d1b2e35c405982f1915607145f3423b8a62463207fc4d5030614c40818f391e4235dc05890b71d2e04348c68e4a81f306b46a440b38166365c6b88ed91b4d02ce0b782e917223bfa058cd7702de3cb202dc05b04fa09cc26984d101660c540818fe1071a15444c5826109a6134405986571315016e08184d30a5e016c00485911fc9016e26b81031dc60c5429881570306135426884d300b609dc11d85510aaa03e407680b081f32a8c00889f681630bc410b816f1ab5016e269805b02060c54298815702f2060c268852d0a5e1274197838b071a15442aa80b1234e03146f840b18196048407682850ff202c419881eb039646c453740b181ea03fc05880f913ed0cc624f849d11ae100432587210b5d0cbe19681831b4a0a8c08680ed1ced0c9e6db859d1d850c6626884d30be5016e08184d10a62016c0c1929704ef3eb40b78da480b714c494b852f04ee0a1418a838d0aaa091c29881790306040c26b8ee300061c0c2da8319018a016c0b791431ae1016e70b8f2d00b63bfa18ccd4b02de379213bc1030a6214bc13b8105024210842c38eb0862b14b429881571385075e276838d0cad06de40481d717cd040e298852d036e040c4d481b5136d040e26a81b709a2135c298849d062a0e8c1c080c501920c640818d7d05aa35b46a89089003e35d218cc3a3019236541d180c905aa423c8f391371cd20434754431589a213541d18531093a0324184908f23ce44dc1878ea71cce04346c8430f836636da0dbc4d1036e13541d1830f0a620c642e580c906290c6638a83a28617172c2de830a836f14c40db82f913410c3e1878531036e048418c430f8a6206dc187831980120ed2187c531036e0be426b84d509a2134c18791b1163e0e8c9638a2b019207dc18acf2b036635f2188c3090b9616f479481b31af50c3e26884d32362262a185cf2902aa3cd2184c30902aa06746c843099f0606cc6cd430583ee223a08ec5dd023a04fa181c08919e50bde7cb8dab03723f72179cd5d02e2356202bcd5b1c82015c73b42f19cd6085c7d842ef85e20bbc0d981b11b0d0bc67a88d8303723d7a177cd7f02a63d4a176cd8b1eb206cc7b342e982de06cc7d742df8fc240fc4bf40b78cfa02da16dc5f1017d0b5616a8155033a365216acd9f03663e2211dc23b1f6236a40b78f92859b0b347b042cf83663e6a166cd8903663d5201ecee319a600f46c6423b84763e140ce8d92847706cc11d42bd95f2056e57b8aef0b562bc208fc5d1023e056a15dca05140e16ac50642b3836e0be456c4021931600845058553085626a205ac0b50d810ab61ab8324854f038c02a429f8232042c191849d053e0a9c22d863e854f0be46d5810d033e3ae47e992371f690a8e7e68fad246e3ad214fd0b30232116c31f82f91fb90a767ce8fd3036636ba14bcfd31f3a06cc0d881551b5e3fb41b08fba850f14b432341ff992e1302011c62b0bf20af4011419b8fc2066a0acc1f302b105b600481670586161c2dc808700aa038c63d8c430f7a1bdc232854b0aa2154c3f0807309020f9405791cb032104b638a848480e330bc03840878012041c043859101da162c744408788de041c004812d08a634242a382bb19fe31ec25086f70e0201cc3f087df010e347c0b6412d88a612cc28e844d08be1ef40ff812d0a9615442a981370a4e4b1c1e242658b16041c0768e7e84bf3cac79b816f1af9096e6d5816f1f6909562e5853c84a7022401d424d851e458a124c5cb020506f627883ad0b8a06f2047c4af011e2f2211dcd9d02aa36a2097c12f017d08e623f859f0b9d08de570815715b108d627f918a826304c423b83832389089600888de837b06f403e421f893a45620ded0eb0379086e00c824b0c6d074e87581d2842b002c1944209992e0152103cda71fae067c7d741e388be17c416186a10fba1b5c3978054829f12ac20c88752182150405084b4829b104c61c405580aa249406d895700a2270c28f812101da260407081f71ca1015606d89570a3e00444e3845f00aa04844c0814d0ebe221c4b6414d8022271c06d89570e6a271202ac9c900aa147a06dc51f040e01440a689c71386036c4e48815124a050404b88af102624fa0a6c51f02422604166851f029e24fc3f5814c829f0534008892500a2270c0fb82b301562714166851f017e19642f8896d0dc61d243698c8d0e8219a431681330826024a0a6c9c901b7078c028c51f00a2272406d892500ab015410340db841201444e4851f024226044d88475029a271c16c881701b624fc0a7830912da1f8491286308413255c1048981029a271c028880513910826090851e840f04844c040518a3e04844c0851f00a2249492289c708be0ad4177824d12da0824103896d12ae0a1403989bf01f6) (ReplayFast.packedGroup 6 0x2b9a04ec2250ab501f600485cf0a8211fa03ac41704aa22447ee407189160022027c8b70ea208ea025c121001100de1d684f100f9008e004846109f620f424485b08037047c08c40098036048c0258037004600240b3846f01ca315c2ca401b8aea197400d8583009611bc00d802308a637440cd86f68037197401b801b009e21c4025830708d5006e00d804f8096065200dc01b0046114c0398587020a02bc038404b8246217c32e802308a605b402780a7006e002403a800118021ef404c80d90096090c17e82211d85012e025809c80eb029c01184530aa21202027c04f006e0b2c00d814110a609f46178040809701d442f810508f60b9402580370596006c01191790d82140c202840b02a2032445340af9d82173475c40a7806e0b2c057902f0536048c13e8300813b012c01b865d1486064203ac85f0046114c0b680751d72021e2e68e9a80eb006c760404f806e065c053902e8097082c09140379a6a11ac02780370416012a038c07305e1013e00481670046114c2a983e4809700dc69a8023034a0cfc0434037806e012c17f800903fe15aa025c03708ca008c22983e503e6012c01b801b001219743ed8137009e02240c7827d0b49013e0118453003604cc7a3404b87ca34d401184530012262c1e7830d0aa63d241088655067900de69a846b0aea0f94011845303e600dc17280731a7a0bc437e8075020e394201bc3e5057e008c229800902ce050c2a9845f0fb605643de813708fa0364070809d08dd006e01180370036021a01bc123009605e401b865d090a04b404c871c806f012c0ba8179242a00dc06c802308a6006c0b6804b02ea05e416280710be22fbc10580cd1d3500de025817502f2057a00dc0f70246006c004804b02f200da00dc04b02f23c74438804b02c605d4066801b009e0f9401184530aa60664776401b819a012c0ba80230b66006c1f281991ddd06be001853a8097012c01181af0006060c044853b09f6048c063821701e215d20d7c1af0246403c17082910ce6446a0d7c1230096060c0638217038201cc2c382288333008c2298553034e3002027c83d0c2d012e091804f0332076419f81af0096050a0d7c33f0046002423e81af07ca0b1c8268c4101ca031417d41af8012059c0118453057206ba0ecc04f03b21fb413c802300363b720ecc04f03320764025c073020a34f41418bc30096027a0ecc04f0383008c2d9801b05063dea0ccc2fd05c60b8432e81990aea008c22981c103c106660cc81c1826e06120ccc45f24de0a72027c19903820b8c17282e10cba061409b81d924de013a0ecc02308a607842ba41c18b4206640c28301058e0b14956804b2242027a0ccc27d032b00242d240cd8046114c00480cd03e615aa074c22f0ee20ef2011cd350246008c0cc828101d219740ca854b0a6a232c1628bad1a7a1c6c2ee87ff053216340e08681047e213406c8c6b0df21f940a1847d1982128a0e0c1e30cb90666074865d032a152c011853502460a0c161845f03321a042f886a10fba1b5c6e8846e8333008c29a87ff0bba0a0c32e81950a06066401384dd031e01e40838c8118d5066601185350bba0a0c0ca863b0b0e04140cc83f522ee41ec08380ed04310666011865d08be14d41418397054630ea074c1950a9600240cc80e9052a008c13d81950a6a0cfc43883f50bba1ffc0b482510d02190c2db40e98332008c29a84a901d2099446c41a580120a520ccc199058a11aa0ccc02314c211aa0cacc8f004707640a1820502461974232847d035e0b7491987e50df2008c23784910132069493e8195040a1974091847d05ba06bc23292330fca404c011846f034a284c2a582c50df2124404c8199038106961f282c3058a1a2c37c90130922284c0d2872d03fa09f43a94199833209c615485da825b09f432f854b02590816004816702460c2413882c503b2081419f875303231f940c8430988de07640048123067e059c2328309206d0c5629184b085eb0adc16c82f519b61d1c2128bf6861341040c8430788de201c02a42f18b0e14a20e9cdb71fc206747e1404b830a063402592ac80fb074c03e42e989b62442160c3d70ec10ac6001904a845711841b38369091e032421d906e825b09f409641ab8356351a0cac2c7032a20ac171822b21390a8e09b829d88fa33a42374295887a2304228429385621bc437987310e921d6a0ecc12304ca19740ec8c170b0e0b0c970805484cb048c0ec865d0d360994183829284cb164420e82648527076407681070b0e041471d41d983b2197213bc1470075076609188cb0d36048c23d82e50d8242f447d807303b214dc0448593027e100401d425b861209da126c29505260a3c0c4822b031908ee017807e8207040c11d8fbd02aa3f5211dc1b102ca3eb2081cf9f1f0605c47c740b18b7e02c2031c1ad124100f61748da68007135c0818ee3007a1354268852d0a62127411d818522b23f847cb8f071e823ed400181a900c61c0c97e85b505e23f8a11dc10309aa14c40bd9089047502c60588f208477096c7cb40038582000a10dca3d0bee28ea10bc24d1a1903fe10980ee816713dc10d405b80c60cd201ec0ff02f2060c08184d709aa134429685311dc600f402d8277187a1c0c2da80b280b70a7411d81030306135485b805b09f2363202dc32d0476040c2688531093a))) (q (q (ReplayFast.packedGroup 6 0x1740cf81810276012c07b867102f614d48cd82670386046414781bb00d606da02ec0cd00e204ec07b805d030219dc338817b00be3d948cd92cf039624ca09dc0f7042a062408590b323de1b2c14f813a831306240c5821501ee071c02181728313062c10a80f723da0c4c025821b21c2136c96380c900ea03dc090892b139a0624101421b8316085407b8172831744fc067818b013d085609080f7042107f60fe8eae831704841d980f723b6062a0b7ce611ab605bc73541a78246041c070418ba3da062c1d9810504c644a4340413b834e04ec737819d1ce904ee0d3813b02a639aa0f1c3932389073602e819f83c605540d88fc080bb3e5c02e8fdc831b07340c640b581ca02d20b9c19f02e608540ce8db2833f3f747da819f1b5508560b8817283c73e5c0b5cf8902e23e8a0b0cf4102d6058479b418f83c6063a08fc11f124105860aa8e151e56378c77e83af011605820f1c1e302aa06c479840638712018a056c5430b1101760b28fb480af014c16a804980a613fc85b81af0bb6469c065804b019a107c2008049239212240569089255a061414282a1218609c2024c05309fe06bc2ed91a7083e100406580ed019a012c85b809f09fe06bc2ed828502fe05e40f790690b1619ac31088f9249a423a01ec0530b72017400a803d0b9616f403a82051e9500f603a805300ba00542dc8205035e000c27284ff0a0200f48f690b3065244fc3248ee3258e012402582850992111c6f88223048e015a02ec053042a086c02e822503063d8202ec21b042a014c02e8225820645241be405d843608542dc8053030608140d784ff00ba3ccc0aa8f26842b085410dc0cf00e9085602980750b72060c10281af09fe0c2c7b185bf1e2904f620f80538112014c08380f720ae012c09e89870393273414689dc827b04f46be85cb1b5504f609e85c90b963f741ae8fb51ece01640bf802f1dc504f67a085c71e8e0d8c78e8f2b02f2131c1c2833b1de900be0178c3d0e0a08ea029cf4901da415c029804b1d0e3f847bc863f01fe0f3412a405381120c9c7bc8107020a091c062808904ae36dc7438e271e2200b4029813503922efa07fc4e10c7e07dc11140358b9a045200ac01503a500ae00a802b1b3636940b88db0805700ac0a9819d1f7900ae7ea819f1f59005600a830f1fc1005600a80350452085410d822521123c34695807b1ac6042475f8ffd00321c4484a821102460fdc086915723da3a0c6fd8ee9107e00ac25d849d027a03fc847422580ce086e01a82151f3e479c753821b021a399a10dc035046a3e7a00ac0350452085440e8f9f09fe4a5c84880151f1e0b3c10d837f0a8a0892114cd19197e135415542259f1e0b3c166867d0443176c0d7421b9a5603341fe4215806a36446d8806789aa085484840358436364403d881d042247b46b584c30806359c2008ffd07ee048409183ed174634ac8ab8d4f211200d46b980190e22425409e8213016636d43cb806681671994059421b82a63f82108c339066e127410a420780860ab20e6c1cd02e206c472f41cd9cde055473241b79c8e055472441a785e6356a030c3650086033c8709269093a45642ef81b700c1063e0c78f3a8277067c0b88d5a80c304ec06481a7027e138c03041a789aa089a030c13b018a032482381cd00c206740b88db280c30df477182071b5601840cf8e1f1e76069c7ea41cd86fa05cc6cb8ee3040e3cb47d68e1700c2069e0e6849682e73f040a98d9e8277411c0b983a30626135426f84e30b1e0df41088219034e3f0c7e28ee1027637aa0d3c37d02e2069c7fa8f471dd606a451342198be63b8c24a8fe5043628c20d3c171034d08461be804b00f604844958203088e05c40c48b49034f0eb47fb4189849e2d041608ae682e7411c0b9800302bb06fc1be89a902ba24aa0b9d047212e135c09f837d018e05cc0f580f1128905761018447014605540b8819d1a9a042c6f0407b852e057403d8297008603240a1926917f504c614b80cf00f70a5c03d80cb009247b419491db093a06240a8407b9b5e01ec0a980c5043201bc8d3829723da42248488f431fd237dc7848ee5034e084203dc07b018a08648d38f391bda3f3c8448f030a7e3f3467880c500de001414b81310eb908667dd819d1fa5085e27d85411ed2009c072815f0286486a108c5c509e502ce2f080b2841f0e1400f4101841e19ac0804189a11245640c4420b8096261a102c4fb035d07560df81d513e107fe33b858a839f038c0e741fd9d52055475c41f380f242840a986028163194c08b403d862200f412d83110161078e7908f2502e23c7a0c6c18d1ce9063e79681651e41046631f82f90231063673581651cc1027604e915882bb42cc191810b064a12740ae8150802f063400b818e801308ac00441b7836e00220f0d06d001104c6098800883bb08e4004414d829a00220a7c14f001107660ee80088383202c00441b5a4c20022092c125001106962278008833721d4004419990ce00220cbc86b00110656404800883231524004416d90e600220b3c74b0011058e3af800882bf32340044159a26600220a1c713001105063908008826f1f440044133a48a0022096d06f0011048e23b80088243105400441078826002207bc4190011039623c800881c3123c00440cd891a0022057c4610011029e15989a9036a) (ReplayFast.packedGroup 6 0x1dc0478095168a2c640258fd3143e2bec3d1409580e601ec00080510626017403b808f0096087450f408f968e2d5c2fb87790e5d017603d800100e602b402e809516950176047804b00ba04cc048807b00022b8c58d8a2501630e9c3d940ad81220174028807b03c202fc07b84db05d2182429086b102a1017603d800100e6012c02e40918096024204acb470a9a2a62048c07b015e069c028831f000201cc02e91e520ad014603d800100e6012c02880af02b2069c2b9805c80a3012c03d800100e6024403b8a1f074e1e4c02840918122012c03d800100e62b8c58d83a700ba1ecc0998a24812301ec00089bd011f01cc39d804b12fd01ce4dc8063804201bc03d405d936625fc4de82e7056e26ea02bc73d0f25012601083d9083d011e20f807a805f018c6f181551bd5006e7f08fc302aa3e92001c01b002245bc00184fb01ee00bc09e85370261006e023801122de194c00184fb01ee00bc0d38077016242cc00d91490091006e85982270192006c02e4047802245bc329800320d20a3c14884fb01ee0c6409b802f050a14dc0c1817f02f2005403d90b3194e045c20f80570c9e3b8c13790b704be05bc0d48222800700448b7802f09f606bc039815f005e00448b790490006194c653402f804214e4098401d805e3b9a000c537003a012c037808f0002050414280b4800317742d187ff20ae152c00080e5003a012c0c886bb008e02bc2b785770ae6039c04a82d10bda052a023c091011e415c0c8804706ca136c0a380f30655024600e804b20ae0394037828504b2077426e876a808f023c083801d20ae022418180470249023e0729057032205b4070811304a50076090804b20ae064403785370112177404880b5011e007483c91770159023e0448091011d02d6044853720ae0644470849b015b04fc0a38850812303940ee8273050d023e0908107009601bc047812913120ad497080da811f415c18a812f0242041c025854b0322023c4c188590159023e090810720ae0c5429b854b000202240c88091016a21440a3813f027641ec073824d023a023a05ac12120ae024408385370bba152c000808900de45dc0ef824d016a0476169805e8123041c08285370ffe0c5482b854b00020224072804b03220c5c4b2862d0122064c08e84db213e0cac1c980951d91024629b85dd0ffe0c5482b854b00020224072810710a202440a380cd027e04ec8d5856f01ce44dc04a90c5039e015209dc5dd027e049492691aa824b0474065412181ca415c09085710aca03840b68191022604941db853710c904a619989ce824b0394070819120ae05b408981950ba6094a090c0db0322039482b816d01c2044c0af804b141e34c403c906082270ba484f814701e7064c065407383c2014a037c06f033206940398533004243045e7909f177901be037827b2182066c26c814e80df01bc2998021218203cc26d825281e712ac86081c101e60494887406f80de008429980f30276187c86084ab0a961634089846910ca0c4c09088c30252274c096c2c100a904a617a86b90fca25dc09686f910f10486255858d2182152c02580f3131626340a481208227430429980210286044c09480c904ed04ee0b385f100de04ec0a280f3218212ac2a5858d05ea25dc4e8812d856a04b20a2c0f3009643044c5854b0bfd04ee0b385f100de03cc860854b0bfe279a037c09900de04a6079804b078612ac2c68129024a04ec4c5814516ea0ad467f8b6c828b05144e8413b8786049409484ab0b1a43042a5804b02760bd40a4c983028b051402a413b8096263415b83c3024a04a44e9812d99fe0152092c0210a6608f48608231024a44841958252825312ac2c690c10a96012c079897712f2048617a8964822703cc86084ab18b647a4887866109b2059a037c06f00f203cc0258a0f1a620152037c0990a6600840a880cb0956044c03781c12355044e010853302a200ec07990c10956164c8f484a482073f247f3819d1b7903de09781e081bf3ed47e081b11f110356274851521da0062056c79309da2d6a02fc79300a90086010867d01ee048402f80ad01aa3f746d581b904223e5a06ac0d3042202da069c1b3036236ca05bcd9502a63e8a02fc02101ee19f40b9867500c20732010c0f700be048494b86710cee008409d80b7025a0e8c220837909a2034c4818525004d034e07682a700b902de064812101ee017c94b813b044d017e07b813b05de04842f7805e8043008407b813b016e0bba05dc2a51399008607b8121252e008205bc021015b04842f7406b9d7206c47604021827603dc01081fd00be19c4010813b01ee048403580bb015a089c03c80b704d60ad47ab8ef71a62092c56340b781ee04ec05b40ad8ce204ec05640bb8242017c3388021027603dc05d827502ae015205dc26b01ee02de0bd8226815b3d5c1f88f4e80d7017c33886770042012c07b80ad062e015413480e3036a01ac4c540ad809604844c1406b80aa25f41eb84570e5e055c473405f81ee04ec0e6405d9cae394c0aa8e54804304ec07b8227024204140b180cd00e204ec02580f7018e415488a80c902260354069805d0156037c0a4860d0892017c0c0818d031e02b40818c8f03da008407180bb03ee04a202fc0df0892052407b80b70482061c3038169004e12e43ff92cf02b90176064813b01ee)) (q (ReplayFast.packedGroup 6 0x20fc0f9400f8a2205cc284850d0a0a001c6d58ba71b7235d46de81b10b8236540078dbb097e199406a400f893a12a401092bf0c26107c191865303c20e4c1fe4009800600246d9800f001236cc6d580190046367c94b80091b6600646d580231b3e09140048db300f600840d7802b0ba636e46d5801f1aa100ae0048db3003236ac03d80231b3e2e9c003802b005a033485d402d80f600246d98021044100ae6d58021035e008c6cf8cbd0bb5008e19690b305a900660048db300f600840d785b9174e36ac00380af00460b5489f84d50032011c04f8d6102fe0fe409181f51ada11240e98d7d0bb600e41bc8497076e4bb2011c07b004200246d981af0b7236ac0338d952112424402282451aea35441d88db90ba60c3c6be9137041e027c0bf8d6c801f36ac28084fb09fe13f46ba8db91b3e040c12583ad07e2016a004c07b00123f74007913f2141006603380210f0e011c09181f501461042007c07b044e04247f390891e0e42447cb80310006428400c82ed01de1c440bf8213212a191477140098006002400782270366424408691371cd1003e0ce800e803f0ec4022400f800601ec89f90b307020084003876d021a30a4738804902f201c42dc817f1c8631640078e3d234e174c701801f002900260d980b700121b2c0f94009836602dc03d80210006107c6908173000e048c20083f722ae47b47fc83831bfa3bac844802b1e1e13240d6862e80073ae40018ea90012008c0018ea9005a3b040a981711ad23abc1038ebc805b008c0018ea90f8e20746b4819d1d5d008e0018ea9004600b401a8eaf033a033c6b44035805a008c00180671d51003e05785db24d20e4c13f800f001616b2016c0230702000c7548ec102a605c46b48eaf1d7a44ac1368021229202a47638ec91d8a12fc33284ef0bc2170428a85dd0f4a1e9c48580e91705008e0018ea9001300b475e40038626000c0268381006e00246b480310a6e00ec1ae8eaf00b200d4027807f1d8a3a3436e81750b6a3a4c45581c5004500de0018313036607f41b08d68806b016401b804c800700d40358002806b3b046e380351d3501ae0438ec0800703240358ec11ad2000c01883812192402c0e8404d80060134056c08900f501360018313009a01ac1b081fc809b3a6c1af83691d5e3b042bf85cd1c0a04540618dc6800735a40d980311d360924761803b020e000c6b483131d8204fc0d180ac80070d747578ab71d8a000c07e403b9d3635a401881b3062600ec42e8f6f02fe3a3443b84cf1b8e03147028bdb026900b61b18ec106ae3abc05883811d720d946b48059009a38ec016807f0dc21dc404381d081630d946b4804d1c7600b403880cd06ae3abc02c83631d8213ac75c8107188e31249008e8d098610b45c58e051d8a229422480b123fa0e6400783210b72171c0d083df0b0a3b0a026ceb906ae3abc1b18ec1009a02c41c083571d5e0d8c76084eb1d7202d476184bd0b8e07443b987a903b502d60268071188e31240688382816348041958e8d09b647f42e38ec2815b41ec74940a981ca09b48a486bc802f008403d80890a7200ec00b815081371c2423840919fc23f0c0b88ff480b7450c89a805a80f30054223819d00f206a407c407983563b42032c1e5171d018e0aa83ad075e384a02fc05f00ee0004048405f80c6017c03289d3056a01e44f385ab00a901e64e982b500aa31ec2a686fb12c61ddc08d80be808f018c023407780f6012c05480ad00ee0ad402a821d00f101de0228077026600044c6891d13060afc3148fd313020f5c63d84590f02026a056c04b016202b44c540b180ca01ec00089e7015b08240544079800201dc4e98d310582153403c831312c60eec07b40a980c601ec000804b1312017e3b4805e8147477409540a185d6368c4c34037870200da04ac07b0123008420f408f8c7e02a4727407385860ad44c5405d97f6050a028c0af034d012627f81ae808b012c02289bd009201741168051000201cc331841f218606444bf88bd011e015437689ba811f2b0474c8ac480bb014400080730cc6107c8618049085e06440768285011e2abc56089fd1496038c02e408f92aa210c02a405d83e23912024c0730092325c02e8bc716310176047805d009200040398c970e6a0ad402886631446107c54890c3101a34cc560408f80e6012464b8045168d012602e804500922c845ab8133016228b2024c05d008a01240ec82d7155501760228aeb00ba0124574405d808a2bac00080730d36023c570404992fe000402880730cc6107c0998073032200043298663218602e41f188bd01da0a144d080491446209c52f404982ae038c729404580ba011405786af00a201cc3318123020e012c048822d183e15cc42d91f70bb6177c13887f50c42495c050804925a6104407a80551b4625fa048ca1f00cb0b6402f404580ca01140258ae0808b01940228073192e012c574408f81c6198c2fb923110661f643bb83e903623d9c7f282331cf5019616c879305b201cc0228051168a2c6439d84ed03ae019432b8b3d14460e2408381111f2d0116329813300ba069c164845b008a0b640478b190f66288a047c1330ca601740d382c908b60874022c23715c2280c56c80e3014639a40228de280bb01cc357804b12fe0ad4173805716790146039807b00020144189809100ba) (ReplayFast.packedGroup 6 0xa000402a800718fa1be43a3800308b2038c6e986cf12e6058c4f04005800e001403b810700bd000600080030aad0006003800300aa11640008005002200240e489a91d1e041c3e7815f13c100260038005029a017a003c00300aa012c002898700de01dc4c48107192e260c4c5854d0022253c48e80bf057e17c404d400380aa0004071804b000e25f42cb80031315001e003802100aa000463e87010fbe0ad400b80070042000400489e313560044007400980aa1e4c44782d3051207dc53880090022002c05e8918801301543c9828914e231f437c87471ba6001400381070df61ddc22c89d1001a25dc0368960800f01540008c7d0df21d1c0098dd3002a00244bb80070f2500260048055000231f438087df056a005e5cd84f5135500560048013002e0152009c01102be002e02a8c7d0df21d1c4478757077d002602a80e30026002c004401380aa31f438087df0025002602a8001135a0c144978009002a2582009c05500021a4438c801512a5003e400892c801b00044d68801125d0026000881f04c2001e042841a800700441c84001809600044c080010096000c4c588830011000e0028051000e000c00680090ae6057c00880010096261c4c0891d131a0e7c31482df0ded00360018001009626044c480e3001702ac10040038002012c01080031311001e000804b1305000e000804b13060044000804b130224742a682bf129e0b6c04d40018006000400380090ae6003a003c0090ae615e4025800501ca065c0af810700fa001a000c003000a002c00081970aad000e004854b000a0154001800d032e31f437d873301c61e4c44787bd0512106c0fb89e3125e21fc04b8960801b000c005c0550012152c07184590f7a1b3c4f34003815e001400181a70125000e004857900aa0044001802101560c1407682231d01000e0088003001624b43b48567073d002e15a82e7077e223a001c3ed0022039403e8105000603ec182891a80130154005801300420014083805303c200240e4800d05820c4c8e48017860a0062006c9d1056a31ec38087df0df21d1c27a831b0f0a2b340f38a348013004c002805303c2041c010800b0096262c161815b002600140048013000a014c0f081070042002c8e483a30132003200ac281002d004e02e801300160054105401382b20324002801306b201d200ac16d002900664968c97125d00560ac8313000a04b40288057137d003e02a821d13c10036025807313160aec0fd82bc8017415c002400986c601d2003c0bb014100160078009000a4a5c0034005800a0bdc06980b6801301ec00384030011001e0078227000b001c002800f02e5001e03d92f50011001600d84d500f6008420f91ed23ba033c85991db0066032c02580cd070200340058005000e176c1d2801509f6469c03281df088a0de40608027030a006400481c5001616e407a84052242040413981e90be207fc157869b0926088c3da92e1021e1cac50289f703f20a4a003d1dd23b6002c002807b019a008420f81e3000e0fec004401b89aa01ec89f802122a206bc254841f23da477406790b323b6048c02580cd000e006c13f90f50011006e00680cb00f6008400580c1038a00a4324841f024606bc25482b1194e06fc00a812b237a10448908273007a023c07f84971c79006603c8202801f02b404480091ac6006400d81550626037c189800e803700640048d63003a006c0b5401d819e00246b18019001f060c0074019803200747cb40198012358c00c401d8012006e04a840500c100667da81651fba060c7b3401382a2004c26a807b1b5e3f4c7dd8f4500b206f47f880191fde006c7b7817f02a1006e7a28daf003a01ea00cc5d3042d003e7ae81551eb1002600480c70012032400480192292003c1b085dc801f002400c807b0042012400d817d1eea003c7b381b11eb1006e00c807b00420124003800900d20014066809507fa4524025826d0106006c0bb81eb09ce007c13981ef01da083401f804106f6046405381271ca1007e004801900f645240bb80f103d6008402480a90096003c075801f074606fc03a89a9130e1ecc4f8401f8096006403d80cd001201a400280a9000e45240bb81eb01d6008414280f1010602541fb83fd0a96087c04e837b22b2010431284a901ae1e7c06c80bf0f7a262c3c98a6e8037006403d80210092023200cc095001e002400c80df03063d7200cc00f0012073406480c70032007c2e9817b0035007e0228063004a388a00dc18100360e8c0df801f1c463c1c7718f410e9a3e5a00fc155005e3b6a00cc04b0012031c064800f00f6073406681230042060c0c082b1040a020c040817b082207ac078844104ba0e847b3828b014e047c0ea81f702c1003e004804300f60084895801f0032042c87080cf23da03740e3858f070212ec03a80c7019208640b8800e803f01ec1368060803301ec8958f371f8e033c7e084bf021647b406e83811dc2024406380c9035238744088dea801f37f47fa8e251dd6022c0d680a4801301ec00180090a2205cc00780191b5606c46ca851102e6008420f83ed080236f4844908f1aea1e5c0598dba8033000c0dc81531f2e04247f3801902723f9200cc1530042107c1f6908901663c1a007c0090a2205cc03d8003093a003c0dc81531f2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29043 : (runProg 6 (evenMask 217) (s29043,get4 s29043 0) p29043).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3907 := (m.poolC true [14] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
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
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h44 h64 h72 h76 h79 h80 h84 h88 h103 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29043 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4210 u15 15) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1266 29),Z5455,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2223,Z6162,Z2223,Z2223⟩,⟨Z2970,Z7037,Z2970,Z2970⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z4434,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨(R u84 Z1454 84),Z5603,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6454 u88 88),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R Z3100 u128 128),(R (R (R Z7277 u44 44) u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4694,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5754 u106 106),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2605 113),(R Z6622 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3458,(R Z7598 u44 44),Z3458,Z3458⟩⟩,⟨⟨(R u84 Z1031 84),(R (R (R Z5261 u15 15) u79 79) u106 106),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1924,Z5869,Z1924,Z1924⟩,⟨Z2781,(R Z6830 u28 28),Z2781,Z2781⟩,⟨Z3724,(R Z7734 u44 44),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4232 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1335,Z5480,Z1335,Z1335⟩,⟨(R Z2293 u76 76),Z6220,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3000,(R Z7148 u104 104),Z3000,Z3000⟩⟩,⟨⟨(R u14 Z265 14),(R Z4526 u106 106),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1493 93),(R Z5635 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),(R (R Z6502 u28 28) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3183,Z7353,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5213 u15 15) u79 79),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1754,(R Z5795 u103 103),Z1754,Z1754⟩,⟨Z2660,(R (R Z6670 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3540,(R (R Z7644 u88 88) u104 104),Z3540,Z3540⟩⟩,⟨⟨Z1095,(R (R (R Z5277 u15 15) u79 79) u103 103),Z1095,Z1095⟩,⟨(R Z1972 u104 104),Z6010,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2817,(R (R Z6856 u44 44) u104 104),Z2817,Z2817⟩,⟨Z3774,Z7757,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4318,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1357,Z5507,Z1357,Z1357⟩,⟨(R u109 Z2322 109),Z6280,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3031,(R Z7219 u104 104),Z3031,Z3031⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4586,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u29 Z1509 29),(R (R Z5680 u103 103) u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2525 49),Z6554,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3260 u128 128),(R (R Z7387 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u84 Z920 84),(R (R Z5229 u15 15) u79 79),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1818,(R (R Z5819 u103 103) u106 106),Z1818,Z1818⟩,⟨(R u113 Z2708 113),(R (R Z6708 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3596,(R (R (R (R Z7666 u64 64) u88 88) u104 104) u128 128),Z3596,Z3596⟩⟩,⟨⟨(R Z1145 u88 88),(R (R (R Z5293 u15 15) u79 79) u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2036,Z6066,Z2036,Z2036⟩,⟨Z2846,Z6907,Z2846,Z2846⟩,⟨Z3847,(R (R Z7786 u64 64) u128 128),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4362,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1404,(R Z5561 u103 103),Z1404,Z1404⟩,⟨(R u109 Z2357 109),Z6394,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3051,(R Z7249 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z4628 u103 103),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1580 93),(R (R Z5725 u103 103) u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2557 113),Z6588,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3353,(R (R Z7538 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z962,(R (R Z5245 u15 15) u79 79),Z962,Z962⟩,⟨Z1854,(R Z5844 u106 106),Z1854,Z1854⟩,⟨Z2762,(R (R Z6763 u64 64) u128 128),Z2762,Z2762⟩,⟨Z3651,(R (R Z7707 u28 28) u104 104),Z3651,Z3651⟩⟩,⟨⟨Z1191,(R (R Z5309 u15 15) u79 79),Z1191,Z1191⟩,⟨Z2156,Z6106,Z2156,Z2156⟩,⟨(R u49 Z2895 49),Z6995,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3880,(R (R (R Z7811 u64 64) u104 104) u128 128),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4216 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1287 93),Z5459,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2233,Z6178,Z2233,Z2233⟩,⟨Z2979,(R Z7099 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z4446,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R u29 Z1473 29),Z5613,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6462 u88 88) u104 104),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R Z3104 u128 128),(R (R Z7291 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4704,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5761 u103 103) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2615 113),(R Z6630 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3493,(R Z7612 u44 44),Z3493,Z3493⟩⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R Z5265 u15 15) u79 79),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1940,(R Z5907 u88 88),Z1940,Z1940⟩,⟨Z2785,(R Z6834 u28 28),Z2785,Z2785⟩,⟨Z3758,(R (R Z7740 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4238 u15 15) u79 79),Z35,Z35⟩,⟨Z1343,(R Z5485 u103 103),Z1343,Z1343⟩,⟨(R u45 Z2300 45),(R (R Z6230 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3005,(R (R Z7169 u64 64) u128 128),Z3005,Z3005⟩⟩,⟨⟨(R u72 Z277 72),Z4548,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1497 93),Z5645,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2512 113),(R Z6518 u28 28),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3207 u128 128),(R (R Z7361 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5217 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1762 u106 106),(R Z5799 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2665,Z6680,Z2665,Z2665⟩,⟨Z3550,(R Z7648 u88 88),Z3550,Z3550⟩⟩,⟨⟨Z1108,(R (R Z5281 u15 15) u79 79),Z1108,Z1108⟩,⟨(R Z1976 u104 104),(R (R Z6028 u64 64) u128 128),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2828,(R Z6860 u104 104),Z2828,Z2828⟩,⟨Z3799,(R (R Z7769 u44 44) u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4334,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1375,Z5522,Z1375,Z1375⟩,⟨(R u109 Z2328 109),(R (R Z6292 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3035,(R Z7229 u88 88),Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4594 u106 106),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1530 93),(R Z5688 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2529 49),Z6562,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3319,(R (R Z7397 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u84 Z924 84),(R (R Z5233 u15 15) u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1824,(R Z5824 u103 103),Z1824,Z1824⟩,⟨Z2731,(R Z6719 u88 88),Z2731,Z2731⟩,⟨Z3616,(R (R (R Z7681 u64 64) u88 88) u128 128),Z3616,Z3616⟩⟩,⟨⟨Z1154,(R (R (R Z5297 u15 15) u79 79) u106 106),Z1154,Z1154⟩,⟨Z2044,(R Z6074 u44 44),Z2044,Z2044⟩,⟨Z2853,(R Z6948 u28 28),Z2853,Z2853⟩,⟨Z3860,(R (R Z7796 u64 64) u128 128),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4384,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1409,(R Z5565 u103 103),Z1409,Z1409⟩,⟨Z2382,(R Z6406 u28 28),Z2382,Z2382⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R Z7256 u64 64) u128 128),(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4644 u103 103),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1592 93),(R Z5730 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2577 49),(R (R Z6598 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3375,Z7552,Z3375,Z3375⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z5249 u15 15) u79 79),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1864,(R Z5848 u106 106),Z1864,Z1864⟩,⟨Z2769,(R (R Z6778 u64 64) u128 128),Z2769,Z2769⟩,⟨Z3680,(R (R Z7712 u28 28) u44 44),Z3680,Z3680⟩⟩,⟨⟨(R Z1196 u88 88),Z5421,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2160 u44 44),(R Z6126 u28 28),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2928 113),Z7004,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3885,(R Z7819 u44 44),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4222 u15 15) u79 79) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1304,Z5463,Z1304,Z1304⟩,⟨Z2241,Z6194,Z2241,Z2241⟩,⟨Z2990,(R Z7126 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z227 65),Z4466,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1485 93),(R (R Z5625 u103 103) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2490 49),(R Z6474 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7325 u44 44),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4722,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5772 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,(R Z6644 u44 44),Z2628,Z2628⟩,⟨Z3500,(R (R Z7626 u64 64) u128 128),Z3500,Z3500⟩⟩,⟨⟨Z1042,(R (R (R Z5269 u15 15) u79 79) u103 103),Z1042,Z1042⟩,⟨Z1948,Z5962,Z1948,Z1948⟩,⟨Z2796,Z6843,Z2796,Z2796⟩,⟨Z3762,(R Z7744 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4246 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1348,(R Z5490 u106 106),Z1348,Z1348⟩,⟨(R u109 Z2314 109),(R Z6246 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3016,Z7178,Z3016,Z3016⟩⟩,⟨⟨Z292,(R Z4560 u103 103),Z292,Z292⟩,⟨(R u29 Z1501 29),Z5662,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2516 113),Z6536,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3232 u64 64),(R (R Z7370 u44 44) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5221 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1788,Z5805,Z1788,Z1788⟩,⟨(R u84 Z2670 84),Z6692,(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3564,(R Z7654 u88 88),Z3564,Z3564⟩⟩,⟨⟨Z1119,(R (R (R (R Z5285 u15 15) u79 79) u103 103) u106 106),Z1119,Z1119⟩,⟨Z1987,Z6035,Z1987,Z1987⟩,⟨(R Z2836 u103 103),Z6869,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3813,(R Z7773 u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z88,(R Z4342 u106 106),Z88,Z88⟩,⟨(R Z1385 u28 28),Z5537,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2332 45),Z6362,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3042,(R (R (R Z7237 u64 64) u88 88) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z441 65),Z4606,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1552 u78 78),Z5700,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2549 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3331,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z928,(R (R Z5237 u15 15) u79 79),Z928,Z928⟩,⟨Z1831,(R Z5831 u103 103),Z1831,Z1831⟩,⟨Z2748,(R (R Z6747 u64 64) u128 128),Z2748,Z2748⟩,⟨Z3633,(R (R Z7689 u28 28) u104 104),Z3633,Z3633⟩⟩,⟨⟨Z1161,(R (R Z5301 u15 15) u79 79),Z1161,Z1161⟩,⟨(R Z2055 u8 8),Z6088,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z2864 u64 64),(R (R Z6971 u28 28) u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩,⟨Z3868,(R (R Z7801 u44 44) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4392 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1440,Z5577,Z1440,Z1440⟩,⟨(R u45 Z2393 45),(R Z6422 u44 44),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3086,(R (R Z7264 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4666 u106 106),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5739,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2587 49),(R (R Z6604 u44 44) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3433,(R (R Z7567 u28 28) u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z5253 u15 15) u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1869 u104 104),Z5858,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2773,(R Z6810 u104 104),Z2773,Z2773⟩,⟨Z3691,(R Z7720 u28 28),Z3691,Z3691⟩⟩,⟨⟨Z1203,Z5427,Z1203,Z1203⟩,⟨Z2209,Z6136,Z2209,Z2209⟩,⟨Z2946,(R Z7012 u104 104),Z2946,Z2946⟩,⟨(R (R Z4194 u15 15) u79 79),(R (R (R Z7829 u44 44) u64 64) u128 128),(R (R Z4194 u15 15) u79 79),(R (R Z4194 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4226 u15 15) u79 79) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1328 u28 28),Z5471,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2285,(R Z6202 u104 104),Z2285,Z2285⟩,⟨(R Z2996 u106 106),(R Z7138 u44 44),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z247,Z4490,Z247,Z247⟩,⟨(R u93 Z1489 93),(R Z5631 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2495 49),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7336 u44 44) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z5209 u15 15) u79 79),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1735,(R (R Z5789 u103 103) u106 106),Z1735,Z1735⟩,⟨(R Z2652 u20 20),Z6656,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3527,(R (R Z7640 u28 28) u88 88),Z3527,Z3527⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5273 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1967,Z5990,Z1967,Z1967⟩,⟨Z2804,(R Z6849 u44 44),Z2804,Z2804⟩,⟨Z3767,(R Z7748 u44 44),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4251 u15 15) u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1353,Z5501,Z1353,Z1353⟩,⟨(R u109 Z2318 109),Z6260,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3026,Z7182,Z3026,Z3026⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),Z4576,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨(R u29 Z1505 29),Z5671,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2521 113),(R Z6544 u44 44),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3237,(R (R (R Z7376 u64 64) u104 104) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z5225 u15 15) u79 79),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1813 u103 103),Z5815,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u84 Z2674 84),(R (R Z6700 u64 64) u128 128),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3589,(R (R (R Z7660 u44 44) u88 88) u104 104),Z3589,Z3589⟩⟩,⟨⟨Z1140,(R (R (R Z5289 u15 15) u79 79) u103 103),Z1140,Z1140⟩,⟨Z2031,Z6050,Z2031,Z2031⟩,⟨Z2840,(R (R Z6880 u64 64) u128 128),Z2840,Z2840⟩,⟨Z3823,(R Z7780 u44 44),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4354,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1395,Z5549,Z1395,Z1395⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6378,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3047,(R (R Z7241 u28 28) u44 44),Z3047,Z3047⟩⟩,⟨⟨Z459,Z4616,Z459,Z459⟩,⟨(R u29 Z1557 29),(R Z5717 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2553 113),(R Z6576 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3339,Z7525,Z3339,Z3339⟩⟩,⟨⟨Z954,(R (R Z5241 u15 15) u79 79),Z954,Z954⟩,⟨Z1847,(R Z5839 u106 106),Z1847,Z1847⟩,⟨Z2754,Z6755,Z2754,Z2754⟩,⟨Z3642,(R (R (R Z7696 u28 28) u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨Z1172,(R (R Z5305 u15 15) u79 79),Z1172,Z1172⟩,⟨(R u109 Z2121 109),Z6096,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6982 u28 28),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩,⟨Z3876,(R Z7805 u104 104),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z141,Z4414,Z141,Z141⟩,⟨Z1446,Z5583,Z1446,Z1446⟩,⟨(R u109 Z2411 109),Z6438,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3093,(R Z7270 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u12 Z520 12),Z4676,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5748,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2591 49),(R Z6614 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3452,(R Z7585 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z5257 u15 15) u79 79),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u109 Z1905 109),Z5865,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2777,(R (R Z6822 u44 44) u88 88),Z2777,Z2777⟩,⟨Z3715,(R (R (R Z7726 u28 28) u64 64) u128 128),Z3715,Z3715⟩⟩,⟨⟨(R (R Z1224 u8 8) u20 20),Z5437,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2218,Z6146,Z2218,Z2218⟩,⟨Z2959,(R Z7017 u44 44),Z2959,Z2959⟩,⟨(R (R Z4202 u15 15) u79 79),(R (R Z7842 u64 64) u128 128),(R (R Z4202 u15 15) u79 79),(R (R Z4202 u15 15) u79 79)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4211 u15 15) u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1278,(R Z5456 u103 103),Z1278,Z1278⟩,⟨Z2224,Z6164,Z2224,Z2224⟩,⟨Z2972,(R (R Z7052 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z4436,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨(R u84 Z1457 84),Z5608,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6456 u88 88),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R Z3101 u128 128),Z7278,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4696,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5757,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2612 113),(R Z6624 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3488,(R (R Z7605 u44 44) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u84 Z1035 84),(R (R Z5262 u15 15) u79 79),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1931,Z5870,Z1931,Z1931⟩,⟨Z2782,(R (R Z6831 u28 28) u104 104),Z2782,Z2782⟩,⟨Z3735,Z7736,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4234 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1337,(R (R Z5481 u103 103) u106 106),Z1337,Z1337⟩,⟨(R (R Z2294 u76 76) u106 106),Z6222,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3002,(R (R (R Z7151 u64 64) u104 104) u128 128),Z3002,Z3002⟩⟩,⟨⟨(R u14 Z267 14),Z4540,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1494 93),(R Z5636 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2509 113),(R (R Z6506 u28 28) u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3202,(R Z7354 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),(R (R (R Z5214 u15 15) u79 79) u103 103),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨(R Z1759 u106 106),(R Z5796 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u84 Z2661 84),(R (R Z6672 u64 64) u128 128),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3545,(R (R Z7645 u44 44) u88 88),Z3545,Z3545⟩⟩,⟨⟨Z1101,(R (R (R Z5278 u15 15) u79 79) u106 106),Z1101,Z1101⟩,⟨(R Z1973 u104 104),Z6012,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2818,(R Z6857 u104 104),Z2818,Z2818⟩,⟨Z3793,(R (R Z7758 u64 64) u128 128),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4322,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1358,Z5508,Z1358,Z1358⟩,⟨(R u109 Z2324 109),Z6286,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3032,(R (R Z7226 u64 64) u128 128),Z3032,Z3032⟩⟩,⟨⟨(R u72 Z380 72),Z4588,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5681 u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2526 49),Z6556,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3261 u128 128),(R (R Z7391 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u84 Z921 84),(R (R Z5230 u15 15) u79 79),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1819,(R (R Z5820 u103 103) u106 106),Z1819,Z1819⟩,⟨(R u113 Z2713 113),(R (R Z6710 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3613,(R (R Z7667 u44 44) u88 88),Z3613,Z3613⟩⟩,⟨⟨(R Z1147 u88 88),(R (R (R Z5294 u15 15) u79 79) u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2038,Z6068,Z2038,Z2038⟩,⟨Z2847,(R Z6909 u104 104),Z2847,Z2847⟩,⟨Z3849,(R (R Z7790 u64 64) u128 128),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4364,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1406,(R Z5562 u103 103),Z1406,Z1406⟩,⟨(R u109 Z2358 109),(R (R Z6398 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3052,(R Z7250 u44 44),Z3052,Z3052⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4632 u103 103),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u93 Z1581 93),(R Z5726 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2558 113),Z6592,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3357,(R (R (R Z7545 u64 64) u104 104) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z5246 u15 15) u79 79),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1858,(R Z5845 u106 106),Z1858,Z1858⟩,⟨Z2763,Z6766,Z2763,Z2763⟩,⟨Z3672,(R (R Z7708 u28 28) u104 104),Z3672,Z3672⟩⟩,⟨⟨Z1192,(R (R Z5310 u15 15) u79 79),Z1192,Z1192⟩,⟨(R Z2157 u44 44),Z6114,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u49 Z2908 49),(R (R Z7000 u64 64) u128 128),(R u49 Z2908 49),(R u49 Z2908 49)⟩,⟨Z3881,(R (R (R Z7814 u64 64) u104 104) u128 128),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4218 u15 15) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1292 93),Z5460,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2235,Z6182,Z2235,Z2235⟩,⟨Z2983,(R (R Z7106 u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨(R u1 Z195 1),Z4456,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1477 29),Z5615,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u80 Z2468 80),(R (R Z6464 u88 88) u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7292 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z564 u79 79),Z4709,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5764 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),(R Z6636 u44 44),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3495,(R Z7616 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u84 Z1039 84),(R (R Z5266 u15 15) u79 79),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1941,Z5935,Z1941,Z1941⟩,⟨Z2786,(R (R (R Z6838 u28 28) u64 64) u128 128),Z2786,Z2786⟩,⟨Z3759,(R (R Z7741 u44 44) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4240 u15 15) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1344,(R Z5486 u103 103),Z1344,Z1344⟩,⟨(R u45 Z2302 45),(R (R Z6232 u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3006,Z7174,Z3006,Z3006⟩⟩,⟨⟨(R u72 Z285 72),Z4553,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1498 93),Z5652,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2513 113),(R Z6526 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3208 u128 128),(R Z7362 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5218 u15 15) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1763 u106 106),(R Z5801 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,(R (R Z6686 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3551,(R (R (R Z7651 u64 64) u88 88) u128 128),Z3551,Z3551⟩⟩,⟨⟨Z1111,(R (R Z5282 u15 15) u79 79),Z1111,Z1111⟩,⟨Z1978,Z6030,Z1978,Z1978⟩,⟨Z2831,(R (R (R Z6862 u64 64) u104 104) u128 128),Z2831,Z2831⟩,⟨Z3800,(R Z7770 u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4336,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1380,(R Z5524 u103 103),Z1380,Z1380⟩,⟨Z2329,Z6350,Z2329,Z2329⟩,⟨Z3037,(R (R Z7230 u88 88) u104 104),Z3037,Z3037⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z4596 u106 106),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1531 93),(R Z5692 u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2530 49),Z6564,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3320,(R Z7490 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z5234 u15 15) u79 79),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1825,(R Z5827 u103 103),Z1825,Z1825⟩,⟨Z2734,(R Z6723 u104 104),Z2734,Z2734⟩,⟨Z3618,(R (R (R Z7684 u64 64) u88 88) u128 128),Z3618,Z3618⟩⟩,⟨⟨Z1155,(R (R Z5298 u15 15) u79 79),Z1155,Z1155⟩,⟨(R Z2052 u8 8),Z6078,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2856,Z6950,Z2856,Z2856⟩,⟨Z3861,(R (R Z7797 u44 44) u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4386,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1410,(R Z5567 u106 106),Z1410,Z1410⟩,⟨(R u45 Z2383 45),Z6410,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3080,(R Z7257 u104 104),Z3080,Z3080⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4656 u106 106),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1594 93),(R Z5731 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2578 49),(R (R Z6599 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3382,(R (R Z7556 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨Z979,(R (R (R Z5250 u15 15) u79 79) u103 103),Z979,Z979⟩,⟨(R Z1865 u104 104),(R Z5849 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2770,Z6801,Z2770,Z2770⟩,⟨Z3682,(R (R Z7715 u28 28) u44 44),Z3682,Z3682⟩⟩,⟨⟨(R Z1197 u88 88),Z5422,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2162 u44 44),Z6130,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2933 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3886,(R Z7821 u44 44),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4223 u15 15) u79 79) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1307,Z5464,Z1307,Z1307⟩,⟨Z2273,Z6196,Z2273,Z2273⟩,⟨(R Z2993 u106 106),Z7133,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u65 Z232 65),Z4476,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1486 93),(R Z5626 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2491 49),(R Z6478 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7331 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4730,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1712,(R Z5773 u106 106),Z1712,Z1712⟩,⟨Z2645,(R (R (R Z6651 u44 44) u64 64) u128 128),Z2645,Z2645⟩,⟨Z3501,(R (R Z7629 u64 64) u128 128),Z3501,Z3501⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z5270 u15 15) u79 79) u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1956,Z5974,Z1956,Z1956⟩,⟨Z2797,Z6845,Z2797,Z2797⟩,⟨Z3763,(R Z7745 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4247 u15 15) u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1349,(R Z5493 u106 106),Z1349,Z1349⟩,⟨(R u109 Z2315 109),Z6254,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3017,Z7179,Z3017,Z3017⟩⟩,⟨⟨(R Z298 u78 78),(R Z4564 u106 106),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1502 29),(R Z5664 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2517 113),(R Z6538 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3233 u64 64),(R Z7371 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5222 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,Z5806,Z1789,Z1789⟩,⟨Z2671,Z6694,Z2671,Z2671⟩,⟨Z3566,(R Z7655 u88 88),Z3566,Z3566⟩⟩,⟨⟨Z1128,(R (R (R Z5286 u15 15) u79 79) u103 103),Z1128,Z1128⟩,⟨Z1996,Z6038,Z1996,Z1996⟩,⟨(R Z2837 u103 103),(R (R Z6873 u64 64) u128 128),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3816,(R Z7774 u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4344 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1388,Z5541,Z1388,Z1388⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6366,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3043,(R Z7238 u28 28),Z3043,Z3043⟩⟩,⟨⟨(R u65 Z446 65),Z4608,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1553,Z5701,Z1553,Z1553⟩,⟨(R u113 Z2550 113),(R Z6570 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3333,(R Z7517 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z934,(R (R Z5238 u15 15) u79 79),Z934,Z934⟩,⟨Z1834,(R Z5834 u103 103),Z1834,Z1834⟩,⟨Z2749,Z6748,Z2749,Z2749⟩,⟨Z3635,(R Z7691 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z1165,(R (R Z5302 u15 15) u79 79),Z1165,Z1165⟩,⟨(R Z2056 u8 8),Z6090,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2867,(R Z6973 u88 88),Z2867,Z2867⟩,⟨Z3873,(R (R (R (R Z7802 u44 44) u64 64) u104 104) u128 128),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4394 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1441 84),Z5578,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2394 45),Z6426,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3087,(R (R Z7265 u44 44) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4668 u106 106),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5742,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2588 49),(R Z6606 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3434,(R (R Z7570 u88 88) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z5254 u15 15) u79 79),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1870 u104 104),Z5860,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2774,Z6813,Z2774,Z2774⟩,⟨Z3694,(R Z7721 u28 28),Z3694,Z3694⟩⟩,⟨⟨Z1205,Z5430,Z1205,Z1205⟩,⟨(R Z2210 u44 44),(R Z6138 u104 104),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2947,(R Z7013 u104 104),Z2947,Z2947⟩,⟨(R (R Z4196 u15 15) u79 79),(R (R (R Z7831 u44 44) u64 64) u128 128),(R (R Z4196 u15 15) u79 79),(R (R Z4196 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4227 u15 15) u79 79) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1329 u28 28),Z5472,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6206 u44 44),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z2997 u106 106),Z7139,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u14 Z255 14),Z4502,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1490 93),(R Z5632 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3158,(R (R (R Z7342 u64 64) u88 88) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z5210 u15 15) u79 79),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1736,(R Z5790 u103 103),Z1736,Z1736⟩,⟨(R Z2653 u20 20),Z6658,(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨Z3528,(R (R Z7641 u28 28) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5274 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1968,Z5994,Z1968,Z1968⟩,⟨Z2807,Z6851,Z2807,Z2807⟩,⟨Z3769,(R Z7749 u44 44),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4252 u15 15) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1354,Z5503,Z1354,Z1354⟩,⟨(R u109 Z2319 109),(R Z6262 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3028,(R (R Z7187 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨(R Z323 u8 8),Z4578,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5672 u103 103),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨Z2522,Z6546,Z2522,Z2522⟩,⟨Z3255,(R Z7377 u44 44),Z3255,Z3255⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z5226 u15 15) u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1814 u103 103),Z5816,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2675,Z6702,Z2675,Z2675⟩,⟨Z3591,(R (R Z7661 u88 88) u104 104),Z3591,Z3591⟩⟩,⟨⟨(R Z1142 u88 88),(R (R (R Z5290 u15 15) u79 79) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2032,(R Z6054 u88 88),Z2032,Z2032⟩,⟨Z2841,(R (R Z6882 u64 64) u128 128),Z2841,Z2841⟩,⟨Z3827,(R (R (R Z7781 u44 44) u64 64) u128 128),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4356,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1400,Z5550,Z1400,Z1400⟩,⟨(R u45 Z2337 45),Z6382,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3048,(R Z7244 u28 28),Z3048,Z3048⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4618,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1564 29),Z5719,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2554 113),Z6578,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3341,(R (R Z7530 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z5242 u15 15) u79 79),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1848,(R Z5841 u106 106),Z1848,Z1848⟩,⟨Z2757,(R Z6756 u104 104),Z2757,Z2757⟩,⟨Z3644,(R (R Z7697 u28 28) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z1186,(R (R Z5306 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u109 Z2122 109),(R (R Z6098 u64 64) u128 128),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R Z6984 u28 28) u104 104),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,⟨Z3877,(R Z7806 u104 104),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4418,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u84 Z1448 84),(R Z5591 u106 106),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2420 109),Z6442,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3094,(R (R (R Z7271 u64 64) u104 104) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u12 Z522 12),Z4682,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5751,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2602 113),(R Z6616 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3454,(R Z7589 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z5258 u15 15) u79 79),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u109 Z1906 109),Z5866,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2778,(R Z6825 u88 88),Z2778,Z2778⟩,⟨Z3716,(R (R (R Z7729 u28 28) u64 64) u128 128),Z3716,Z3716⟩⟩,⟨⟨(R (R Z1226 u8 8) u20 20),Z5442,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2219,Z6150,Z2219,Z2219⟩,⟨Z2962,Z7022,Z2962,Z2962⟩,⟨(R (R Z4204 u15 15) u79 79),(R (R Z7845 u64 64) u128 128),(R (R Z4204 u15 15) u79 79),(R (R Z4204 u15 15) u79 79)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4212 u15 15) u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1281 93),(R Z5457 u106 106),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2225,(R (R Z6168 u64 64) u128 128),Z2225,Z2225⟩,⟨Z2973,(R (R Z7067 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u72 Z180 72),(R Z4442 u106 106),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1462 u76 76),(R Z5609 u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6458 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3102,(R (R Z7282 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4700,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5759,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),(R (R (R Z6626 u64 64) u104 104) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3489,(R Z7608 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R Z5263 u15 15) u79 79),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1936,Z5871,Z1936,Z1936⟩,⟨Z2783,(R (R Z6832 u28 28) u44 44),Z2783,Z2783⟩,⟨Z3738,Z7738,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4235 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1341,(R Z5482 u103 103),Z1341,Z1341⟩,⟨(R u45 Z2297 45),Z6226,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3003,(R (R Z7162 u64 64) u128 128),Z3003,Z3003⟩⟩,⟨⟨(R Z270 u8 8),Z4542,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1495 93),Z5642,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2510 113),(R Z6510 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3205 u128 128),Z7356,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z830,(R (R (R Z5215 u15 15) u79 79) u106 106),Z830,Z830⟩,⟨(R Z1760 u106 106),(R Z5797 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u84 Z2663 84),Z6674,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3546,(R Z7646 u88 88),Z3546,Z3546⟩⟩,⟨⟨Z1105,(R (R Z5279 u15 15) u79 79),Z1105,Z1105⟩,⟨(R Z1974 u104 104),Z6014,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2820,(R Z6858 u104 104),Z2820,Z2820⟩,⟨Z3794,(R (R Z7762 u64 64) u128 128),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4330,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1359,Z5511,Z1359,Z1359⟩,⟨(R u109 Z2325 109),Z6288,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3033,(R (R Z7227 u28 28) u88 88),Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4590 u103 103),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1527 93),(R Z5685 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2527 49),Z6558,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3263,(R (R Z7394 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z5231 u15 15) u79 79),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1821,(R (R Z5821 u103 103) u106 106),Z1821,Z1821⟩,⟨(R u113 Z2719 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3614,(R (R (R (R Z7672 u44 44) u64 64) u88 88) u128 128),Z3614,Z3614⟩⟩,⟨⟨Z1148,(R (R (R Z5295 u15 15) u79 79) u106 106),Z1148,Z1148⟩,⟨Z2041,(R Z6070 u104 104),Z2041,Z2041⟩,⟨Z2850,(R (R Z6916 u64 64) u128 128),Z2850,Z2850⟩,⟨Z3854,(R (R Z7793 u64 64) u128 128),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4366,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1407,(R Z5563 u103 103),Z1407,Z1407⟩,⟨(R u109 Z2363 109),(R (R Z6400 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3054,Z7251,Z3054,Z3054⟩⟩,⟨⟨(R u12 Z475 12),(R Z4636 u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1583 93),(R Z5727 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2575,Z6594,Z2575,Z2575⟩,⟨Z3359,(R Z7546 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z5247 u15 15) u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1859,(R Z5846 u106 106),Z1859,Z1859⟩,⟨Z2764,Z6770,Z2764,Z2764⟩,⟨Z3674,(R (R Z7709 u28 28) u104 104),Z3674,Z3674⟩⟩,⟨⟨Z1193,(R (R Z5311 u15 15) u79 79),Z1193,Z1193⟩,⟨(R Z2158 u44 44),Z6118,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2921 113),(R Z7001 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3882,(R (R (R Z7816 u64 64) u104 104) u128 128),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4219 u15 15) u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1293 93),Z5461,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2236,(R Z6186 u88 88),Z2236,Z2236⟩,⟨Z2985,(R (R Z7110 u88 88) u104 104),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z221 65),Z4458,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5616,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u80 Z2474 80),(R (R Z6468 u44 44) u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7319 u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u12 Z567 12),Z4716,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5765 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),(R Z6638 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3496,Z7618,Z3496,Z3496⟩⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R (R Z5267 u15 15) u79 79),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1943,Z5939,Z1943,Z1943⟩,⟨Z2787,(R Z6840 u104 104),Z2787,Z2787⟩,⟨Z3760,(R Z7742 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4242 u15 15) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1346,(R Z5487 u103 103),Z1346,Z1346⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6238,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3009,Z7175,Z3009,Z3009⟩⟩,⟨⟨(R u72 Z286 72),Z4556,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1499 93),Z5654,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z6532 u28 28) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3209,Z7364,Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5219 u15 15) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,Z5803,Z1765,Z1765⟩,⟨(R u84 Z2667 84),(R (R Z6688 u64 64) u128 128),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3559,(R (R Z7652 u88 88) u104 104),Z3559,Z3559⟩⟩,⟨⟨Z1114,(R (R Z5283 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1983,Z6032,Z1983,Z1983⟩,⟨(R Z2834 u103 103),(R Z6863 u44 44),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3803,(R Z7771 u104 104),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4338 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1382 u28 28),Z5526,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2330 45),(R Z6354 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3038,(R (R Z7231 u44 44) u88 88),Z3038,Z3038⟩⟩,⟨⟨(R u65 Z434 65),Z4602,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1533 93),Z5695,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2531 49),(R (R Z6566 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3325,(R (R Z7501 u28 28) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z926,(R (R Z5235 u15 15) u79 79),Z926,Z926⟩,⟨Z1828,(R Z5828 u103 103),Z1828,Z1828⟩,⟨Z2742,Z6725,Z2742,Z2742⟩,⟨Z3619,(R (R (R Z7687 u64 64) u88 88) u128 128),Z3619,Z3619⟩⟩,⟨⟨Z1158,(R (R Z5299 u15 15) u79 79),Z1158,Z1158⟩,⟨(R Z2053 u8 8),Z6082,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2859,(R (R Z6958 u64 64) u128 128),Z2859,Z2859⟩,⟨Z3864,(R (R Z7798 u44 44) u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4388,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1411,(R Z5568 u106 106),Z1411,Z1411⟩,⟨(R u45 Z2384 45),Z6414,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3081,(R Z7258 u44 44),Z3081,Z3081⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4660 u106 106),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R Z1604 u79 79),(R Z5732 u106 106),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2579 49),(R (R Z6600 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3385,(R (R Z7560 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨Z980,(R (R (R Z5251 u15 15) u79 79) u106 106),Z980,Z980⟩,⟨(R Z1866 u104 104),(R Z5852 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2771,(R (R Z6805 u64 64) u128 128),Z2771,Z2771⟩,⟨Z3689,(R (R Z7716 u28 28) u44 44),Z3689,Z3689⟩⟩,⟨⟨(R Z1198 u88 88),(R Z5423 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,Z6132,Z2189,Z2189⟩,⟨(R u113 Z2934 113),(R (R Z7009 u44 44) u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨(R (R Z3907 u15 15) u79 79),(R (R (R Z7822 u44 44) u64 64) u128 128),(R (R Z3907 u15 15) u79 79),(R (R Z3907 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4224 u15 15) u79 79) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1316,(R Z5466 u106 106),Z1316,Z1316⟩,⟨Z2274,Z6198,Z2274,Z2274⟩,⟨Z2994,(R (R Z7136 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z233 65),Z4478,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1487 93),(R Z5627 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2492 49),(R Z6480 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7332 u28 28) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4732,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1723,Z5784,Z1723,Z1723⟩,⟨(R Z2650 u20 20),(R (R (R Z6652 u44 44) u64 64) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3505,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5271 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1957,Z5978,Z1957,Z1957⟩,⟨Z2801,(R (R Z6847 u64 64) u128 128),Z2801,Z2801⟩,⟨Z3764,(R Z7746 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4248 u15 15) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1350,Z5496,Z1350,Z1350⟩,⟨(R u109 Z2316 109),Z6256,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3018,(R Z7180 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z300,Z4572,Z300,Z300⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5668,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2518 113),(R Z6540 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3234 u64 64),(R Z7372 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5223 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1791,Z5811,Z1791,Z1791⟩,⟨(R u84 Z2672 84),Z6696,(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3569,(R Z7656 u88 88),Z3569,Z3569⟩⟩,⟨⟨Z1138,(R (R (R Z5287 u15 15) u79 79) u103 103),Z1138,Z1138⟩,⟨Z1998,Z6040,Z1998,Z1998⟩,⟨(R Z2838 u103 103),Z6875,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3817,(R (R (R Z7775 u64 64) u104 104) u128 128),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4350,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1391,Z5542,Z1391,Z1391⟩,⟨(R u45 Z2334 45),Z6368,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3044,(R Z7239 u28 28),Z3044,Z3044⟩⟩,⟨⟨(R u65 Z447 65),Z4612,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1554 29),Z5708,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2551 113),(R Z6572 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3335,(R (R (R Z7521 u28 28) u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z936,(R (R (R Z5239 u15 15) u79 79) u103 103),Z936,Z936⟩,⟨Z1837,(R Z5835 u103 103),Z1837,Z1837⟩,⟨Z2750,Z6751,Z2750,Z2750⟩,⟨Z3639,(R Z7692 u28 28),Z3639,Z3639⟩⟩,⟨⟨Z1167,(R (R Z5303 u15 15) u79 79),Z1167,Z1167⟩,⟨Z2083,Z6092,Z2083,Z2083⟩,⟨(R (R Z2887 u104 104) u128 128),(R (R Z6974 u88 88) u104 104),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩,⟨Z3874,(R Z7803 u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4406,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1443,Z5579,Z1443,Z1443⟩,⟨(R u45 Z2396 45),Z6430,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3088,(R Z7266 u104 104),Z3088,Z3088⟩⟩,⟨⟨Z512,(R Z4670 u106 106),Z512,Z512⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5745,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2589 49),(R Z6610 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3437,(R (R (R Z7577 u64 64) u88 88) u128 128),Z3437,Z3437⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z5255 u15 15) u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u45 Z1873 45),Z5862,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2775,(R (R Z6817 u64 64) u128 128),Z2775,Z2775⟩,⟨Z3708,(R (R (R Z7722 u28 28) u64 64) u128 128),Z3708,Z3708⟩⟩,⟨⟨Z1210,Z5434,Z1210,Z1210⟩,⟨(R Z2212 u44 44),(R Z6140 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2949,(R (R (R Z7015 u64 64) u104 104) u128 128),Z2949,Z2949⟩,⟨(R (R Z4198 u15 15) u79 79),(R (R Z7836 u64 64) u128 128),(R (R Z4198 u15 15) u79 79),(R (R Z4198 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4228 u15 15) u79 79) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1330 u28 28),(R Z5474 u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6210,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R Z2998 u106 106),(R (R Z7144 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u14 Z256 14),Z4510,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1491 93),(R Z5633 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2506 113),(R Z6494 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3181 u64 64),(R (R Z7346 u28 28) u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z5211 u15 15) u79 79),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1737,(R Z5792 u103 103),Z1737,Z1737⟩,⟨(R Z2654 u20 20),Z6662,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨Z3531,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5275 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1969,(R Z5998 u104 104),Z1969,Z1969⟩,⟨Z2810,Z6853,Z2810,Z2810⟩,⟨Z3771,(R (R (R Z7753 u44 44) u64 64) u128 128),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4314,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1355,Z5504,Z1355,Z1355⟩,⟨(R u109 Z2320 109),Z6270,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3029,(R (R Z7214 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨(R u72 Z329 72),Z4580,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1507 29),(R Z5673 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2523 49),Z6550,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3258 u128 128),(R (R (R Z7382 u44 44) u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5227 u15 15) u79 79) u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1815,(R (R Z5817 u103 103) u106 106),Z1815,Z1815⟩,⟨(R u49 Z2682 49),Z6704,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3594,(R (R Z7662 u88 88) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R Z1143 u88 88),(R (R (R Z5291 u15 15) u79 79) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2033,(R Z6058 u28 28),Z2033,Z2033⟩,⟨Z2843,(R (R Z6883 u64 64) u128 128),Z2843,Z2843⟩,⟨Z3829,Z7782,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4358,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1401,Z5555,Z1401,Z1401⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6386,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3049,(R (R (R Z7247 u28 28) u64 64) u128 128),Z3049,Z3049⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4624 u103 103) u106 106),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1566 29),Z5721,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2555 113),Z6582,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3351,Z7533,Z3351,Z3351⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z5243 u15 15) u79 79),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1852,(R Z5842 u106 106),Z1852,Z1852⟩,⟨Z2758,Z6758,Z2758,Z2758⟩,⟨Z3645,(R (R (R Z7704 u28 28) u64 64) u128 128),Z3645,Z3645⟩⟩,⟨⟨Z1187,(R (R Z5307 u15 15) u79 79),Z1187,Z1187⟩,⟨(R u109 Z2128 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z6987 u28 28),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨Z3878,(R (R (R Z7807 u64 64) u104 104) u128 128),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4422,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u84 Z1450 84),(R Z5601 u106 106),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2435,(R (R Z6446 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3098,(R Z7272 u44 44),Z3098,Z3098⟩⟩,⟨⟨Z554,Z4684,Z554,Z554⟩,⟨(R u80 Z1638 80),Z5752,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2603 113),(R Z6618 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3455,(R (R Z7596 u64 64) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z5259 u15 15) u79 79),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u109 Z1917 109),Z5867,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2779,(R (R (R Z6828 u64 64) u88 88) u128 128),Z2779,Z2779⟩,⟨Z3719,(R (R (R Z7731 u28 28) u64 64) u128 128),Z3719,Z3719⟩⟩,⟨⟨Z1254,(R Z5446 u103 103),Z1254,Z1254⟩,⟨Z2220,Z6154,Z2220,Z2220⟩,⟨Z2965,(R (R Z7026 u64 64) u128 128),Z2965,Z2965⟩,⟨(R (R Z4206 u15 15) u79 79),(R (R Z7848 u64 64) u128 128),(R (R Z4206 u15 15) u79 79),(R (R Z4206 u15 15) u79 79)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4214 u15 15) u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u93 Z1286 93),Z5458,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2230,Z6170,Z2230,Z2230⟩,⟨Z2976,Z7082,Z2976,Z2976⟩⟩,⟨⟨(R u84 Z183 84),(R Z4444 u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u29 Z1468 29),(R Z5610 u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6460 u88 88),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R Z3103 u128 128),(R (R Z7286 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R Z562 u76 76),Z4702,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5760,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),(R (R (R Z6628 u64 64) u104 104) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3491,(R (R (R Z7611 u64 64) u104 104) u128 128),Z3491,Z3491⟩⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z5264 u15 15) u79 79),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1937,Z5899,Z1937,Z1937⟩,⟨Z2784,(R Z6833 u28 28),Z2784,Z2784⟩,⟨Z3756,Z7739,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4236 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1342,(R Z5484 u103 103),Z1342,Z1342⟩,⟨(R u45 Z2298 45),Z6228,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3004,(R (R Z7166 u64 64) u128 128),Z3004,Z3004⟩⟩,⟨⟨(R u72 Z276 72),Z4546,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1496 93),Z5644,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2511 113),(R Z6514 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3206 u128 128),Z7357,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5216 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,(R Z5798 u106 106),Z1761,Z1761⟩,⟨(R u84 Z2664 84),Z6676,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3547,(R Z7647 u88 88),Z3547,Z3547⟩⟩,⟨⟨Z1107,(R (R Z5280 u15 15) u79 79),Z1107,Z1107⟩,⟨Z1975,(R (R Z6026 u64 64) u128 128),Z1975,Z1975⟩,⟨Z2822,(R Z6859 u104 104),Z2822,Z2822⟩,⟨Z3795,(R (R Z7765 u64 64) u128 128),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4332,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1360,Z5521,Z1360,Z1360⟩,⟨(R u109 Z2326 109),(R (R Z6290 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3034,(R Z7228 u88 88),Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4592 u103 103),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1528 93),(R Z5687 u106 106),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2528 49),Z6560,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3318,(R (R Z7396 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z5232 u15 15) u79 79),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1822,(R (R Z5822 u103 103) u106 106),Z1822,Z1822⟩,⟨(R u113 Z2720 113),Z6717,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3615,(R (R (R Z7677 u64 64) u88 88) u128 128),Z3615,Z3615⟩⟩,⟨⟨Z1149,(R (R (R Z5296 u15 15) u79 79) u106 106),Z1149,Z1149⟩,⟨Z2042,(R Z6072 u104 104),Z2042,Z2042⟩,⟨Z2852,(R (R Z6931 u64 64) u128 128),Z2852,Z2852⟩,⟨Z3857,(R (R Z7795 u64 64) u128 128),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4382,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1408,(R Z5564 u103 103),Z1408,Z1408⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z6402 u88 88),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),Z7252,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4640 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u93 Z1590 93),(R Z5728 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2576 49),Z6596,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3373,(R (R (R Z7551 u44 44) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z5248 u15 15) u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1860,(R Z5847 u106 106),Z1860,Z1860⟩,⟨Z2768,Z6774,Z2768,Z2768⟩,⟨Z3675,(R (R (R (R Z7711 u28 28) u64 64) u104 104) u128 128),Z3675,Z3675⟩⟩,⟨⟨(R Z1195 u88 88),(R (R Z5312 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2159 u44 44),(R Z6122 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2927 113),Z7003,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3883,(R (R (R Z7817 u64 64) u104 104) u128 128),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4220 u15 15) u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1299 93),Z5462,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2238,(R Z6190 u28 28),Z2238,Z2238⟩,⟨Z2987,(R (R (R Z7117 u64 64) u88 88) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z226 65),Z4462,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1484 93),(R Z5618 u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6470 u88 88),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7323,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4720,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5770 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2626,(R Z6640 u44 44),Z2626,Z2626⟩,⟨Z3498,(R (R Z7622 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R (R Z5268 u15 15) u79 79),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1945,Z5954,Z1945,Z1945⟩,⟨Z2795,(R Z6841 u44 44),Z2795,Z2795⟩,⟨Z3761,(R Z7743 u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4245 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1347,(R Z5489 u106 106),Z1347,Z1347⟩,⟨(R u109 Z2313 109),Z6242,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3011,(R Z7176 u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u72 Z289 72),(R Z4558 u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1500,(R Z5655 u103 103),Z1500,Z1500⟩,⟨(R u113 Z2515 113),Z6534,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3211,(R (R Z7369 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5220 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1770,Z5804,Z1770,Z1770⟩,⟨(R u84 Z2669 84),Z6690,(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3560,(R (R Z7653 u44 44) u88 88),Z3560,Z3560⟩⟩,⟨⟨Z1117,(R (R Z5284 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1984,Z6034,Z1984,Z1984⟩,⟨Z2835,(R (R (R Z6868 u44 44) u64 64) u128 128),Z2835,Z2835⟩,⟨Z3811,(R Z7772 u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4340 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1384 u28 28),Z5531,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2331 45),(R Z6358 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3041,(R Z7235 u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u65 Z440 65),Z4604,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1535 93),Z5697,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2532 49),(R (R Z6567 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3328,(R Z7503 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z927,(R (R Z5236 u15 15) u79 79),Z927,Z927⟩,⟨Z1830,(R Z5830 u103 103),Z1830,Z1830⟩,⟨Z2743,Z6726,Z2743,Z2743⟩,⟨Z3620,(R Z7688 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z1160,(R (R Z5300 u15 15) u79 79),Z1160,Z1160⟩,⟨(R Z2054 u8 8),Z6086,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R Z2861 u64 64),(R Z6960 u28 28),(R Z2861 u64 64),(R Z2861 u64 64)⟩,⟨Z3866,(R (R Z7799 u44 44) u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4390 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1412,(R Z5570 u106 106),Z1412,Z1412⟩,⟨(R u45 Z2385 45),(R Z6418 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3082,Z7259,Z3082,Z3082⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4662 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1606,(R Z5734 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2586 49),(R (R Z6602 u44 44) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3432,(R (R Z7563 u64 64) u128 128),Z3432,Z3432⟩⟩,⟨⟨Z988,(R (R Z5252 u15 15) u79 79),Z988,Z988⟩,⟨(R Z1867 u104 104),Z5855,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2772,Z6809,Z2772,Z2772⟩,⟨Z3690,(R (R (R (R Z7717 u28 28) u44 44) u64 64) u128 128),Z3690,Z3690⟩⟩,⟨⟨(R Z1199 u88 88),Z5426,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2203,Z6134,Z2203,Z2203⟩,⟨Z2942,(R Z7011 u104 104),Z2942,Z2942⟩,⟨Z3963,(R (R (R Z7826 u44 44) u64 64) u128 128),Z3963,Z3963⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4225 u15 15) u79 79) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1327,Z5469,Z1327,Z1327⟩,⟨Z2276,Z6200,Z2276,Z2276⟩,⟨(R Z2995 u106 106),(R Z7137 u104 104),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z244,(R Z4486 u106 106),Z244,Z244⟩,⟨(R u93 Z1488 93),(R Z5629 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2494 49),(R Z6486 u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7335 u88 88) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z5208 u15 15) u79 79),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1734,Z5788,Z1734,Z1734⟩,⟨(R Z2651 u20 20),Z6654,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3506,(R (R Z7638 u28 28) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5272 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1960,(R Z5982 u88 88),Z1960,Z1960⟩,⟨Z2802,(R Z6848 u104 104),Z2802,Z2802⟩,⟨Z3765,(R (R (R Z7747 u64 64) u104 104) u128 128),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4250 u15 15) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1351,Z5498,Z1351,Z1351⟩,⟨(R u109 Z2317 109),Z6258,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3023,(R Z7181 u44 44),Z3023,Z3023⟩⟩,⟨⟨Z316,Z4574,Z316,Z316⟩,⟨(R u29 Z1504 29),Z5670,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2519 113),(R Z6542 u44 44),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3235 u64 64),(R Z7374 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z883,(R (R Z5224 u15 15) u79 79),Z883,Z883⟩,⟨(R Z1812 u103 103),Z5813,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u84 Z2673 84),(R (R Z6698 u64 64) u128 128),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3572,(R (R (R Z7659 u64 64) u88 88) u128 128),Z3572,Z3572⟩⟩,⟨⟨Z1139,(R (R (R Z5288 u15 15) u79 79) u103 103),Z1139,Z1139⟩,⟨Z2001,Z6046,Z2001,Z2001⟩,⟨(R Z2839 u103 103),(R (R Z6877 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3821,(R Z7776 u44 44),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4352,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1394,Z5547,Z1394,Z1394⟩,⟨(R u45 Z2335 45),(R Z6374 u44 44),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3046,(R (R Z7240 u28 28) u104 104),Z3046,Z3046⟩⟩,⟨⟨Z455,Z4614,Z455,Z455⟩,⟨(R u29 Z1555 29),Z5713,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),(R Z6574 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3337,Z7522,Z3337,Z3337⟩⟩,⟨⟨Z953,(R (R (R Z5240 u15 15) u79 79) u106 106),Z953,Z953⟩,⟨Z1846,(R Z5837 u103 103),Z1846,Z1846⟩,⟨Z2751,Z6754,Z2751,Z2751⟩,⟨Z3641,(R Z7695 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z1170,(R (R Z5304 u15 15) u79 79),Z1170,Z1170⟩,⟨(R u45 Z2084 45),Z6094,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R (R Z6981 u64 64) u88 88) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩,⟨Z3875,(R Z7804 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z139,Z4408,Z139,Z139⟩,⟨(R u84 Z1444 84),Z5580,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2409 109),Z6434,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3092,(R Z7267 u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u12 Z515 12),(R Z4672 u106 106),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5747,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2590 49),(R Z6612 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3451,(R Z7578 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z5256 u15 15) u79 79),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u45 Z1879 45),Z5864,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2776,(R (R Z6821 u88 88) u104 104),Z2776,Z2776⟩,⟨Z3710,(R Z7723 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z1216,(R Z5436 u106 106),Z1216,Z1216⟩,⟨Z2217,(R Z6142 u44 44),Z2217,Z2217⟩,⟨Z2958,(R Z7016 u44 44),Z2958,Z2958⟩,⟨(R (R Z4200 u15 15) u79 79),(R (R Z7839 u64 64) u128 128),(R (R Z4200 u15 15) u79 79),(R (R Z4200 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4230 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1333 u28 28),Z5477,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6218,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z2999,(R Z7146 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z264 14),(R Z4524 u103 103),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1492 93),(R Z5634 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2507 113),(R Z6498 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3182 u64 64),(R (R (R Z7352 u28 28) u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R (R Z5212 u15 15) u79 79),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1751,(R Z5794 u103 103),Z1751,Z1751⟩,⟨Z2659,Z6666,Z2659,Z2659⟩,⟨Z3536,(R Z7643 u88 88),Z3536,Z3536⟩⟩,⟨⟨Z1091,(R (R Z5276 u15 15) u79 79),Z1091,Z1091⟩,⟨(R Z1971 u104 104),Z6006,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2815,(R (R Z6855 u64 64) u128 128),Z2815,Z2815⟩,⟨Z3773,Z7754,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4316,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1356,Z5505,Z1356,Z1356⟩,⟨(R u109 Z2321 109),Z6278,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3030,(R Z7216 u28 28),Z3030,Z3030⟩⟩,⟨⟨(R u72 Z332 72),Z4584,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5676,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2524 49),Z6552,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3259 u128 128),Z7383,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z908,(R (R (R Z5228 u15 15) u79 79) u106 106),Z908,Z908⟩,⟨(R Z1817 u103 103),(R (R Z5818 u103 103) u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2705,(R (R Z6706 u64 64) u128 128),Z2705,Z2705⟩,⟨Z3595,(R (R Z7663 u88 88) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R Z1144 u88 88),(R (R (R Z5292 u15 15) u79 79) u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2035,Z6062,Z2035,Z2035⟩,⟨Z2844,Z6901,Z2844,Z2844⟩,⟨Z3830,Z7785,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4360,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1403,(R (R Z5559 u103 103) u106 106),Z1403,Z1403⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6390,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3050,Z7248,Z3050,Z3050⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R Z4626 u103 103),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u29 Z1568 29),Z5722,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2556 113),Z6586,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3352,Z7534,Z3352,Z3352⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z5244 u15 15) u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1853,(R Z5843 u106 106),Z1853,Z1853⟩,⟨Z2760,Z6762,Z2760,Z2760⟩,⟨Z3649,(R (R Z7706 u28 28) u104 104),Z3649,Z3649⟩⟩,⟨⟨Z1190,(R (R Z5308 u15 15) u79 79),Z1190,Z1190⟩,⟨(R Z2133 u106 106),Z6102,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),(R Z6994 u44 44),(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,⟨Z3879,(R Z7808 u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4426,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1452,Z5602,Z1452,Z1452⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6448 u64 64) u128 128),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨(R Z3099 u128 128),(R Z7275 u44 44),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z558,Z4686,Z558,Z558⟩,⟨(R u80 Z1644 80),(R Z5753 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2604 113),(R Z6620 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3456,(R Z7597 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u84 Z1030 84),(R (R (R Z5260 u15 15) u79 79) u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R Z1920 u103 103),Z5868,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2780,(R Z6829 u28 28),Z2780,Z2780⟩,⟨Z3722,(R Z7733 u104 104),Z3722,Z3722⟩⟩,⟨⟨(R u29 Z1255 29),Z5448,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2222,Z6156,Z2222,Z2222⟩,⟨Z2969,(R (R Z7030 u64 64) u128 128),Z2969,Z2969⟩,⟨(R (R Z4208 u15 15) u79 79),(R (R Z7851 u64 64) u128 128),(R (R Z4208 u15 15) u79 79),(R (R Z4208 u15 15) u79 79)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29043 ok29043)
