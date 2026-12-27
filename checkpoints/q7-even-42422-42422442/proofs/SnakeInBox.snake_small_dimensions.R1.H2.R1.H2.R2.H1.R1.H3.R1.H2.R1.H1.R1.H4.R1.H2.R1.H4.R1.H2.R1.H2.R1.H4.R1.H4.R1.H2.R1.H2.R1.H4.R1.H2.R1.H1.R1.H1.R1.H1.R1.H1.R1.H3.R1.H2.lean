import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s36856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490065) (lf 57349) (lf 57349)) (node (lf 125905692565637) (lf 1116999922186387510) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167502018) (lf 7896107275837910876200) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 9076536752677232869390) (lf 16443547813) (lf 16443547813))) (node (node (lf 13355901063) (lf 3211591) (lf 13355901063) (lf 13355901063)) (node (lf 11068316684945203691532) (lf 7084324422609508073488) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344827939109294114947140) (lf 7896107283534492270646) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 9002749780780306956310) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956871) (lf 3187075) (lf 9731956871) (lf 9731956871)) (node (lf 134702322458773) (lf 95669054717996) (lf 134702322458773) (lf 134702322458773)) (node (lf 990909030104334484) (lf 85222083723284) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896691) (lf 8707755005684329529380) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429642887) (lf 15033983072) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 136354475212896) (lf 1548349) (lf 1548349)) (node (lf 1810637) (lf 130851011411976) (lf 1810637) (lf 1810637)) (node (lf 136905775554793) (lf 130857453863016) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1335431) (lf 3260709) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 954875276826345507) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503777927) (lf 9150404810258172526636) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 675621311724306452) (lf 15638257863) (lf 15638257863))) (node (node (lf 92918464454789) (lf 3277145) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 7822239221555506102288) (lf 1433647) (lf 1433647)) (node (lf 13624729743) (lf 8855337980866691924032) (lf 13624729743) (lf 13624729743)) (node (lf 16175177957) (lf 882787994900561942) (lf 16175177957) (lf 16175177957))) (node (node (lf 1224988445433233416) (lf 756694357259911184) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633258007) (lf 116559910174766) (lf 65424633258007) (lf 65424633258007)) (node (lf 122609976533143) (lf 891803996086911014) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641320629) (lf 1044926379994841126) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1302683) (lf 1008895937332641822) (lf 1302683) (lf 1302683)) (node (lf 4228309023) (lf 7895990176750040891422) (lf 4228309023) (lf 4228309023)) (node (lf 6510321745) (lf 6051171644292049518604) (lf 6510321745) (lf 6510321745)) (node (lf 140753864851676) (lf 1071964470836232248) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 4630683653) (lf 3506479) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999397) (lf 1080987068958376032) (lf 57728185999397) (lf 57728185999397)) (node (lf 4899512329) (lf 7527136368864564609070) (lf 4899512329) (lf 4899512329)) (node (lf 108807456308923179341512744) (lf 8560036929110215540756) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624270987) (lf 3228003) (lf 13624270987) (lf 13624270987)) (node (lf 1071952929991475342) (lf 9150503874056812068880) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395921) (lf 9150503904843137646664) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449927727) (lf 91270471270436) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161207443) (lf 13087522846) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 112162400469046) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120868937) (lf 107756703383579) (lf 8120868937) (lf 8120868937)) (node (lf 8121147495) (lf 140748629082150) (lf 8121147495) (lf 8121147495))) (node (node (lf 1581201) (lf 1116999921246863400) (lf 1581201) (lf 1581201)) (node (lf 175926223028284) (lf 8855355976573503766558) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990885) (lf 91268860657676) (lf 1990885) (lf 1990885)) (node (lf 141303956250849) (lf 891820483728162884) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 2617319431) (lf 3522875) (lf 2617319431) (lf 2617319431)) (node (lf 3154485291) (lf 131951059927056) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 8264961099116549947444) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 882786896194338836) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918828891648401546) (lf 3375473) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16308920467) (lf 117658348077086) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 747682759421771784) (lf 16309182611) (lf 16309182611)) (node (lf 1657386792662171728) (lf 135250937036836) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 47830836371475) (lf 13087801408) (lf 47830836371475) (lf 47830836371475)) (node (lf 499739) (lf 123158724870216) (lf 499739) (lf 499739)) (node (lf 1827027) (lf 135250333057104) (lf 1827027) (lf 1827027)) (node (lf 1117028513516011702) (lf 129755526299716) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 55528357437477) (lf 954862087988478004) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042086981) (lf 7379481348182792060968) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258181) (lf 882782498147827724) (lf 7047258181) (lf 7047258181)) (node (lf 3514795) (lf 9003056051943247773766) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286727) (lf 3211543) (lf 286727) (lf 286727)) (node (lf 8412526037914533249156) (lf 1008911880586788928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172895966150788) (lf 8265060171711282511912) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 107761669537806) (lf 7449944167) (lf 7449944167))) (node (node (lf 22541129293831) (lf 3342663) (lf 22541129293831) (lf 22541129293831)) (node (lf 11068532865973856010252) (lf 9150359758868735950864) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130305886871749) (lf 8265060179407863906358) (lf 130305886871749) (lf 130305886871749)) (node (lf 59930564993069) (lf 747680006884605974) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 10671480971) (lf 3383707) (lf 10671480971) (lf 10671480971)) (node (lf 1098977826827436180) (lf 109962706092076) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1098999269653250196) (lf 85222217941014) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880243) (lf 1153049058962374692) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145171) (lf 16644333688) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 7379454321087469649950) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 140746615619592) (lf 6510338079) (lf 6510338079)) (node (lf 1153058410315284712) (lf 130857722298476) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1597579) (lf 3260711) (lf 1597579) (lf 1597579)) (node (lf 8486322024707362447522) (lf 1080976073842098252) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259987013) (lf 7896107278036934131756) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 6125057704176870785044) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490069641) (lf 3391835) (lf 13490069641) (lf 13490069641)) (node (lf 11142328850567594852390) (lf 7527136352371890192400) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040648847) (lf 8855355995265201438784) (lf 16040648847) (lf 16040648847)) (node (lf 16175177901) (lf 1098960780235571222) (lf 16175177901) (lf 16175177901))) (node (node (lf 79724190736521) (lf 878301992559493136) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104730989123407855638) (lf 136351119769646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951382) (lf 140748629696550) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114405) (lf 140748628885542) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960965571011592206) (lf 774711505823563816) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516127) (lf 8264952079822667284510) (lf 516127) (lf 516127)) (node (lf 140752589668572) (lf 7231790286609372577804) (lf 140752589668572) (lf 140752589668572)) (node (lf 134156258083004) (lf 1098987168514752568) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 11074084997) (lf 3424565) (lf 11074084997) (lf 11074084997)) (node (lf 10920940896786378440740) (lf 86871082516496) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729796874249) (lf 8855301942174068244526) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803303) (lf 9932767252) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 42334217707533) (lf 3391845) (lf 42334217707533) (lf 42334217707533)) (node (lf 1466419) (lf 9150548910053085855760) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 9150666034429723279432) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194343) (lf 8560036937906308562980) (lf 16175194343) (lf 16175194343))) (node (node (lf 1243039678052057092) (lf 11543273516) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35737953558569) (lf 131953610063926) (lf 35737953558569) (lf 35737953558569)) (node (lf 1549304248956272712) (lf 127553751547960) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 7986798647) (lf 13153894456) (lf 7986798647) (lf 7986798647))) (node (node (lf 123158188507280) (lf 1008900885470511148) (lf 123158188507280) (lf 123158188507280)) (node (lf 17248559293) (lf 9150539910550412492830) (lf 17248559293) (lf 17248559293)) (node (lf 1990887) (lf 107761535320076) (lf 1990887) (lf 1990887)) (node (lf 3187075) (lf 9076689904751377694788) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3440961) (lf 4764852231) (lf 4764852231)) (node (lf 90068884478223274941366282) (lf 7379409277394614468624) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13758980235) (lf 8265042163909842763828) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063176) (lf 1062930883168305172) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 17043571204107) (lf 3539313) (lf 17043571204107) (lf 17043571204107)) (node (lf 31339638464533) (lf 94569274638376) (lf 31339638464533) (lf 31339638464533)) (node (lf 5704933397) (lf 1044920334828765192) (lf 5704933397) (lf 5704933397)) (node (lf 141303419363565) (lf 1044925280483213348) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10256632915856606773254) (lf 13690830915) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11584834534455200006170) (lf 117661435084876) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728667) (lf 76974940848136) (lf 1728667) (lf 1728667)) (node (lf 2039929) (lf 127556637229126) (lf 2039929) (lf 2039929))) (node (node (lf 55528357404677) (lf 1080962874132160564) (lf 55528357404677) (lf 55528357404677)) (node (lf 97926681115941660810297348) (lf 6715425583125804515368) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564549) (lf 1153049057351761932) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 140753058463824) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 954873083104755784) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736542807803314182) (lf 9150539916047970631720) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7986864231) (lf 129751902421006) (lf 7986864231) (lf 7986864231))) (node (node (lf 9740205138888510980100) (lf 3457357) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304812884133) (lf 7379481334988652527632) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 9150539923744552026166) (lf 130305886822541) (lf 130305886822541)) (node (lf 59930162339885) (lf 107762206408726) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 11745222791) (lf 3506559) (lf 11745222791) (lf 11745222791)) (node (lf 31339772796967) (lf 123156845821996) (lf 31339772796967) (lf 31339772796967)) (node (lf 7986667591) (lf 1107970730551590934) (lf 7986667591) (lf 7986667591)) (node (lf 66528306045013) (lf 11140726822) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 7896026205551422750854) (lf 774708756708950046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548469) (lf 9150341752166807830558) (lf 1548469) (lf 1548469)) (node (lf 15101321431) (lf 1153029265873731592) (lf 15101321431) (lf 15101321431)) (node (lf 140754200461544) (lf 17181818990) (lf 140754200461544) (lf 140754200461544)))) (node (node (node (lf 872488965) (lf 3244331) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 1117009266760155220) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 8855446056262632734764) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908841) (lf 7305649324896429572116) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3375457) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 7527172381168909221904) (lf 96218744414351) (lf 96218744414351)) (node (lf 130855441318030) (lf 9150539929242110165056) (lf 130855441318030) (lf 130855441318030)) (node (lf 130307497500845) (lf 891795194960723990) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 79724123619464) (lf 918841536031588368) (lf 79724123619464) (lf 79724123619464)) (node (lf 105015642742935) (lf 112162266251316) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510272597) (lf 13288824902) (lf 6510272597) (lf 6510272597)) (node (lf 136905641205941) (lf 9002893904764476096550) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10671546511) (lf 900812295390167080) (lf 10671546511) (lf 10671546511)) (node (lf 12819292335) (lf 8264961087021922041886) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 6125057699778824273932) (lf 827459) (lf 827459)) (node (lf 210014103650366) (lf 17180524600) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 13221601413) (lf 3211577) (lf 13221601413) (lf 13221601413)) (node (lf 128104447385737) (lf 98965710602256) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 8265060175009817395246) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915945) (lf 135249863294996) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112711552835723) (lf 3228009) (lf 112711552835723) (lf 112711552835723)) (node (lf 3691405331) (lf 94568603549726) (lf 3691405331) (lf 3691405331)) (node (lf 12396716465226405969936) (lf 8855401037858544992332) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16040911023) (lf 11006312484) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136283283) (lf 12080930868) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524816023605) (lf 116561118134336) (lf 66524816023605) (lf 66524816023605)) (node (lf 761883) (lf 1044942876092203076) (lf 761883) (lf 761883)) (node (lf 136905775538359) (lf 15838576696) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 352291) (lf 900815593925050414) (lf 352291) (lf 352291)) (node (lf 614467) (lf 9150666011339979096094) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 129751768203276) (lf 1925315) (lf 1925315)) (node (lf 3260675) (lf 1098986069003206724) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 6420223621556246741008) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 8855392017465150701620) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 1153055654958497812) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 25840603766799) (lf 3162487) (lf 25840603766799) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 105564391079976) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7852433429) (lf 85221546852364) (lf 7852433429) (lf 7852433429)) (node (lf 1153054011731837160) (lf 140748494667812) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10256777044239291965446) (lf 14228676692) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1548443) (lf 117661971955796) (lf 1548443) (lf 1548443)) (node (lf 6510321749) (lf 91268592222216) (lf 6510321749) (lf 6510321749)) (node (lf 66528440295481) (lf 17181491270) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88255274414894044026257412) (lf 900819991971561526) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112713432342661) (lf 7527091329569755938856) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906709733) (lf 82472901722126) (lf 15906709733) (lf 15906709733)) (node (lf 3326217) (lf 140753863868496) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3490079) (lf 1335429) (lf 1335429)) (node (lf 96218610196615) (lf 1008916278633300040) (lf 96218610196615) (lf 96218610196615)) (node (lf 13490512007) (lf 7822230229749414133804) (lf 13490512007) (lf 13490512007)) (node (lf 7986798631) (lf 1044913185855307790) (lf 7986798631) (lf 7986798631))) (node (node (lf 9740205152083120300036) (lf 3260753) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1062944631225090188) (lf 9150368766067990708240) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097464460) (lf 9150666024534118629430) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057873069) (lf 129752439291926) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9346855575561) (lf 9664225296) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508519) (lf 100067235512366) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 140748495478820) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434528969722038816768052) (lf 17181229094) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1220745) (lf 900827138461597726) (lf 1220745) (lf 1220745)) (node (lf 4362592303) (lf 6715398556030482104350) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 1044909887320621064) (lf 14967038111) (lf 14967038111)) (node (lf 17248919773) (lf 891820483057057848) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 1409392645) (lf 3522861) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174537) (lf 1080981571400237142) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436416069) (lf 7379517380278345973806) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642313) (lf 91269397528596) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9597722763) (lf 3514795) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 8855337954478412857360) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750395977) (lf 9150666030031676768320) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211051) (lf 1107967979624726550) (lf 7584211051) (lf 7584211051))) (node (node (lf 10134659219) (lf 1116982327450206224) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161190) (lf 131953475846196) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120967255) (lf 15973179502) (lf 8120967255) (lf 8120967255)) (node (lf 16443416757) (lf 1044926379995037734) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140077751713934) (lf 954855490918711336) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 8265042151815214858270) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 7305649320498383061004) (lf 942187) (lf 942187)) (node (lf 17249018049) (lf 1099008059235991608) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 7231862348606289805445) (lf 3326265) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044928033423917192) (lf 112159850332176) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044945627757707400) (lf 9150548926545760272430) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789388457) (lf 81369229623316) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112711552835717) (lf 3244397) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170899) (lf 105563719991326) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 9150666041026793046100) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946257) (lf 127554355527716) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117110136283269) (lf 12214362166) (lf 117110136283269) (lf 117110136283269)) (node (lf 11511308769138242404392) (lf 136352327729216) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1827037) (lf 1044943975603830854) (lf 1827037) (lf 1827037)) (node (lf 135805995245751) (lf 2097208) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1400995) (lf 1080971124630487086) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 7895981175048344272936) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 882782497342423052) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 1153055658179723332) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134610055) (lf 3260741) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 7822176171160722800656) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 9150593965840568942644) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 7231862349700968775702) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448974183116652550) (lf 3342711) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702322573477) (lf 117659019165736) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206597) (lf 10403037198) (lf 134705007206597) (lf 134705007206597)) (node (lf 140753663525096) (lf 9002893903664964468772) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10671546503) (lf 14362894422) (lf 10671546503) (lf 10671546503)) (node (lf 1466539) (lf 123159664394326) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 108860778528776) (lf 15101305037) (lf 15101305037)) (node (lf 8121131065) (lf 16375513168) (lf 8121131065) (lf 8121131065))) (node (node (lf 99517145063557) (lf 1008913531129298998) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377247941) (lf 8265006128515753967656) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443613413) (lf 7231862345302922264590) (lf 16443613413) (lf 16443613413)) (lf 3326223))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 900825489529700416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 7822338331541218279556) (lf 8855337967672552390696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 91268994875406) (lf 15369543845) (lf 15369543845))) (node (node (lf 13356032135) (lf 3227975) (lf 13356032135) (lf 13356032135)) (node (lf 11068532865973856059428) (lf 7379472327789397770256) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827885064449117683724) (lf 8855337975369133785142) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15772246187) (lf 9076536757075279380502) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671497359) (lf 3219847) (lf 10671497359) (lf 10671497359)) (node (lf 846776247694688404) (lf 98967589650476) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1098999269653364884) (lf 747682760361295894) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662547) (lf 9002902910864219226148) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429905047) (lf 16107462768) (lf 14429905047) (lf 14429905047)) (node (lf 4362575925) (lf 136355548954736) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 134149546344456) (lf 1826911) (lf 1826911)) (node (lf 141303956300009) (lf 134155988795496) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1597575) (lf 3309861) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 963882483530252364) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 8265006130714777223212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 7231799298206673846292) (lf 15638257831) (lf 15638257831))) (node (node (lf 11342520453) (lf 3293529) (lf 11342520453) (lf 11342520453)) (node (lf 61026049810471) (lf 7896026197850478526480) (lf 61026049810471) (lf 61026049810471)) (node (lf 16040681615) (lf 9150485886046581620800) (lf 16040681615) (lf 16040681615)) (node (lf 132507057823949) (lf 82468741251094) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1225023080250851340) (lf 774708755769425936) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 65424633159703) (lf 117659421818926) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 91269867634726) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443662549) (lf 1062940778772758566) (lf 16443662549) (lf 16443662549))) (node (node (lf 1269907) (lf 1008913529518686238) (lf 1269907) (lf 1269907)) (node (lf 516151) (lf 8264925058224903012382) (lf 516151) (lf 516151)) (node (lf 1585320401457348688) (lf 78074720927756) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140753864851644) (lf 1107993268392067128) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 4630814725) (lf 3195187) (lf 4630814725) (lf 4630814725)) (node (lf 57727112224777) (lf 1117015863829921888) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 7822284274044454305838) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751456828358694338600) (lf 9932570644) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7453250302387237781643) (lf 3260771) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 7896161305839299887120) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62127843418129) (lf 7896161336625625464904) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503521126143666995246) (lf 747687701855387684) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7748434236364146507923) (lf 11275624488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558581) (lf 116560447045686) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120967241) (lf 107762541953080) (lf 8120967241) (lf 8120967241)) (node (lf 8121147479) (lf 8781695105466144456742) (lf 8121147479) (lf 8121147479))) (node (node (lf 1843345) (lf 783720904101576748) (lf 1843345) (lf 1843345)) (node (lf 175926223028280) (lf 9150503881753393463326) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876163) (lf 747674509326467084) (lf 1876163) (lf 1876163)) (node (lf 141303956250817) (lf 8560181070686570725444) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 4764803079) (lf 4764803079)) (node (lf 3020251147) (lf 136349106503696) (lf 3020251147) (lf 3020251147)) (node (lf 12175328511995280900106) (lf 8265006135112823734324) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 136905372803241) (lf 1153029266679037972) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 918828891447050372) (lf 3408241) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8929043885775664726162) (lf 123155906297886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929188018558074372242) (lf 10402988040) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657386792662138960) (lf 17181212708) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 30238650327047) (lf 13422362691) (lf 30238650327047) (lf 30238650327047)) (node (lf 516147) (lf 131954818023496) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 17180524571) (lf 1827019) (lf 1827019)) (node (lf 9150697582724241866934) (lf 134153572876356) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29139809902597) (lf 1008905283517022260) (lf 29139809902597) (lf 29139809902597)) (node (lf 55531042021381) (lf 7895990182247599030312) (lf 55531042021381) (lf 55531042021381)) (node (lf 7047258149) (lf 1153029266142167052) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 9076843028238220197958) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3277079) (lf 548871) (lf 548871)) (node (lf 8412526040113556504708) (lf 1080969474624847936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 8855355982071061905448) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 108861181181966) (lf 7986815079) (lf 7986815079))) (node (node (lf 40133315338247) (lf 3195211) (lf 40133315338247) (lf 40133315338247)) (node (lf 95119232770189) (lf 6641611572038928285712) (lf 95119232770189) (lf 95119232770189)) (node (lf 112713566560397) (lf 8855355989767643299894) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722662989) (lf 8560036930209727168534) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11745222795) (lf 3408255) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 112161729380396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 882790749182656534) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 11140530214) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985488007) (lf 16643981379) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559213) (lf 7822176178857304195102) (lf 12953559213) (lf 12953559213)) (node (lf 778327) (lf 7305793433487435923464) (lf 778327) (lf 778327)) (node (lf 140754200477940) (lf 17181802604) (lf 140754200477940) (lf 140754200477940)))) (node (node (node (lf 1597587) (lf 3309863) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 963886879429279828) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 40136939708425) (lf 9150485875051465343020) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 90169885884436) (lf 16577781959) (lf 16577781959))) (node (node (lf 110512261177481) (lf 3490139) (lf 110512261177481) (lf 110512261177481)) (node (lf 11142328842320922066958) (lf 7822284257551779889168) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16040845455) (lf 9150503900445091135552) (lf 16040845455) (lf 16040845455)) (node (lf 132507057627309) (lf 140747555143702) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731956877) (lf 864780748316999696) (lf 9731956877) (lf 9731956877)) (node (lf 100617327796375) (lf 100067638165556) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108003719927611542) (lf 458779) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712114389) (lf 7305793449980110340134) (lf 16712114389) (lf 16712114389))) (node (node (lf 10551960982613777399830) (lf 810740302842593320) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 9150395795362336374814) (lf 12953575607) (lf 12953575607)) (node (lf 843877) (lf 666609716033650700) (lf 843877) (lf 843877)) (node (lf 210014640652382) (lf 127550328799288) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 13221568645) (lf 3359031) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 92368640737296) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047028745) (lf 7527172397661583638574) (lf 7047028745) (lf 7047028745)) (node (lf 132506789404873) (lf 127553281785876) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42334217674757) (lf 3539301) (lf 42334217674757) (lf 42334217674757)) (node (lf 3691421747) (lf 9150593946049359642640) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192721) (lf 7896161338824648720460) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192058031) (lf 9002758795676143108132) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10182981059645083369476) (lf 11678277678) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023607) (lf 136351656640566) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248956256328) (lf 135250333057080) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 7986667575) (lf 13288128568) (lf 7986667575) (lf 7986667575))) (node (node (lf 1335331) (lf 1008913530458210348) (lf 1335331) (lf 1335331)) (node (lf 140750441922748) (lf 9150548917749667250206) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892547) (lf 108861046964236) (lf 1892547) (lf 1892547)) (node (lf 3195139) (lf 1153030369411907652) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3473729) (lf 2617434119) (lf 2617434119)) (node (lf 11745468587) (lf 7526983229984559317008) (lf 11745468587) (lf 11745468587)) (node (lf 1925323) (lf 8265060178308352278580) (lf 1925323) (lf 1925323)) (node (lf 9150666052579048063144) (lf 1098959680724140052) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 25839664226315) (lf 3195253) (lf 25839664226315) (lf 25839664226315)) (node (lf 64325255864357) (lf 95668786282536) (lf 64325255864357) (lf 64325255864357)) (node (lf 46734814781461) (lf 140747891343368) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419363561) (lf 1062939679261130788) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10256777031044682629126) (lf 13691805772) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564861) (lf 123158993305676) (lf 1564861) (lf 1564861)) (node (lf 1663131) (lf 78074452492296) (lf 1663131) (lf 1663131)) (node (lf 66528440393833) (lf 129755660517446) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88253503491431971867082756) (lf 1080971125033140276) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943859833552900) (lf 8264952085320225423400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564517) (lf 6051198666989325418510) (lf 7852564517) (lf 7852564517)) (node (lf 3227913) (lf 1099008059235991632) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 954873085252239432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 8855446054063609479208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 135249460641806) (lf 7449927751) (lf 7449927751))) (node (node (lf 79791760605864921497911300) (lf 3539277) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 7527055287578597376016) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464516) (lf 8265105215404137693238) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13429720636300764741676) (lf 108861718052886) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 11745353871) (lf 3539327) (lf 11745353871) (lf 11745353871)) (node (lf 31339772796951) (lf 131952938975276) (lf 31339772796951) (lf 31339772796951)) (node (lf 5839052823) (lf 140747891458070) (lf 5839052823) (lf 5839052823)) (node (lf 66528305913909) (lf 127554489745446) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1237141) (lf 810737553727979550) (lf 1237141) (lf 1237141)) (node (lf 1548461) (lf 6420241643651337650206) (lf 1548461) (lf 1548461)) (node (lf 1843423) (lf 891787498379329544) (lf 1843423) (lf 1843423)) (node (lf 17248985325) (lf 135256305746036) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 1409359877) (lf 3391789) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174565) (lf 1008923975214694486) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047028807) (lf 9150593961442522431532) (lf 7047028807) (lf 7047028807)) (node (lf 66527500754985) (lf 8560027921910960783380) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1006739467) (lf 3408225) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971431) (lf 7822320286348798918672) (lf 131403384971431) (lf 131403384971431)) (node (lf 130856783528078) (lf 9150548936441364922432) (lf 130856783528078) (lf 130856783528078)) (node (lf 15906480301) (lf 8560181045397803286550) (lf 15906480301) (lf 15906480301))) (node (node (lf 1204243) (lf 954870333050617872) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 116560312827956) (lf 135802505322663) (lf 135802505322663)) (node (lf 5839167561) (lf 1269840) (lf 5839167561) (lf 5839167561)) (node (lf 136905641074869) (lf 1153029267886997542) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14966579351) (lf 900827139132686376) (lf 14966579351) (lf 14966579351)) (node (lf 12819292319) (lf 9150404802561591132190) (lf 12819292319) (lf 12819292319)) (node (lf 827427) (lf 90169349013516) (lf 827427) (lf 827427)) (node (lf 1720439936224313406) (lf 1099005860212703288) (lf 1720439936224313406) (lf 1720439936224313406)))) (node (node (node (lf 11074183301) (lf 3227961) (lf 11074183301) (lf 11074183301)) (node (lf 92919873962120) (lf 100065222246416) (lf 92919873962120) (lf 92919873962120)) (node (lf 128106595131529) (lf 8855355985369596788782) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608430249) (lf 17181081620) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 95117487743109) (lf 3260777) (lf 95117487743109) (lf 95117487743109)) (node (lf 7717969971) (lf 95668115193886) (lf 7717969971) (lf 7717969971)) (node (lf 12396716473473078722576) (lf 9150666036628746534988) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1080995317913796782) (lf 107763145932836) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12147925125) (lf 12080144436) (lf 12147925125) (lf 12147925125)) (node (lf 66524279119913) (lf 117660629778496) (lf 66524279119913) (lf 66524279119913)) (node (lf 778315) (lf 140750642249755) (lf 778315) (lf 778315)) (node (lf 136905775440087) (lf 15972810808) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 417827) (lf 963877534318641198) (lf 417827) (lf 417827)) (node (lf 680003) (lf 6715389554328785485864) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 130851279847436) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 140750642348100) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 10134560903) (lf 10134560903)) (node (lf 15772016811) (lf 6715371526736136437776) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162635) (lf 9150539922645040398388) (lf 59928820162635) (lf 59928820162635)) (node (lf 9150666052578913616040) (lf 6125057705276382412822) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 25840603750411) (lf 3252619) (lf 25840603750411) (lf 25840603750411)) (node (lf 93091568025198314593337380) (lf 109962437656616) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 140747891376140) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507124990184) (lf 7305793448880598712356) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10671546515) (lf 14362001443) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 123159530176596) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 1153012773199069192) (lf 6510321741) (lf 6510321741)) (node (lf 8121147449) (lf 15570108496) (lf 8121147449) (lf 8121147449))) (node (node (lf 99517413531813) (lf 963870386754863158) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377215173) (lf 7822239234749645635624) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 6125057700878335901710) (lf 16443580645) (lf 16443580645)) (node (lf 3162383) (lf 9076897090125446414440) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 1080973869248479299) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023060679) (lf 8264952087519248678956) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 6051207677487115059220) (lf 6912794663) (lf 6912794663))) (node (node (lf 9731907719) (lf 3293521) (lf 9731907719) (lf 9731907719)) (node (lf 1062952877763674252) (lf 7527082309176361648144) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854107422429315212) (lf 7527172407557188288576) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726093) (lf 130851950936086) (lf 15906726093) (lf 15906726093))) (node (node (lf 44531361898509) (lf 13087408144) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424767508503) (lf 105564793733166) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211661586583) (lf 11141341222) (lf 118211661586583) (lf 118211661586583)) (node (lf 13724918087123332661300) (lf 882796790993584166) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 10067542152) (lf 918821190502998046) (lf 10067542152) (lf 10067542152)) (node (lf 4362592287) (lf 7084333437505344225310) (lf 4362592287) (lf 4362592287)) (node (lf 1826975) (lf 140746615816200) (lf 1826975) (lf 1826975)) (node (lf 17248919741) (lf 107757508788280) (lf 17248919741) (lf 17248919741)))) (node (node (node (lf 2483134469) (lf 3359023) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999399) (lf 1117010366271782998) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874309) (lf 7896026214343152943150) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642281) (lf 7231871355800711905300) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476770955) (lf 3539297) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 9150485859658302554128) (lf 131403384938639) (lf 131403384938639)) (node (lf 62127843418185) (lf 7822338331533634011208) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211047) (lf 140747555340310) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013707411) (lf 1116999919636250640) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161174) (lf 136351522422836) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120885321) (lf 16375832692) (lf 8120885321) (lf 8120885321)) (node (lf 9150688575524852891828) (lf 1062940778772955174) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1302673) (lf 1008898686447255592) (lf 1302673) (lf 1302673)) (node (lf 1441187619047702584) (lf 8855337962174994251806) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 106994141370981130044981282) (lf 8560027917512914272268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 140753326932024) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 127554691580040) (lf 116557896908816) (lf 127554691580040) (lf 127554691580040)) (node (lf 1044945627757707400) (lf 8855446057362144362542) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835899593) (lf 1044916484390191124) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 774698310208405636) (lf 3162479) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308936883) (lf 109961766567966) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 9150593984532266614870) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913489) (lf 129753378816036) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954862087049461892) (lf 13087719478) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516157) (lf 112163608428616) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 140750776483867) (lf 1810643) (lf 1810643)) (node (lf 135805189939383) (lf 108864805060676) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1466531) (lf 819754099167117364) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 8264916056523206393896) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 76971183112204) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 1044943972181082182) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 11208351879) (lf 11208351879)) (node (lf 24741897609229) (lf 7895963147455695224848) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 7822284278442500816950) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 7305649325995941199894) (lf 15906726091) (lf 15906726091))) (node (node (lf 96216999387275) (lf 3375481) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322573461) (lf 123156577386536) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510330671253) (lf 85221681070094) (lf 121510330671253) (lf 121510330671253)) (node (lf 1990771) (lf 9076680879959936892964) (lf 1990771) (lf 1990771))) (node (node (lf 12282224791) (lf 15033172003) (lf 12282224791) (lf 12282224791)) (node (lf 1466523) (lf 131955757547606) (lf 1466523) (lf 1466523)) (node (lf 1843421) (lf 9127460872) (lf 1843421) (lf 1843421)) (node (lf 8121032761) (lf 16509747280) (lf 8121032761) (lf 8121032761))) (node (node (lf 125906229469349) (lf 1080963977066709046) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111747289221) (lf 9150449844055423057960) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676933) (lf 7305649321597894688782) (lf 15906676933) (lf 15906676933)) (lf 3375377))))) (node (node (node (node (node (lf 548869) (lf 3277077) (lf 548869) (lf 548869)) (node (lf 8412526040113757855906) (lf 954868685058244672) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8412634141899923931268) (lf 9150485872852442087464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 747675608838094862) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7305658333200028598407) (lf 3260743) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11068532857727317475340) (lf 7527046280379342618640) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947084) (lf 9150485880549023481910) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1071986469458493610) (lf 91269531746326) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11745239183) (lf 3416479) (lf 11745239183) (lf 11745239183)) (node (lf 1098981675319574692) (lf 100067101294636) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1098995421161226388) (lf 10403102742) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662515) (lf 9003056033251550101540) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985488019) (lf 16107044931) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575917) (lf 6346436652957855711262) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 135249057988616) (lf 6510338135) (lf 6510338135)) (node (lf 141303956283625) (lf 135255500439656) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1204363) (lf 3326245) (lf 1204363) (lf 1204363)) (node (lf 127005338427527) (lf 1008918477656555596) (lf 127005338427527) (lf 127005338427527)) (node (lf 1646665) (lf 7527172396562072010796) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 675621313334919188) (lf 16577847527) (lf 16577847527))) (node (node (lf 13490004101) (lf 3342681) (lf 13490004101) (lf 13490004101)) (node (lf 61026049777679) (lf 8855256889685120040976) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845511) (lf 7822338327135587500096) (lf 16040845511) (lf 16040845511)) (node (lf 132507057823917) (lf 1044917583901818902) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1225023080250851336) (lf 810737552788455440) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93694038668630720082395158) (lf 123156980039726) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108007568553951430) (lf 1044926383417786406) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662517) (lf 1071947978161717286) (lf 16443662517) (lf 16443662517))) (node (node (lf 1269899) (lf 1080950779504255006) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 9150368773764572102686) (lf 4228243487) (lf 4228243487)) (node (lf 17248821471) (lf 6051198665889813790732) (lf 17248821471) (lf 17248821471)) (node (lf 140753864720572) (lf 140750642249784) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 9463472261) (lf 3277107) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999369) (lf 1117015865977405536) (lf 57728185999369) (lf 57728185999369)) (node (lf 7047094345) (lf 7896071250339426730030) (lf 7047094345) (lf 7047094345)) (node (lf 108807751488355205487591464) (lf 107762072190996) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1155085) (lf 3309923) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 8855391997673941401616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 62128917192777) (lf 8855401035659521736776) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194347) (lf 7231871364596804927524) (lf 16175194347) (lf 16175194347))) (node (node (lf 1220629) (lf 11274838056) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 117659958689846) (lf 31339772813353) (lf 31339772813353)) (node (lf 1549291054145634376) (lf 108862053597240) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 8121147447) (lf 9003056034351061729318) (lf 8121147447) (lf 8121147447))) (node (node (lf 1843393) (lf 918828892922937388) (lf 1843393) (lf 1843393)) (node (lf 175926223011896) (lf 7896161313535881281566) (lf 175926223011896) (lf 175926223011896)) (node (lf 1876131) (lf 1153012773467504652) (lf 1876131) (lf 1876131)) (node (lf 141303419248833) (lf 8781541999571487998020) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1543626759) (lf 3375425) (lf 1543626759) (lf 1543626759)) (node (lf 7181017131) (lf 6198817656675055681552) (lf 7181017131) (lf 7181017131)) (node (lf 1679563) (lf 7527172400960118521908) (lf 1679563) (lf 1679563)) (node (lf 132506789159081) (lf 8560181044298291658772) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 918828891648401540) (lf 3457393) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1482805) (lf 131951999451166) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 85221278416904) (lf 1744981) (lf 1744981)) (node (lf 1657386792527921232) (lf 882795691481956388) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 47830836371463) (lf 13423370312) (lf 47830836371463) (lf 47830836371463)) (node (lf 516139) (lf 136352864600136) (lf 516139) (lf 516139)) (node (lf 1826971) (lf 17181139024) (lf 1826971) (lf 1826971)) (node (lf 1117028512710705334) (lf 17181474884) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 29140078338053) (lf 1008913530995081268) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926090784102505085681668) (lf 8264925063722461151272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693637) (lf 1098955282677628940) (lf 7315693637) (lf 7315693637)) (node (lf 3383707) (lf 1099005860212703312) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 155659) (lf 3293463) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 1116998271643877440) (lf 1368103) (lf 1368103)) (node (lf 12027736550504451858498) (lf 7896161319033439420456) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274567) (lf 9530114062) (lf 7047274567) (lf 7047274567))) (node (node (lf 22541129293829) (lf 3375437) (lf 22541129293829) (lf 22541129293829)) (node (lf 130303739125925) (lf 6715398548333900709904) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960629957) (lf 9150503894947532996662) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722662957) (lf 8707610882799672016918) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 96217938911367) (lf 3441023) (lf 96217938911367) (lf 96217938911367)) (node (lf 1098981675319459988) (lf 116559775957036) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 7986667603) (lf 891797948437413910) (lf 7986667603) (lf 7986667603)) (node (lf 1108019665060905138) (lf 107763280150566) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118208171532423) (lf 16644595832) (lf 118208171532423) (lf 118208171532423)) (node (lf 1581245) (lf 8264898036627138740254) (lf 1581245) (lf 1581245)) (node (lf 6376054815) (lf 882780299124572168) (lf 6376054815) (lf 6376054815)) (node (lf 136905708437736) (lf 134156391448686) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 963886881576763476) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416071) (lf 8265060173910305767468) (lf 5436416071) (lf 5436416071)) (node (lf 16577781927) (lf 738671706507608084) (lf 16577781927) (lf 16577781927))) (node (node (lf 13490266249) (lf 3539291) (lf 13490266249) (lf 13490266249)) (node (lf 11142328850567594852366) (lf 8855301925681393827856) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130856783528134) (lf 7896161332227578953792) (lf 130856783528134) (lf 130856783528134)) (node (lf 15906676941) (lf 7305793441184017317910) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731956873) (lf 900799095143686160) (lf 9731956873) (lf 9731956873)) (node (lf 135801968418983) (lf 105565196386356) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553853078) (lf 1269816) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712114357) (lf 882796791798988838) (lf 16712114357) (lf 16712114357))) (node (node (lf 10551960982613777399822) (lf 819747502097350696) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 7822239229252087496734) (lf 12953575599) (lf 12953575599)) (node (lf 876645) (lf 6051207673089068548108) (lf 876645) (lf 876645)) (node (lf 210014640652350) (lf 129749620490296) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 94567664025616) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595147973) (lf 7896107279136445759534) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404841) (lf 129752305074196) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 95117487743115) (lf 3178857) (lf 95117487743115) (lf 95117487743115)) (node (lf 3557187603) (lf 9150666003643397701648) (lf 3557187603) (lf 3557187603)) (node (lf 12396716473473078755400) (lf 8855392030659290234956) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194287) (lf 9076545771971115532324) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925139) (lf 11677491246) (lf 12147925139) (lf 12147925139)) (node (lf 66524279136297) (lf 109964048269376) (lf 66524279136297) (lf 66524279136297)) (node (lf 778333) (lf 891820488761327684) (lf 778333) (lf 778333)) (node (lf 113038991888536552793096246) (lf 655416) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 303139) (lf 810743601377476654) (lf 303139) (lf 303139)) (node (lf 565315) (lf 8855446048566051340318) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 9395896332) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 1044942872669454404) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3506497) (lf 4764917767) (lf 4764917767)) (node (lf 11611234443) (lf 7822131135164449013776) (lf 11611234443) (lf 11611234443)) (node (lf 1663115) (lf 9150503893848021368884) (lf 1663115) (lf 1663115)) (node (lf 8855486620552901755048) (lf 140747421122580) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 17043571204103) (lf 3277173) (lf 17043571204103) (lf 17043571204103)) (node (lf 64325255864341) (lf 98967321215016) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852433477) (lf 9395462156) (lf 7852433477) (lf 7852433477)) (node (lf 141303419347177) (lf 1098968476816965668) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10256777044239291965458) (lf 14227767331) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1548467) (lf 131955086458956) (lf 1548467) (lf 1548467)) (node (lf 999920077649821850) (lf 1153003977105915912) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 8121147509) (lf 130855172161606) (lf 8121147509) (lf 8121147509))) (node (node (lf 88255274378863047984037892) (lf 1116991674574110772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747322053) (lf 9150395800859894513704) (lf 117111747322053) (lf 117111747322053)) (node (lf 6778560549) (lf 81373390077966) (lf 6778560549) (lf 6778560549)) (node (lf 3260681) (lf 140753326932048) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 963880277192015907) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430052551) (lf 9150593959243499175976) (lf 14430052551) (lf 14430052551)) (node (lf 7449927719) (lf 17181032462) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740205152082650513412) (lf 3178833) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 846771849111306380) (lf 7822203192758487072784) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 990904631520952460) (lf 8855446061760190873654) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175177963) (lf 10066984982) (lf 16175177963) (lf 16175177963))) (node (node (lf 6420178585566483398790) (lf 123156241842243) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34638441930775) (lf 136350985551916) (lf 34638441930775) (lf 34638441930775)) (node (lf 7986667543) (lf 747687708499165220) (lf 7986667543) (lf 7986667543)) (node (lf 13724918087124272316500) (lf 134151559610406) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10134659209) (lf 864780749256523806) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 7822194193255813709854) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 8560181037701221892104) (lf 15101321375) (lf 15101321375)) (node (lf 17248985309) (lf 17181868148) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 2483101701) (lf 3440941) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 1008923977362178134) (lf 22542605918217) (lf 22542605918217)) (node (lf 4899528713) (lf 8264952088618760306734) (lf 4899528713) (lf 4899528713)) (node (lf 66528037642341) (lf 8707601874500905631764) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033271307) (lf 3473761) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971407) (lf 7896107262643771342864) (lf 131403384971407) (lf 131403384971407)) (node (lf 130856783495310) (lf 8855446067257749012544) (lf 130856783495310) (lf 130856783495310)) (node (lf 8855504637150434525356) (lf 8707754997987748134934) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1543675923) (lf 963877532305375248) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 117659824472116) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120885333) (lf 15570526312) (lf 8120885333) (lf 8120885333)) (node (lf 16443547861) (lf 8560181054193896308774) (lf 16443547861) (lf 16443547861))) (node (node (lf 12819095695) (lf 918826693899681832) (lf 12819095695) (lf 12819095695)) (node (lf 12819226783) (lf 9150449838557864919070) (lf 12819226783) (lf 12819226783)) (node (lf 942183) (lf 738667308461096972) (lf 942183) (lf 942183)) (node (lf 17249018097) (lf 1108013059601662008) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13221666949) (lf 3277113) (lf 13221666949) (lf 13221666949)) (node (lf 127554691580068) (lf 105562780467216) (lf 127554691580068) (lf 127554691580068)) (node (lf 127556839325892) (lf 9150539919346505515054) (lf 127556839325892) (lf 127556839325892)) (node (lf 136905372803301) (lf 882786895388934164) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 112709673787525) (lf 3309929) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031301390908245950482) (lf 98966650126366) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839167571) (lf 9150548947436481200212) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 108862657576996) (lf 1974385) (lf 1974385))) (node (node (lf 14295408773) (lf 13087703092) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023593) (lf 123158187999296) (lf 66524816023593) (lf 66524816023593)) (node (lf 778267) (lf 108857020432411) (lf 778267) (lf 778267)) (node (lf 136905775440055) (lf 16375513144) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1351843) (lf 1008901984982138926) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 7379472340983537303592) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 134149814779916) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 1153049061109858372) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 11208302727) (lf 11208302727)) (node (lf 15771984011) (lf 7379454313390888255504) (lf 15771984011) (lf 15771984011)) (node (lf 59928551710789) (lf 8265105214304626065460) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 90170020102166) (lf 1925227) (lf 1925227))) (node (node (lf 25840603750407) (lf 3277175) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568025198314593337364) (lf 112161460944936) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 738668406630473742) (lf 134704470319301) (lf 134704470319301)) (node (lf 140753663541484) (lf 8560172045895129923620) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12282159251) (lf 14362632278) (lf 12282159251) (lf 12282159251)) (node (lf 1564843) (lf 131955623329876) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 9127264264) (lf 6241820749) (lf 6241820749)) (node (lf 8121131113) (lf 15838576720) (lf 8121131113) (lf 8121131113))) (node (node (lf 95119098552453) (lf 963877534855512118) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111478853765) (lf 8264961092519480180776) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 90169483231246) (lf 15638241477) (lf 15638241477)) (node (lf 3211535) (lf 1153055660864077932) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 1117002669690388552) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503909063) (lf 7822239236948668891180) (lf 15503909063) (lf 15503909063)) (node (lf 16040927463) (lf 6124994653782087483412) (lf 16040927463) (lf 16040927463))) (node (node (lf 11342520455) (lf 3178841) (lf 11342520455) (lf 11342520455)) (node (lf 8707709974640019669132) (lf 8855247882485865283600) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097415308) (lf 7822320312737077985344) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906726061) (lf 135249997512726) (lf 15906726061) (lf 15906726061))) (node (node (lf 44531361898505) (lf 734173610343907344) (lf 44531361898505) (lf 44531361898505)) (node (lf 30239992635415) (lf 109962840309806) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164759) (lf 91269867438118) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712114419) (lf 891803990382542886) (lf 16712114419) (lf 16712114419))) (node (node (lf 253979) (lf 918841536971112478) (lf 253979) (lf 253979)) (node (lf 532543) (lf 7379481342685233922078) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 1153049057083326472) (lf 1843297) (lf 1843297)) (node (lf 16443613405) (lf 1044942872669356088) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 4630618117) (lf 3408175) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241161) (lf 1117010368419266646) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 8264961095818015064110) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 7305658332095684329492) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13624254603) (lf 3162467) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 7822338300747308433424) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535388905489) (lf 7896125307828606435400) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584210991) (lf 9003056025554968707094) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161191059) (lf 10940039198) (lf 14161191059) (lf 14161191059)) (node (lf 1107986125593821334) (lf 105565330604086) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510256201) (lf 16510050422) (lf 6510256201) (lf 6510256201)) (node (lf 2023543) (lf 1098969576328790054) (lf 2023543) (lf 2023543))) (node (node (lf 1581215) (lf 1008913530189774888) (lf 1581215) (lf 1581215)) (node (lf 1441187619047702584) (lf 9150485867354883948574) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892581) (lf 9076536751577721241612) (lf 1892581) (lf 1892581)) (node (lf 17248952513) (lf 1108019656671526968) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1006706695) (lf 3391803) (lf 1006706695) (lf 1006706695)) (node (lf 127554691563656) (lf 117657408552976) (lf 127554691563656) (lf 127554691563656)) (node (lf 127556839325832) (lf 9150593962542034059310) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835899561) (lf 1098959680723943444) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 918813498284261508) (lf 3285391) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388627) (lf 112160789856286) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 9150666042126304673878) (lf 16309215443) (lf 16309215443)) (node (lf 62129722695761) (lf 130852890460196) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237015) (lf 12886237248) (lf 1237015) (lf 1237015)) (node (lf 499763) (lf 116561655005256) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 127553751547984) (lf 1810635) (lf 1810635)) (node (lf 1117028513516142806) (lf 13153992772) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 1351717) (lf 864790095440904244) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 9150359772062875484200) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 1062926485121597452) (lf 7315726437) (lf 7315726437)) (node (lf 3449251) (lf 1107994367903793222) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 13355835527) (lf 13355835527)) (node (lf 59926403964965) (lf 8855193839290336739344) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162573) (lf 8265006136212335362102) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 8560027923010472411158) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956875) (lf 3424633) (lf 9731956875) (lf 9731956875)) (node (lf 103915996881045) (lf 131952670539816) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 747682760227078164) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913395) (lf 1153029267752779812) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429708439) (lf 15033720928) (lf 14429708439) (lf 14429708439)) (node (lf 1400987) (lf 136353804124246) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 127552476479496) (lf 14832804045) (lf 14832804045)) (node (lf 13872496543863466164280) (lf 2097232) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 99517413499013) (lf 1080971125167358006) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 7527172394363048755240) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676901) (lf 8560027918612425900046) (lf 15906676901) (lf 15906676901)) (lf 3408145))))) (node (node (node (node (node (lf 155655) (lf 3162391) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 963875884313002048) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670170696942895236) (lf 7822338313941447966760) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 9529917454) (lf 1892455) (lf 1892455))) (node (node (lf 1122313) (lf 3293511) (lf 1122313) (lf 1122313)) (node (lf 11068532865973856059404) (lf 7822194185559232315408) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114897932) (lf 7822338321638029361206) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 747680005273993238) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911371) (lf 3359103) (lf 96217938911371) (lf 96217938911371)) (node (lf 1098981675319574676) (lf 105564659515436) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9003002017000365523092) (lf 82467130400790) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880275) (lf 9076843009546522525732) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532435) (lf 16107724912) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 6420223629252828135454) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 17180983304) (lf 794719) (lf 794719)) (node (lf 1153058410315284712) (lf 17181769832) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1335435) (lf 3162407) (lf 1335435) (lf 1335435)) (node (lf 6715398561535624495238) (lf 1080976071694614604) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4899528773) (lf 7822320301741961707564) (lf 4899528773) (lf 4899528773)) (node (lf 16040911047) (lf 9002686729286012026900) (lf 16040911047) (lf 16040911047))) (node (node (lf 11342585993) (lf 3359067) (lf 11342585993) (lf 11342585993)) (node (lf 11142112669538808283150) (lf 9150404794865009737744) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14966907023) (lf 8265060184905422045248) (lf 14966907023) (lf 14966907023)) (node (lf 16175177933) (lf 1062931982679736342) (lf 16175177933) (lf 16175177933))) (node (node (lf 1225023080250834952) (lf 819744752043212816) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 93696104730989123407855654) (lf 131953073193006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 999917328870719638) (lf 1107976778201088038) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 134706483601589) (lf 1098969576328593446) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1302559) (lf 1080971123556745246) (lf 1302559) (lf 1302559)) (node (lf 516143) (lf 7527082316872943042590) (lf 516143) (lf 516143)) (node (lf 17248821469) (lf 81373255860236) (lf 17248821469) (lf 17248821469)) (node (lf 140753327849660) (lf 1044943972181000248) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 10000343173) (lf 3391797) (lf 10000343173) (lf 10000343173)) (node (lf 10920724715757726105608) (lf 1117024657037197379) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 5436416009) (lf 8265006131814288850990) (lf 5436416009) (lf 5436416009)) (node (lf 108807751488355205353373736) (lf 108861583835156) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 42334217674763) (lf 3342691) (lf 42334217674763) (lf 42334217674763)) (node (lf 8781505959233624260750) (lf 9150539902853831098384) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750363153) (lf 9150548940839411433544) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192090799) (lf 7305658340891777351716) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46732801122309) (lf 11544059948) (lf 46732801122309) (lf 46732801122309)) (node (lf 66524279136309) (lf 123157516910646) (lf 66524279136309) (lf 66524279136309)) (node (lf 1549304248285167688) (lf 10402529336) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 7986896951) (lf 1153049059096592422) (lf 7986896951) (lf 7986896951))) (node (node (lf 15101075601) (lf 918841537910636588) (lf 15101075601) (lf 15101075601)) (node (lf 17248559295) (lf 8855392005370522796062) (lf 17248559295) (lf 17248559295)) (node (lf 1925351) (lf 9395699724) (lf 1925351) (lf 1925351)) (node (lf 1157561459784024256) (lf 9002902928456405270596) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 2617368583) (lf 2617368583)) (node (lf 7181033515) (lf 6641539514444890226704) (lf 7181033515) (lf 7181033515)) (node (lf 15772262603) (lf 7822320306140008218676) (lf 15772262603) (lf 15772262603)) (node (lf 136904835670185) (lf 9002902902068126203924) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1171471) (lf 3482023) (lf 1171471) (lf 1171471)) (node (lf 31339638579237) (lf 136350046027806) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852433491) (lf 85221278613512) (lf 7852433491) (lf 7852433491)) (node (lf 132507192107241) (lf 891802890870915108) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832447049751) (lf 13691543628) (lf 47832447049751) (lf 47832447049751)) (node (lf 417835) (lf 116561923440716) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 140753864188020) (lf 1728715) (lf 1728715)) (node (lf 1112522164304265398) (lf 13288210502) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 55528894341157) (lf 1080962877555081268) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 9150368779262130241576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 140746884251660) (lf 7315693605) (lf 7315693605)) (node (lf 3178761) (lf 1108013059601662032) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548883) (lf 3326231) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 918844288233209928) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027664485213765386246) (lf 8855392010868080934952) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047274535) (lf 127552879132686) (lf 7047274535) (lf 7047274535))) (node (node (lf 40134926016521) (lf 3391821) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915460010125) (lf 7084333429808762830864) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 8265096208204882935862) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722466349) (lf 10066788374) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480967) (lf 3473791) (lf 10671480967) (lf 10671480967)) (node (lf 1499191) (lf 117659287601196) (lf 1499191) (lf 1499191)) (node (lf 6376054807) (lf 85222218137622) (lf 6376054807) (lf 6376054807)) (node (lf 2007157) (lf 108862791794726) (lf 2007157) (lf 2007157))) (node (node (lf 118209782210711) (lf 878294296917508126) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 8855193846986918133790) (lf 12685058221) (lf 12685058221)) (node (lf 778271) (lf 8560172030501967134728) (lf 778271) (lf 778271)) (node (lf 140754200477928) (lf 135255903092846) (lf 140754200477928) (lf 140754200477928)))) (node (node (node (lf 1089541) (lf 3457321) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1080980471888609364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 8855392013067104190508) (lf 57729796874311) (lf 57729796874311)) (node (lf 15503777959) (lf 7231862348601457147924) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454313395251101828) (lf 3318163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11142328850567594819598) (lf 9150449830861283524624) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 122059348295822) (lf 8855392024062220468288) (lf 122059348295822) (lf 122059348295822)) (node (lf 15906676909) (lf 1153029266813255702) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940489) (lf 900827137522073616) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418967) (lf 109963242962996) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798001593970114710) (lf 13154607172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641205973) (lf 8560172046994641551398) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 86441664369572064459407374) (lf 878307491728326696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 7896026205547059920926) (lf 12953575583) (lf 12953575583)) (node (lf 942181) (lf 82472767504396) (lf 942181) (lf 942181)) (node (lf 210014640521278) (lf 134148203872312) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 11074117765) (lf 3178809) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402121) (lf 95667175669776) (lf 128104447402121) (lf 128104447402121)) (node (lf 110514274869385) (lf 8265042160611307880494) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 134150351650836) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112709673787531) (lf 3211625) (lf 112709673787531) (lf 112709673787531)) (node (lf 7717953587) (lf 92369580261406) (lf 7717953587) (lf 7717953587)) (node (lf 12396644407632368042000) (lf 9150539935839179931724) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16040943791) (lf 1153012775078117412) (lf 16040943791) (lf 16040943791))) (node (node (lf 14295408787) (lf 13087653934) (lf 14295408787) (lf 14295408787)) (node (lf 35737953542185) (lf 112163071557696) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 107762542051396) (lf 761931) (lf 761931)) (node (lf 136905775538391) (lf 15570108472) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 319523) (lf 864786796906020910) (lf 319523) (lf 319523)) (node (lf 581699) (lf 9150593953745941037086) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 127552744914956) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 1062957271447371844) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 4765048839) (lf 4765048839)) (node (lf 15772000427) (lf 9150296708473952649232) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 8265096207105371308084) (lf 15772246155) (lf 15772246155)) (node (lf 9150634525732254580904) (lf 9003056024455457079316) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 25839664226311) (lf 3309941) (lf 25839664226311) (lf 25839664226311)) (node (lf 64324987297813) (lf 100066832859176) (lf 64324987297813) (lf 64324987297813)) (node (lf 5704818709) (lf 10403020812) (lf 5704818709) (lf 5704818709)) (node (lf 1153054011731837160) (lf 1107975676205924388) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10256777044238822162438) (lf 14227767363) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548459) (lf 136353133035596) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 90169080578056) (lf 1810525) (lf 1810525)) (node (lf 8121147497) (lf 135253218738246) (lf 8121147497) (lf 8121147497))) (node (node (lf 88255274414891845003001860) (lf 864791194952532022) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 7379517376979811090472) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304034852) (lf 6051207674188580175886) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3293449) (lf 1108019656671526992) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 963880284506996808) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503794375) (lf 7379508371979579588652) (lf 15503794375) (lf 15503794375)) (node (lf 7986798663) (lf 882783596854050830) (lf 7986798663) (lf 7986798663))) (node (node (lf 9740205152083120300038) (lf 3244369) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062952877763674276) (lf 8855220860888101011472) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062962225558880396) (lf 9150593966940080570422) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057873101) (lf 127553416003606) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1187857) (lf 10939924496) (lf 1187857) (lf 1187857)) (node (lf 31339772698647) (lf 98967723868206) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 11007123492) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724918087124272185396) (lf 135251071254566) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 1237129) (lf 878307491057238046) (lf 1237129) (lf 1237129)) (node (lf 4362592311) (lf 8264916051025648255006) (lf 4362592311) (lf 4362592311)) (node (lf 1827031) (lf 1153030365385375752) (lf 1827031) (lf 1827031)) (node (lf 17248985277) (lf 17181884534) (lf 17248985277) (lf 17248985277)))) (node (node (node (lf 4630585349) (lf 3457325) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 1080981565829988419) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259986953) (lf 7084369475098456277038) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738601) (lf 9076536755975767752724) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2885804043) (lf 3490145) (lf 2885804043) (lf 2885804043)) (node (lf 105015105872015) (lf 8265042144118633463824) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071978770662473870) (lf 9150593972437638709312) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1957999) (lf 1044917583902015510) (lf 1957999) (lf 1957999))) (node (node (lf 3422740499) (lf 1080971122617221136) (lf 3422740499) (lf 3422740499)) (node (lf 855784546461073558) (lf 123157382692916) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510272585) (lf 15838961772) (lf 6510272585) (lf 6510272585)) (node (lf 16443547829) (lf 1153030367398641702) (lf 16443547829) (lf 16443547829))) (node (node (lf 14966841503) (lf 918841537642201128) (lf 14966841503) (lf 14966841503)) (node (lf 864796144030826654) (lf 7896107270340352737310) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 843843) (lf 7231862344203410636812) (lf 843843) (lf 843843)) (node (lf 17249018081) (lf 140753058463800) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221798021) (lf 3309881) (lf 13221798021) (lf 13221798021)) (node (lf 1044928033423917192) (lf 109960827043856) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 110514207752328) (lf 8265105211006091182126) (lf 110514207752328) (lf 110514207752328)) (node (lf 132506789388489) (lf 891794094777892884) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 112711552868493) (lf 3342697) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282405043) (lf 100066161770526) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 9150593983432754987092) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 11006509092) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295670933) (lf 12215148598) (lf 14295670933) (lf 14295670933)) (node (lf 11511308765289750364200) (lf 131954281152576) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 12765570287955020955674) (lf 108862053679174) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 136905775308983) (lf 16509747256) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1368227) (lf 1008913530592428078) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 7822194198753371848744) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 17181016076) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 1153051260133146692) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 13355786375) (lf 13355786375)) (node (lf 8633859947400709554314) (lf 7527028265980833103888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710733) (lf 8855446060660679245876) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976939) (lf 738672806019235862) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961376916589078724614) (lf 3309943) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 99517816152213) (lf 116559507521576) (lf 99517816152213) (lf 99517816152213)) (node (lf 117112149942421) (lf 747682759824424974) (lf 117112149942421) (lf 117112149942421)) (node (lf 140753663541480) (lf 8781532974780047196196) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 14429642899) (lf 14362001475) (lf 14429642899) (lf 14429642899)) (node (lf 1564827) (lf 136353669906516) (lf 1564827) (lf 1564827)) (node (lf 15101305045) (lf 107761266884616) (lf 15101305045) (lf 15101305045)) (node (lf 66528306077753) (lf 15972810832) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 125905692598437) (lf 1008906383028650038) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907571875973) (lf 7822284270745919422504) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 738668407972724750) (lf 15638241445) (lf 15638241445)) (lf 3244303)))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 1117002671837872200) (lf 127005875314855) (lf 127005875314855)) (node (lf 14430036103) (lf 8264961094718503436332) (lf 14430036103) (lf 14430036103)) (node (lf 16577798375) (lf 82473304375316) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004103) (lf 3211609) (lf 13490004103) (lf 13490004103)) (node (lf 1062952877763625100) (lf 7379517363785671557136) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040681671) (lf 7896107289032050409536) (lf 16040681671) (lf 16040681671)) (node (lf 130307900154029) (lf 17181098006) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361882121) (lf 878288798419763216) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633258023) (lf 112161863598126) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804653068487) (lf 882796796832153638) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641320661) (lf 91264834273318) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 221203) (lf 1008893184392323102) (lf 221203) (lf 221203)) (node (lf 4228309039) (lf 7822203200455068467230) (lf 4228309039) (lf 4228309039)) (node (lf 6510338129) (lf 1153055654153191432) (lf 6510338129) (lf 6510338129)) (node (lf 16443613373) (lf 1062957271447273528) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 2483200005) (lf 3457327) (lf 2483200005) (lf 2483200005)) (node (lf 31338833158153) (lf 1080987066810892384) (lf 31338833158153) (lf 31338833158153)) (node (lf 7047028805) (lf 9150404811357684154414) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205487820872) (lf 747678907372978196) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476787339) (lf 3195235) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 8855355968876922372112) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192781) (lf 8855355999663247949896) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449960495) (lf 9076843001849941131286) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013723795) (lf 10603749406) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220062870) (lf 109963377180726) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120967253) (lf 2097307) (lf 8120967253) (lf 8120967253)) (node (lf 8121147507) (lf 1107976775717748774) (lf 8121147507) (lf 8121147507))) (node (node (lf 1843359) (lf 1116985077504344104) (lf 1843359) (lf 1843359)) (node (lf 1441187619047702584) (lf 7822338308443889827870) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925349) (lf 1153011673955860492) (lf 1925349) (lf 1925349)) (node (lf 17248821441) (lf 140753863868472) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1543577607) (lf 3440955) (lf 1543577607) (lf 1543577607)) (node (lf 1400875) (lf 123154966773776) (lf 1400875) (lf 1400875)) (node (lf 127556839309448) (lf 7527091336166825705524) (lf 127556839309448) (lf 127556839309448)) (node (lf 128108474212521) (lf 7305793440084505690132) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7527046280383705464964) (lf 3342703) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308953267) (lf 116558836432926) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 9150666047623862812768) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792662171752) (lf 134151425392676) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 30238650327059) (lf 12885450816) (lf 30238650327059) (lf 30238650327059)) (node (lf 499755) (lf 117661166649416) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 134150821412944) (lf 1810587) (lf 1810587)) (node (lf 1117028513516142774) (lf 127556503011396) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 29140078370853) (lf 900818892459933748) (lf 29140078370853) (lf 29140078370853)) (node (lf 46734412161093) (lf 6715398561528040243240) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 140746884055052) (lf 7852597349) (lf 7852597349)) (node (lf 3482023) (lf 140750776565830) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3162439) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 9150341744470226436112) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 8855301946572114755638) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 8707601875600417259542) (lf 16040943819) (lf 16040943819))) (node (node (lf 96216999387271) (lf 3449251) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702859460773) (lf 136350717116456) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653364932) (lf 10403086356) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986896947) (lf 8560181053094384680996) (lf 7986896947) (lf 7986896947))) (node (node (lf 12282159239) (lf 15033172035) (lf 12282159239) (lf 12282159239)) (node (lf 855787295240175770) (lf 131956428636256) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810645) (lf 129751499767816) (lf 1810645) (lf 1810645)) (node (lf 141303956300021) (lf 129757942218856) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 125906229502117) (lf 1116992774085738550) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 7822320299542938452008) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547845) (lf 9002749776382260445198) (lf 16443547845) (lf 16443547845)) (lf 3457297))))))
set_option maxRecDepth 524288 in
private def p36856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x432e80887e6a193164c25750c780e24282862c9030fd1430e80888cc913722bc44d50c1a162225285fc3cf0822024c85ec87f12021f9a85dc26b05791dae7bc876b1ef542e60258406a16f1764383856ca16b187433550b386d22194484885a83e3073482481f091fb0e641de47dd8fba23f21f3c3cd07cd36a601d80431b5110361e7840ca163240443f50af8abe15ac24a50ad839a07b2855c3cd0bc210ec1f350a98e0615b2853c2e90bc600fc0f750a58bc210fc32150a3839e01ac18b8211104f0d5c4138901109d428613580bf0229427e39c87a481cb05f42cc81b881c3038400a80e4a13b1304091509b8afa0fb424a50998e6a1c8c2ec50978b46153e1e08487916e22e443644838906153c24350958afe1cac3d450938b021e9a848c7a50f4e1c042fc85d88f9b015420147cb80221f343e550898b461ec4843cfff11613cfe2918f3ea10b3d3c3b98f84a0ff1dec3b78f56a0d717d420050578bee09343364f2d8bc607b2004c009023e3cb2004c11f00c600247b3505589ea13e42b6504f8b3a072279fc33520fd301605f82b10229228616f837e900b15f424c408b8e661e32044c2d70671002600490908017207c42840098c5e075c08f808901160174706800b1eba2014198832b1e9a34cc1eb805b0326060c0ba8e49084612a42268f771ee6002476b860300ae381405f837f07220e4c1054805823e002c7ae805d1c1a18bc0eb83d7100a02240458117010e016c82c822d05760ac415b81931c923d34450844d049a108c76b850b0a460ba47bd8773190a40f42788f7d0f0a3de2450cf4d1eee0a840d88d3307ae421c7b947d38fa622842a3400b823e18bc0eb88050112022c043805b180a416411583351ef63d341ee862f07ae016c0c981831c92108c3b9845f001641aa602c11f00ba38340d88d330c5e075c40280890116045c04382b1056e415419a821706563d347bd837f07ba0f5c02d81930306392421184ef0ee6117c0058ed70bee3014172820505220e2c0e48f750b3a11fc8274c05800e00046028356801717b4005800109de0ba41f4905706ad3cf65b780c9162938663b9876f1c31215646e8854900b047c4028f2d80be3a52402c11f00c620147b34e0587aa075402b802c80130ba40044c058296200c428400980120004304877b0bc64212402c805061e047c044808b022e018402e808700b60f5c84490591e5a348c70281b1022a12842538193002a009471f8f1f0322142c291851b082a3cfc2b687731e7a101c2ff85f50c061e3412c8c04a1134224848c11f00c23c42847c5fb091a1002846c5fb091a102279ec4e509f240f41768f3ca11715f42b65089900a047c044808b022e017404381931c1a0c3c02d81d70c5e08b41eb80c505620aec7ae8e491e9a34cc8448f73089a17d412684231dae1284253850b0a46146c1748f7b0ada1dcc81e84e509e210047bc848d1eea1a1414c827f0bb230ac3908c16a07b001c000903c9007240c401508985763ddc6998f4d056e0ac40d8830f00b6075c317822d05420f5c31890878ef6182412e80570942129c085802d027e05041bf856d210e3dd42ee86d70cee190c36188cd11b7240446d508780ae180c24682910812082c2bb88ef871207223ebc7d711dd421632181ef103e233a841c60300ae101281ec14b207a151a840c89f103f240c40f507f8e021d8a412c13b06fd1f6e3ed882481870694061507d822e072282ac11f0112022c0c9806100c6017402d800b000e00047068f671e2239247a684a903ae18bc2778f77045a41f47b9824d1dae17b4174905507d141f600580010bc218243bd864320720fa283dc8d320f32374450507785da31ca83ac6090c163e3a839c57920e3119424a506f83ea00b2830c025032120468308810a0db1adc1614805861e047c045805f00c2018c02d800b000e00047b38e951e22064c0eb862f1c9208b42778149100a1f4c43c83e90bc217b47b9906b849a3b5a3f2c8110fca22c42d150698c5a08b2833c1d7045d41960df8ad8a0c7044c1615061921222c282fc14f02aa00b282ec26b0585416e2be8500a0b3075c317822ea0af21d44818850a0ab052c43c905391ba201246cc8f311b1414681f8544a07b40f4401504f801600042a5903f07c941364818874a09718bc1164833920a20ca824c87b115e208a823c581093541161c59028a087199c22f50418a8e40fe43a903d9206227a81dc6670f1d40e643a8903119d40de0ef8ed8a06b241c370503384d60afa818c61f0cd119ce13586b103ee0a5a338c6710b7a19ca817c6250ebd241e483890911c123960ac83fb0a111f7e3ef88e4a05b0d041bc82c6a05707640ed837ea05309ac14d502788d215b2812c36f057d408e1c986b30f5140561cb901490031f7c3ff81228fc31f84400502183e60e3c14a501f90ce211e4828846a03b0f641ed856ca0370b5c80cc26b071e0dfa80bc38f053540561658328a02717fc20350119202209a807c3c306b522f6489886f877a1f8e3f1886e8f931f2445e85baa01b1ec4487883f91ce20fa41dc9091075402e09c802ca013135c2815007833a0e6c1e081ad200b2194801c909102140064888819917220627ffc909120d3ff61c78296878b0f041e1c907121221921adc3c506b60f0a7fdc19d0b120e6c0d54ff988ce124a7fbc46b0959) (ReplayFast.packedGroup 6 0x22a646485ee8b77231c2dd48a7918a16ea445c8c30b75217e46085ba8aaf22b42ab485d914e155a422c8ab0aad210e454855688c7222c231436990be0da2418c85d06d10b5642182d48fa3211416a4269906209a2008c7d100211f3e3e780108fab1f5400847d98fb2004289bc06f226d0cfe1eb833ea29710d48a5422f83ae08ba87ec1d521f907b62f381eca1a301bc8684da9807e36a2072c1a101c9429e12090a68f9b0f543e6508f87aa423a846c3d5211941ae1ea906aa0af188c82b4c0580f630120a1c1a3028509de0ec82768457075c115422983ae08a2105c1d5041508260ea8208840b0754102420783aa081a113c1d7044d100e1ea840288130f54204442387ae108a171c1db05c5138e1ed84e28407075410141b9834206e2202c3d5080910061ea8400a0d301fc834518d8c56463282cc08320b1420e1ea9082a047160481151cf9d8e3bcc30788f8a39b0de41ba8338a397135c29250c382e600b247cc43f11f10a7e39587c68427183c0e790c304250a6614c836f053d47262ae84b289f3012c1eb85ff0a5a101427c84f50969471e36686f2a38b448c81f854aa21701ac0e7915b1016442a88dc43f2235470e1e685e1087e459a8e0c041223546fe0258454a2ab17ec8aa501b8762406a416c8631059459611d9164a37b156c29251bb88d212628dcc465093146de312875ca36b19e47fb51b38cf2176247cc041214a40e488d480f8e9a23e4407409984761dc404c90c3a186190a834c1d7066a41a28d8c7cb110146be2b3852ea2eb45d40b751ad8b3646ae23284aca2370f342f0911aa353069c0e451a78a2630028c9c3cf23254696854856d0282138a87dc13d0ad913ee27d90faa347073c152821087d30f341f451a1893e15b28cfc1cf042545960e7860f22c946761c8837ea337046404950e780fe075c19a90e6a33318342085197806602528cac10b0059464e289841291af235c3f85191a18a02528a8c51f22a1463e253856ca31b0f5c0408523084520a60358828a31715f4281518983060cf2006c00d01f1461e3ac85d8a30b1b0c2dc874ca113161c844490189f6066a25ac4650ad912c625885630969209e11c8319104e02623f9c9010fe5460e361882d10c6237a42dc90910b60da28c0c13509de01040a5517f8b2616a28bec7010eb9412e289904aa2f71bf443d51798cf21b9c35a504b879e412a8b8c3910605412e11c861b22e20c5c89b4875879a21d230cc06b0c3220a254fc1d7209523de0538a9e8a131d5c19e45058a0a156c284487589de01042a3889f1146240c457887511ee0fa42d7874ca2c301bc8b05177826a13bc0b7854722eb203c43188a4a2e71d5c295440787aa101a8b8d12f082545be30f866aa2db159c2b18524a2d70de415e51698be619ba8a0c4532281459e02084ef026a0fa40b78873100f240440345b38b6616ac8b2c3170425458e2b38524a2ab0f54028915490f7221c43d874ca2c344d48978098a2bf11942594099839e02628aec87509de240c44f854aa2b704d40b751598b961734016512fa25e221a8abc3d70be201442269155892210128a9c48f091615b28a8c5190ad9453e2cb856ca29b013406e514b80c644d28a4c32d06660dfa8a3c5ab217d4516226866c91f3218c47c48bf920622fc2dd487b915e23da116c1d704591f5e01b84ed22461c543eb887a91e3240447851438c4211348a0c5f50cdd44fe001816ea1ab073c03080998c32435204bc0970002026289ec3cd006e0fa289dc27306fd43168628874a27300dc8915137839e186c1095135879e185c2888412a26701540cd510d8c1e0c5c3bd910d21864492898d04d110144be457882aa25b158c249512b90fe21ca894c625205e449e2e786d2a24b17743215123879a17a427683e8a2431fc443188890821103e1e7840ea173164c0e4452d87ae113c85c452b8a561584296511f89ae14a288ec7010bfe176288dc4ef07d14466888816ea0270f548095117809a436a88ac3232219444e1e7841302d644461868884a21f185c28b84128fdf22bc3f7433f8c5601dc211433d867a0dcc19f50a7839a429a886c1cf22151fde47987f6a217183c03582129053073c09a8317042605bc405c829061b2374405415983f20564184c30d06da0c22884c19d0b0e0ea43d790010355441e2cb84150a49412e041904aa20b05f42cc8528a20707540278202a20311942574dd39b9e373436d8dd2906f239c41b50ff896a12b40608114907321c441c50fd8c06082a87dc4f70ad943e605c80da845f0ecc1da822ea1470bac85150f787620cda878c5d700593f968768fe521e143d62de90f38b7e1b4a878d0ed1f553f963bc8fe4a01b403415650ef81922daa46bc86311ad21fe480887f082107b60e6803b04fe07b2876c77b0eea3eba875c701205d3dd605c81148ecb02e406f47618ec217243b246d79eea3ddc36b8f72a1d3075c873c62d045d43961d6905ca1c70f542bb857908112186489836910e22182870c90d109b23fc42650df852e0a7c13680dca1bb1d7c3ae83350a4d436e05c80dca1b3069406e508589b21c32475c90311d51dae3b58f72a0ff41fc84250d783b209b401650bf80c642fa86ac3190425434e01085d8a1a3186c208c3cf08213ef63ba877b1f79208641088ed91ba23b2867c2d706fd43360eb86290bb1)) (q (ReplayFast.packedGroup 6 0x37ec289806d033204bc6f587cf1bee37cc18b861b22b644442094c4d91322adc2748099008a065c0cc812f0f9e3b5473a80690a26103c442830d1da23b04715831722b530e62fa85f31cf23a04020912291332adc2748099008a065c76b889900ea30e46f78dfd1bf61834289806d082622148589079119a313409780af156a37dc11884cb0ef61912626c5490ef637da61cc89900ea2adc2748099008a065c76b812f015e08c476a8e7500d2144c55a840f110a42c476c8ed120f223343bd864509961522462c5111d05226655b84e90132065c0cc812f113237bc6f58df71bfa37cc8f48dfa91333b5c25888991cee3b9c7168ee91d86434430d8513026a220455a88c9209a03c44388c4d1dca1b348aa8cc50dba3baa44ccc3900ca23147638ec91c52144c30681350ef6103c55a8885061a41e48ad8549061e132c66288c901e21b3444c48c580ca0c5c462823b1dfe38cc868851319032214186915a918b0c5c88e8eff1c621dec4628f01239d30e673d8e1b1cfa39cc3bd823b0c1e434447c90b11cf223348aa91251cfd2fbe18b911c956f01dc47988e7013201140978255015d285623288f7817a037247acee51c5a3ba486e88f8913330e40b38c4c8b3f1bac33444e989d2167a3e7c24f00ea02ba323c61f0f0245f22cfd1e51dad13a604c812f008a3b5c03b88e711ea02ba18ac1d70c5208b4016816b85ba050a07bd0151da102d63fb87ce813302d40cb8ed701ee02646d08df91bde11ec6408dfb0a2632f40cc8deb09de330c2be85010ace125204cc1990132450476b80b501ee065c47290650a0241c40cc9141062a01940b58513197a475c27491d9156913a62898199014e07046008c9f06922ada0b5cef31b7205ac71843159b5a39e470d816b88f613bc65d40999dae065c05a80990962476407b816b00ca066476a8513156a029c04d81c31b4a18a4116830f156d05ae6d68e7d1cf639e43068069007a44ac88940999dae02d407b819700ee0cfc4798199067a026403284e9062a046c6db8db51b7a05ac6d844e99e0e3b241918646862b0c547728e2d1dde3b0c1e685e1064613a218ac3151d8a38a476683cd0bc20c6c274c51522cd0c5618b823b11ee2fba04cce7d1cee39e47418e730bc2019c04c416b8bc2026207bc90500ee239c8ea40b5832e03dc6d0912f00963b5c05a88991bf902d66f78cf5009632046fd83cf00da144c3068a1508262204442830d20f237fc2cf85a1033237ac6fb81350072456c3bd816b0f960c542a380b5035a13a4700c81b0aad37fe2a485450eea13946ff4c819bde01dc19f88f31c0237cc1918515067a320207bc04b01ee22662fa8405080e45048f046478a2a320207bc8990096066407b88e520ca164c8808405080617fc28146458c8e16ac32240f78332226489781971dae12c476a80691b4a01d431480f7014e08b41878dbb9cea2ade289840f110a0c348ad8e2a81ef476455a8ab70a2601a473e80f7233136960cc8da50236479c0538dbb1ce63b247618f2d234d36ee03490d1111220b473a8ed122ca3b626d2cdad1b7636c46d28db523d308ec18b85132215479e55a8ab723ce144c73951e7a1a2144c07bc8830fee01a46d680b30a22442407b51e38bf646e25dec4fd2025226603b91a50096108c2de840508ca12cc2c9859b0ac2101c2be847111e60cfc89781971dae06642818255067a02bc08b81c1113239d483f8b891779437686e8eef0ede3ba25c4ccc702ce321244cc33d04aa13943b4878f053e1b54268889920f239d42a391e70a2a478c5c451e784aa151c0b3851517de478e80a8eeea28301dc473512fa3c601dc04e8021009644bc2fa8407080a15f41ea84b10c3a450433686e70932159c33f85d90e3e066428151e5885a3b528f1d12f11ce012c2fa8405080e47860cc857d09624194232861d0a061264373872b0cd144be8978ed6a3bf11a4061502d876240b28eec47b07cd476e2f886e70cd9476608d8db2a3af3b9423d8db4a3ab111421c8ef4a3a721941df4f01a2aa3c028e8c46d096547062f08640a34b189c211512f888a3b6288ed0d1225e44da889c47b2155443e3c887010f1d44362fd8404a1bb1dcc3bd8f06a0cb15842b384aea09711b401648f584aa23cc47a4dff880e17fc6ff50159db23cb611d8ec0921318a41154905887210b477948e58ab22392481c593220123fe829801091eb11142168efe91e718bc21148e78c42108a472c55d095d237680e91a4919718b486e44f9889e13e2464c06d22251f5e22087d68133183c04c482780c2209a463c06f2095231611d910c8b6701ac2d948c387aa4472460c3cf221d22e60e68f2c916f071483248af8afa23920d6c19d035907ae0e681ea83df07340f743e5879a0f921f5c3cd07d522b61a19014835f06740d741ab833a06aa0d4c19d035108560e7821488270f3c2094211839e0842438c43f2381206e438881a908b22e44224863917222da3ecc8630fb1216643188588ff3218c3fc47f190c61fc23eac8af0fa9228e45788a2910f22bc443480d915e2032448c8e7112120be473882e8fff239c3ff484991fe2122454c9051151210e482884290632414418488f920a223a42ec90910b9212e484884a8fa323743e848ab91ba23d2134c8f304d1225e479889688c7240c23142d592060b522f7c8cb0bdd) (q (ReplayFast.packedGroup 6 0xc0a92fc6230cd1497635e87b0a4b70334016525983e6094a92bc2d7060d49562b18498a4a717ec20352518e7a057419e50e1865243843d7524f82ae140a926c20d064d20564268814a49717fc20252498c5208a290ac7450f5e48543be524789b6050a922c2351e25490e07f82bca4831d0c3d7523f852a17f4104523d8c761b9291dc1f3246e48e63c98296a46f07cc182523589ae149a919d0e1064d48c620e85d8a45f083c193522d869a3d3a915c07b005948a635e9034a44f107c0c0852aa44b1aa43d3522381ae0a6a81ad0350f6148864478484973b0e9c1d48b9ca43f0ea43d7921da00206b290dc379052d486626b84fea42f0dd414b52158fba2432422c8451221484e3a587aea4230e8c907c7450f5d48363008204a417140c27f920980aa4432903c053040548160ae873d0675480e10b82bca40317dc10251ff840a080c2de80130455427606480f1035a42748fec7ff102d42f603084350c36025485e8412a08313bc020904107d147ee2fb91f98092081a8a0c451228145162fa9144a3ef07bc175800aa3eb17cc8fa500b80f2402a8cec73b05ae467243ac07b10e900260048094a3eb187437587850cd5446e8c89122a18b00cc8cb90c5223532f62798cbc8fef01ec3fb51f38c1e1dec8524f018066110478051f1809e081a8f7c865078147b617481eaa39f180c8e751eb802608228f4c37f23cf1c1417151e58c06015c77a51e18c06015c20451dd806242fa8ecc27706fd475e3408276a3ab173c2df873aa33700c402e919a8013002404b51cf80ae101a43fc5ed07ce42b423882790ec9207643f881c977b01545de4ef9849a3be28e1c5f522b9463e250918ea36f04ac87c41ef85d607ba8d8c5f30f0a19a28d3c5ed07cd07be2f581eea32717b48ee51818c2600c408f90bea2ef055c183516788ce1a128b2c2d70675002e0058356a1971854030811d054a024c8658210a2bb113420251318c5e08aa897c61300c600c408f8411217a0242895c471082244c41f3512580820ba40f7511d80d60c5c8cf51138c020822888c2d707620cea86ec5590a5143461c79028a0a7055c804503982ee050a80ac5f7040d3cb626b914e9e0f010c2f68f0105d221f43ed81ee9e0313bc1f44efb8a2610b4209459f8c3a167a77cc6230bee3bd6116822b0412406c1034ef38c060822777c37505353bae30182069d9b0c5428987d38fa62212764c135016600e41e791b106293b0e024820291ff01041e6813511fe4602741c59722bd37de2cb85249b7b01dc22880ae9b77012c22980ae893b018411e9196892f125c2ae849c8133144c30b831b013130e60208df6959718bc082822a95932b245658531158d23d635586f2910741c42328559095921d615d862920cd1fde15d8908862b01b48c942138e3a176204cc77310e901a66fa8213062a093c03a8623045a0c3c04c84250332065c47a80691b75151e42188b2862b30e40348ed708160264212845500960c548ec8ed917de18342088885216241e44668dbd1db617ec248840909ca065c2a385131ce90c5618a8c39013201a410987f70c5201d421280ad0332065c1168e331cfa0c3c2898c81081d1fde7418c38862b30e4205809908aa3a0c61c82130c5201a404c84250c1a104444187f700960f542058075015a06640cb822b054203e4058906506293a0e20584b09cf71b6c76e4e7785ae0c0a739c62d045536e616f908498733b541098db9153e18bc1878099089e30e476c4dad84e6176261ccc39033202642128ed7032e36b271bc5610ace12ca6d6ced31da239d471585e100ca21c48e18879209a14546269053119e3b8c8c082ed1dbe36b46d0863f0c123b7271ac22f1bf930e63bd8775187138b62b2856b095d38a627e84089bfb166c0dc4dfb8d0202ec13b4c398ed243748be8eec97df1dec76848c9a07218fa109c2131be9134e3c18ee284273b0404c8425032e2fbc76b8e751b720664109845308a202a48688ed31102220c442904d112e41e42898e2b1192134c6fe4bef81323b5c0cb8199042623d62288ed48427109407b82131cea2fbc76042139d8203dc1098e291db1084e03384251daa113c10988f51db1231630e85f10dce19aa269c7691dae38b46fd84d308f21b544628545096213bc85a85f11c69231628988c51c36187c61c866a9c5b14e429f8ac311ca419428048c98c360f3c03381cf026a01043e580e9119138a686e87690ef61dd47738eed0c5645f26ffc135119137f627785469bf7434486084ce9bef13bc1f24df38be6187c3c0866a9bdf11942494deba0f222126d2d1350a2236926dec5dd0dba18fa6d2c88520f2152264fc06b22c923e68ae88708427084c77a8f071cfa327c719832322ed084e3078da50bc223e41098e1b064638da6d2ce791df638bc1918515221523d63078da5119a40440cc860f11ea459473c88f91c3536e605680989b6315dc2804dad8db63b747708edf1b423b8a0b0c1610f95369632186450bbe178436d8ef91dee3bf46d0c7010efe46da47acee90c1e3b9471688f510e223e431588730ed21dd48088eed233e1c04187876299eb05440a1403d807a444a65ec5e907d12fbe5f78ed0993f14547834c4d8a2a3b8255bc7f501f122662cd83b3037102d605a80f889d3012c2fa840481332adc2748099008a065c44c8c4d1bde) (ReplayFast.packedGroup 6 0x35662138d58a2f3170c2e2802ca2b30f5c256513783061d5c19d512f834606941ea804b005944960ea80490059448e1be8377034a068408a84a9057d43c60828130a17b1c7438650a58b520f2c0e450418b1e487a61cd18d0335301e0c1819a9443188425b49c58ad6159425b493380a64b5a3e4c9350a6224ca2f1c56b0aca12b2004c0310011126e180815a83db19e4866403b83da33bc01d8d351a5a1dec4e28ce30062091422580090fd21fbc826881f11aa126c1ea83d71a5e34c430690a489371dec24d8d2f0bc2448c8f990a50f9234ec68d86070c1234f42fc870103ae46cc69c449b83460694702849b1a2e00b42f181d70c86183c68d49c5807634d451081d503ae346c12a89c4944300ec69a8d2d0fae28843bd81a3034a00b41ea83d71a5e34c42f08199032e33fc6828513208128860258049008e34bc68b8cff04823c1a4e2c1d5128608dc68b487387aa0f5c22d47d7888a34ca3e4c60b0ede190a37dc5e10bc634bc02b8d168bd307f414a449b80ae015468b90a719fd0c560d181a50baa43c201dc56b0346157c0d285e9007600b41ea8d33092a33bc1ea8d2f08f625aa01dccef03aa345c01d837106fa0a542e981d70bd219d40f685f10df608c424d84250cca1ad469990af25c2114c6988ce300c60c5408f87e70125126e0eb8d1b03aa345c1b8837d052a174c2f883770abe0dec24d86b50cd242bc203872b1a761e943c18d2d06720c1469e82eb0632276a37dc1d51a2e075c68d8943046634b218ac1d71a3601bc30d81d51a2e068c0d0901121620c542098d050a1606441878d2d046644da33ac1a3034a45622f4c9c51a5e30e46718441180e08c40178019003607b42f88cef1a6642bc23d90bd0cea19e446285d90ed21bec38e8d3b0bd21f5a33acd2f079a17c42af837b0ad234e424d866b1a7e1e143c18d3b09fe1c3469e85e909da448c37e85d90c22288443986750f9142f62b585650c3a18842564c39938a34bc0238cff19de157c2b484ef0a0234cc857847b16cd301e4e28d2f005e07b42f8837d06e230e43738679180e338c0248047052a345c67f86b50bda13bc23883eb10fa1f6c8928d2c980f30e40f685f10cf21b9c4e280871a5e33bc2af85691a6642bc23d91790d6a33fc02c850103ea13bc6034c39938a34bc0178cef217a338c2208d3308f645e467f912f187145e6220802f00a6345c8c9912f90fa1fc400450bd938a34bc0238cff09de15a42af8501009233bc69990af08f6301c68b8cff06fa0dc41bb837b034a0684050824f057e34b4181811505d233e408d8a9a938b07b4677837d06e2015c02582951a2e338c975804b19c600bc89789c50c46188430f8d1b1a6234f428890bca25f012c67185f1084a0fc42268d331a6244bc8bc8d38938b012c67180571a2e00bc699811f088e025c3f4881f1a7e1bb48d88d3b03de34b224dc6ed1a7d07b64e28d3719de126c697804b19c607b4977c4471a6507b60258ce300ae345c01781ed25d708fc69641eda5d607b224dccef1a6e27142b5855f0ad20f7423f849b25de09fc68b805319fe1404978c4ef16cd4bbe2af856b07ba126c6778d3708fe0dc41be829b16154bb62128096a5d7208c3f78008a5d3188c11552e787ae12da4e2c37106fa0a6c2b5855f1a6e33bc97384991a2e09fc4e2847d1a654b9e6778d370ad6068c2af81a503aa3814016849b1a5e11fc4b552e58b8600b2971c39b077d27160d181a5138a271c01652e1889e113412b509f8afe0e4484f47d38a221f4c89a52df8c5e020c8f252dd842e096a55dc15703351a8e29e853f15751a5e34b86a30bb14b6e2fd85f909fd21a62cc8757031e14a2192c397064a0efc4268868a59b19fc2b6418d87e2117a0c3c187031a00b27fcc6a70b02135c1f692cd09fe3fe484c52d989ae140296bc30125714b5613882c2a5a70f541ec8492a5a31a8434a85d8a59f1c9439b85d8a41f0e8c90752cd8c96106c22a42898ace158c294428585120d7c14252cb9ffe400c1d49293035a1adc07384b6a35f165c8d784b6a593135c963c597082a441c29391098e7a057488452c5875e1f1a961cf49088235d221ec43d08763672960cfd31b2211247ea52bf842e0b0295ec101083e12c293ac0a724e949ee1c2927aa4870dbc1b5821924854aee318878ca573180410552b78432094a162c21d04a50b06162837505814ad62cb81770a514ace08286cd05854ac63538492a55f085c19e52ad82ba039c0d752aba39a0afa954c7b70f4d4a9e1de92a587861eba951c62d04514a8626f8142a53f077c1a9863b1dd14a761c687a6a50b163c1d4874b25094a6e03d8226a5332a7c2585297a31a23cc19c52958d7a4a4e1d4858f0f614a4631d8f86a51f05340a9802ca51b2124179528b88da030a944c4bf2069449e2e49126a50f1d1416588610f5d1c1e38384e2a50b059c3d99001035d41b6073906c9083210415652838bfa0812420c81910814a061b382f2a4ff1af43d6527d840a18042fe87a8a41f161c907527b84c20a1a93cc219005949de3668105096549d6331825ca4e71edc938c72d0f4949be34387a8a4db11b407e80c2a4d7083439e833ca4d3088487b52678faa229a34cc6a50d321762920c58b248149961ce87aea4c70d3c47e522189861b82471d0350dc2154c91088e2a4b7034c92d526183e6)))) (q (q (ReplayFast.packedGroup 6 0xdec2b481a10f0a1e0c27f83050a4a0ce40ad81911c5a3dd415088b913f602646868d0b1a063444684842722c1026665e809893f727c449384c913f532f618b83231a9502666908d1f1a3a349c67e842d013129a698487cf0ad60df42b2837700ee448c15e86d3096524b60d2829301b50f9e02183e690ff345c697804310fd22e66918ed71ac2351c6878d571abe185c851487d808617b485646fb8ad6159403884b68893069406d86ab01b9104603e9122842301ec08a41618046434a049c4491a6e05842088d39012610c401d40939a6e024c43e86fb02c234c4108856b0aca4554697887f025612ba43fc9f31a6e069406e80db08e209e41498d170bda0f9a208cd3710fa024c69986fb02c234c4108806313e606943099181217e10446778117023a22048aa80db19f2413440f8d2f052621fc68b487d806221f467743e787ce412485640939a6634dc0b08d310422112404389f308ae024c01d8cef230234e4218c61d1a7e15ac2b28d25022212ba049cd370df60584698821100c627cc0d2887d0922038c86c82790526045c68b80930fd2207c8a390ac842310c46994161a5de22e403e8cf907ae1bec97e80811a0a346c03081cf010e27cc0d08211187633bc04b803101661fa4098841f08322ad4534892d02c1084645c837707ae1bec97e837d00fa0af468d80610892188469b89f310fa02543f39011042234e433c89218dce1b4a45cc3d70df64bf468d8061089227cc69b81a3034a00ec016887d22ae07546978d170bda110404a87e9209a207c8d390ad08e2352237dc013007601446978441002600ec0268cff009e345c0288d2f13e63c1c69644499a6e112437d842522aa340237dc6fb1a6920760ea804f00591bee69984490df6207445c8051009a27cc6978cff124233e402e90c4924304ac4f98d37095234e430486db2382233c826881f1d9233c407048b9903a1bec1eb844913e634dc97e88b92156248467b8cbd012533de0d181a500b6018401681d51a292486224881d117242ac37d83d725fa021c4f981dd04ae33dc049805d124142ae69b81a5022e036c67890491d912486490809299ef34dc65ec7e9209a3b22490c1a3034a016c030802d19ee04ac49048b98df60f5c97e881d089227cc0d280e321b209e408b8cbd1172208c3f7809300c201740958cf6997b34dc0d280e30526345a40ec44910fa34da37dc4491a6e178c33c89f31a6e069469880630c1a207443e80930fd21fbc826881f11aa33c476480e300a2013437d8d2f19fe190465e86d51a761e4c9824ec988e2124469990ab1a5d33c64f98d3704f20a4c45c8d1690fb0694678481d80c634dc0d28117103a00bc01b80dd092234ba40ec11713e634dc0d2881d01ba036c23884911a6609e41498d2f2156345c43e87db1171207608b860d13e6013c68b881d00a234bc37d860d225520760708279103a22e26a4c27901c533c60178037006a34bc68b84910526038a224c4491a6200ec02d8c3b13e634d421b860d23ba183421b912125ee33c2692c6790dd21b4a680cd35088634ba108c61504220a9467c444986ee00ec03e837d01060af4040802113e634dc68d8cf91a6a33bc6828d330c1e00c422490cb233634e43f487e70fde19e4313904d2022235401e91151a5e34f44618d3b0bbe190436a86d293e727cc69b4cfb9a6a091469649f393e608c42b5856519f62a8c01d8ce325ea346c11c8d2c9547013c5514cfb93e6338c9758d1699cb346c68b823519c533862b5856509650036006816e975f2ebc6748ce1047633925d7cbaf1a9208f468e4baf848a08e46924aa38bfa0a4c10349f3832e06649839309046215942b48cfb1546114c228852713e634c468285690abe14040d281a300ea075c0168513145a33fc2778d2e93e715942b4852706ee0dec19b8d05175e0c5c6988513013e068c0d289f313ea00b25d7c5690abe14040d181a519fa34847648d1e954708c49848cfb1a8a1f3c057807100ee346c68285650ad2149c1bd8377066e0df418b82bd1a6233e42898baf154533ee6808cfb0f9e01d4097803a99f7347467d8d45825e026c01d4d019a0234240d185650abe15a40d2845308a214046a185271a8a3b262778513145a28ac04f802c99f7342403581cf1a0215942b480af00e201dc67d85271a8a144c30d930b22aa351c678842d1d914c2e680855f0ad214046a184ef084e330a983d3072613004c022803aa60f34d411893071a3608ec6965307834606940eb8075225e00b401d83d7025e11540575179834606948bc530586e2157c35a85f90f4946ce2b5856500e246ca981c53f15cd4c063b987d2893713f424d52ff86fa0dc40d280dd01c2013c14b52fd834606940eb808300594bee14b92f98ad6157c0d280e101b6014424952f580f64bd297bc245012d44960d181a522494bd604184ae8123109404852f38b1e06b296bc1670e96344290fd005077d44c60419130906f20dc43551f3834207228d9c077095d464e08081309ab317c433648c7886a231a61dc03b06fa15941bb856919de356467c811919c601cc03a80771a0a0af469885270a262ebe68d8d0506ee0dec0d08d2d066e0c5c5d780f1187535662b2856900e201f403d807919c634c468d8d051ab2149c21a851316bd356621288c71a5935466a8843f1ab135466a684331aa1) (ReplayFast.packedGroup 6 0x4e063338790a6ff1054258537d953e14aa697c37306f234ba9bdcd4d26f340040d55377a6722b8c2c792059a9a48140d553718b361b349b85375968e351c9b68b78a6e7198c378535782ae0b649ab53718226457a9b7c1db261d4d969b281c8a0db4a4c83692f2a6db05f469b536b88fe3e6a92ac55924a94da68f9901aa6cf0ecc681817b041a0a9c0738dfca6cb06841d9817b067645149b1c26f06fd4ad61c781ff0e620c123f0c58f25690c7e18f82a8824b1f84092486f9a7221ba9b0c73d2575430e0bc90c2a6bf105422e535d80e202ba9adc34b1eb14ca641f82ae98b74ca462d535983fe1cc418448019002205a9abc173248d4c9e0879326a6ab0eec80281aaa68f212c41d820f06924d1a9a9c1f304a94d4659280f115c50a8e1b382a3064d4d3e1d281aca61b086c986519582224652086c1a305b24062083c10d020d4d360fe815306114d2e7a08ebb062e3ec29a4ce0725363c2a8eec56323b94d169a28b80a67b4d2499e8c14a6930d541a48c96a68f48bc1b382a6a68b0d2c5a3534383fa436a9a0c4fb060d4cfe03f822aa6234454988533d86962fd299dc1c9267305ec69b52038afa480a99bd00507814cd61f68496a6670c24998ce290a094cbe0be81c8a65b19e414b532b871e0de417b8294a65303c45e65327821200b2992c6670f194c8e12f837ea643083c1a48f0aa63f0de41b7837d1b594c761bc836f0609041e083802ca5cf0f64973531b85b61c3298cc305060e4c5e0298206947f28fc52085d8a62b044c82e531388d61a12988c26b071e40cc16190d1052e075c05c807b25fe07cc0fe8ef52032172c987c2d900594c361c7901920560b6c2ec530b832606e2984c57d07da469c27f47e18fc221b2983c56709594c1615f92f505854be62af856b25f2126297ec05108bd36b68158dad06fd4bde02790f8a5df0e6497752f580f608b2977c39718794bae16d837ea5af0f541eb8454a56b03c40d6528198ba03c45e7525d85b60c2a91bd147061548ae1bf902b04de17628acc3d922b148a60288408a437083c78c521580ea089a909c11b1bad480e1f6849284ef02fc13b51fd83fa0a628e0c57d238147ee26c84fea3db09bc8b351e58fc60f028f1c3b306fd47761378684a247199489151c187da37ba8d9c1670b1a06aa8d3c5670925466e0ab8504a30307ec12e51618d8e1bc28aec2d702f60cea8abc3ed0a09451e1bc829ca28b1d443aa85d8a25744ac37751398d8a1b242ec512b8c4a1b142ec5123815a44860f9825ca22f165c2595115871e07fc87ec26b052d1b2e20a852a8d8f1b1c36585d8a13b0e9484e50d3874e48a2865c3a3242934762c98d1c9a370eb468d45e38496178a47cc43f11f143161d3925c9a67119469947d79d921f5a85fc4df25690b1604e82c4a1570e3c91b449d88961272852c03f23d928560268a149df701b477d4acb81062b2a3e8c1d30fa10b560e982d484d30744134446387a2118a6a6c58f1a99351e1d18d46a147164c8af50498b26348a680c3911a0140962bc91b89a4b18946924fbd8c424512783c4412271230603688c09dd71dbc7de4d378b3634da4e2c5fd138904ee17d813a90ff17fc43f4ec987ae4bf2714c0571dd5358612891fa89d3114c27448f3810623ca6afc05721f9355e1d490031ffe163c6a681ab0e7a05742944d518ae612fc2d14d4fa5020a026a6c3a90f5d352e1c881570e720c1a6a4c21721ed351e2c592129a8b0e141dd4d398b1e400c7ff81ab06361eba69bc3b5022606e2699d1e3092934be16c8cfc9a4f086c36590329133063c44c4d238af216a218fcfff0f621eb42aa831f10b534861a4835a9a3f06b48fe81249a3b12cc2ae85a89a3740941e54d158b12168c84488b10d6e400c87280e70359344623285810d661262687d0870f5d34361d892029a170e749144d098e66493a681c17b07660cda680c72d0f4533fe1bc836d03e60a5a67ec2bf058602e49154cf7871e486c1824cf1871e07cc90d923699df01ec87449fb93f612ca65ec05509f6494a55ac6b3212529a63f281ac93f73dd403e84ac86230c4415349c5809e0a4c105492d891212342b649298bf207b245cc12b222d04ee09d91e690ff0154714481d8c5a08b225ad1410b2e11442fa852d09d215f426b84b48faf17d4226915d0106101c47386fb8afa119479645e380ea18b48f244498346069440e40998e561e92049c0930132338a218c4311aae10e46a64431884e10b46a740999a8a4c2469b8099084a10c401d90d9125a124443f4431813e02662b28569013200ec61d807700e6149c2188d351a6234143eb8513156910c604c803b00ee34dc21880770df502669848d3722aa026433a807700e211246a8861d138911264fd8d36813334dc9849155125a02648d980af08920f5c97e8254889334dc4968d5110fd0f9e2f683e681334c2486c8d37034a036c34f844914d2026421885e2813334dc984844921b2069406d869f0d6219a453487cf0346026401688b90f0606840d185690aca14941bb837b0672064469b8449197a33bc49484c91a6524a60d0891f126a4b5c4944cef8342269c51c92d713f932f669b915513f724b443f48b986e215941bb855f0342429204cc3710aca0ddc2af81a1214a34dc0d280db21b21ac422486690ed2455449689f303460dc42b283770abe)) (q (ReplayFast.packedGroup 6 0x4e3a671ccfb19c54f3e6b58d69023635ea9dec465096d4d266b59349048a383a9d1c64d0bb14e868508f7505354e2e692852aa5034e2c07892811762083c1a68f0aa73f10549cec59709594e4e2cb93bca71f07fc2f98304a70f18b403d822a974746bc5d15385869a2e029bbc071015e005408a4c95992a30f262bc4e30ad92e8e61e8c5717464da62c683a91a8e059c9bc4c95992a2ec49b3c3a524dd2e365f28c1317ea2e341cf926ea6cb0e9c920535b8b8219aa9a3c2f706fd4cf62cd9327037212cc0bc904a806b00d45aa53298e7a1eca988c0f10fc21af4994881699f3045c80d810d034a024c61d802d0d0e036497f4211834a084467c530d80f24282800c26b057a40cc07386b720024bca985c0751ce54b0e03a822c8c871094321527f84ba095493dc07521d100d61dc8034a4df1af43f09001a0024a4a917c4ed1f490c2e164830aa22b162c862507584d618ca831c3b52031405e35291148c670ed43194dff8eae063c19d4d0ba0ca149a420d2a320b2089c03f852a905f0de418548238d7a2102275c5550f5d11d66478c89176215d427584750b1e155a0f5c86506b500d601a81eb104628541ce8117078221948018fff105e2d1c16b83b126ed208e50a839d0782208c43282d7200620ec5bf8b2516221f8435e826115c60aa41068d02904728541ce83c110ca20ec5bf8b2516222d1c35e8261063d18ce366906283d7045c0f5933b006a07ac50a88228b071cf46a641eb806a28541ce81170782219c419858301c22c943198b6b1622032493d868703d62dac06493451b8d18ce1ce8a150782219480187e110760b5c5888ae304c24d9a2c1c035142a0e741e0886510763ffc8018391272e1ed42c182d70c65160e1c886a70b021ea439c93970f6a28541ce83c110ca3ffc5c08b4716e61d1492087ad0f5e2de42a086b70b061194256841516c128561c28b108c672e045928b1124821f841308b7915c6340c9d18898806b00d4396934d20460e4408b863304d628540f990ab06e60b6c67f82950d5e1a7406e90db00524b5486682bc942b18cc01a872d0722285480d855f24de024a50ac117168e2bec6908865105f3ffc9c24823873a045c9c34633806a091c396934d20460e7431981f321560c2498e81db06e60b5c16c8981164a2d1c5bf8b6b0d7a130c41786870dc2342c470858f10464c9c571482f96fe408c5b584c3164a0e4408b87a9202e156406290db10461fec091930b26a1208e8018fff0fc2351c57180e516f118ce01a82470e5a0e4408b863305ae4ad418281d513024d92319cb4715f62c941a4820f16fe3c2c35e92491ea5091e35481eb8f6a3402046c6b7272500d61c881171bfe054c04687c7156a47cc12381f3006a09ac14a829701ba07240cc86af0d3a00a41da930d04a500d612381f3046202341c887c7156a37fc0a9814d04f20b9401a82d7215607ac343869d130225f45928b7f16d64b3c261821f1a16340c1f3c58f15c50b4659286bd16fd07ae3e381170f4e15644c0897d039205ec1d99327037100d69a28b7f1de206640c98d891d56017c01a81eb10461fbc04a84c91f6109260c98d36848f02349da93ce811b045c83a86a91bfe054c0a68391011a091c0f982c5052e260486b42479bfe02349da839d06b621948018fff05ae0e445928b810fc2490412387250e6e4e7c571424785ae0e4418281ff15c62de468183b3273e039403d85c90455023613c8117011a08c40f9939d224611c48118bbd268a3b447a4819925860f9a046d33d0d52054c0a68391073a045c1ad88651ffe02345c09241168e1d146a687af0f5a160c35b898112fa2de4571932701ca0dd414e8a150965023699e835b10ca212c435882f1ffe0e740ee8b25168e2bec5c09347041e1d144bd897f01d603bc12482470f5a48bc31b8633011a1afc1684dff9bfe4da41c88dff05ae0c0c0f983070e6e1c9408b93a09bff37fc135839124fe07cc18482970f264d6a93fcdff022e4cf49e79075a3e609ac1c886a9222a0a5c86881d503fa07241da901905b60be4811931101ba00a43634dff9bfe0e440f9830320ea2d1c9a2839d06b621947ff8b2517022dfc3a2927ea0eb1aa467f42a385461eb26ffcb47267a0d6c4329003073a2c943f0933d06b621944258391073a2bec6ff830305924e3c9174dff83ba4cf41ad88651ffe351c435882f15f6083c1248247011e390c7858a9f24924a8c113807f1e9641d46ff8e8ea79f1f1c7ac534790ca0e7457d934717014f362b58684a7971ccc9e4c1570611451e1c7914706054f1e0f98298a78b198422e53c38e6207ec18453c18d560a629dfc41708ad499e3d492cf05a709cc98942d185a20b4c93353bda60e149a9ddc68f24794ee60788e14a76f105422b5369822e4da29dacb8106aa2bea9d9c58d200d4ec602880daa75f1e5480e92cea75b07e418153ab83f20c229d4c61f1e9d4d6e5c0935b168d4e9e39c9156a74b1e4c18453a3841a039c15353a183924e7e0d0817b1a060ecc1bf833b0c5a09bc0b0822aa73b0e440f986a92737437c67f939982a60c0a9cbc6a721254e563558296a727039c8af53918616420c282538f8e8a2e029c6c44d09614d1e3a29346989f01442804bb9989e03c45dc538b97ca03c45c653898322066a9c3c3c110ca3ffc5a393859a8e2de49c1d36d0391) (q (ReplayFast.packedGroup 6 0xaf49459278a8271d2c3d9540f8d9e1b442ec5405a80a503aa08c4d70afa0fb427f540d9ffe4f541d0819d20063ffc979832101ce503442d540f875a0e2487c93ad0585503612f82c2a8175014a004185831606140165409822634dc9e7807f0579501e16092d5044200b2190c3a30b1e353419081aaa80b01340278308a75b0de413880db009a4eb2a01cb810e8a2d1a9e7d3cf0585500687c80db003a09c496a93cf857a18a411651d7a1de2c426b5c0bf23ad04669e78d6b023204746e653ff81c2375a9fec6650ded4fee26f856ca7f30f0c9fbc38507814fd61068336a7e707540ed8304a46312cc258846b246137fe1d98dfea3e34fc48f88302a40b163c1d490031ffe48129f8c3030c020c1a9f7c73d0a5d06ce0d988dc8d2f119425986c50d2d478e16b91e2904703c44114bcd88ca2f32411c8230fc1485e18285fd2631405612a825d00ea419a4ddc0f12081238e01a8b2511c61ef44dd4e09837a2b8a471ce0907221e942c08b6b202a2dfc2b787a30d0e2c940758b110192238a80ace0907221e942c08b2501d62c441e58373075e405490b53ed8b021a9c3d44dd59b8e1de46ea53eb9ffe353218fc3a710760c7a9f4c9bb16494eae0a993aaa7cf199412d53e5873a0f02151c39f1ffe212c151885aa7c7054418353df84c20a029eed1b909264f6e02890f8937706f44dd537b8cc21e4280ac305060e054c3c88663202938267048034a6933dd400990f8a6470e9c35e82aca5a715f424952a38e621c8489c52698b36457a0dcc599031e06e2922c41d095938260de8e09164a1cb41c480eb13761ef49cb83cb242f045c07083a704c20eac571935117022d1c5b587e10192205c6e387ff107e0d340918121054e2bec25e8087041a096c3328b60a42b18b43af49bb93762b8a8ecc6630df10c463f08813102e20c441f83109c1303ac5884cfb8e7a1e3a67cc1930605337e1208f12992b030423591d88d2f12cc36485d90d2e2f362ff849291c7130c1d386bd11c52ee67ba801321b519d633a8ed9248a35f233ac675047a090c7604baf80e201d415e4a4582fe49a217cc37905f20a5a4ebc1191ae903ae01a838f022e03ac0f989d7075a09ac1e5923b20420a5c16d86af0d661e4c18488b9229a0b0c15e802903d9275e1c780eb03e6291408b8bb907961ee45d782d721560c0c91d87250e6e1e541be81d904de064c9ec833b043e176451f875d13ae40741d3859924de268a5d7c0eb022e0e3c5dc83cb03e62f343598793263a0c245d79020979b07cc1c78cff052e33dc181826f0e4a1cdc0cc825304ba188c0b09066977307cc1c7837306ea0eac181923b20422ad45d7cbb90332094a522c7bd0d52290690b83ca8ceb35bc11b8d7088eb10248f08051052903ae57d80eb04d60e3c1d683cb19be1ef43dc810d022e19d416b901b012630ec34392ff052e07540ff8baf08ea088467c8a45148218ec69a4baf992a2eba33ac0eb04d60e3c1d683cb19be06f43de87b9021a045c33a8bcd03b60b6c67d8629045a007401193db03da434414b80dd05f2408a67dc26b075a439498285cb2329337e1c781fd24724d325e6c26b2066337c8008bcc99bf0e3c85a88c503fe0a5a33ac10d04d60e3c08b837f012630ec34392ff052e03640ea81ff0cea2ebc23a8ce2975f40cc85a8bae8ceb325403a86750459325604986870abe069413582bd00e24b4c0164c158c521b4a075c1bd01d52e8e1c787370d5e1e8a5c6d3630da526ee1d2926f16fd11d63118cfa8423188c33540eb95c603ac23a838f13760f1c64a82d7071e045c1d48a21041a2c9407887e10422205c41f93229443163c1d482d706724f644dec73d02ba4dea4ddc3cb07562d1a23ac19d071e045c3de86a9213e4e5c1e587a306ea0e541d58297053630f40fe830123c203c43f090db1bda206c70884751c1103ae08b830f074203ac5f287e10b1e20644888b8d137626f41c787bd0d52091c9cb83cb0f464a7460a83750e4a1cdc2ac855d0e8a0a5c14d87b303fa1adc86d8a2081d70c3c075820d20b208a492492a32536089c90a862300fe4d240788ba298b71ef435486f081d70c3c07593dd19be0d343a28f572082316c31d8f4f26b7187c9ad875e99bf0e8466f8c5d041e4c429eec0eb071e1cb43dc87a50f4615642ae869d0f161e4439e861f0da612cc07383a10b1e4bcc40c891105a21eca075c30f071e045c3de86a9048e424c3d383cb0f4615642ae837306ea1c9439b8297053607540fe80dd21b600a40758c5d069a288481793dc94431bc43428a210bb103ae187820f01d52076295807510394f5635b9292a5031d0c820512b882e12c2701d12b0f1d2ee68a6801d20ce0664311825c933f13743a78721263523fe34c80efa6261762075ce0325023c2c07880eb01de267c47f93d5011e09149ef8bb891ff4ad4785838f05ca065c0cc8e8506060c1c71c831b03fa1ccc47f8f171e1a1e0420486ab0df14f86232939ea7bf198478953798752163c9bc9292a45b0c242f8819904b9324e64b874319252f365e68bb1179e18ec91653dd8e8a3d5a9edc013003a0e3c0ff8297052a1ac406e5001875240029ecc2d7066d4f5e850837ea7ab083c6b853d3832e094a6d1d3271bf935ae6b58da3023e38329e8c5590aba12da991d323054d33ee67d866aa71f1bac2584cfb871e) (ReplayFast.packedGroup 6 0x28c12e546983aa075c12a54658eae1e3a04cc57f0131515e0fa80d90531514e02280dca6eb036406881851b454d4616e833aa30f087c8c34f918d7a3e42946c74505454a1e1ce924d86a20efa8ebc6a70f41067e0cf8b108a3b1d148eb419f822e14740e4851d006a2cdc1c3819f16aa0e741e088651ffe4ce49ba4c7986860d2c63c4c9786a2325a8cfc0ad03350da694683688eab16043aa4e098cca1be26b5c25528a6096a28ec19f006a045c1d68d6b0f722bec59b8b81070e38245a39403068e475c571851d233d475e1d18347059606742c78d4d20824a1c48680e704be213492682bc8a3b16045a387b917020d1ca01851c9c134aac704519fa3ae03846e3451d8342166c69b84650ada3d5c28e87609ad7067c683c38d27090c46380875e833f2c440cf8117062207223aac6ad0e521e82109c58121261e9434d86ad04250c460cf8035022e0e343aa87bd272e475c0708ae3166e2c949a8819d074a0e1c1308823168e0c446e3482387560f2a3aac19f15c62c945bf8261074a208a0cfcb11037a51945928b550732098401a8b37070e067c5a382cb068635ac4328d2b10b5067e01a8b3715f6067c1a88755170125f62c086a723711d56331897d13021d52405c5810d4e11949ee419f82f60ecc187839904c200d459b8387034e35144328867107637f407382ad054e515c360819f1a0e01ac0b4880b233d380e39587908eab1ed43c8878f0e521c743aa92d11c05519e39587a0a8cb00d459b81bd070e2c945bf8b5505a209841d383c110ca3ffc41d831f222a0ab45a38b7901ce22629ffc11727fd518e30f833ca8c315fc39d545f874e0e8c61e545da00a46caa2dc21720595166333825aa5570ec410b9459103224446a692930e7a1adc95554598752163c97981ab01ce057468683791a914afe36692bea8af09841cc82a7106208341648d02a8ab0b746a453eba7d62d1a6b5c3971a890ad615a8d6aa8a7012495c5451841a0aa2173c36705ce0a02a21c5fd2885513e11082bca89b0cac15e544b85ba0dfaa24c26b20520a5c02785f70411511e38f9084a88b375c8818ee2a887012410442afa0063ffc902837920d90aae1578365055550fe3ab81830a1244c429554398bee0a62a05c1830b2e447a397c72f0f2141b61d4906ca3670e848d95409876a5022779c61f0ecd205602b8ef28653059c2c68329102a06aa80fc3bb203e0bcaa02c035166d4fae1a18f58a75b4eb4630834f18f94eb61a2834918c54ea639785d8a54b0a6c14b804f222548b6013801901b947c61ed83d509fd336e027804d0605324e649871b8e8a1d2c66d4717a7d621922d7c71b0b5e1c5a6eac3850505275e6e389d71c0d28d6952835a810b19ec25b4035810a00d2510c391242e1ea24e5c0550605268e1c8801b259e238e18380530609021647183ad0722272c04282d71a92085c0cb819303060ce496e80eb8c8e0c1a042c11701d6238c1c889cb075a50e40de83cb14421e4c9d58dd523e21a1c049902b0f3202141bc82d9134649e2042c8e30722272c1d69439037a0f2c3dc8a210f264eac6ea8687012640ac3cc830706fe064c0cc814d04e202144d1c9a313f24da451a4085805a465410c80850582096c31384190cd147c63438093075a50149d6939921f24bac0f682bc9bab07ec9164a2181d6288406290cb23ad288647180eb022e28842c08dd503b60de423291f107aa411c9ccc0290036036a8f8c3910f521cdc392940f057e086c9334dd58722238c075811719e63754865c581237137569d680db034a0dfa679c1f9273128860758b1101d6045c0708b7f1baa37424e5c11701d6238c1c883ad219647c416b81bd2872272c90b87370f2633cc34d8ae31442075c11193a8a803163c1d481aa99e7475c35a8cf32275272e08b80eb11c60e441d690cb23e20b5c0de89cb15c6475c2c087a9144230ec0eb822322764ea64c092ce9397045c07588e307220eb486591f105ae510ca1f9439139616043d487371b8e35a4a248afaa3e30b5c8f881530326036c87b833b034a09c48a449cb822e03ac07090cb287e50e40de88e3075a37444e58b7f1bab1a3c5b549cb91c60e4416b8c3b227640ac07589cb172e30cc5108223259e37529c2c3ad0795432e865943f01d650e447183ad0722500434387930126485c81582db2816475c5c093850d5a1a6c4c08b7f15f6500c2ec863b27523d5aa05c0eb022e238ca059444a80350fca238581280203148dc54018b0203ac47183ad270a50046e35449847209146e082111b9d500608b940100a237baa23c0eb022e03848eb9445a70a371aa20c3910e7215fc3d450cba87e06f4a1c8391288216043d2870f15c62e042c78b4716fe2bec9c2863b219534e61d48d38a8870664a1952f387524bcaa20c0eb022e03848eb8ddf287e4e1657d9385168d50fe471943d875a0e44a1dc7b9079550e64719437875a1ef4a1ac391079550ce1038049060528d651a8597203950c6366915ea85f08ec6b9542da5d61762a15c41b08b950a61cb83baa84f17dc2f98308a84b1054685c5971a1550860899420a8471adc07382c0a8431b341605299a5320b02a0fc3ed20b5507645e87b0a83709c4945541983b2075c15f5407a32a501aa0bcf511da209fc6e3521da5260ea42c7921ca82b090c6ba420786064fc41035279a32a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4038819a904f3dec6bd8f111ee63d343b88826a957478422f54a98b120e6c53454a7a94e32c429e8ca2a43f487c0d648298c2a20a2610cbd706920d546104c4b898e130462554a78a8614fc64e54a589822ff25eec8bb0fc60d6a5ebcbd517ae15045ee4bb78b1216145db8bc50a822f2a53dca7b0a7229faa51c39b035a07ae80181eaa94314e42988cb0a93f159c25b549d8c621bca092c12506b51d8e2ea85cb0ec541b67ff900304d60ec4836401f803e004c0ad53a98e3e4ea2402c46501ae2012a33c4b30ada1364a0748bd873a22f4920526b8afe519a3d9c58f20063ffc41d81ab0f660aa40ae926aa93738a49419103a206125aa4cc1df1dc543ce85a861d21e513ae35e858f033a0b2c1d1941304c2242c40984eaa92f085c08282bc89d720f43d984eb055152560bf8221067952366029148a3934724a4685d8a92701fc8334e0b8a26382a9d6cd5f041617f42494bf58706401a5f5d3ad17ea2fac1a18bf8865f1b747be413f865e04faa48d113041217f43d15461811e5182a47c025003e045285bd01d216d52360b080290229522e2548454a9131abc39487a2a90f077c768548584aa094c0568668a9070bac1748e4ea90337046b4823d1b9d04fe09f9476a8ff07e40518252a8ef1c24171432987420ca2a2ac1df17f151160ce8ae2a80b15fc27f53e985d23b8a948c17528a943be45e8d4698631ccc8bb413b806a2cdc618813b16aa0d3c7ac4c3198620e2c9c293e88bcf0e8c2f347e1874e1f82618d40528ee43bc01a8b7f02762c440ef8ee324024a445c042af87620aba609cc1303be30c2877d477006a04ec58881df1dc65114102875521dd51f690692830f4551ee1c683ab287551e61c68098a8ef08c409d547590ca4fdaa39c5971aad13ae19181aa85473ffc27582a28aab0e0c1e041719ffe05c42aa9210a8df1d3c26e8524a8c335f42198d78a8bf18ac85b541d8b3611948549138a82709841c38830a80716f42fe9014a7eb1d4c20e852a937b0ec410b83a90b1e35244de8338956b0e4c55a4cb783ea32da9f5c3930e3a1e929d1c39306fd4dd60a0856ca62317fc39d52798cb24e8a919c66304b5479e2ff919ca393009c0108114a2ab0d9c16493f5054d407e1c583ca996f036414a4c978e16137c171413b82762bea63cc3930d664a948114c758d5231be95287a298d350a438bc7450e2d04ee80f813b20f931866348c6318f23182634cc6918f2325a634ccb7068e31f238dc2df06710c9610b83b120010b462ac91c8849b085c1d89032833f0e74a0e416d89c21c3209dc19f072605b40cf9075034205b41da819f04d60dfc164813b203e00d43e382d10d5e4ce4919811320ba0af410681ed0e1234dc0ae80e51f2e093438d8c60827705b41da81a1203e067c135803506fe40ac09d9029052a1a7435781f5267248cc089905d057a49e4866413b806a06841da826b06fe045c99c9233059240ac08982bd041a086c09d869d0d5e27142ec871d0e161c2469b815d032e03940c9825d0f16199c3cc91550a0e09346378c750a6631a2126cb55168e0e0c1a18324827709ac1da82bd03420dfc87e81f5049a092c09d902301ba009417187090f1904ee8f3813b027e066a93cd279251b0b841bf52338baa00ac1715187804a005c06e501f82da067c01a83ad037a407c59b8ae317024aac1d49001168e500c10682cb068e48cc6a650ada0063ffc836501f87161eae1d6943a85a343f43d187a703ee1c14a3041b98d6e1eaa0b6cafb033e0e4c0b6803503722cdc5928b8115c60e9c9b387e116fe400c40c86a910ca24441688b5519f70e0c94342d18b1e1ef441194030f661adc37a41b982da067c08b8b25074e07245928ae30fc2206448883930f72208c55a8b4705a2198c62d86b703710b465b58b250fc22064488858f16fe0b4498884c30f660c647a645e78b16504a0dcc58f19f61eca0b6c16d15f505c6165928c82db2c940de81b916aa05b4a2f8035166e0e0c1e088651ffe2d1c5c082cb06861d14151855524c905b659281b9037a407c3e383a716aa0ecc0d0819f072640ac354803502e22cdc0cf8393061e069c13c811707060f044328fff17020d449b2898116f2063c8c38f511d1e00bc0fa816d1da220242f3881f215905c659b8581076606841c9902b0d520e0c1e088651ffe26045c093650b3611948dc937516f105b60b8800702d9461e0c783b30342368c86f82dd03ee340c19d9363230d4dd62b684df26e9407e0de81b9006a2cdc5aa8b8106a23d623edc57f09ae463c29341b983722c92155c72b204506e60dc945f033e09e401a82ab27d60e4c3da946f0b3225ec4bf8b37168e2dfc168838305960d0c1e0886510ce21ac7ff831f108e1f7c3d682670e7a1d243a3817d220a447c295855b16e610545b084c90dc21b8c34385dd0f5216ec38787db203e0bd40a390aca03f0b2c1a1901ea8e31cf429553eb855606e401a93eb166d0aae0de8b5483732c941d981bd006a0e9ca3887b516aa51bc0dc818f0a12039c1068b3707060f04432883b05a20aaaa38c19f28e21aa48ec5471833e0e4c0de83a707660684815803516aa2604a38817b076606e46ff850928ca0de416e824f049a4c9c0cd804d052951be01a8b37074e51baa38cb3728df0e0c1e088651ffe2dfc88a8b78a8db05ec6fe546b83ea) (ReplayFast.packedGroup 6 0x275c37486c90d8a117c2cd81a1071e542c53d93af0b021daa215cf5f08563da24d8c9b10a7a26e2390c9d70ec6166c92e92e722421c845614c019e262f865f08bff0a6230025f0c53d0a6e3032515c73114552b0e83a859b22be12c45618f1314ee38347b98d7b1e223ddc22582a517c14b9e973838f0c9219543c187850dda12cca858567263623faa8ccbc5080528ae0ff860491ff176413788fe8e43166c8af92e722561984259845f08d61c843998a2aa4bb1d8c25887630342166c4eb94e324ba4484a368a9f1e2653d2a71c6a9071e1884259950b0aba11ac53d525d8ec6166c8af89d7225612cc2ae846b08da0e3c2cd81a10d5229eca5780dd2a3110a66be8d77085235e2927d18d157538d62de84229457055c71a49d793ae1d8c5154e358ace15742814a2b8b36510439c857f0dd212cc2b3924e93af1ed40de876314564974374859b0966159c97384b10f26275c0eb862f010638d4968918d2635275e3b18a2b24ba166c374915f0dda096c7898a7713ad4976374859b22be4b9c376912b08be1e4c92e541d88be49761c894e323c2006402a925d25a11c868f0941d0e421cc42ec8019081154861c887a895672acc4884d0f9a1e168aa7cc8651ffe1eb2a79c58724c951b61d9946c94571ed4515546188da12baa0ec3091842064c6fe4c2186e60dac182418ba49208ac1d9818b1bf92f5e16d91389587416444c88f293af1d8c5e580e117ae4ce41da80e5294e2b0c2c3839d0b4622ec3f189d727ee30825ebc0e11796529c35189d717ae3c4c1aa913128c22d925ebcbd7179b161c1ce8385212d28ae3b18a2b298e2f3437586cd0d921b1412d91810b3606849d78a7b0ab623941eb8083219a38d4873931a979b28aca63859b03421d8c25984b10de61574235862114f70e44a794a2b94561b1436486cd0dd6166c0d0876307222f343d493af14f628425e6c58111ca0384898811929f129ee1c88a2b0d9a1bac0d0876308be11744399131082a3c4c53d858127da46e45e6941d07e2009c06d4a7b81c2046453d4a2b8b361d8c25984b10de6157423586210b3606841c887a90e6e4ebc33784151455543e1c886c50d9211942c093ed29ce2f34a578406a9e74ebc3d448278b0e0e7484b4763a9e61bac41387630f8644843fb8f13095253a622e94f48ec71ed43b149afaa3e26ba3b5d1e119ed1d8e2ce94f30dd21b2436284ab104e0e3ca8586eb22421fdc78984a9039206840da81b1275e4f649f6845d29d229dca8787630ed62702a85c1d52a154d0e1c7829726860a6a417c38f105d209e3da87bd0b3a07241c894f3056a12a437581a1036a478c9758875205e202c12d82e508ba209aa8fc39d211139ce03d8e72aa3b1ef40e4551b86f20b5c982551983aa076414a4cf589b633d2a8bc57314b1534616d94d0a3c706848f155158d525102497c931097224ba922c5972489544e2c385a2aa230e3c0fe934d05f20c0aa87c3db0baa172ca86c75f0a5d542e0ec8296aa1315cc2b88ca4904f209c7898a76aa0f473c24b55058d0e024aa74c1c9034253a281cc4df2071540e1cc93f6aa03295452694ff870a4f92a7ec9650a862632a7dcb5b0a862dbaa7ccf13149539ce94d8e7322c953de2b98571157953d6579854315fd53ce3de83910b3a07240d0859b22b253a2983c18327b13306983852e9977131c2608cbb0a7e3302a52c4c709822d6a53bca77294a29d2200d08308021f342ff8308a9e3531437953dd9e9a35ec11c8f1099ab17cc2fb8304979316049ee4bad8bea101a5cac39d172a2eb40d690031032219448893f719aa30725d6cbad0e8a2f225cad04124ca4fe45ca54ef835a401680293f6a9db0e1458a54eb87224fb48f0830499ab483c6a38cd4a46f0eac1d69058979715cc2b88b66978b015c91b4a3b8e8a2d12518ca310a7214fc5e24a31979214c45e542f9871e0be2515ca310a7214fc5154a31946214c451d54af8032006c5ecc391259e1ea25e9c559295d2e165e98bd926d22e12a74c1c9036a52ec81594b8a9cf16042494c5785b2315aa72c55b2635538e35086a70811315e16d8c56a9c3439c292425783aa075c12b54c783aa531aa6fc1f904b953762c487e50351536e66d80e2971314dc29c8b88a9b346cc50354d781aa00b267ac2d919e947e62fe91f8a0730b6481c54d589ea463aa69c39b0781533e84194cea9a31c9c84254cf8a020c0427f54cd802a004c08a53e38e4e4f8a915c38f245528762a18a1ca6d74dac7d64a1d8a7a12e46674a11943a150c29f8a10943b287429e8a30998714e429f8cc2a99714e429f8b70a99351fc92c80e2a98f075c1295163a2c612b2a62c5fb080148a609e81410335239e2fd922880b31884473918f0cde137c2e285f7005a054c02c54c3a8a645368a6819aa98301dc02480ae902320440d554bf949252f60648adca97706c40cd54b982a652e253bc4c7097229daa5cc14d264d48de1c7805100aa48daa50c1ff0be633da789d4a11e163c4c1228d70a94352846be823b1ae9528611e82391e9d32cea508cb30a7e32b2a5bd1e11ac2115a417d0df05320a5c026882ea96b14648c754b382fa149aa58c4570336054c20454ab80f201ec9ec530f8cca52ac12e4ac9a0564c3c1bf4ab390c6168a351c6a3158e150c5594ac38b3a2b2429c853f158552be2ae84aca95b)) (q (ReplayFast.packedGroup 6 0x26ce23294e690c30e4401481a517b21764967914929c9181637494410d921b3482c906717f6543c13b41618f6a0582164c1570e664cc49e541618272016409881bb03821b1436486cd0dd61ba41c89441136e3c4c164950b019a034c0b082d7084218149678bd9005a53ac472845f083e2f820b0c3912a160edc30292cf17b233dc2af88e503fe0a2c0b04605a5ae27042a189b283170e44a8586c50d92062a164c0590dd61ba436686c90d8a26dc789944107220b2423294e727da543c1ea845d082a4b3c6d0907f137d0b2609c805902621b346fd81bb0dd61ba436486c5038226dc78994410c0a00740128027005206949678bd90ab6156416482d729d6117ca7a42c99bf60e4435b83b706fe4bac164902f13ae064c2948b85196628c41c2839d033a2f8c949826110c1275e0cd819126be53d2302c39129b6038c1b98604936f075c1159131004623945ec49af86d60cea302c3910036006402894af009e4b3c2af860528591dae4d989b7097226ba0c5d2cf031507ae0f58a170a62284a393c1fd060510860a68175033505861eb8ac925d610840b040598f6a016213bc01d0026038a0f5c5370a7a28b2075d30315bd016609c93cd03d6016416b8277020203f40758597030621cc9c9841522b2066c0a98a11005903ae09c93cd03d6016416b8277020204ac01d83910e4e1aa414c829b0de607f41ba8ef9066e47340c980ea8e4f04e49a093cd03d6016416b8277020204ac01d80fd179606ec1c887270de61daca63930f19e62e540cd815d02ea00b44eb8a1d1986287a5cac14d25ce00b23b5c39105ae335498c87250f2a1dac2508ce08ed70b5c66a93190c8e1daca5b845710fe0c0a3b5c66f0c460cf4044815d072a32cc51889d71ff628748018cc310ca4fdc615472787221e4c9f99217060e4eac987814d29fa00b213bc3910262336c39380e30ed609da393cc0d05f71aa437942778722336c25883d705a2038c01380bb04ee1bb4310931317b109de25883d707221bcc3c992170e4e23cc12d41eb88ca1a9ca7385812372035437985f502564e34203416d83d64bca02cc13926824f347bb81bb04ee1bb402c864d298e4c3c0b680e7020203f40959067278e51fc17d859722b200b4439c14d20710beea538a3125e6400c43283a90b0e2e549fb85310a7a30a20b6c4b105a204c41eb905917b24974a64405984ee1bb49e6813926823ddc1c882fb181a5284a8580e7020204ac94d8299053647840fe837904de0164325845707ae105486b85d9259e1d840b64059979606ec02c94a717c228c4a5492f320062194951835b1a4210e41aa8c8485f709dc3769341027206ec9e68f77076e0e4417d859722b2016420a939f0c96195c5fd856b01de325202cc59722b24af41c8840110e603f4095803b00b254845e986210cde509c66a815326dd01662cb91590be61e5433780590c3e458a17dc2770dda4f3409c8bcb268206ec7bb83b7072230043258657198e0404095803b05f6548498c855922b203ba17dc3910e4a1e5493382d905f64e22933cc9519c252dc67c94b099c3129c8c788dd09c604f609e819a998f12c409883d701de3384a6d80bb06fd30062c3840110e6039c94d94a717c228c4a5492a3172a10e429f8531198d21ce25882d10c4245a4a904277a68204e40dd93cd1eee0edc1c886f30d0e1a543c986a9012621cc12d93ab20b212c408080fd04ee419c2e58ac890e70e44379879327e61a84354869526320b6c43985971082456478985d9083a53a2439c3910de61a843c986a926320b6c16c868701261e642718c0108ba21cc8c787269803499c94d8c00a4cf12c482c8c009eef0e4408282c109620b44098929903ae18bc1eb92670dda1a9c3c986a90e4e4eac47980e3004a3dda9e6c13902ae1ce42bf85050a06136c71b810101fa3814184534f9af608d47884cc18c3e33029a0c1c102714b9e4b8898d0a6a25e2951cd771e1a08e47a4525d88d602ec342524f8bfe10228eecc3726d2311225bc597096d412e078934e97c72f8c9b48bde9eef0f5c88b841f209530361c786ed271e0b44a8583d70c4230345ec837d2799303637582d10c421bb41eb94e323ba2f625fdd38f08b92f5e2cb8526978b1584a4f4bb78102108a561c01d0026036a53bc54316bd275e5188bb70752204640885a293730e6c9fb413982721674a8e40ef83b603ba473d117084520be24888e68ed711b488b40ef86f20b6c0774763a0d21492393c6a722565072390c2750d09062e1c7950b19ee0c1c0ff8bd682731c844eb86e90dd6166c3b187270272062c399808b19ee493c88088e520ca533a0c5c76313ae1c843938139071e1ba4a8586c90d9a1bac2cd912103163c4c4179101095e10041ec8a2b0ed520be39086eb0ec61b3436489d72242062c789872702720e3c374950b07ae4a8c67b81ff0ed744e44cf8be082730e3c374950b0d8a1bac2cd81a1278a117c20c8873093e4a8c5e2878d19ee07fc89c945f05b60c1c27d876b091e0a6c1ba90d7027237f23b5d1e1105d1c9e4eb95150e421bac3b186cd0d92275c890818b1e261c9c1c786e92a16166c0d081bd0d8a1b2436686eb0dd21adca8793af179629dc7f28be717f60e6484447278e42275c1c786e92a161bac2cd81a108be1174439849f0ed60fcc89c82db0e4e4d023b5c7210dd6) (q (ReplayFast.packedGroup 6 0x3fc427287690b5e065c75d45eb8f0616cc609842d17f916ce28f87810f0630bc2f585b31aca3464223825119d516ce3c185b3088e3df22d9c4b511d916be18b8357109e16bc80885b2985f3fc46b38447096a367a2f5c8d90f0610948c68c39062e147c11886930ed20bac2f58c2f080e13941ab85af90a2213c47590110b5d30e675d8d13088e12d46b64c2f805e47da60bc0550b73012c0cd451f8f06147c2dc80550096109461c8c13982610d42238fde9827366c2168d9697ff0ba41758e7093c327846c884391b35278622384411fa5147e28f89b191da111c3c18f7c91db1e0c6c3451f8f0623b428f840b085a208228fc8ed0f06147c7e584391041147e47686930c3e109433688d90f020f5c8a08dbd0e9e1d5c28f812d0332070c0e08505136244e491849b183aa0c245f58957084a26c41a2853d13c123b634984250f02101c202857d11da2ffc8a0819920112ffe3c18f7097fb3dc469f84b497ab08cc78c48ed8f0610b47be48d98f063d6243cc821087210b47e548219fa6109c7ef47159f4a3f6477e8eaf1e660c5c17583568b5f1c642da911c83df010c27682eb0b5e07ba349c1e30bea16e63c18f6508723df20f1ccc70cb62d34609865d0bea17c432d87810f06078c93589d70eaa2ffc5ea882117f9078e3c187810cb617dc2f885f51826305c1a78ef10ed21e0c3c085db0cb617dc2f885f51826305c2dc834f03c617d43c087830ed23efc6708fa48b730d3c7df8fa51f763bc4617804303be0fa443b887911b223b438a85b90d2612fc6974c179a0249ac4eb875518ce305c63288218d1e2082638ceaf062e3cca617d22f1f7d2ace2c38ab324c9304e3c187810cb617dc32a85f10bea19746638d0124d6275c3d0857b182632d4650853d195d304e5b18afd18260d3c6388c769827421c6178c1318e314f463850879dda3b942768b749827304c63b4c2f83be304c29e8c2ea07316242d190871a993fd62b3855d09fd3f5e2c892349eef15dc27f8e058ac216a26fdcdfb157212e455f4dfb898e130465f482190423fd26a7c3a31a1f161c68743eb8afa13fa0f8c1f107d52ac626284cb156134be76b8ff105d63ec268ac075045533f64798757153d338627691c494830e2c520482189da3f5a2d7c8210b5d331e3c085f10f0632ca661c579225a16a2659c38d0f4532562bb9008990b1f0c9bd4c3785ae45da615c2db281e34ba606c7b925392fee396952097c31a9c6004551871a1ef49cb454d8a72297213ec27d14c615c452d95170a72150c52e8a57086f135c20a8bd707da065c22b427d886e15c452d95170a9a1cac5f1902314aa29341c2827d213e02649358be106da0dac1b886a70df60e745308a5d078a2fea13ed5170ae2296c3959023149a2f8c52a8385086e15343da8a61073a09f434383c110ca21ac7ff87df24ca4d84372427d97c629541ce872b204629343da8a61070a15342b794411bde46e43d492f914a22f846af80c506da0dac37d8ed714ba2fec48985510fc609f41de82eb1fd52fee8628d4724ca293c529873d042e0ce22a8c3850aa2242c489883310621f8c17383bc97c71ee4a3c4be194a22934525949b17a7077c76b4bc98c9a1bca21bcbc9086e15c452d89171236545c2b78be314ae131453086a71bde0fe45fd8a4917c22f4c2cb8a5d0e86298c600c7b524d52f4e2328bd309592fee2cd8bd323592f8648b891b20823534073891309621f8c89c872327da408c1c69500979310dc2b88a5b2a2e2f2434386a714c2131452b83ed17f6298c5f08a5d01261bea5fdc64f08a92f863a18be10c3a12c48d680e7208229225f0c3ed08a92f2621b857114b6545c2b784651bde0fb452b84c514c21b2425684b1235a165c0738bc91492297455a90410f6a1d0c5314437aa2e2f8421b8621082e295c2628a610d4e1bca21bcbe10ae2296c48b891b2a2e15bc5f18a57098a298435391b91bde0fe421b90230e4623fa21bc46517922b0c21b4be3922e246c1f68def0d5a1a6c2ec909923f52f86a8b84650ae2296c48b891b0ade189c2528bd314c2131452b83ed1bde1a1c356869b0bb21364049856c97a7119435386c51bde42641fc93ed22720db41b890b721092e561c1835111792e1634d916694f71ab439a87a8945b0ea49204a1d87064932473c07b25d110de47384b0885710ac22184371eb5284e11482270b7a47aa102c203040a004c2de822c9423055c9d349d7872652224e0c77f21d526fe085941a85a71b3c16949b786fa024c34383710535232e1d48d1490c3506467e476b870e353a210c58f25950ede1c7923a856b020494b425787ea33d401641f996d2062e2988b6682c30e8c61b413983464a3202cc0590dd605840fc91210fee3c4c1c786e92a1604e4254845d01fa040435b81c12882543c5e5876b251e062a0fcc13900b21bac0b084a908ba12ac07e8101056a095c12d825d10ea07e4210802d0f6a0eda302c18322e50ede2ea83db0dd2232ca20852503d50ad63da813902c204ac02c86eb02c21fdc78982b5027212a422e84ab01fa040408186c50d921b34374803b038251041db82d7084228441c893af13464b9498c43b7a8820e4422e83b717c24bac815902f237a29ea0b0c059027204c40b086eb04ba07e436691211bf6460412d82570d8a1b243748605043a108443080e31c0a) (ReplayFast.packedGroup 6 0x172c2e185d512d5261e2e885cb0b8617540e087c3037a256c4b5c91b129e47249dc894092b700a449dc38b270924d62c389f892631ee4680491f8e8640e2081ced91afa08fc7a740f781ee040c1198cde91bf1f0c330878e919309f44a78883930e4d9c4a043d5820a0b02014c1c100460f5401483d72732220a014c8df07aa0f5c22a8931126a247c1ea83d708ae358476b85d10b861ad43dc801b07aa00a47f680e31bee23246f349378d1e434a49ac7bd1efa24c61c683d7120a260401185d10b96170c1ec85d5095a12c42cd8d1312624724497c7bd2709232613f89c68f9326744fa874b147907ae9a78ed682073c2c11b8f4e804727f435b895b00463f0ca8f89610046256c35b89368047008c081895b125e07ac2188a0e83d71f2449786cd0046161c35b83d7097226645ce92931222206446481ad0356039c0ae8d0b142e07ac29c91f10e56287a497cd130047256c3e483d700460f64014892f12d61b345118115095e165c49a853918ca24ea511c96b0f92256c49783d707aa0f6c22b8c65127639c4511496b8982256c4b5492f925e13042638a0e926f06f449b4dfb87464222697c1df1b65256e4ad87c8945f04ac01d4a2987320f024cec74513e910f621e92c0932f0e4493847c98f9210c44b2891f87ae0f5451747c98d6e17442e586d3123e1f244cb89051302161c1eb83db25260ea4488881910c606ac0ae8bd7120a26040f88dfb1a5d265e48289810b0e10c41eb83d907aa269c4cc899708aa0e7431887b1121e24443ef88630dbe354434394e713391f260e0843112ca0f5c1ea845708aa199c3e4491f87ae0f642cd8113095d1f26482898107ae008c00d83db015e065c5eb8d37130e28a448f827d075207c43e44a29875a24144c084cb126e28a41c5943a9f8f20040d64a2987b20f549cc8581092924de7e1908907522502498c931126e130451447c98f924222517ca2f08ad21e643c8936945f172c2e183d707aa28bc22a4931897e24c26fdc57112e12ac66fd84bf1561224644888b49f8b4f4c19b4fc38ae625aa7e0c3b322b93efe399919a9f770e4c35487a29f2b0e4c912495b8b02256a283c1570a0d3d962bf8f378f7a1aa494e4f338d5243f2795c7bd213d3bf63968eaf87220c1a283c3d507b61ce42bf85069d5b1f1c09d4e718b3252ca72fc57f0a0137de7e9847f1bcd35ce16b83ab066d35b60f983089263132c4984d6782ba51c269fc34f06b534be0f583d707aa168c22b81eb07ae0f546b687c893fb24144c049f98982168a4f5c15d1ff524162bd890492b70f641ea92b0920b256c482859313fa1bac2d449e584a208224ecc1bf0229256e2c9895b0af616a24adc8df13fa164c1eb83d9095e172c2e886d30576044c35b80e707aa115c48285c3145e1e0c0cb8d8b067a25044bc928512b524161eb83d508aa237e218896490f3269c07889d89053164429347f9875a42ea3e7c3ad206510c6218842d1a5e0f547ae45c791be1fe407c44319a5e21e42e384250b96170c1eb83d51bee3f047cc84310f9e19b433491b104a2093c3c18fc7120a3cac7e482eb063227ac26289e51ace27e23e7c3d51a5e0f5c21285c710f237dc7cc802300361bac7e28d3f015e1f3c118819703323cac7568e5f1ae620a269fc3d71a7d34be21384391a5d21e61eb83d510f137de1eb83d51bee3f0c2228fc09bef10cc2168fcc9b3f15ec6cbc5910b5124161eb83d5120a3b5a0f8c72b1b2d010e02181f09b2f0f541ed94049b170f5c1ed8df69ae70f541ed85370a6626046d88970902316241d088109adb198422a49fd8b264562218c3d707b20f541ed88790b4e1694218856c93d727ac4fe8d6798420222697c3d71ecd171e2e383d707aa34ba69fc12d271d34be6978d8b085a3632697c439084e364a2e3c4410b8d34a616b838f24c134660e881d3106128e633380ad08b5040e1eb83d90b36040c2574a2f815a19aa3e4ca2f0f9228e2517c531145e1f2626580a90f91288e29c8a23098202a449a4d1387aa0f5c054845691930f5c47280e702064bcc4cc45c787ae0f5422384351f8110ee02292fc807b00f421d88c8885716f42e386b4885310ac2144ceb8e7230da670c5012496140a663c2411e9532d63bb91f6995f18ac4614ca180ae3b2496f4c778ea61492633c4c119a5319633092d69873144481e9300985f08e486a4c1387ae517a5fed1912279126e02b849a9403188412d49f593ea1d0c50049e180ea012412580ae936317fc64a48ed8f864e123a6c5110c2e1d32475c61d0dd619b2427c37928990ab61cc83c106be0ab23ebc6bd21111c661cd8589212d078e33881e30c3e19b238ac3910af649ca2f5c34b285116ce232908a83e317b40f845af8e3223ac44f451f91b21e043c187690a3e16cc2f585af1362093c7a045af8ed21e0c3c088d90a3e16cc2f58fd30f0616cc21285af231a21e22d7c7830a3e110438a85af04a2361a38ac7830f023e522d7c7690f06236428f84ed0462134c17585af1d3d17ae118842513c221e4128824f2282463428585eb08723f6477e87151d5e213c18b806b100e44fc8fb45eb88723cca2d9c51f0f0616cc7be8425085a1f5c8c685ea8faf304c1278f368bd717ac1278d29096917ae2238d7322661f5a2d9c51f0462109446c86930f021e0c2d98c130096094420385eb1a5e)))) (q (q (ReplayFast.packedGroup 6 0x2a46ba50cd814e531a859c5932165430e1a1835aa18306fc49e50b38f8216a24b3c9470192259a829c019004e036c55a922ca033198ca344d3d868a0d3c4f74d3b8f6e3fe2698d4d913dd34164c1891724de252a671c1830a112ebe29285270e7a057487049c38b9a075c2eb875d0679002e174800b214d26463e387a690c31e0c33546178e7a075c0ed8d031322060c87b89bb13850cde1b583368893028c0fa825285ef1ce482941fd83fa26dc1d6810d04d60e241bd8cdb10c20f2c17b8307060607cc8fa8449175e430c0ea887919c6270435b85650ad2068430b4cff8aca15a42924617959e2bbc9bc936902ba14bc57c42f9858607b415e41fd83fa0bdc1d6838907960be414993a485f30eb40fe901b203209ac7fe8cff05f2013c81181c121b642649e7451788522bca0fed01b075a4064135838920420a540fe85171b5a042c9e74517871209ac14a83ad21a217f4975902b19be439403d87ce85ef09ac1c483ad05ee4cac4db837e85ef0eb4086826b07120f2c026886121663ff40ff81f305ee0c041bf84492186430447586eb084a42d43b48783032634b46988d3d1a76341430b86fd0636145a860c3ad04d642cc7fe838905ee0dfc22490c1218701f404182bca18309ac8598ffd07120eb417b837f0892157c860856b09262ebc0ff804d08ba055c20350c1875a09ac8598ffd07120bdc1bf81f32a1621e445c82bd153e38b2859c6870126406c1d6826b216616f435888b9057a430411681c12131430685985f103324482081c10321820904a0a50c19ade42ee1228ed0a1670eb4343809320320e24815804d1855041e1619419020d426600e801301b942462cb84152201422e7df90832795421e12592c29c8f0e6c99b904a9c3f387c2898e46970b09cc5c2506fa50e355c432505f9a1612c40ae903d8d6e4de2819c589209540760ab8d6ca017160453d81a10b3616cc26c846509664404805831309ea1ea2805c4650966440418992d2a01310545eb443184d6417415e902908620a522e3c5c70d85320e1f68c829ff315ec8bf428d851a0a441bf4ff18c3e1c242ec4fed86360c5c78b4e859d3a0c647424fdf814a027c0164fd9a0ca441a217c42f099a43048cc401b8172013400d4fc98e7240227e1c39327d6275c3d3869d0bb125c631287a70cf225c27c7c61d23b5189e3918928862719e431385d885ab04dc18982d5101205ba70cc58f1c313e160628687204938661d490031ffe4bcc3d880e70d6e428a709c591239523060ba817f0b9521ee027828f05fe4ae228bc8c10a2e21ea00dc01b201530ae00d8c2a84af006c12b4df7803648aa47fc01b11fd2f6600d8bd881df006c0774dad80364dba6d2c01b29712b2600d8ac89b47006ca334d8b80364ea20c2c01b0309359e00d90c28427006c1094d138036501a66fc01b281d1a5e00d869698cb006c99e4b9d803648c251ec01b2271288e00d8da2943f006c8ca4a1780364c9a083c01b020d283e00d8dac93fb006c98f486180362182224c01b089107b600d81ec9253006c494469980361a62363c01b0d8d27d600d916093cb006c8a249d3803644920c3c01b030d271e00d905e934f006c968499d80363fe24ccc01b259d263e00d925a931b006c86b4981803643324bcc01b213125c600d90908bb3006c2ec402d803600b2211c04b00ee113c211852d0df610124b5c04913c9259602691b692c3012c201495b808a43e24aac01b298e49e24a7c063086a369248dd0b3077924162de875c9193132c84b488380360a6c14b80b920dd21e600d83b104d60b5c80d810d034a26dc66d802d2956513a3e4c41d235d17561bc836f060517460ef82848b97006c06794d68b8720bc283d3110f5110c600d85fd03d90f6e00d844900750f66588868f16fd0f5e1ae83be83e30d541ad401b8862259448281f10036344c0e441f187ae06841ec81f1131a15fc80e859912f22e54283895483e307c41ebc1bf13020f5c4b8853112f10f5e1eb83db1ce112de3a1926487b3006c4b0403da0063ffc7fd8d6724c900ae2f0803c8037070400d891a80531ee455a401b837a006c01487b912b500a64a7896b1105006e00d898c8047161c862401b8ed200a4011801b0e7a00ac1ec824d1b161f221ecc5cb12d6170c3b4866b20fd00ae00d896b120a260401185d10b96170c1eb83d90baa06f48e488c900561d0c25b89d2805724144c0896b0b9617442ea85c3239200ac43c8987899625061d387d680571dcc703401b8ed217442e585c30baa06f400d91c9129e2504078899d1c25006e4c380290716008c1d690e504d6263c1268999003634f41bf401b8056006c2ea82e3204233fc35990da93331da42e585d50ebd263e011802921ca039c0de876912d6263c83485cb07ae17541ed8bd70eb9263e2e585c30ed219ac4c789992082269a4ccc63b1f09263e820898e930f06f44c385cb0ba217542e1802300521f3c8e4876907ae0f644cc499d8046172c1eb83d90baa266625b875c930f00a401185d10b96170c2ea81bd0f9e47244cc89871c25266601180290f9e253a4c3cf17054a3e3a4b5c999038225ac4c385d10b96170c1eb85d5037a47244c689411236253c0789041271e38624ccc9870052008c1eb83d921ca039c0de898d128241043a184ad0b2e25e24b5c1c100520e2c9c281bd0ba2) (q (ReplayFast.packedGroup 6 0x42ca6cbc4d7153e31dc97a4d3da6da1b340eb941905820eb40828d3b039134c633191c70cc634c4366874f28d234f426b82d125b627726b4c3ad039134f633186cd0dee1f043e18105270534c680c87868ec72a7c3b142138f720e341094d2b8b021ea2689c6f70cf21be2682c0750092180477a4cf986620cac1bf40b580ca02cc05a4ceb85ca271262bc2dd2541300e0418ef8976f188437d8bb697ff1bec4794bfd8ea20b7c19d47878afe1cac3da8c010d421a543d2878706da192484285d897bb13642d9472f8d261cba5eac78b0a3e1e425cec03717f92e2601b8441223529ee147828b2291290e09a831b02dd28fe0d1898f136d10c61d8826b057a08841c98431131e068ca25443187260ec413589b7114210c2519c6b71d05277e1d889de8683158c1a04a278afe3f2225bc587096d28960d09062909f0dcc4274a1981ce0462506c3b1292d282e2bb8d969413076c7f8408987560222503c577243128161c88cea9407160453d49fd86ea27f24b5c5f712d527de34f91ec8f670e9c3d949ef86c645524f1c50b17111f6e2cb87da93bf506468949dd8b2e2e724eac1532a21273ea62951891ff28f447f437b86f6315a4e4c3732a35268e2f89402803300644d142e786ba0b9a4e1c2db27c526d637d8e2d034a068c20f85cb005a0fec85749ab85be1c324d4c4c70996300a4d0c4d72011259e4b38af9022e069c2ce81c913422f8c96494f4934315c457b49838b2e50c24b3c57112ce2bda4bac2af10c9259e4b3853915fd259e08b81a70b3a252e5f181c8923b0b740ba90f6922b0e4c35992228ba7035c9e0431f923a4b8a151c7450545099e8d291008043438401041cba01e4a520dbc3931e65009e18f8117004e0e4c0db902b21c247ca0dbc117036e0f1c8298266836f0e5401383930ba617340ec81d5122a0ed41d981b7036a072c4b386d3134225d414e86871306252c4cac58721a525d6013811721ae48b24b3c02707261aa4a8541cb863e282401a89e3070627544fb83430776219416580270726045c0ec81d505461d1452181cb0d521ed4829829c83970c7c4fb803513c60b2c504838313aa0d0c1dd886505461d145218fff1a8e28cc01383930ba61734369813b0396157488b495781e252a2495c38311910d062b3849f0a49009e08b8019004e036c1a046e180b200d21a0c34104ce045c18f91f3125640ac3cd90cb0dc124ae4ab892b0dc20ed40db81b50ba61734369915e92af25f4370492b84ce245618f907c8fd3162484e47499a7a27741a489da8dc304bc37081990e921fa44b381d703aa36cc6e082331b8d1fa60ea89a9136a26ac0648db31b4e0ba46e3474983b607548b846e1825e259c6b489428baf10547ec4341825e27fc4a1431f9ff206fc2d287bf0f7634ec08b85cd0bae0d045068995075224ac18f8d4d20822444073881928020574370875f1a62447c82f8a05082a150450146e183ae076c87b431f83ae076c39e87450e8627bc18f8a0686830e743dd8117068234148604341873a34ec0eb81db131243042c783411222244c40c87e303560d6c0ae834b21ee255a1a0c1d703b649046a689750e7a1d144ab831f83060ec41a0426783b207541c682950041072e2e985cd05421b4c2e281d7039607642eb81d50f6e282448a8a3f13ee00d435e89e307060b2c1a183c110ca219c4358fff05460c7c42387ff0fbe44543a3874904ce098451989c913861b8437186870bba1ea414e88bf0e1e03143f482f51e4a127409349c38992130c50c93e1144924ae4e7892b141649bc4ca49a1a2be13042658a26928f0d2c5ee8d50927b070c3e349398d7a4de2491c1db03aa0e3c181491d90ca400c7ff861891b3075c0ed8d028fc34cdc0d54619a5e6508c9494617854a3c4218ec5870f6109ee84884e2825f075c0ed81d5298e18640cc90cd032e1f840978d031f8a0cf44e1836b0e7a0c0c13d8617072a4fdc4328fff1a9a53cc86089a084f724e4491891d124a0e146a683c3250d04be4a38989070a065c0eb81d5025e255c1cb834b1d1e35146958ed11e16371c18e886504f6216a3f0c02112b91866a3486190f06531c0eb8197067a26b44ab4619a8d2199ca6382310332065c0eb87e10f023d6474f8f191f2e394c28a86188fc30754184878b03aa236428f89df17fe3b8a010c0210fc22f541b581db03aa0c141818193127a075c4d6878128d203dc4a14bd5927a1f8401083ab06d617342eb81db03aa1d7c67c81d7135b26b45ea8e851d1d2f561918fed1e1526b67ab8fed1d3924f63f0802107560dac0ed81d5127a26b41818199298d24f61b581d703b6075449e830501ee1e144ffc1d703aa3b8c5ea8f58927b24f41d589ff0bae17343af81d5225b3b844a8c7731da124f61d589ff127a08cc1e38f58927b175c1d585cd0ebe075c78b87731e151f8601083af127a44e401083ab12a2255c0e0819d00420e54165913d10261f848968922a27b00841ca9413128d44e601083ad129544b6165819d2826204c3f081c1122d00860ec81db071a0082097c019004e04bc06d4d6983ae07546e08d69046a36ca010c37f03820082892c7830671447676882391d8143ae7688d75046a3c2a010c0190042009c06d803aa1c307640ed838b2a1654141bf50d78d660e4ca8550d58b9a17140eb81d501ee3b44785866d046a) (ReplayFast.packedGroup 6 0x281c9048c9494173c5468e8577090211c46d285a91416427c2b08a3713d22e54523872b1e2249aa78acd1d0aee1eec8bf4f119eee482428145959a3a15dc2ca85a90f763c4268ec1bf12de070c78885751b4a0f4c1e88963127e24642a0819d0b1e262c42187c110264bcc073858f209625343668d1c9e232614240c481037e24fa6d1c969090312047888da512c6368c3958bd49e231edc6d1c593131615dc1dc8da309ae0bdc6ab8953111b219467d44818b1e06746d283cd07a60f442bd896312de12ec2ba885d111a1204343868f129215041c992a913153c3e9cf86eb08b936960df8da5127d3b361fa92d887ef10545eb93931a16137426f86eb291625e41fb88d89d5f10547384da59ca23fe43dd89851b4a3fe43db8caf1ca74d9c70c88651372262c1ad8355069625244a68945064a25626d2cda512d139460e189189b4b15ec8bf87bf0f6e36746d1c19d0b1e368c4858a170aea25dc4af898b12de4da45ca8959140a254a6d1c977145a262a40dc19d07a60f442ab881b035536762c783a91b17337c07381ad2082206439e891127aa10546c2d16d273d360e801881910ca2444971877324c9359e054819a9ac310544bb4d3d88d21732672c0e719bf105482f4caf838a257a632c59924690e261c490ce987318ac2114c2b83ee196412e4c1385ae4fc43a4916492370e74130838512352f667db8d9d04723d1a51fc26b06da0b7414b9029009e00b251ec2d71d5d287e13586c726e64a9250bc3d107a6210a4b5c57d0e563fd427f92d309b2241e34d812e9157198422f48898dc6241c94947d38af61ea23a6cc2127b113a602584530bea13a437d840683730eac6a492af042e0de439e81b9057d1bf62b989348c0f361c11c8f188633285c4b587850c3e188c3b483191e2e3c547858a1f1c710c6650b896b0f0a28f430f86070ed20c647288f571f2613c411c8ecd1b0a065c74e431992d6285c3c28769063201bc7218f5509e21f4a18cc96b0f0a18743038769063201bc89a8885111222ac416874d042a1bf435e8f8c943f13c41768c38942f25ac3c28a3d0c3e188c3038769147e01bc6098bd904720c6450b833d032a287c6c14bd9982625ac51f8785147a193c32885bd17b235d47aa823522963b444409317209a3c1c7a4902321052f6630f862317b1304e51f8a3d0c3e3d5c30f862304722f646c24a3f8c3e188c78b896b0f0a28f4327861f0c4616f43b48f0b147e2f660ca833d135a285a51fcd7100c628fc78a930109ca13b48e792a2947f018c11f87d31d9613942768ec500aa101a4b5c6210c4628f44b58a3f1af125ae51e87850c3e188c3108f4b1e1e3dbc11983191daa285c4b58d61067a0b5c1c78195060d28fe7a582391e1d28f6328864f15e5288e2c991aa943f14448bd9134942f193c59f40858cf202124ffc61f0f0619a2109c5f90cf604ba010c02104251e1e01087868863008421849f5804228fa4dac0211369006e010801a93e3008480549ed80423f7a460c02111810c4e010831292e300844b849e780423f0a43cc02110f1220e01088828b9700842e549e5804232ba4eec0211855095e010825691ff008447f49db80422f624e8c021216d27360108da4938f00846d149a78042362a4cec021182506160108184933300846b349938042337a34bc0210d2d263e0108c64931300844ee4979804228f24aec0211445245e0108a1e91b3008450b469980421a62363c0210d8d230e01089f48e9300844f245d9804244ba0c3c021030d173601089c68b8b00844d344ab804226720edc02113310766010898e83af008446141d5804225e2097c0210bb100b6010802c804f008433c8625095642da010c8d9004e0e440104027922e23641b8836b025e075c01381d501ee08c42e685c503b2076c69e90d51e1602a4375866f1e9a0afc3c183390e9210e42168f4908463d2a3a4c02713a2083c4f8402191b20dac01083b903ae009c0ea80f7025e076c1aa834f0e9244944f648d9922e04bc01081d7004e075407b82310b9a17140ed88d9060a1e1433780a91a7a0d544c448d98042075c01381d501ee08c42e685c511b219bc0548f111a79236646c87b5025d2366097802103ae009c0ea80f7046217342e281db0cd619b486a87830f0a02a41a78349060a33944f389db205623641d8833d132627340ae8938928719842034021825e00844ae492781520162492d2030ace507a491c58123ad04be4ff8027924e250c09781d703aa094c86681991246009c7298924924f250c0978393128604bca8589430b9a17140eb81d504aa094c86686ed032e52143c1833d135a009c4934021878e0082729c1d51eb24fa47294fc58706209a799c3a720193c961309322887b4b0421e8fe90886366a788c34f06aa27b2742c2331e8d37067db8f29046e3bc26cbcfff2006163c6cb81aa9b4f05749f74d97a4a2353269ec1d703aa43aa698c1f721f9245e0138916909f38a4029850487ff13ec1ff9178882334c43668d690b2e34f442781050821213e26b82c1109e2a7c3b19234909f1d5c1d8911f0586213c1b7837d1b8135a626b85971a37107463b44119b4e34c49b686cd0b2e10443ab8d9703921f0c68d44119a7a369c698936d0d9a135c2cb911f0a4a502c3b184111ad24c141bc836f1b8309cca238a0f1b1619543c64da78aee))) (q (ReplayFast.packedGroup 6 0x340a0a4cb7916f629742658b53090a2c3c2a98587073a2f349fb8571195e21944358b7108ca3ffc3ef94f30f621cf435b814916fa1dbc2a186e516be1a1c90141498e5628fc57081491a560dac1b790ac82931cac0a44a3f8342044c2cd8d3704921e349de9157176d12162658393090a28fc2c08ab50d661f1c84a8bfb18ee209c2b88b7098ef0e0c59a4a3f899632bc2c3839d104e547c2d183830d6e22c445d8b351ffe1f8ca79835b0e7a31dc570811328da092451f898498ef400c0d58d3902ba44445a2448598ee2ad481187c70e5a2cd41c18484947f09ac1c9872d269a0c1c1b982d912af245c161468d8d1a079c14248b383ca079c3ea4893995e2c8c4ab8ae09073039ca364011861a00422a9c385090b28fc5914287870a132c2b980c90d1e22cc6a88553090a224c3f18839050d22ce1c288b3117620cc3f18287850e0d949fb428781921a3c1434caf8ae62da263bcb690ae625ba609c6af0d3a04ba51fc58712891a2e06c8d108c6b18d434586e4947741d40e44a178cc651aa4fcd033200622c42c4857313f1078e3c58bd503c61e424c5c3fb0a091f563ea88a692b32dec4ac8ae0930b28ec5be497f871e068416b817b076651b49b189cd182525de122942e92df25bc5bd47e58b121f94819496f96f2261c59147c18f8247624b4c6630f1102d61f78dee800b001405a4011800a00423ecc0050fb1217e002885e914f001445348bf800a22fa2ddc0050b75222e002888a8fab00143ea47cb800a1f2a3b2d02524a641ca086d0250eca41ca083c3b503421aac1c7826b202e434497580d90d8e0434083480190024bca3b2d4cd24a510ee71b84db122d037e21d80df0eca47424b1c6b7033d257e2b98bcc92b3132c465495385be0a324a6c63b1111160e7ff858292931a6451f48af8e720e4445788d913e125161ce83c521890a7e55a829f204524fe1cc909692331aa42cd81a1204616044be846529ce42a42ff905501b225e447f8407082e46b2427cfbb0d522e8c392897911fe192c3774321875206748018fff0642216a101c203241a213a455c2d71379211690883c30bd5206e1ba92048faf1cb451e45b78c9217122d8c2df217916864cf8d010e5a17142a3c7530f1512ae3c386a10d2a124e3a9874f025d1206062868723710f4e26b947287a30e749fc90c4879f0684232875512fa160435393970ada124c1b584dd09be01444bc898e879b03144be436188ca426a0d7c6af0f5106562be8da4800b1204002897e801f165c20e8c770a564ab45e24005800a15cc2b8896912de003c3958465032a34ac1b886fb12ee14dc9018962832b00142d0857112de003c2b9896917c226145f1895f0e5625241ce83c110d61f7c4328fff29e61cf40a4c68725761b92007c98b001e00142b8896f0a86258c2b989690a7225dc25583ed09020f341e787c71ac23f2a007c0050ae225bc2a189630a7225dc0de92c9127d00160ca89770b0a052449f8005130a003c26585a311623ffc0118d47129a4ce44ac4195829224fc0028985001e132c9b681bd129a257c1cc87d6829300144c2800f09960f4c1e8819d0b12151c2d1400f9232368c00789770b0e2112007c587000a26141e983d1037624fc0ce83a91086242c45987b1218a25347888d5112d1001600289630a6e14f44bb896f0b2e135c2c3800f123206ec49f8d57145e22c44b484b90b45003e0ca800512c614dc4bb853d12de10444a683a70b0e135c263800f142e0d840ce893f037a425c4af400f874e161c48588130f5e40cc39e9105127d00160ca83cd035e25dc298896f103600140078149015a113c4a28fbf1aa6254c3e1895f069e35020a4c8ab12d213043da8d62801f0674729893e800b001448c81af12ee16140dd8845127d00160d78977032a14c440d8005115625a42c28caf13f1001633084250ed21b541e6800f000a16dc2d8844f0f6a3f5431f88cf0332200c0a48e62903706bc4bb853112de16140ca8661079e4f1422a80a907da24644b484c11aaa32bc2d141af832a0f3c20a860512b2161c1d18d851036242c49f8a1702fa0fdc6ad41959316150c29f853912c625bc4bb8d6109ae2f5c738815d02ee060c0c0893f12b216241d08195035e157423692d907ea00b20d7c19d0b2e0f4c1e884af01ce38040d7419589ae2f5c0c08597032a17349db81a508da13ea455c5390a62262c4b783ed115532be65788b09e2f0a2488b481b8b0e06741d4881b142e057448585830a55361620a87b10f5e1adc39e8d84946f107c5eb484587a60f440ce8845075228da78ad46f08aa0fbc4bc49b5820a26d2788c6b7020a3a0a729c1bb1231368e0dd893e92930e0c1c289531b462522728c5b309b6236271ac0771c6a14b2657c3d307a2162c42e4481995e06fc240893e9337164488f4481890225a44cd87bb2091266e4cd89849b4b119479684d7034a068c6d28181083e48d26d2c5cd005a0fec280499b890225a4728899b0ed2394a6d1c739204528be37d89b5020228ba68ec6f5148f1c743634a0b80a2404a4cdc99b13161f048248a0a946f206c50dc5151a99282e240896893d315ec859499b837e26144c5899b134b1edc824499b8902368c4cd4595880a281a240cd1d090211c46d285951e2a286c4d28a0b0f6e291c29d8a3709ae3c44a2089e90b220e0c8374f118f26) (q (ReplayFast.packedGroup 6 0x2d9a86bc573168143562b88b50a1a31ed455a50cda87e198ca324d5b8726156c26e87a51ab61e9a51fc5f70cd105862ce81c9147e0584354857f07261ea439a872311fe10740be8c64a0df09447cacf7d1c2a04746c34eaf9676150c5974a3fa09e058448c859d147e072265dc04f21b528fe0b08a3f19761a8c20a817d1ce20fdc2ad8f94997705848378f950ab63abc65d506f82c232ec0be83f6997728fca538a3f179632ec8378fc5165d43063548c00a15f165c7ca89d71f76156c38e8d1b11fd28fe85781610d5228fa85bc53d1699104626087e487e710442cb84150cc22564a37845507e625e278ac597082a198478a93e08d4b165c20a8661278a115405286a4a15f1ed40b0500d878a4992352d1e108121a948e38299177240320c3c4150b2e0fdc0c3810928c142768018fff011b4bcc046929282c3058426b85970b3a07248f9817d20c748d420e841f0afe15b480cc57f08d611b40ea85cd0a050a7628f8fe9087e112c7e98d9b0e5e30e20b0c59d02c20a740e4817d20c6414a55cd3f5157240220b0c59d03920a7420a816102fa39c49fa8ab98ab6279a14ec59d03920a7452b8ab9098a298255cc29d14ae4db413e84f98a7a2ae20b0c59d039205f480c817d0b3a13e40b04ab9958a250454a4a919522250455c506f898e529c2a1853d1f8a31ca777c0d9083a1a7c8378eeea053156c34f80d923710a7614e90291569426e46c8e629ddf3bbc072506f8d3e0364254849713ee0ff40974eef86d63bba814c29d0b3a40a427c87c6a08f068c9fd44f9a08e14ac9fa8597208e14a426e869f0ad23f2485f8465083e13e473189171e8e3dd424c44f989f20722823c77f204513e606c84650b2e06843599023208e13e48995063882a060c80484df07662574052913308ad414e80484dd082a14ac8179392853b0a747be904b8982132c5b6502b882a4e4a14ec59d0f8e0a7480c90298b3a4cba0d7c3930e5206ba14ecab11efa0a744c7c59d0f8d21a62a1853d16ed1a165588f7c853b16740e48161a6da05f41c9816111321d5c4349173076644dca1f84a9021242fc26e841d131e0de460981f50146453414e41618b3a07248f9936d15622f2c342873d02c11a161c9817d15622f2c144852b1f92441485f841d09ba0b8c60987a90e5204bc137868526c61adc1ca9088a02f0e4c3278785202d40661c984150b2e51bc804852b0ab61dfc3a9901798261ea20b0c5870b4622c47ff87af24ca0582731ce6301a200b2806c8f7095d402e2fa84089ffb09bc14d4ff5873628727f8c4bf155129a62c48a689fdb41942974959882a2562633c4cb18cd3f7e0f98ffc9953132c2608ca89fb312fc38c4fd585c61724116486f873a22c443788ba9f9733948204fc98ab643727e1c685025d29b6536853f14dd3f062de861f0812116a358c65711fd1a7e358869f025d398e731802c92ef25dc5ec4fb7a4263df27c9c72d204532f624a8cbd093137de16b875b1bed3e3626e902e9eef0e740b0c3a702c13d1e46c84df231e2f5a78cc64f0cb604ba788c74f182539ce96689f69cc726348ef470d89ba1c32729c415278938065e28bd69b4b060c8884da3883e14aa6b1c1f3013a4ada51cc415147135868048a3b830228ea6adc6af0e75355635490289aa710543024d4185ba4e8a515c69911fe19545154d3d84d60a52693c5710ae62efa684c4d70afa342251dc177005925be56084bf1599256687f81812725217e15780e9071a208c9c2885f12b229745708b23130a26ea4acc2af12b23eec07486a9071a091c4eb871d07960dd4952866312f2316a4acc2af156a32bc0748a5d10be16744ac896e90bf06f407442af81d21efc5bc80e914ba1ee43de8b7b14762dec265858716fa06f442f8ae125560abc57c88b111c248f42d1853f0d0e32bc2a18b7108ca480c5af4a3b89961d844c28f7a90bf217c5bd4a1f8baa48e41844a0f83e6408414c87932639269630e825a820f4f6c6f740e9820e03a4453c7bb1ff103a65bd8a5d020e03a45a98a1f134a2df4570885f1c32219451d485f96464d9c57046358446283a074c0e916f509a61c9809881d32da469e8a5d020e2d4c0748d2681db03846f340e9873a2df44b984c3054206fc570819d1476219443590031ffe1f7c97994011a9a18d407380ed01d2057439e89850e7e1d148888c77166a4a4c3a086b70d72516c453885f15f2203491e816f0d1e09a251dc9b906b62c3c1a5835514762d1269ecd3b020d349e5bd8a5d020e2c8c9b381bf15c109a613482cd10b5287e0df810691271ed41c986a91f76275c38e8a1e820f041c5bc489188ca42a434b41499122120a083c1c9020e05244498b530b0e349a492d335240624945618d3c9a4f0e7435385812372166c6f7805121f2457c35b86c90d8a1ec44ed891318ee4792083c14911262d4c52e8d27020e0722693cab50f6a24645be8587164635045704107a04606dc30083930d4e40a4027826b0342041c1da91132746349c38286c71a7327dc0974a3b864a2be2449cb5314ba224c6578b6909822f34587489382922d4c52e8a3b195e340c4498d390b0e168c41388b118ee3ffca79873d1f8226126a0c0f120821dcca514893912634e62608b689a071aa45dbc7b5147f275c7dd871d144b25e447f85538c921bba242c2d7144a51b40bd83b31ce6) (ReplayFast.packedGroup 6 0x4642bf917b21b215fc47b8f2ca2f7135c028804d0a0143a620a89a29bef060c1e3838b082a4024874852b0ab615a426e8bc50cbe37dc39d8d250f5145e61bc826f067645de3ac812ea2e31b4c09791170eb245b20bbc3c7071645c40c0817722e607cc0fa83db131a0dfc632813f220d45ce12e82530ca6419a629c65f03e6314a8b8c4150a5640248948bc4a2cb408c2c086b3202637ba8b1c1f3143d280682c8a0098df05843de8c6ea2c31054472515d98ca14928acc45708ba014462bc65f081106260c48c56a297419c51f4a01940228fa637c9a3082a45624d1c597096212bc8b6846b18dd0b862cb84b308da15ac4d18669131209548a5828d05c200b28acc3f710d13f0e33c86d2947f096c51f82529d9f096c12985f70b3d32ee4c6888298df18943694a398ad2137c4c68c6493cf411465d829687ef3bbc85783f68d0b02b4a2c447593ae279c2ae8f110e3a1e747e143f79dde05841c583cb06ea165c23a86851d9e1054327946f07ee304c637468588ea3bbc55a86670d0911d60b08be31dde2ad44eb838b07960dd423a878f0f22443c3a9872d18264a9451c86849fa33d742208d7a9e231e8c788878a9e53124c4d3878a9b1b1e3c6c687909cd73ca427684ef033239aa794cfd1033213c47304f098ab646e2767c1e30be61e043368b8f1d0b107430e8567273937062b48c529b13012c9274bd98d3e480a4bbcdc11d0a08ec1208ece847b2f644bb8d89047a3ca2742ce851e1145568988f12a29b01ec038825aa29707d412a514584d60e2c91f9044a27f04e4097513d837a058289ccc53220d44d60528415284a165ca308a3aa1d3096c84dc25d0b2e1054848845b23c2135c91a90e7220d414e2b48c64a0532e1c1d48a6883d712c478b8621032e19b42fb81ea9fe30124a6080af0302342a475d0f511d520960d188249ddf1ee40b04e7398ca15b2738d05921d214aa6d1d03b2702199c93f8d8d8c02124a67bd2cd0da52e3e3c5878f0be633da5c3cb8712822e3a68dcf7500f2368a684c4930f1d33de2cb878f0a4a441c20e866c99530a6c2fe8294992f228434f4c65992e0dfa629c4dd192e4d8c0974c0b899613046294a2b8312263467c498fa0b21e0c31194930a551c9e26584c1181507fe2658c0e831f112c21f8d8c82c3063c0b0859d1ce616740e48161031e07fc63281610e4e063a0ffd135031f16740e481ff031e058482994a687fb12fc4a041ff82c2267c0ff899707ee156c2ac8d1a87e727b4a5d41ff83fe16749c141ff931e0584a8a898f0b3a05840ff818f039239c4a5341ff80b20ff402583f303fe100217bc57f05ed263e4c7818f14562ab4547827d02c225047c98ff09457263c0c781611f2632a42ce81611f261cb49a681c90e4e2f2c4cf887302fa257446c8373072a4ad44c486b72111273e8238916926b3f246098bfa8e63156c8d346a5871e07cc9cd43f38d56342478a83fd239e404c67b4397872e0e6454641ff8cc207fc1f9866103fe1a921fec99f0b2e28ac9fa86c9083a05f40c090fe87ef304c68041ff882a01640c3d1bf030d063e2ce81c926da0fdc0c7859d02c239cc0e4893503fe39c435141ff82c216740e4818f07ee3bbc439817d0ea6267c4e78a2b03fe1cc41fe8c2112b93bbe1fb818f0b3a05840e4817d10e63f2429586ab2372107c06c909a831f24d41fb91390b3a058473981c9031e3bbc351912927c13bbe2ce816103920fdc89c817d10e616644cf87531dde149c81488d91a153bbe20f8eef213544e62ce81c902fa058443991050a56137420f841d2052426a1fbc59d03920fdc0b0872718ca0fdc89ac1610b3a07243938c38a23718ac30f845c87ef0fdc2ce81c902c2414c1fb89350d45273e9fa88fe87ef05842ce81c9223605f41fb4655a1320a6a1fbc99f27ea23fc51587310caa273c1fb8790a23716740e4936d126a16740b081c902fa21cc13e89cd284a04244f6911a939b2ac427c8a90926b05842ce89351ce6273282dc4d70a4a020488f4e738afa135c73981c8939b16740e48161126a44d44e68c65831e135c1c78e7102ae05f48828c650c561d7c18882db272139ce0d085991ce6135c0ab817d220a416c8c589e518c944d649a8161139a43762ce8c398f8e427a4e6c59d039224d40b087278342135c0ab8fbf02fa44149ac8c651872066a0c7c899139a0e3c16b83b3031e4a84393895c932b132c4ca49358b3a24d40e44e71882a4db40be91231ce250949c9852b270e13740da9307205d24d686e893502c2414e20a81a1071e05f473890530ab60b5c44c848519e63d1a88dc1b1139a066a86ec869126b24d486e839d223544be80b878ca23722c47ff85871b0943762ce81c9126a22c47ff816121ba091c88a8587218a4db429e8b1ca22b14f45b150dda1ba091c5ba50dd91623ffc2c390c526da2c8249ac1610b3a437449a91151796408c55a93e10e6e1c943e386c911fd445649a90dd02c2445488d9513099644bc89286ab27c21b1436491338b02276a897cb7715be424407390410ee605b288dd115126a544c265911b1232449629f8b82a23724645ba5115926a544c26090e196de14fc5b3493582c224d47c98bca926b058449a8f932a26132c1238b6ca1bb058486e8bcb1f2621a286ed0dd10d321a45ae853f16c9437686e8f9302c1437649a8b5b0a7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x248650084b08eef2ac47a08ebb1fd24d2c8858e6c81bb05840de81390b2e03744ac94a51ef91c9e87384488a2f107433744599ce614aa021c47f00850fde32c812e81bb037409c83f702c20e2c25481bd299a1ddc22c8c6f00e2431c7ba93a11952231422a8409032e268222cc16107ee04e406e8777037a5334254838b08b21b8422e93b7118a195c20493a10302268222cc16107ee04e406e8777037a116430e866f17721c9a22cc16107ee04e406e87770716208c43a81bd299a12a422c86f9221a3c4c28b445982c20fdc09c80dd0eee0e2c4118875037a2ac422c47778716208c43a81bd299a12a41e5837521b60a6c339825b032e1dda339c6790c3a248232ad0a11eea0a5206ec6550c3a30ec09c83f702c20e2c2cb83cb06ea19cc3738a41053617dc027897901ba1374236856d22c241bc337467382c204e41c586550c3a208c1fb90f5224e19a481785d68cab05841c58139104619ca0f6c62903da195483347778a563e345eb46738eee273c09c8673008a065c84c9425015d1dde2cb813902c20e2c1e5946b06e60dd43bb86c9202a07dc4bc84dd176606640cb809d2542149c016849f01860a4c37c4bb38d92096c833909902311dde0b081390b2e0fdc87a9127205e1ddc9a9825b032e447c6ad85288eef18a40f6906721321dda4fbcdbd0a55273e09c8f94929309bc996477787160a6c1ba901e8ee30eac45046739f6e385222ccf411fd23ec411d89670ef62f9a09cc16108b204e438281fd075a0e2c3b887cf13ee09ac63c826b0ce632dc10d913f122d1dc60b0845902721c140fe826b0716160463c8cb70947165c25189ce844308844a483db06fd1c163fc81fd04d6165c232868b0b0231e482382191cc504e60b08459075a09ac1c58c3b0272060c4508c530e0a304c4f3470588b2058409c826b1a1a1fe40c18c5318760d061c583ad114207f46099149254a3f243d4413982c211641a089e718760eb413583f727461e64085c38b03fa09ac1d68c650b2e463c2b684a30f9e042c86d801728ee1492085c1110216165c0fe83ad04d60e2c14a8fd5122e451451d8139043654321a0c16108b24394366816108b20eb41358c3b274643943fc8629071607f463287050b2e1e64609856d0e120d02382c45902c20eb41358c3b07160fdc8059099279e439436793a30ff218a435b81bd052e34c40278ef9025e1c1438487a90ade45845588f4d1ee6544c4588771215a2eca3b8c7710eee3fba5d9cdfb1765402e87287f90c5209ac1c58295210e0462629c22318a53f5600b81f51fa9279e135838b13cd30ee0498c3b18571a1c97f494985be088c4a44b8d8b2e14ac2938e01065a18b42b48b8c97bf15fc7964bc198260a6a5c3cd25131a43d48ce87a891cf135c72f47278be250e220dc41b0c3e14aa370c45d08ae17d485a445997be058422c86e111ce01c439348e788b244d45ef46e182c22f7c22c84150b2e0e2c8748071037a1b82393c597071606f44ac86e927411b860cb90ff27164e8222cc16117be1054615859d0e4e239c37084590dd6165c0de895888b3116440a810291cf1c9c86c816117be1054615902911ce132c26081bd299a2f0422e93b72592402a473d3dd11ce1172393c1610f7a43645ef8c2b20521c9c5c35029882a4f8481191f508b92e1e073841507ee05840de845d276e259c8148183170d40a62fa8fc1a16a40aa5efc59702c21ef45ef8ab10d66344481185811bde03640ca901297bf30ac7e08597227a452c0b087bd18de039c9ee896720512e1e5c387e514d20e8c5ef514ba2621fdc03d90fe9f8330ac7e08161032e0fdc685913129821ef433880f729e93f067e087bd02c13f0661583f70ce2165c8a583f7185619c47b98f4d227a3f048a6896792ce2b3a8a6cb8717ce1dc481c514b956226a48aa91009f8309146bd4c6f837a4dda5f3cbe70fca2e42615c16107160f1c6378c2b00e206f40cb948f218e4e847ba8c3b20420a541258fc111420cf43ad8c129f8331948c64c538eb60cf2615cc6f02c20f1c1fb838b0b3a314c26b81bd027e30ac370914b1f82060c8bd514b8cca4d7a7e0c597291e533426b81951772101461d918d03264c348f48504827f06f426b838b027e060ca058a370eb21d6c60993a0827f06f4a6684d7078e0e2c6609009220e01e451d930d27423dd48b981a5204204fc1464cbb8d3e32ea629cc6f02c20f1c1fb838b18a606f42cb8a3f0d564e8403e914d0dd646aa51fd48f299a28fc9f084152296060c7e0819b2956056a8a5c597291e5334677887522524c3492c8cff22b928fe6608183147e3f0635993a099df066c295815b19de4962739c4dd0ebd314e6378161232206f4a66948f177230ec8a581bd0b2e2ee4a6683c70716314c03c930d274240843cc8e7298a71054804852b19de3f0412d8c5304a546460b083f718de06f43de91909ce728ec98680c11ce546465dc948f299a452c6604a3f80f64534a318a3ea297060c0cd8a0f02b533062cb8a01229601ec03c914d1d9e330451f514b9402452c87f86291d9d46362cb8529146e51dc9eb4c6fa31a436463780a3013a398c0d186faa31b436405690d918de338626b80a3033214062bf8ce0808f012c023850080e701cc03b9234a1b331bc86c91818b2e065286cd0d918dd45ee2cb8bd70a5210743ac88fea1b3) (ReplayFast.packedGroup 6 0x128c12640c181ba058400f83ad071609ac06088a10306314c60989e7003e09ac68681610ff2060c629834081bb03740b0801f03fa09ac1c5859708ca1acc382858118f20444823888281bb058400f81bd07163bbc08590e50da21b3c06e84d70afe075427f85030f5248240f5c1931341042e1d6826b13ce1a1c3cc809302164e8a06ec0dd0d46337c53640c1812630ac4db401f82c2007c7b280c0832b02b49f34085a0b202145eb40c182c2007c1c580c1037a06541e58375156a3cdc3548fbb048e2e8c2ac93431fbe1c944bc89590a2d078e39e8d0e832b03740b0838b0182007c85783cb06ea31d43548e090d4505de3108524818305843de801e80e7057435b873d0093039c78b401f83da007c2cb8049226221040c19234809301240f6801f02ee030403989a103ee065c11e40738b2e065403941778092165c06e81ed09ae09f400f8d69171e1cbc0608f2908d606540bb89a1032e0a520bbc1e315623594548829d20aa2082024c01f02c20e2c1e3804903ea2102024c0c103da01240bb89a103ee065c7894049818207b426b80491342441c0cb87831e2501260f68d6902c203040de8597003e0e2c0ca804915621e0c4758d5920b64e840f540c183da03740b0827d037a007c06092c914c901ce3388ab11fd23d0411d8fb08093037452580f71e2601240cb8073134202ba0f6c01f03da05841c58841075607d60c1884122622e349c3852a83db087417080dd003e05840f686a3082a07dc11e8977032e0294804852b03ea43d48948d7304110b8606e821d04fa007c5258ab5139a0a540cb8ab8852b181c7ac4255a87e210210ec161078e007c1c5821d226221040c1825520122e343fb81f484ab037400f821d108250fc351421d82c20f1c06e801f07163bbc0f68177082a07dc78980f7013e065c05289d3201214ac2ad84dd09be07d45c3912883ef10542cb801f21e607d4804852503064d6a0fac567273d07b653f853f14f105de0b08eef003e03743388a4b1e2603dc6378ff0827f012c20441398ae60ff2060ca7514fa29c403dc4c51281007e03d801f02c206f4a66901f06ee1f6c0608161003e06f406e807b291e53342cb838b10461a8c20a80ad19de117403c93a10ce643fa060c161003e06f480f837500f60e2c55a8bb905360a5434e8d8d0ca219cc23a4085a0b2538203dc08500f605841c5801f104602b439391290bad021603d81610716007c41186671b46443c2df826f212211ac88b81ed0d0901ee03d8161003e0e2c1e58375196e0ebc1bb80dd0b2e119437d84af083e398c04290be80f705841c5801f104608c4285807b0182028c04e8255032e06641e5837306ea4a840168d0b251602f420e911721ea19a43bb40c180f605841c5801f10460f2c1bb8a010b2e2484472906521ea449c67b92cd1302269203dc0dd1562058403d8a9117c6058406e84f900f72f8ca7b401f82c2007c09c80c102ee0eac03d80ad071606f409f8a3e82ef030409c801f02c205dc05683c707164f8420a8875225233fc129825b03ee07cc329913882ef1a1443a93e080f70e2c1d5817719c601ec10f93a11eea195434f89b712a505de3ab81b11bfe0cf45fe837905ba01ec10f8cb7197504e600f90910183007c8c086b328ae4592042c73d04fa295c52483a91a1e14f42628ac4803f05841c5913d003e0eac04294cd018204e403d865507b6523451586ca827302b4129825b03ee194c5dc8138818344f404281610716007c1d580c1043e01ec60293a10caa0f6c4508c12818302140b0838b003e0eac89e80c100e2431c8c48f7519521d6c09c40c1803e094c12d81f70181021604280ad010a05841c5801f075605dc10f824b03ea0b8488b846d28a60872170c949182907d687a911708da514c357829882ef007c04280dd0306142467086a2810b058400f808503ea05da10ec29505320de48bc879318260cd438641f587160eac20a8183171905de00f8085043e05841c58177236207d43dc866883eb17c487a82d10f5105de558801f010a087410f816107160eac89e80dd04ba07dc0fa83db145645e43b889890d6e161c13e85a311623ffc9498a48810b058400f825304b607dc04280c0827304e43ac812f18263ff209cc71b239a2f02042c25b0ca6516412981f70716165c20a917104de11ac042829b25fe2f7c6fb40c193fe462200fd13d02c20e2c09c948f003e01ec60293a11eea195483383db2042172417183c70519007e00f80ad02c204e489e80710716195408a80c107b603743dc8bdf0d45007e129825b03e605dc329913d027210542cb816105c201e4a5689a1003d0b861c593a11f8643fa0bbd13d027205843dc8cc0827304e40bb825580ea065c7384177827202b44d18161078e165c5588139227a03741c5841f083a065c0cc80a304fa161c54885a3116205dc8b18255147214a212ad12906220b4417087a882ef0f1c0cb80a30b2e0e2c0bb82510a3e437c7e18f1682ef09549a981f7149237046ab4139827205843788177131e426a378c161027251640bb413982c2165c09c90591c5a239483284b1259a305209cc7b91d9e248206ec13901ba24ec0b042298452492431186f0939f060451b40dd81ba04e455a45179e6e3eec62d93d10be6145a3edc7db17be030451d4727a22e159c2368921082a40248b687271475)) (q (ReplayFast.packedGroup 6 0x2bec053866324664164214423d97024d143a2823d10ca3ffc6a681e088ef11dc58842a386860b2c1c182a3111911de024847689ab07740ef927515f511de0dd944513790f860ce89bc878b1ed44b442d58f6a17aa024c04903c306ec5714049800a11dc588819d061e0e641c2826112f62cdc2c78a0516e601244b48b81078a2de40c182d515f64ed41de8eab10ca219c7ff885b0f62353409b86c10d7e1cfc3e8888b0d221c4431b83e103c222a216ac0a71eb2361c74f805f23de06747ff885b1a9a1cfc16a4049870a1ed45c083c516f2060c16b858f04c20e64a8188652006365c3d99205035a0ccc35b8048878b0e641e2936488ef2c4445e8477030613548668b8089ab163c1cc8351047a21942cb8fff141911de45e82e516f22e545c085eb08ee0d3c37c8afa88ef22f45bc8b9517022dcc2ba84d50b1e09841c182e5033a0e641dd886510ce217441986f915f6077c1418477050122f62c7838307321ed45c08351047a22f44328b791ffe060c2cb8a0d8f62353435b873d2056447c5b0854116e527360dd8b96937b2ee45a34005800a2daa3b1ca9f178a165c3b18e0093430e7487745d18f26485a002c00516a90f9e82b8c20800b26f41f381bb15c62bec00288fd168e4da46908b790b072194239c58313410f667e08670800b2bec0dd8ae30b1e25ec150839d022e28541ec8b1107820414432886720063ffc4198847280206b46a6815d0e7a28348888b37069e28e400285d087cf06ec1f38b7f072606eca228ae3139a163c1ce8afb164a1af44a2929503960d7c1c1890b121e0d2459b883f0fbe2d1c3968c37055250fc5b9823b16f215d436f888909aa11cc42149cda76a072c59249bd985627344de421d8e5a358c10e8c3b1ad9273652081bb15c62d1c9b48b7918a62cdc1c183431399314e439821c939b165c1c9839d063e0efc4328d5709ba273261dc02502a526f60dd8ae3020a26f4506c39d15c62c440e993f70b2e21946ab8fff08421464949851b0d6e3c5a4deca0d06f226f240dc379103530ae0dd83e716fe06ec57180a7164a163c1ce86bd128a4a541af8383121e2cdc41f945124b10f9e5928b7f142a0f9c4a245478a8e3c4210ec26b04391e9e2958fc906261e9a0a9c14d02a600b210ecd6304393016136926c83a72b8c5bc8b11168e51744dc41d183a2074c42d4c0396aa2b8c5bc8b1107361634a774c0187be378a1dec3550779088694a838306a2088448943d78b1e0e6c3a2834b20824994073890d12260b0442687e3041a0f5c1934be783be36fa5ecc38b125d2f064cb85590aba49da5dcc3430596246a38bc71719f52ece1c987a928824a925d7c3930d5e17cc3d449c7893e271a5d1cfcd088236625c7c3930d5e34c25c6c26b076235025c3c32110c92ae67a48f4d08f6371a55bc0fd005924a6138802c8df3198c37b86f91a261a843a487890e3a24a46b5496987221cb468082d70d421a5490b874912d117ae2f5926a9523086ca104777871a15fc94e87a50d421a54391877703a92a0e1c28fd8931f09c44c74a7986f20dbc1834a658f6a427a520c26b141928fe5958b17049a2bb251cc38303be37541b382f085cf0b9ca0945eb8f0e1a8434a874886731e3c19d83390cc6192499f44ab895617aa515c4c5193528061c28b0a8073041436684b1238e19441604005807200124ffc7b9132d2486089892093a717ec2ff8cb2828f051c3e58ab6939b09ac7ff8d4d0e7a4a4c35b900325e6039ca00815d08421f2454f8c13262634c409749a589ba42f24d1c10519bd262e35b898a93433ffc80194010c3205749be498f8762433a4c5c1052531260607d80ff005902ae10b80ab28b125de4dc8b0292df430c56b4959820a4afa4a9c4bf277524ee54f8420926f0414490c6cd253123f6082843091d710c4095869e914312fc49b4893897e130454b4475882a0e940d681ab01ce0574258916112e211d243ccba30e4a25e437a487589721304541477792f21dda42fc9111b0921063ab88de9043105421047f9938a1bca30bc6171c191f6e3de838d0e5a3404123943506e6485a3ccc72d0f1508060ec8c1305360a64137898d040204ba3bbc64b0ded10867ff90030b2e1084a008d4d0ace369a397c1db26351c9e52780c916011c862bf8ecc8e372db42628b5a82c310540b0470d88ca2f62382cc6712dd061e89381868de30bf49a346d182aa262a2d0c7b50b410e261d583888497092c682400b8ef6002a34fc3931aa91a6612388928d17007c42f4685889e38d22d8c7510b6119561358d0c8ca33b246014607822e30ea1cfc3a3175d0a8e1cf82a28b930e6c9aa403d8b0e00f2005c241001514be1208cb48a3f0e3c43c41ef8ef207ba28bc0e71e6514260738e371aad13e61c986a90f5112ae1e1920e8947007c542446f875211ba23ac5971fd911be20a859720063ffc0d681ab01ce05749bf90650d6e4ca429743afa10a17121a0c5730ae23332171c573163d001609a800485c32c648618b16853b12ac60042958696483c1e1823d870a23f2110c7e311f908760ec902083ef2afc35e8a9283eb15cc68741ed88de1c820c3d0f5062505863308187278903066af845a803f05841c5801f075a03041e5411184d60882085c69913ce1b3487240dd8e8a294a060c161003e037406081fd04d61c142c08c790d16) (q (ReplayFast.packedGroup 6 0x302c171839d0fa22c62388c7110e820e4c4c389950ae21a1c84a8b328e231c446818b388e230e6434582471f2625fc5b6904b169215cc3e842878e220a1c5278a4d0d8b1cfca8142878e221b1458b84cb16020a1c5e68b1f0ae21f5459046c58d8a1d061dc86c88e230ee43a08711152e2a2c3da85a1213e03a42988a948e231d0452883b914c229341e287b50b420e1484f80e907321c423e8c74b1a1d1d063a087d1162d1f762608bcc8fa31cb45938b010d121ed49bd82e318962f323a0c74107721f440748b390f6a2c0ca8188651ffe351c2988b2b0bd62cca3e8cb39053a0e645818b33070a540c2c3857110ca425c7ff84c71b0a2cba3a0c3b90e8203a43e8856f0ae615c44cb87b516da2dd43ead357115d1f463e88b13179a131c825853116c628445ba47d18b0a1cb41cc83c50d121ed49bd94a50b46425c45883851ffe1e866a38b048e830e642d082f716262dd4a81858710ca3ffc29e8d8516c51cfe4328fff00451cd63998c31186e1e443c582db1de51c461e088650a623ffc6a38aa08d931b542ce8987132a15bc34384808d8b132c2c3898721a625142b8868707020e1484a8c188d230a9c07392688d131ed431bc581132d135646080f50b950f868ff8f1287ab05d49a84017802e004c0c8418f87aa063c5d143d5887211142238d8e86d336642198d9281ab034c8fe40498c4a04ba01cc431203603fc4fa40058092001435480d5038200e204dc98d0136464a17cc6a910e60764080841f257a239436286c913b509be3548fdf014e09bc6784039809200143548bb70092001435482f9036e1a7c027803885f32d5417c8b6a84bf1aa42bf828309f21cd412f42838afe1c8c27c425f91fe25e45e440058092032c00241a78afe2eca002c1c10009035606b90ca8197035c6884049962206ec0d386910aa22d5402481a707221a449f687250e6e16043538bfb01aa2d1c0658ae317022c9436383d681ab0e741c281a700921a442c086a717f651045b98ae31702035412f8b252a0618dc43240d5834e012434885810d4e2fec1418b80818f1b341ea40499622069c063836900921a9c3da85810f421c745f0875512fa37bc4bc80d512861bba024c1c118c60124635436983760e1c0d380c70f6a070434885810d4e1804a2287a10e1e13547bb91d917d60f8463e8c4717f20b2c13081df06d10f8657183e1164913560638691034e1ed435381c10df22d5434484d515f60d3c778469183822d540e0804916d5031e0638b108d13357c881433784ee038c2e68c4e85bb03ec96a423d86da0cda07ac2dd029e491a063c1c1166e06ec5aa80c7168e2b8c38b8b80819708f45a340c7966e06ec0638b5517020e745718b2506a20e1c06540c783760e9c06380f516a918de2cb909c81eb5114571858104c20e1c1e0886510ce400c7ff885b106634649799293059e0b3407a80f30d821afc45981e0818f0a845b580c716a918063da85810d4e1d5468e87a081130b5c66a866b0422187c04441a78382069c5aa45e7970e540a0d3cb7f034e2c42240c39117f626420f0cdd509020a020e9c4650c01069e0f0858f034e0e6c1dc800527ee21948018fff035a1ec40738a32834f069c1dc81d301ce300a0e9c5e70736069c1dc80050b022de42c781d327ee0ec443290031ffe06ac92087b10f5e05745c086b70e7a2e14816833b292a2ff411182dd0b9634cc0974601a08e11da2f3ca150bcd11de2cb8e832202061c20f84768bcf163c4a28b248aeb40140d544778b9646e2200c6ad22650ef61309503106e37521ddc2c504da054a17cc0050092031c17c426fa24209bc392895485f32cdc0f086a905f221e47dd42f9aa2a2dcc5c082f9168e4d143a28d4d121a1f7429a8b790d520eec38787370e4a1df44bc949c877754545b984f90aba0eec2a08b60877702a420a8f0e85f31aa416b89d52a2a2dcc1c986a905f21cdc392840911fe25e4379864d0c964ed45b083df1e910be68558305276a47847a48f5108f23d32063c049000a1aa45db80c705ca31849778383168e2c945c0814782e2474a063c005009207845c08b2507261aa4063858f06a20e641c18cfb033e219435b8d9710364af414d82971a5a1bcc0698ef8818f2e545bc4049800a01241de80c7028d058e1b9837905b60be20a3c7b517822cda063cb1103c20ef40638049000a051c1a18b46828f0e741508117168e25ec26a840108ee0a745b982cb033a0e0c1dd886510ce400c42d884728024bcc13182f102c6057c0a34477968e2de43a58167115a2134486898b0bcd10063da80a724ea198c919821b0f22443c30085c511850ef60638049077a307c6198a15139a0d2c2c7896307ad0ef606381e1168e0e149a28c691701031e0028049018e1ed42f583c5063e2c445b98b3709aa2bec1a78ed1240e38a49068e431e9213cc7aa431f814e198c96e40c7809206ec50a839d15c62e040638b37140a2dcc12f82838a6a2de212fc2d7030636946a4873d15f60ef46a640cb92ea0efa063c1bb15c62c44a228a15073a0d442c7897b076233ec2e4831f10ca219c10b90031ffe42b44198afb25e6353412f81df00ca1d0439f883105060a0416686910d12031c06587d48093012459243bd87860ef2024c005009211dc5888b47166e0e4411e87b50e5a02649bd8b7316c210041ef8f490692) (ReplayFast.packedGroup 6 0x427a1fec09b07fa2da204dc0230b42026a23acb0b168209842f3409b92fe1cd424280230d1221cc1c8847501361a2a23ac2f70ae6104434b847510d11a5e17b85890d461a5c23795028d1325fc39a848507fa008c34494fb08eb0e441d285890152016423a881910bd1a262c4801f1402391c52c42f996b2150c5a640d580b2213a04dc6a905f2035404d829a87fb008c34483fd004603a42ce83910d921a9c37d93ed0e6e1c944be8059136625e4342812909612646073909110d11a5e543853f15110ff601184650b2e0e4436486a70b0225f4a7393ed00b2411c02887250d2e01c41a0c0b9005901ee2b88ade804701ec5bd807b090a008c65783fd16d1008e03d8023090a0a1c5708b530b123e4c0e9c3d1161d01ee011828700f6074c5ab82f706821a2c4c889d5a22a2dd21a0c72d05ee0d0482789d516da2c4c5b1854f89722f320e9c28703a6008a03dc023090a0a1c03d81d30a9e162439682f7179627d44ea8a0d097e1c6a506cbcb128127d600f8945128212fc500454f85ee349c1fe8adc83a716740e981c880f7008c242828715b201ec2a749918b2e21cc4cf841521d202a44ea845d02024edc43f8f1903b247848da91468a9f153c39682f72a1227544c8894093ab105487480a908ae040407e91e102a60c222a7c01f074a0bdca84898b1502174c554407b890a250c517887321aa153c85b807b1939074e439872d0b02074c08080fd02a6172c016830900ae41c24c5c4cb0fc9251e5ac853f16a1008e0118b7b1316008c5a9858916fa532c3528a0516d2251c5a249cd89ae165c20a80a908ae0fd46b0846d01fa12ba2a7c4150152424422b810101fa153a011c98b1286008c4decb830a7e0bdc5ba49958ae22dd2011c48500460bdc5e589950a7e0ff45b7499585ee2f2c1fe8b66804712141d2858903a6039c0d688191222008a0e9c5970b02074a4c8c4bf14551cd65ac853f0e69262e1438ae112ff0a1c17b80ea8a6702a47294485962e003e24282870a66003a4bdc2d71861258e0e0868a8a67258c39685a1126a321459185331639258e5698b27126a1ee445e8571163e12fc81c873d0f3124d65f18b2091833c4c5754811a1ce2aea007c485050e250c00788c08a9f0fc401643058736153a007c38f0e5a3e4c569800f02ae30c484f857f21160b6c80b8d6722121e32007cf9305c62b4c49a800f164214c4591400f860a0e6c2c48f9305c6091c5938b1f163212fc6a888111bf640e4458815d0d6e1cf4801800e926b16241238f931886312462084bf1aa222c480183a9280240e4844815d0e7a1adc00785311889003e4cf800f126923064a18485050e23047df93cb1c52029c55d815d05ee28144b1897b23b9258e5cd89631725230614388c115a525569b48b1891832c6c4aa88c116450c16396839105ae18143ab8ce311c60c14328878c91830e6c2c48b211182219429e8fff1b0a2c724bdcffb20062194460496986321e324b1c39d17422e649fc8d46890b0a1c4b1848512d231642988c55140a4da461f49698a722c8a242cb290a7e1212237c46f10c9258e5d285390a7e2e8417b8b9e92b715c459049558a622c824a1c287209d121e24389b891ff060c3ad833d0c5e14aa472c3850e31230e12383c4918326e458046c987224e5a143c6c9050e06f458d48bd8b0227fa364c1bd0d920a1c59648afa13e055c1c791628e1b2f7438646c983761b22454c0231a8e31fa449c3a716ae2c1c2e98b4e8d930a1c0de86c890f314c429c8b768d931b2443c8b58911b14e45a948798a7214fc5a9873585ee2d42364ca5510f21cd43648b568e6b2d3c396839114aa1ed412385a10e6a34044cb937b160e03845a8908f169a032460048798e5a0e443448d2b10f22d5a445c743169521e6343899490bb1d0c3a58aa690630e9c011924117050a1e0dd82868fab12fc55947d18696317a3a0cb350a6e2cba2e9c5870d7a1a3c94440d781ae1aaca8385d28df70e443a0415199ea05440a0918a8d4b14e42a194cb14222d7a240c5810d6612021bdc38527bd0a1e1bd8b1706f60a1c352868b0a722ca2352cb2907722c041c2839d078221947ff92410a7e03a4242c2f716410dee242837b14a11216143837b1676121429c868a890b0ee4581950310ca21b47ff88630a7e2ccc24284b701d112160d086fb0dfa2cc21bdc37b050e0ee453185390a7e03a417b8a5a86f71f54143801f0b3a12141bd86a50d1614e4345853116ed1a963458a050e7214e434585850e0a206c2d188bb16961f8c690901d15fd0dee2cd8391034216043599023156a119468894410e4a4b142b6837b09c60dfc0a6828b143d121634586a92a2a2464242853917960e645b784c10fa22d2a242c6a509091f5614387d51062217429f87dd97962d9c3ee8b0c90bb20c41dc82f70a7203a2418d4ed145221b443186fd16dd206e2b98b6e8fab0a1c3ea81a10b36206c41883b90b3a1f1c42e84cb1ef9217629f8b7490630ee486e47d58342166c3ea873f1036261c5c1481b8b020e449cb897d27da01644ad88908fab0e441dc859d0e831ce484f93ed0f8d1cfe2b88b768e2314e4531439796de2ddc8e08b64850f0a1c34587110e7e2a2c1238f9312fe09f45498397151a224c3e8473f8e220a1c52882471f2609f453083fd14b11c46143868b0e222c5c1238f9312fe)))) (q (q (ReplayFast.packedGroup 6 0x9240c1811280b314fc2b883e30b120c3c43785a300b20ff400c84c10bd22dba02cc86901521b3449b805927f90f8ea1b83e30b420f145a9936916790f8ea1b894684e71e443318a09242d06060c0819a83d30e443da872d0f4a156c3d18789263616da0edc5890722076c1c2839b04361cb410381e916ea2d0c9fb886f26d221946a88b7108422d9c4cf841d0802241c69541e98436081c1c28589054215c40af8b4910de4da42d18b7b13aa106c82589a314c1057e2b8839b070a16240ce93f711921c6443288670fc614c429e84bf20063ffc7fd81ad02ba4a4c6a68d190d721aec36c86db0e7a057c5a286cb167d057e7ff8d4d00ca0674190815f0e8e098c07c87f508c61f2c45f855707c607a427385ee84370e6c2c48869045a11bc9fb4207872209243eb41138226081a0edc21b16ea2d440e081db04e615bc4ff41db96ea07041d6858916ee006429c88ab16e2076c5a188b10e8a3544820899116cd086e1c8821b087a1eac5ab443d8ae209cc0e081050a6214f4214cb5319be2d32139c58901de167413984cb0b4622d43ef81c90e5a24c43dc86870dca18c43c8427387221eac52a421b928e07041d6912507fa00642b884cb2a2622c40edcfff200642b430c827104e6086c10c81db02a629e220dc99f0e5a0e442008d2b0d36124c183cf190f190afe4cf872d072218dc2008d2b0d3604bc2498968856b2c3c2998b0884b72d445a7853d1e2a2d320d9c7571b49006600c81b302ae510439c91f9061106ce00c81b3045b532c109c87916f907fe586853f162906ce43988690353165c05289ed082a245c4df910101c1060616b8249286502260b385c880ff2a7c116862308b90066077859d11de07241d683cb0b3a03bc00c88ef0492064c0d981a900fe02247898671083619ac2e087370be21d7c7e4952081132a7c12d82250a56116490a83110ab20b6c510407f8b3a03bc00c88ef0492055c21e82ae8033167407788ef03920eb41e5859d01de23bc0d481b3039202241d6819b02ba01fc43982f7030207fc7898671284e42d49f082c100322f2c07394dd01d507fe54f822d0c46040c714845b10d102261d682d7148a495c73b808927e21c9478983db0c6906ce2ce80ef11de179a0d4c1a902ae2bfc29f8af68353084c0cd80ef0b0e0ad421482f702ba16740e486330ca60afc239830713a638a418487251326262407381a91032244457f853f03fe06ca239d5131162400ca0042bf81de194c109819b056a10a417b86330b3a07241d6818110e6057447784730c5240f400cc2c1057e245c1bc837d0baa29e402785d1003238a43ca91b9277e2ac2314ca9f20d208b48b68629273911cea8984731161194e4b3827c8c672e2c29f8b908853167407788ef00fd0ad60cd859d11de0ec416b8e77030638a40e480890852117c15a45e7925e072221eca310a6214e49b48c90860f4edc338843d08be26a453a425b953e096c116407f802e081c1b982d900fd084e183859d01de23bc10944298852116c57943078b3a03bc0e4424985ae2914124815280ff005c0c88207295a01fc8b5401987222724103913b00310b1e66a866e849306944c7421380b24e12077c1bb01dd05ce577834b15e1044e052819a81df0e4407782d702f629148f190f704e2088c0a9830681df03bc3968113275634dc12489991dfa4f0c4ee89be822703bc3968391076a044c69b817302f2194a077c0ef04260e44124863315220de41834213924203ba0d9d20f14e503be1c881bd076a16743e3909f26da1a942f380e1022634dc4df8999275633cc39b872506f2264c163821b01de084c3ce81b28bcf427c1c885e68d4b0e441da81131a6e0924a04817302f20de432993f10e4a264c94c46a3969622ac57f469791562ba2234d3691685033e13880fb08d2033c0614689953e207212dc62d0a55028612d825d04320f6c050825b005a36b4564821b227627f4270872e880316f42df840081430284a6f4653a79e194c1bc88e28ca724a49e745e987221a9c9f685810e6e1c943638b850de619344ed45e78b021e9469b84650365174e329865f025d06ce0d081b2860f0ed40d0913b03b60c1a22cc4590a4d153e135838f0bd1128e13891de813717042de87668047128c04d8023090a0a1c0e0855114ba145e6578ae108222da2251c02312c61214143802301362b842518b0f0fd2145a251c287090a008c04d8ae109463344657898b0a2f070452e44a3917a1a945be409b8046026c25181c1050e121428b8f2b0b4215cc2088a630a7e296a28bcf2b0b4203aa251c4850946008c04d81c10ae6104409c8a608947008c04d8485050e070400f8ad115ca0e9c2e941f794b2261c5b6409b8136008c2a88f2b0b42438204dc0230382026c242851703ee0bdc5e541f78b12153c55f81f7094609844a08f3319ca2ac22a7d04b0fc9145e011809b090a22f417b85170ae209f49b38b748a2f153c5ba801f0b12262c28b8a868a9f26f44c583fc8a2f1a8c35e82610a2e42421fec53f14c5026e0118485050e026c45e8adc8137070456e855115ba460403d8a6d130e2f4429f8bc68047008c04d85e716a60ff439682470f6a4dec58785730a9e2d7a2f3c09b01d2008c14383fd0d122b842f3951529962df22f3cb0f0ae60e1438c8b7d0972532c2f38b5e8d13026c5a945e7924e) (ReplayFast.packedGroup 6 0x3c5c71b8b7b16be057c5c280a90319081e00c8b330a6214f459a9091165d06362d882071e3206321f1c3e301da2b7c07585310a7a2b842998ada87c70f8c076807b15a22b9456e84bf17990f8e0768adf0a6214f456d909115c10f4693a86630ff10f3e3da86f8879b029c09843c582b6068c87d4207a92a0ec41ea802c82c33cf453140ed837a05840dd80ed034203a42cc817d09ae418a0bcc4d720322f7a0b0c1bd02c2081c076801902f21304a528b31169e05645a0826782f651b407a8109021e17341f9417983760584103817901da006452c84b914ae0dec33087b51c05081e1038161161615cc0de801916063f145834207837a099c0b08019040e03bc5ca881b1799099e0de816102f203b400c82070f0e1ed439e85eb04ce2d3c59e85731a9d099e0ac90d71799081e598895f16590586103817900322c0c0768161172a2f8458a4207837a099c07681790032081c07781bb01da2e54353892501350f0e5ca81591695081e596839d27ee21947ff8be1096e2cea0bcc1bd078605e4825820716da2c4c4af8b56840f05e41e1904b037a16140dd8019078a354409c88b1116a22ec7ff87ff0fc6081ca36933901ce1c9c09143c596162cc45a7838702b225145a09339163d0f0e0bc81bb003206f413e8a5114c2296452a830b897e3f1215eca61149a29644508a4e82f306f415e850b01da00640bc830b01de006416d839d0b0a0e149fb894510ca3ffc9208b2926722d2a1bdca5114aa2e54531430b96722e0c5ca8b5685b72c0c16ccb9516290b2674a85131ecd0af61338019037a0af429c815916b10afe75c85131fb9099e28580ed02f306842cd872b0da239440bc8dfd06d627c20bcc59b03421cac3688e5102f2064c8ab826722bd0af61878b0303b62cb41d193f8852b14dc6644277972a2dba12dcb0f052a2df2124c72b01524c241f693bf0d5a25aa10ccccb172a333a0b0c1bd160d03b607681bb00322ccc5868a5b070e161c0b08599037a2d443ee839d27ee21944358fff0ffe0c7435b936d164225145ba915f27c2039c5ae84c7079a048a0b0c0ed02c206f45a8416181da2dc40dd8a5b161a006459987dd073a05649fb8b4310ca05ec7ff883b29e60c7439e86b7067a083499c8b2104c21a42076c249043215c40dd8277037a2c6c52a8b07130e2d5c29e894704b62d3423884c1019205840764277837606f429880e88493161c10c8287073a0e0c1dc81bb049205eca3680e704ee0ee429880e9149a293c2c382611e661adc29e902b14ad09262c38219050e0e741c183b90376092413bc3c110ca3ffc29880e90b3615c446490971b0a529443489d504e71ed41e7424987720e7429880e914a6161c86188650a7a3ffc6c28a56843306ec0de853126da03a2103c7a129fe07a66a38b3c83b7351c59541599a8e0f0c86140e38686268200bc01704ee418407140598e96222a01ecad907a22b9200cc2e50032008c298815900b2076c01e8287001e2b7c9e5944103ba1a1c1de8ad880b3076c172805883b700f4172801900461614007815903b607a42b78571132e1ed410c8207140a43541e8899484332c345029369160907a601e82e50032008c0f48a65078a14c423441e983d205641728019004616140078531043228145ba83d116a108661728019004605640f4853103b6081e1728019001e0e9401e80230b0a11a416481e302ba06ac801881910ca2444a8188a883f7431466641e9807a1cb41728019004614dc29881e914ca1ed49bd8c2683d30b9400c80230a6214dc0078b0d16262c244a084bf14222c2a0edc2e50032250c0acc2e5007a0064011850b13fe157c45e87b912621cb43c587910d26056433187da82b310ac35a85cf0cfa0e243b3403d807a0b9400c8023050e054629c8ae680b300641438ad0807b0b9401e805928821a1c39c83910032003c1d2819d02ae008c28581db02260984a818385077a219442d81dd0615044e29c8b1480b30b9401e8f2b140a1ce400c800f074a055c0118585266601640d58819122220c207fc8bb0fc6540c56c40fb8a622b7a077c53916b10286a81883706f500f6172801910f2008a00cc03d01de00640508733059205640f1819701f603fc17b8191004a054407190f081ff055c3998a7901fe086492182bd06e630c2050c019022600f40ab873905ee028499941e3814e2aea050c0fb014e0e4484f94411a961ba437686a10ec20dcc16e80a083b722345ac4113807a00642ce811281f70b5c10b9291148a51fc01680fb04e23432089c1c1187101660ae919f13c5006601e80ef0b3a252c01e873902ae00640ac8d4b279229e41b982db05b207ec02c409b8a6e2d9202cc99312ad00f6077805915a2026c103872d00b200f42d087b517aa4dec0898c28807b026c2c48059161a2c4c298853d161e2c2415f943d161610545838d51007a22c2089c53126d2307204dc1ff00b303bc02c809b15be03ac29885a115c1026e077805900f62b7c572811315b20e1407585310a7a2b8404d8add030312fc413411380b203bc572807b0382292426580eb040e1ee456b87990746078a04dc41b057e2eea02cc39103b6016439685a1078a1ed40f487a301361a54139405983b60f8c1c28589072201645bb8d8309563fec5a1815d049222ac0c04059845a21a41c8853f00b21a8c5a5823105ae)) (q (ReplayFast.packedGroup 6 0x2a400c82650cc2117c9e28d5f082e106493a822b1181059607c89cd073a006450080a916162c7c5988b6904c2540c23a827710ca365c9e287b322621adc0f240f9939a03b4071c01915a22b545708385172a038c57382d515ad026e05580cf00b6003407c81650ae607840f3838303a2540c103871910ca026c25c83d316bd07460f383830ae607445844207870615cc38c84b903a607740ef927515e5079e2b98019165e2c0c25c88e483c315cc2428b1d0706074625c871882cb28041ce8b0b163e11d4a8188651ffe53cc949873d0d6e502c25888f31b2d03e606780ed00b603e407fc2b515b62b4456984b901fe544a07cc0ed15b9033e055805b001a006406780a902621b344e6912b1c6e0b4419b8015004a0b744ef8373126e19949fe83d1238e1d843c983ae819f02ac00680c70d9a12c471b862f11e6020c80c911680b702ac00680cf040e46042c4819d073a15f400c824904ca059463b8b7d161e2cd44b9825b12fa33ec1a88261168a031426a88650b92067c48d80a100b603e436086bf059e079c45f880882cb006416d8589033a0e14130950310ca219c8018fff03a2216c4198ffb035a4a4ca799365026e1bfc0f0816501e61b0435f88b3167509961328484849302ac5f0800c840f033c055800d02bf15f4076801915aa2b44569838304c2540c43288671ffe20cc8c094f303c22b843a181dd03be2b9c93a8ace819f02ac067800c813714e404d40cf819e50c406386cd13061584258820711e502ae055832102be02ac5ab80ab160e0c8416c80ab001a00645968b1b0afa1af42759379167a057407a847704910f3e71b818720c90c8616c80ab001a2d5c1e78321169d0f3e2c48573097e354481c88b120060f4ca00851516a50c864da824996a614e429b8b5904922d32170c9cf02f10b660c680ab801a0b6405582e1164e2c4ca81886520063fec7ff83d329e614545bd42e181560b64170800c863f15fc28142e18b1200641708b0316020c2e1c18944860b251458f42e1937221941c2858905c225141e98b2285c326e443290031ff63ffc170421b87a62192055c30504360b642c4800d00322c4c59c8b6d090e15cc2d184b916c627345bd853917060e141cd858926d22d2405593f715fa21941a78fff05c2172214ac29519ba150c66242958a720a5210dc2d9001a0c142c4801906162c2c581821b1aa10c2e2c489b910ca21b48018fff10c63fec6a882e107a62da2182c00d060a26d458785390a6e2c541248b08860b033c16c800d137221948018fff25261adc8af8e37096215941038bff0c310b8628a94f285b303b416c8ae501da2b443628ad285b303b457282d901da0ad400c8ad506162b7216cc00d073a03b400c8ad507060f044328fff019e161c3d886b7136a38dc2588ae1040e14dc56d42cd8ae62db215ac57315b909965918b951651098e16c8b0e84370e0c1824207a83e10642e641e587a20f320c6c0ed15b1057e4498b1a801b00340768b510a6214f42148ad8816f400c7ff808d94365002006c3e302be0034586853d0a620ad40ff400d801a2f2c04680b716ce06345b884870b12168c25c8cdf16b9063600c88790a6e2d74054866108be357c93a8af7069e521a044c343011102de0468385073616240ce80b72a06098443290031ffe14c429f8ffb035a01945dc87b10f5e03e442d86c10319074e050847d077902de1cd9005011a0e6c00c8ffb02ba02dc4328d3f21862874298853d03a60b8457583cf1651074e0e981e5284a2d920f2c6cd284a3c5c3ab8b3e83a72be44ac8b44816f3fec2c4839b035a02341c286d5022e14c429f8fff00ca06743d887af0c2202dc42d80f906420636167880e816f098c13285c6811b0e6c2c4808d02ba15d2046c019166614f42988b2f284a2cd2006c39b003200345818383011a219497190c3143a0d3c5828b15079e2ba2046cb0d20063ffc298808d0b2e2c3a006c39b031a00342b78571016e2194a818a1d1642180439f40b792da0e141cd8589033a400c7ff8ffb035a019405b8b212a060984079886710b620cc16782cd03c2079c0f287b10fb21b0435f85ba816f3ffc1cd85890c022ddc5ca87b114662dc2006c18d0736003405b88652a0634fc8618a1d16422bdc5a1831f16ed02de1cd858920063ffc7fd87af011a14542cb8b70801b162424385a3031a11c436a839b022e14c429f853d09a2225446d88f1016e2194a8190c3001a206448887b10f5e18448c2400d873616247fd800d035902de2c484870a7a11c436a81170b46134444a88070a6206341c2839b20063fec0d68065016e098407cc19d0642216c166816e816f019423886d5022e134444a87f3070a003407c80b7064106361cd8019166651d48018fff0a6202342cb8b3482bf0f8c0af8bcb031a0e0c0e98b0b1fb22c4a0e9c48703a62dd44ea853119be2dea0e9cbcb0b12168c4dc8d5110ca07e438d900313d650920c6c01916722cc45418b02801b019426888950fe6201c006415f82be2c34298853d161e4244584415f87c60e6c2c4815f137221948018fff1ff653cc3d8815d0a2a1cf435b8f1716e1057e1f1820707060e6c2c4853102be0f0443290031ffe3fec0ae94f30f621cf435b8f1716f6074c591415f8a7a14c41cd85890542033c10d89b910ca400c7ff8ffb02ba53cc3d8873d0d6e) (q (ReplayFast.packedGroup 6 0x1c1496480aa81f30214006802101e603b4568858917c603e42d188b107a6044c58740f98ae62c2a079c085001a00845f18b15230202ae29c8b0e810b02ac042800d00421ef43bb408581e602ac042802101f22e0c96480fa81f300840068085015603cc06780f9071a03fc9b392c9029214e4157938516450526265858910362df42d18137816e22c207fc021010a02ac07980cf01f203842c48a6304fa296415e84bf137e247c52e84d71ac2055439040f9819e03cc01080ab010a0fb421b836123820314343869b01f22e0c07dc53916f503e61d4857f0b1203e42658801206a039c35b8e372256075427f40f98a9a298a07acb29123e2c8a060cab123020a52055c0ab019e00340608a570f7a15440708b5b0192375a060c0ab018200340108019071a1ef42bf87a5253a1c8c2e2864d1ad6189c37b40c181e602ac06780191d5e00341c687bd0aa20064a3e854301c22bfc0b08be68157003405580cf010a008400c80c1165e2d8c52b838717c62d949b38b1d075a4aac28e8b3e8183003405580cf010a008407980c1070e150c5c1838d14c64d9c59483ad270a4aac5a5940d26d222c415786fd23022dba060c0191d5d02ae0068021003202ac5978af316c62f8c1c6857f0ce22d9493e929e8157008400c80c101e619c41018543170602ac57f40c1801a008400c8be31d5d02ae31e9036810b008404280ab001a00641c687bd0afe1e9494e87230b8a192c07a8195015a18bc060825c81eb033c006802101da02ac2a894bf01c21ef407d857f071a006493e8dbf03be2b3a079c00d17c60082055c0ed15ca03b40068021019e292400c8ad517c62b9c042842509ca161c079853915c203d4485890f10661ffc3ef80ab23022b7207ac587218a483c5698ad7030606e2079c02101da033c52484cb00322b541018bd3159d021600680ed00422b6c5f1854315cd008604280211619021629f8021162a008404280cf01e600342a8838d11da29342b88b0b08222c02079c0f3004207fa079c00d038200842b880850f720e345268b1313164e14580408581da2b44010c0f3004200340768adf010a03d42a88bcb0f7a0e345bb8b6707521304687874510462d0a07ac0ed019e00840798adf010a03d42b7899517961cfc9b3853916422dc42328597208e21a484881a9122e0fc49db40f596ea132ca89903916ee22c43a18b71104221a2079c021001a03b41c6808501e615444768adf17962d9c208893481e70214006802101da2b7c3dc838d16ea4d9c9c28934810b00840678a5a8043003401080f30ae2021407a853f01f215443de838d16de10449c28b2881f300342b888df0e7a00341c688ed0aa226ec58f84c1207103d629f8085019e03cc010853114ba298c00688df190a1c043a985c5181a156c9634085819e03cc01080f50a7e03b40068551297a03843de808501f22f0a042c531001a1ef42a880e101da52f41c688df190a19844768ddf0e0237a407f88410ea61714606855b0ab202140ca8dc504762b3a07fc0ed0a2e2e8207dc0e10032299ca5e8ba701f313046f340218042449429f80f90ae203ec26585890b46008445880f31042084a07dc0ed00424c0a07cc0cf00420ff207ac0cf01da2922010c0f30ae2033c00680f901f603fc09b80f5029213040af802103ee302a0afc53116f505263f28b26826f003426585710f7204dc81d873d207104de2c485710996168c45887b9071a0064a3e8821026d00863dc838d00421d54849869b0c9e342209bc4cb0a622f4c57c40ff80322ce407d80cf01e6003407c87b9071a15c44c59385090903ee06780f301f203b4572800d0f720e342b880ed270a261c56940f994c2003400c80ed149229442988a5d0f720e3407a80f9015a40ec333904308ba1d5c6af905904b103e6a1f947d293229cc2758a7081eb00343dc8d0681e721a400680ed019e03cc29e8571071a154449780f515b62c74a5287e481eb033c52b40f38a7a15c41c687b914ae2b6c5b1938513162c72067c1c1001902ae26080c90d1e254c055812702461a3402e8b9c815712fc0a48d5080cb02dc8f7403d92ea26e2006c00d01da413a006c0ab007a033c5a7857301da2b642c4800d01ce0ea453492f300ca12e440c8b51169a24442988d8516a5038e0c1902a819f02ac006812b12f902ae076803d15b22c1c0068b5701ce4bcc40b883f020a3c9458d405b82ea03d201ec0ed0b3a072402d803c81371f8c4b7403d807a03b456e801915aa003404d8ae701d604145ca80ff139a2b8204dc0ed007a026c56e800d020a03fc05493c5082a2b8407180fa813703b45688385007a2b7415a818115c900f6076904f007a016e2c4800d01ce0e6c0d6900310ca00642aa8976807b003401e858701da2b44073810515a6057c1308adf1e6614c429e86b715c24f8456d403d8b0e03b40068ad1007a0414569400d81da16740e4805b01560034032c18d00ca2d6429c8b53139a0be2032c065053a2d4a032d36905aa2cf202dc0cf00b602ac006809b01f205944e68587073a00640e881e100ca098c58140658ae606741c282612a061c6443281d320063ffc0e68ffb035a019407994f32526216c30885150d7e04dc37f88b3166907864e681d101520064330845f278a357c20b841924ea08ac0f0867515d10786a8188651ffe53cc39e878683a3) (ReplayFast.packedGroup 6 0x34007858900461a2c3548f652182545403d80f120821d0c29b80c11c8e0e0c59d40c182c24704651407b8d163d94860951506f5003e011859d001e00a62a881c8801f008c2ce800d0d1601ec060800f0a7200a459440c182ca27e40fc407b80460034345859d0e22091c014c7b501560722011c02900462b92014c0eb00520304011800d05560542014c02300522b4c03d8986818300a40118ad3056a261a04dc383145100a652480238b1200a400c838f001e008c1d2809b018240cc4fc8819122214c429b9369248203d40a48b8318623efc16b8c8281eb00641c78c8b03f625ec66940c194c2026e014800f26ce008c00c838f01364da429c8a5312f6298a04dc0230a62296a014c0c1164e03ac01480c1013614e400682ab165100a607d80c10136256c00684cb075212142c4892b0a162c6c01480f48183026c07d9033103224449b380c1132a04de006868b055620c2060c0fb206603c482093671026026c3f281370b120674006868b0a1a210c23086b30556480c0604137a6ce00340a4868a81f7293c075809b14c209f429889410a72131400684710d66296c15583968137026c07d8b1f02ca2c8c09b86fc81f705948198819122203c44fc858926ce4104668873d0e961d0c2988537001a322c66981fb197e0e4c04c872b0afe36e4897409b949e062c0b28a5d031a026c0c08be301f604e42988abc8137162404d8a9b06162afa04dc00d0726059452e857302724da454e83830a621c645628ab1016e425439588650d3a026c55286af0e924c9453e418d959a04e4560418b82ca15320c0caad155204e4547416182c22aba0afc2cd02bd05d60b280e90a62168c55584c11949059600f800c82c332ac4fc8bb482bf161429c87050b4504b6135838b208a26dc64b40fb96da298459389f915c903ae345800c81af188c19e40d58b02166c405889081573eec38e89d70d52407c1ba80ab12f24dca069c7910f1e35ac93f927b21ce24cc0cd40cd80b22612065c7490f1d031e096806881530db44d7408984ca2c6a01cc1c1019600e40448b588073003401c80c701521b34082905d076224dc33282fa8153031c01c80a9001a032c07580891652035459d80cd15fe199412f845d082a08b2066c09b10ca208405b8b7c818f003401c80cb01ae057c06680fb04d61b340638105256612c41b983b1010623cc49b8c53079a034c1e881d914762d94950853d029e2dda0afcbcb2182206a07dc0eb001a00e4065808901ae2d945b78b29097252a4a8f871901ce1adc1c184b10c2e2cec137913081d7032c0dd808915cd032e0e08769019614e40b08b528197032c0758039001a14e407d9123004623ac49b40fb966a273429f8b3281d703ac1cd8589019600e43b4800d07060d4450e921f0b922194073815d1ffe509418e822d0d6e0a0c17d912b0d6103ae0658769037614e457089cd01d5035e355880501ad032e00680390376057c06580fb054209ac36680c7020a4acc25883b111e624dc1188c5307ae28fa07dc1bb02be032c3b4853900463aba065c39b0ed2287407d80cb10c9057e2a18ada81f714e453b40cb87a621a204dc38324c5022601c8d03001900e60e0803903762b645ab800d01122c6c09c80cb169d02260068393075216241358915169e15cc25f8d512072422453488b10e7a1adc073900320da42b40af9401167a0dcc5a9815d0e8a10843e48b59083e03ea032cdb9060d00e604481bb15ca00e400680650ae6032c5b64065801a0e6c2c483830e32032c5b684b916c601946c58b7a80cb0e0c1cd8064811300e404d81650706003404485730b12032c1824089801a09ac48a8bcb0ae616241c188fd16820224861821b195d05960068589070605940658fd906090596006838304d6245447e8fd902c903ee85f80fb040105962c4838316820224861886f16d221942d188210e35026e04d800d0376032c15a409b8072026c1c18165097e161c49f81bb15a5059600680cb03762b7204dc00d037609ac48a8add0b0e354445d88fd013500e60b28175167200e40119369169228140a4c53116e900e6006814900722d249b48b7b10e60bdc4c08b7516924da45bd853d19be2d8a0bac16502ea060409c8484830305941cd858902ea35444588573097e52a40738181200600342188b2b23662cd42c481ab02ba50941e98b2f0a7a2cca0c0c00d0ae612fca5480e7086216246a888b1072616740a481810f8e427c43c80cd0316358c0f981531b5a0c0a0c5c5891aa222c47ff9003097e15cc81c8619127626120c0c00d2952039c218826b1ffe400c396821d2a3e40e485686190d6e1cf41b98a9f1dfa03349e88bc502a6548498d8225182505d600680cb166205d40119369168228140c54175801a00e45a0936916d2314c57a85831a4105960dd8ae515aa0594007800d019604e456e4165801a09ac48a803915ba0ad456b84bf156637ec3a2874b0d6e04145738ae1058208743b1416185f227344a3415f91623ffc47e81e88293034c2a74113871a24ba07fc1a3171903ee3a789a481f3121461a402385ca008a007c2e5001d03360668c0481e7012c227901309ea01dc2ec85ff0b661012067c1a11e8d02ae1c98c74810b0e4c2a340218b2e09ca006c085001a008407980ed17c6033c56880f901561ef43bb8875150a131c61240ab9562))))) (q (q (q (ReplayFast.packedGroup 6 0x11942c98903030e12ca083c579020e4092141c5791bdd024e3bd822c807700ec1ed837d06e2024c34392fa80fb068c2b28569034a00b451d807d0a4d08663a2821884fb0e2c9ca427783aa09cc09c835103a109ce01a81b8812f025c3f5889704b509be229804b080d010e3bd825e801b09fc0214005801a0012134c00d085d099e006894e84cb0034756413b801a04ea131c00d17d5097e00688f884b700342674249801a1512123c00d0a9108b6006854a8457003461e4225801a2d1a10ec00d1911086e0068c8e8433003466b4213801a2de2103c00d15c508060068bb083ff00345d441fd801a2f3a0fdc00d194d07e60068c1a83ef003463541f5801a318a0f4c00d1859079e0068be483cb00345ed41e1801a2fe20edc00d162107560068b5483a700345b941d1801a2e020dcc00d14bd06be0068afa835b003460441ab801a13320cac00d18a105e60068c4682c7003462e408f801a2dfa02cc00d168e1edc5a5800d168e1efc59e805902c6065456b8a53001a2d1c2c7839d0b2215ec2d4819d0f762cfc5a484c90c72222435b808f01ce417c259841f083a15ac0bc85411685023e0068b470f762d2426483b9200e347c7e394a3070a0e0c04780c502e62c145078b2a833b163c6c54163801a06fc5a34059801a2d1c02c81bf15ad01660068b45032a294c5a383a9038a2cf40ce8b4b0ec201641e18a2d20822cac48980e701e20e443f1895527ee07c45828aef04d62e3c0f990fd02c60edc7cb419d801a34ec5a34195801a070c5a3418d848208ec765418b9e8a3c141198fb2825302e40949452803b007423683fe83031f3402a876482eb1b1c4fe82c282e315ec3db85a882cb07cc1c79021077639da07ac74901e905860068b2482bf420c5ff91ce82a300345b04149801a2daa09cc00d166d04de00681c3000903ee1f692030f2613fa077c0ef1dd63ecc3b98ff281df1c3c3b68eeb0ef23ed2076cd751e9a047c6e340eb823a381a060c00d1846515463140ab9e9e3d2421f800d1e9e3d24721887109de414204dc7750ef23d3a044c751135501ee2c9856c80cb0e749204035801a00d201cc34702e1008e2128094803f003464940198a6a303a007c83305cd0036007800d0032007c83a8065013600e40118d471222244c43187e30a621bf4690800d0032003c0fe859d09022d9c4578af4804700e4032800d0032003c135801f076a008c0fe859d1692132c2408b410ae6547c35b9314807301940068019001e09ac01c801f0046026c0fe859d04fa298452984810e961f5452c4065801a0064007826b0072007c011809b03fa167459e8b5714aa12041d1874b099607d45a74023871e478a00fc00d0072006400781fd209d003601c801f0046026c006800f0d3214e459d401f80f6008c00f8be300ca2cea00fc023165a294459c84cb00f6003404d801f01821d0459885730dfa2acc458874b016e2cac1338ad480f7008c599800f0046161c2b88a511672132c2d188b11ffe026c0ed800d0b3a4ce456a88cb0391008e01c8023071a003c1d6943b00f6026c29c802301362d2c9b481bd15cd01ee04d8539004600340de800f28f62f641358a6317062b9c2658325119631e440d40238072008c03d800d01360f0c007869902b20e742c380ab14a62d2415590d7125501ee0118a5500f6003404d853103d22d4448882ab10c61bf45a7407b96b2019629c809a804700e407585370a62003c00680230d3201941c1839d01120f0403d933915bd02261c9857f04d21cac84a81af0d3a1d246dc878d18260c1c18c8b6280cb0e4c5a880651699008e1c98539001e2d6443c837b0afe008c40d8b6f01f613045c180892a3d019639590950d5e1a743a4806480470e4c2bf90230182280c39186c7004502ae0ac800f14a62d0c2b880fb1692003434c83c2813311948a740898d6e008a03dc0b710c9008e35484f904d60934952400f8136003c0de800d0a16008c03d8d030111008e011809901de02ac00780c101d902ae03d82e3015503be077807b12b6003c1438b1b01f7161c1ce892a81df01ec59340ab8b0e01ec007828716360e744958b26813700e4075409980f600e4527407b804601ec08b800d0d16003c2c38287013202ac1c18945013621947ff8531123203ba07ac17b067903be09b8b7481570264006800f1232003405580c18b3a0a7a055d0d5130e2d5a04cc117001a007c34583a70b0e003c14380ab0706251404d8b9502b221944368fff10c61ebc37e85370a621cf404c80c116820b545b740c19a06086204cc00d0d1614c4645815f03f632fc1c9857f0e560ecc0bd8bfd225e0262055c117001a1a2c0558b570182430407740c1801e02ac5ab8117001a1a2c1d3858721aa05d429c88b116b23ffc3d78d470e7a2cf41d9946d02f62ff408783d5067a236450b822b0b7a1aa43da8a24815704e45a7407b807200343458539001e161c143807b070625145308039001a340c531407b80722952011c1bd001f00e4011800f15a5008e006868b001e008c03d853921a22b9a03dc00d0d16003c011807b2182054203dc023001e00341d3868b149201ec07a8247001a03043e180aa8183030456a40f58dfa14c45df40c191761f8c2aa8ad880f7003c00681510d15003e007802300f603ac07a80c11eca003207ad0c100190306285808880f7) (ReplayFast.packedGroup 6 0xe2c411801e81f307040dc40d38ed206e406982650daa007a069c1bd009f1da40dc8035040e089409c80f907521c5c16583471a9a41040ea890d01e221340b08327075a147410683872002076a010c7bb1b3d007e0f4808f0042007c06986a9009e1ef45ec8229044a06bc90d816081ab04e41c181d4809f00840d78021011e07a400f803504c6045c06986a9009e0a6434f8dc7102a284c7a88f4908fe0652027c2630d520e4c84c9187009e06dc14b822704da514c875404f84c61aa41c98815009e0a2c88982092922069c2e085bd0f6a056c3af8e431eae3d247aa84f301a9034e01a8117035e034c01480e1028a076c6978ec324020814a4040d383b600d40a2811701c21ef41c6947d035e34bc09c402983ee04840fc401f811e07a4010801f0aa241f200fc6a70aa200d400f87b50eaa248c38e80290d8e2e142a9812e8053098c0d78161044a083c1148f0a803f00d400a855104c6007c3b08f56804307a404780d300524dc401040f9844a1d140e840d58432086a010c1a10d4e160408b89190b360054232897d1bde0084405910122be2b0c0289521234a41649d692e0805307a408b808f0052034e06a81e9011e41f43de8113006a03e43318d0301a503e60f4808f01aa41f407c87bd27fe051608b814481f307a404780d520fa0e343de83cb06ea044c08b86a9053642647ba8f59006a03e470a80f1040207fc1a381fc81f308ac0b1834701f103560f48117011e06f400a80e9006a03540a4822502720d0c5ca81d11a0603840298dc68407403c6a641e9800a06e20a2c053028a07a20fdc5131d1d07d600a81c883cf392c36e8e4c83c308443e741d384ba497c12941b58b8224120c2ce7b1db105f631d83530ef905e67bf86d91f01051e2bd800480f715e4232807a824304e40be8121001e07540d781df070e20d441981471092219c0e984f102f20bc20bec00f03aa06bc0ef8387024220d4419884910ce0bcc0bcc3631a89051e08b800f035e077c238827901c203241018db48243045c00781d5035e077c1c3847104f20384064828106ca0d9c2aa8867108e0bc43b584f103a6080c6d9400f801e00d408b933b04c5003e2388279022e00d4070826301920484676814703ea0e640e48839001d051e08b827908e20384064814703c234bc761920107c1051e1a781ae8243079c07c834f02f1003e09c82610192003c3fe883d02420a9c11c81ae828b06e40648148824b41aca78405580aa1652087c615234501565038055192903962bb8f2c815719341fb40538192076a00ac1bf002900e66368343191900560de81d501ca02ac043810901ce06f40dd801500a609dc9b681b902720e740b081d104ca0e0c1df812510ca21ac01c87ff044a04840628199031227b44be8151097a0522072c1bd03760054029827726da51b4072839501aa04e40b081d1044a0e0c0a340d5837a0752055c0ab02fa066a055c1b5037a0054029936d0156075409c8161044a0a8c0e840ab837a07540de801500a606ec13b8109021e17340a280e726da05f409c816103a2074c67d83830e262194433883b108e27bc17a4053837609ca010c91901a900569b681bd034206fc16c8035030a014c12a8263035e3c2c00a88151da203dc11a84e91ae900560de936d0376014c0c281bf05b200d40d0817d27ea00841708263035e095409d85990a1608740fd8015078a066c055878313ed07ee23681fa843b04ec2ad8fc920121e0c16e41fb88ca530c55c8194802b00540dd936d037a014c0c281bf05b200d41318f49034205f49fa81af04aa16642b684dd05b6530c6e3819508fe03247a88c1303b506560fd81952642087216dc731019f1ab4483405382fa06149b6805302fa00840d093f505c24db417182db08ca16642c0904705ce02640678465079e539a173cc17057a0dac4ae42db82fa0b8c0d093f505c2021416d42e189ae0b8216dc1bf037a0b6401a818505c6054417382f705b6075409c834304490bde16c81bf004204ec9b6817d0f0a1e0c7e49105217e033c4ae83cf06d61ea2173d36d02fa0614029c013014639c40cd805304a50b8e20a80ad0cce11720c2c2d9037e00840be936d0b3206841d988990eae50fc3028d530212043c2508fc9030a305c051819b009a32f40a88fd1099212f45b64021837e05f49b68021076622643ab943f1aa604240878663030a054460b80a3031d00863da8020810b1f342dc84028043008404242dd82a20b6e16d8f9b088a3e7216dc43f08723eaa042c1bf037a0b6416d8663006a098c0be93f503760b743c580850e9e038490085c5282e076a16ed36d037e198c12a817d0f0226b411242db82fa4fd488787910b8a1ca44bc86ee85b306fc0dd81b885ab0b542238445085a365216ac369089610d47ed42d18a22144c75f42379e4e08dc0c542cf8af62eba166cf9f1f5a11ec6ee42c1a39e272c15ed2530806404c69542b58386298214ec39d254d06160c2935100590a567c5832f1f0d076e14a8ad1037e076a14ac1db052a163c1d482b5162a0a7458282ab86960a7e3a28a34853b0a7c526829d16264d9c58082ab12ea0d6a155c29f149a0a74589936716020ad458a835106aa0aaa14ec29d0f76076a15ac1db0f6e0a72155c69716050a7e0e181da853b3fe40ed4295838a2c1a143c1830d9509ee8e0827a830f)) (q (ReplayFast.packedGroup 6 0x3bc07a8a6f15322abc90e83bd0d7a2a2447a8a60825b27640dc412b8c06015c3288ec91942057c003800923c2025c3178083231e46e405c812b005a04b487c41419e12495424c852908ce45da04bc471084a08c431784230af21234254809681db00248f08471000e015c764815f084a328411886030c5e108c32880ed028212a40fe807b091a025e379808f0dae025c10740ed80ae3b240049059012a0cac87391e1000e020c32881dd005a02e405f8cf901da357c1c482ff0f1a03bc0a791bb0d0e49b45448a99077a2aba0e4c51b0a4224b20a7c57903a103b605c828d237615e407e81b88013015c76480ed03fe015c76486030c5e108c0cd80571d9203b400380830ca206c4004918f09ae13d426d8191066a1e340a5c0ef14c5002602b80830012041482c40ed800e15dc0dc810500ae001c2bb81b901064164004c05b156d001e02b8ec90c0618bc2118117000e0464004840901da053c0a58901231d053e076808300ae002430184091d9218bc2118117000e04640a7905900b6263426c84f7025e12a40cd9313052233e20a7cec9057610ec0a5819b029e245a0a5c1b1231e15dc08581c881db0024301805708123b243178423000e04646af803521c603b415d94d502ae10ec28140ed940a416204ac2b706624162004c0571d9202546af803500f6015c76486030c5e108c914860300ae3b243178423000e0464041802d0212180c02b8ec90c5e108c0af80070232020c01680bf012a357c01a90e30b2616a417283ed08e232840768117084a08c4328814b0326126c17e86f1056e4164187948d26be12a407782af06ae214c42b8855112e1fbc46982011ba60024107cd7b1afa1b6c6c042018356191475b85151fcd052e2b3819b0a36064446e8a3c812b015c76486030c5e108c0038651012a1acc7844095823212a447a84a700f624b404782050dae374c08f8d7c800f045c02b8ec90c5e020c3018007017200b404a848f25ee463c096c4e1095234e204ac11721b5001e04a8007022e015c764815f0c0618bc211812d07da066ca6180bd09f504b602b8ec923c2123c301862f0846001c096814b03360c04a90414b80ae3b24301862f0846001c0a5409580ae3b24301862f084619441008007025a164c04a84a5040b1b5c36d86dd1f1108067078d7d023a3dca0a5d1e10916123c08b80830416398c147828b0c5e020c0cd8825078a48dc11790b8825b271455d882e81d71bcc851808e812b129409640079942015c76486030c5e108c0af80eb084a08c432880071af635f43bd80950812139411688a311aa191436a86db0dba36046bf867905261ad204ac471092208046bf40079942015c76486030c5e108c0af80eb084a08c432880071ee638343bd805d032639248cb87ed0fde41e446a8093048e191427284f10a1647844178f79091e122c36b84a511b9001e65080571d92180c317842302be03ac21282310ca2047470781930ef637b4019820508121394116889f114a228c40187f111aa025432280070dba052c6758e10840b11c42488e1104031b7432288d1112e06aa075cf4d01d635d20ffc4f7231d07f60a0918e83f31c8c8fd41f784a645bc19e418f831e117c03941e580e619c40c741e1897601ca0d9cf4f03663d320ebc3cf132638da0e0c47d26d506de23c8b6c83671b6c7a941ad800a09ca0a3c1470af609ca0d3c1b3287d068642e8a5c81131c7c044419588ba0b54039417b827207545ca81d082c70b346ec84791bb505461ef807281eb0f1c1e4837e819716443dd8d228183163c1d490031ffe50043d78a2d02ba1cf44cd80e880531a3c910401f8ab63812007c6d5001e27a400f400f80521a5435087b50196003c2bd80290f6a19242e28e050b61003ea3d80050392230c01486a9000a1a9c34a86a1076605ec07a8bfd0b8a087c941800e805305443da86f4801f03840dc81451b6600a40608dc7069e079400781ac82a31ed436a89e9000a007c46181630cc2198c373926b28f60544681819482a3058c36a89e9003e1ed4491939702a21e041b6836b067106560dc920120d603840a280291b9237346e88db308f203046e3834f0359058e3da8791221e058a0b6c47f08fa39820b1c72912f105463948a4680e705440398d3b16c901ce0a881c314ae07145a6816316c601cc0df8adb26ce2c740b689130fc60d6c0f8834b15e622ac59f416d82c62d8c0a881bf15b6070c52b9367163a163c0e28b4d00e628b49328b5f0e7a1d146d28b3e82c7229c0a8407382a207145a681bf15b62cbc7fa886520063ffc1a883830b1e2e5414e816d28024a4c0398b5e829310144d88402825b1bcc0474121a02617fc0eb905508ce1012089c38d1045042e089810b032a06f40e08121075a081c1358163046208941c593690b1e04e480082af068a0b2c54f90530b2e0e7a088c38b289223142f881e08217065413581bd03820eac0dc838b040e400411181490222181c3b8810a8223088c13583ab071609f409680d10221052608981bd038206540908163040e1ee40dc808f04d60eac800822304620e2c63c86070ee2304c4f390e50d6e05240e884c31299058e0d78163032b044c0e081b9037a1ef4047816126ce081a0b1c26b02c6343494882170892245a0b1c1130382013e0de804f0f720742090c1c104e5044e07c813b0daa) (q (ReplayFast.packedGroup 6 0x9de13b8ed5025a3b5a13bced71a2e025c0878ed3096a3b62117c22f04cb2fbc76c42619dae06140d5422f829e08bc2288ed504ab144c0cb8e74845f44b412a850b1da21de411742559db22fbc76c8d6f1da209741228afe848f066471541e383c6052a117c6471dbd078e12a81e3046208bc2058087032a09940f1823104aa091c76f8df3038a070c01080e8848f018c768877904b508d6306877504c1078e76881e31dbe08d413d8e750a261de4102889d216209da0f1c2471da608d413d8e750a26099412a80630816021c68b85ff0e02065427e861f0f023b440e1873b037e3b5c46381e307223b049768311291a04746fa427b832608d60318e2b0066008c3f6907904f63b7c278823484f70954043840b032a018c0f1c7e7216209ec0f1427d840a09ee285864684ef018c0c98e750a26078a139c01f105109be46a87ef093a09b60c98e2a84cb09541238ed300c6021c1328ed084c71dec13142659dc6102c0ca85f50f06078c4429079040a082c3bc84e5045a3b7a131c60d04c308146f581f884b7081444e90b103c508b6380822c84ab3b844a88266849313b4783903f03f9091e205808707ba115a11ac1fd0ef23b42117c5131cea41a488e422d835a1cea115c6130c363b743fb8ec081830304432410da6920432084c16b02121b92024c701009108a60d281a313d9071e0e3810914fd089e0258148844736bc2898dca843f3d7c0958f68843b04f47ad421b884a18fa10cc4250c81083e212825a841710941244205884a091a100c42507d107fe21283e483fb109411641f9884a104a0f4c4250819078e212840e83b3109432241ab884a06aa039c44100e5071e31e80728377110c0394191887e01ca0bcc4bd00e505b62a0807282d71324039415f888e01ca0a7c53b00e5052e21a8072827b10cc039412d885a01ca095c42700e504562258072821f111403941098c7201ca004c2d1001104161c882c08127112c04940fd8afe07e2033c067021d03ae2fa826e81bf051ca9040c58e2a06b205ece6902da36aa050ce0b1be1025e21c80728117165c7fb841f05a607b408a40898a26144474e40578c3e218200bce930a2a3dba004ceb30a2a3f8a003c0570c06020c3178ec90846002400b9059000e04c404b84090112016c0ec4089802e41646af82d70c06015c04b840901120024764862f0846001c0988ca10106194402d81e3038600b419890e704ea0dfc045887b01de074204bc0571d920024301862f0846001c09880830ca2172c2488097245212948a9408980ae3b240af80090c0618bc21180070262005c82c80830ca204bc04480a10b96123c270856d094a124404b40a180ae180c20480a11abe2044a6840a18c06015c20484d9051629ec14789ab19f221fc6b340898c5e180c09780571d92002421180070262005c82c80830ca2159c2ae8563091602f4204802d0112127c05086f301ea023c2d481c71279028630180570812271406290e719e9001e00b90590012001c02b8ec902be18bc04186510c0606e42c980a12146102406184b30ace19ec09782df08da00b406290e70666095c146820a818b0b7c3018057081226aca68887f041605ac198828c81871bcc07a8a608143005c06f8c150c5e180c06f812f0186001c0dc859300ae438c76485a9002e002465080830ca207743e286e90f82127c8dc807b1122267406284e101de398c54c8aaf01422a2206fc0c3000e06e42c9860300ae438c764815f001218bc21185cf0cf24b34914827a8187001c0dc85930c06015c8718ec902be005c82c8009194218bc04186510812037c340867f259a415426d802d018603ac53d80e081d74c940a540df825e13648d040178012001c02b8ec91942180c3178423042e03ac07e840901be005c0dc90e30b26271a00bc60300ae10240dd8131138a0a4c0f18157144e005a06fc60300ae3b240af8007001203ac07e8ca10c5e108c06f8131138a0a4c20a8ec90c5e108c09881bb0812085c00b8aba81bf180c02b8ec902be001c00480eb01fa19440dc8593020a0a4c06f41058012506c00381b90b26180c02b90e31d92057c00480eb01fa102431784230106194401684db0ada19ec097935f14ba04141b592371386173428189a706f5041682e82c31abe0dbc4e140fd9d9218bc2118083092204c425181b9005a164c49684e10626428a075c60300ae1944764800701d618bc21180fd0212438c2c98105033604ac24f83c482573b2431784230336164c24f84fa820b180c02b86511d92057c6508007042e03ac08490e3037e020c0824109800e07a207ec60300ae3b2431784231942057c00386510012085c07582b90566020c89086f1033604240dd8131082a005c24780fc82133b2404181b921c606fc082c41501fb129424f9375032103b6270899281d71bcc07a80bf856a023a04bc0f501d5002604b860300ae3b2400382bb017e0ac400491e122ce18bc076812e81eb1b5c102817881db245c08284e100f606e205fc0970012478402b8ec90c0618bc211848d231e48a448b409780ae3b240af84150012180c02b86511d9232840af800723c203b404b862f0846020c8c780bf01fa04f401640bf80ae3b2430186511942057c003800923c2025c8c784a7095204ac34380e7010607740dc85a9025a009405f81090e0e138c381870b0f1a) (ReplayFast.packedGroup 6 0xb340e0816281030e140ed4061810241ac03040818aee07d2030c0611fa6057c6c84061812e01cc6cd404f9d2e043c74a40358dd619c2007c005009e06e401a80d503aa02041038015042605ec2c58061001e023c4a2933902c102068d4804f81f2045c0408091001e045c09d804f010306f41038005010606e4047811126ce0202088c1bd010600140dc813b0f720744047863b035a04e41a98231040e4d9c0b08f4f0222076c9008112810302040b04159aa0a4be20a5c65504d61acc1c980ff110504ce0a5812b1aed04c610f81910439047e74f85131ee104762fd831f027d044e0ef801a8047235c01140ed8b22400c28492f281b70afc28a85111d61034e0388194818f245c03d80ed1445025624886ed031d024e022935c8123034c0e840838f7a044a040c1af2556081a034c593220223dc864406784e209ac06d40638e121d72030c13902b2089202fc82d11490136026815f012e35da026cd7b00e63d72019cd8702be3df2018c67700ce18541529182803700ac6b780c700363b440158d6f00c23b040318ed50c5e017c73a80030ed21de43b98edf1e7e3b8200dc003225a00ac6b78069003600c476c861f000608bc3b4802b1ade345c2268ed3006e2e240118edf0fda17cc3809079025e082c272822d0e7615ec1c886470622148c010915103ee1a0c8a4401b80623b6430f8003005635bc1188ed10ef208e476f8ee31d8217cc3808df30dda04bc00d82d3226100c65f78002803700ac0348d6e800700ac6b7801b1cea3b44019825d00060c3c18b8ec1153e01a2001c02b1ade3b440198ed9048a045400d8e7500be000c011801b1cea00cc76c8ed10fce404464f8ec1005635bc08a87ed20f208142898ed504ba44c454f809309ca09143f788d503b2013476b818f0dba061476d84a90d9e17ec41781310e92046453f4003805635bc76880331db2091408a801b1cea017c0018031006e36cc769807f1dae020404984e5105e3b6c36e81d9119a234c46a880710aa1fbc0b4835906ae4bb41c1811d2765020602f811500fe143c122889d114a201c3f8885902d24bb41ac8357023a2fd203fd175040901360158d6f1da200cc76c8245022a006c73a805f1dc2313418d8205113a229440387f102de000c01140339da200ac6b7801b1cea017c0198ee1189a099c18d8ed503920814226889d114a3b4c76b9011100e1fc401b8c2f148605bc0488ec11c5604cc08f811d010636cc6fa804d068100ce768802b1ade01fc11882391d8200cc0a580731daa3b4c67e9142806700ac6b78ed100fe08e476082310c3e006c68b84d30066113454f91311da63b5c199803704923b7c2f987011be627f40ba919d09ca0954238847b1b6622e40cd407f839200ac6b7801b1cea017c0f18ed5089a3b4c01b824900463b7c3f6907904f900ce0158d6f003639d402f8ed50a26096a00dc02b1ade01a40158d6f00fe3b4c0398ed7006e02546d9847b023e006c10780908037006c118802b1ade01746fa80331db218840308ec125ea345c04092e9056233e41c0807f1da63b5c04a8db3023e11ec56581b1037241cc0dc8a6b0306071452e93b31551025600d8231005635bc03f8ed300e600cc76c8ed7010200dc127822b03fa227c44e904d11b63c1c10081ff1dbe16b42d585e51db6025408b811d098637d40d88f7509520a843618edc812b1884040802b1ade00dc0398d17012201740308df51d82025497a92e906560ac43cf837e849f00ac6b7807f1da6093c039401b805635bc03f8ed300e6006c127c7ed20f208ac0fe401b805635bc03f8ed300e6020476b824f1b6600dc9768117023a37d40d884a900363dd476e8e2b054213bc0fe889f113a413446d8f0103fe16b42d584c30d85093e039847b023e4bb4107c7eb112e083a03fc0331db200ac6b7807f039300ac6b780c782be3b5a03fc44d00d3078c76a4033805635bc85d806911aa00cc063406980fe093c0158d6f022a01a41f686311a2e190c0ec85df0bba3b7c76d845d039212242468ed711ba12940c2424f805618c4307860b1d823b8412e9068806700ac6b7803304d9031e44d87ef00d211c40158d6f022a18c4011805d1bea031c0318ed4818f12a41304069805618c4034818e80ff18c4015818e80d300ac318806900fe3b0433a824f018d01fe0158d6f022a01a42ff86311da2097412290691dc2182c03f8643049f177476d87931dc501fe0158d6f048a045476b88d311aa41e43f7809325da139408f840900a236ca034c02b1ade04543188edf0bbe01a476a80811da2097412280c71d8201fc19a82478f1a2bfa063c02b1ade0454307826f0c8501a601581e31add00ae13b8069089e3b542298ed90c1a00ac768877b018d07a636e826880d301a413b81e908a209920f4c0691daa09dc22a81e90c26186c76e8ec1049e3b443bc8edf23ea3b8a115c4ef04d907a676a81e9110a41e4769802b04ee091c277820a80d33b4c015827704f63b5403480c783d2031c44241e9805607a413b406984ee3b4c13d84551daa186c760824f032e08aca12806884f709dc2288ed9033238ac0218ed0818f41e4102402b8a16031c015425583fa40fc0ff422f8ed208ba015ced10a1601a476b827704aa3b54228844f09523b647698edd030a1dec2f086090056086c6d988d10172225c0d5847128a5)))) (q (q (ReplayFast.packedGroup 6 0x10740f78027132619cc2958133021904260af81a5204d022e0848227004206c409b81c1011608aca62819d008e063c7f28e6b196104261138021026e0704115810914c2296404594c503c206747f2818f1cd62b1a0cec1771d0a0012045c1c1045600840d78137037e1054045822f236a273c29385250be21ad40cb818107264edc0c691e1105e0672084c1c1045600840d78137037e06040c6879b0212023c20a808b045e46d44e785270a4a17c435a819700ae4edc8ac91e1033b34f469290fe821306fc0c0818d02120e6c1138021046e17c40ce8177000a167c2b39244846f07041158227045e3f94a62818f1cd62dda117c415011608b65eb8197032905de0df800502c605da10fc46502be04dc0df89cf007615b2045c4dd0ace07041158227004206fc20a939f236a08b40cb808b015a087c082422d882a4d7c2e986e0845706e426b81d903d6482a0e0c1bf0f2606040c64109838206bc09b8a49073a089c01081af0d0e06fc0c0818d0f26042457284c315ce43b437288e90fc633ec0f893f706b62b5456781db069642ac16b8058821300840d78ae5073a089c0d7868715ba2b9c359808127ca21944358fff0fbe04249f086b70f5a1dbc36f4227837e05c2076cfff25261adc076422583be219210fc5f107b104ae095812d012e3d6a095cf6702563d72042ccb117ee32b41a6801318f5003e042800e80c3018400740c18182003a08bc117001d035606a800e843b0b3c0074213844e003a107cfd7001d081e139800e80d301a400740ed81da003a086c10d001d031e063800e83ff229c00740cb8196003a00fc01f001d05260a4800e80430084007405580aa003a0fbd0c9001d01ee03d800e820f041c0074187830e003a0b8c171001d07d63e9800e83df288c00741ed9206003a0f2d0b3001d078e709800e83bf386400741d9992a003a0eaccc3001d0746851800e8393348c00741c5a092003a0e1d0e3001d070645b800e837f164400741bd8b26003a0dcc577001d06c60e2800e835f06fc00741a78f6e003a0c6c5a9001d062e2d3800e8313169400741818af6003a0afc579001d0516655816d194904ee3a1810a816b003c2bc86ad016904ce0cb942a824b41ec3214105882a1152023c08f008e2962072d17f001d035e839800e800b19c4002866880e701cc0998f5a81a7006c06990ea80e704cc0398d7881a708cc11f8d70818708cc78640ab832e345411e408b8bf604fa044d0a908320c52042c3a90b1e428c70c86b70ff640d47c2812680c3137c414405b8026060c375902a809b195c37686eb03da2742009c00f1a76004a023c1e1011e2982009c05b0026012c08880e5001e060c3dd80d6806b02240c6818a8027016c00781c5026e165c0c18013209216a460b80608027016c0c180130109005608c80c28027003c0c180150b4e016c0098047026e00d406b803b013204940264015826e00540c1856709ba02ac01a80d70dda4e4c88b808b083a04bc2fa804c8157016c0c18085982e063a02dc00f0306016c00f8085244e107c3ab93931a1600d40694085801e016c00f80470306057c16b80850156338c3ab9137015204ec1608199031e1e141f340ab801e007c0c180d7020a0e440cc813a810b057c0c18085001e016c26f802d003e13742ad8047216602ac0828199028a04ec80980a90a3204c2082c2d7008e060c0ca818f0a3202a41604085801e057c47f82d700b6137c016801f008e04dc2cb8183015e069c0cd8105010a063c01a82c727261464054408583022ef48e7808501721d3485194311211041608281e482bf003c02d801f026e060c3db87bb01ae0624057811582be04540878d7a82bf35f40af8f728313060c007805b003e1edc3dd80d7008e137c01681af01721d940c441af801e007c3dd87b70ace011c2cb81831a1612cc28c92af067a02a41e78c1523aa1f4a0d6c02b1f06393c0058f548313100c088405b830628dc072805b030b06940bdc1a3005903966cf800e80c301840c7405b801e165c0c18529105228dc02385a701324544201846d005a06240cc804c808f003c0c1805b09ae28dc023802d034a11b40724047801e15dc0c184d702aa011c0cd40d78ce200140b180d70cd105d62789076815700d437681ed015505a67d380eb1f31058e3388005206104860c7812102c305846ae811519cd05860af810f19d1051e02582bc828b070c0cc925706120dac4f0930682770b5c09d82c111fe060c60392571cee4fc40e189e127b20cf41bb8759025e00848d8814708d64544098413b828e16440c1815709ae140c91a8c0701e636c209cc39b0ae9045e24c8f09092e0a2423389e5105103060608cfa8227264c9cf41118222025c0c88f7282233d740878f5e8217162c1ce900c811308dc7764035806a00142cf40178112005a07cd07b043503562bc91ba811f05ac0bc8b6c800b00140478f7c817f05b45b34005800a023c2fb85f50be217cc1188ed71f5a3f3c0f78fea800b17c42fa8005050617dc0478ed701aa17cc11882cf0386038405f8de503de3782002c08f0be217cc32c865d0f8e00141c68d2b0372042c07081451b9903560478f4c817f09fc0ed408f81aa196432f808f16da05e405f408f8be217d432c80d50506023a06ac00f0cbe07840b581c314b217d42f882828123115c62b81948107) (q (ReplayFast.packedGroup 6 0x3c1403681350ef201fa008c2e900223af401ac77909e231ca008c06d026a0042010c06d004100c60cb8137001e00340268061006227b4058802f17ae15a410780eb0a560f740cc850b006a05a47908e5b1d4a178c344813500da3ba41878011a2b6073401f8010806b065c09b800f001a0134030803113da00bc5eb84dd0ad214ac1078199006a3c7472b85e30d124c2c1998ee70c0a09c48f383091f521dd427882ef18e500d60cb8137001e00340268031011601844f6802f17ae13742b4852b041e0664285860d006a1a24187860500b6362409f85db00de3ebc7548e5d1df601b4640406f8c1a08d40368ea31d4e388436e805280b74c2c13883330a160fbc8ce8e8f1eaa01b411a40358a163a1c78f8f2300da1b7411a8f271b1211c41344031805e00340cb8137001e013410780eb00261a2478e813d1e4100be0cb8137001e0034026820f01d6016c042802f025a04f47d5402f810a016c30d806f039e065c09b800f001a01345eb84dd0ab6083c07580610a56066428589ed03f2022c1038881110a41e4105802f01063a92017c50b0c3601bc0fc888520f2081444388d5041a03ac11a80311b1204fc8f08fb91fca00d42ed802e80631da4037847107de035405c80d11c5200c47dc81e91fc900c6106873b0f2e39dc4e081b31c0e3d4407b80311ea5020e05880eb1cb604d427887cb1f6600fc6c4811701063ba2042c05b0c3601bc0cb8137001e0034026820f01d60664285806b03f222141869079040a1dec042831722b6392a042c04d041e03ac74b406b801a04dc007804d0096066402f405b801a04dc007804d0096066402d805f84264d740f6405b80b600340cb8137001e013410780eb00c2066428589ed0116017c7598eb50ef6183c11d85dd024a081202fc0b1039e2f5c2ad820f01d6142c035831700be399409a915b00fe20243bc87cb1fc200fc6c481171dfe020e0688e2880bf1dec64f805f0409016e09b800f001a01347a5405389e21dd407c820a809b012c03b844f015d00be36e8218804304d488c81f8801b003c09b802100ee014c0578045001a016c6ec80d7005e385c0458083009a3e6a017c1370042003c029800d00b6065c7508013153e3c6c28581af0332395401783231f46350ca5a818b1f4900be03594c11dca073409a8077015e01146ec802f22b6202440687cb105602cc70b937709520a840438fa080b7003409b802100ee003c02980af008a00bc0098a9f298206640cb81af0a16021402d8ec51cf236dc0e7806b026a0c5c0b78809101a1f2c41580b31bf24ddc25482a11dee021e30a821480b704dc0d88199032e003c473805300260084a608a9f001a0214285808700b605b42788aff048208cc7978f310c4245a2043d4c1153e02140618087153e069c638408785d203145f440859c4638bc71d8233062e2bba02dc08500b60d541a48c9080b72fcc1a58c10801b016c0298097026e008403b800f015e01140098a9f29820664473819701ae022c76b800d1c4a38fc05e831704662fc2006c09709de0ba40438dc3001a3cea043c23315ed016e0298097026e008403b800f015e01140cc88e701ae022c04192f11cb1014e20a8020809b046c52c4021804204140cb8061004227b45eb85690ace156c295800f026e06fc30f808b031a1e0c02683d91be6014c0fa821d035202aa029c021032e14ac5eb855b037e06343c1856709ba40bc9cf4021832e2f5c2ad801302620394295861f037e1e0c22c400f80a6027401080a3032e022c0078bd700c23c2401680b903d9003e056802102be06fc04e85d9096a022c02d80a3035e06c409b80872302026486580f309be1464016878d01de02e40a38381012229545da8cb902d6003a048d3e510ca03b4573405b81960082029c08b1366008201cc35710a2207c43e90a51c8900860cc80ad0146052447380130362089c0538053004200e402d814516de05b4643834b01223e6a01cc8e7028a00e47cd8e5909de02fc6674039821200e2010c0ad014e0084047410986a21f42053c227033202b40518149026e29640538021008d029e0cc88e7015a004c0d88137014e3e6c531816d15420d2c5554099837e04240bd8098814f029c02980ad02a2296a048c1911f55014e23880a70116024412880530532514c05d8393052d014e05680a708e205e407080531b990246056847112c2044202dc0550c420084002405580b6509c02a808b0122187c18880de812300840d78137002a022c0df852b0a4a45b40cb801f09ba037c0ce939f0bae044c8fa94cd1a36432c04841138226067202dc055037e064c295861f08b10156439808b037e004c0c188ff17ae081c295855b0ace15a402a819908ae17d44e8805b07b2037c3cb849b058a094c0a982752291015647f818310e606fca138c07233e27b4026866a802b008400a401d8332063a00ac4d7037e460400a81990326055488f820f0c5604cc0bb8121031e01544e7801d0b9904ce0f58015a302135c0ec8e5f002a0fd409991c303c6083c30f8183062104ce26b8015082a08b200ac4d71cbe07648c081bf026e06e4045817704261404116816100a241548c7849f0029022e0df8021044e022c0e080cf09ae50441f581d902ee24b40cc8160821b02049f240cf81161ab4359815f004206bc09b8465043e15a426e80cf03ae) (ReplayFast.packedGroup 6 0x1f40ca82af0bea015c00b40078462006c0af800700463ef40f29142804708c40038023037a057c4d990710be2063404a81710421008e041801a800f08c400380030205007e09b804c800f006c0038086803707b43fb81ee8033115c03940118046190a005c0030c620652001c1970332007c0568137007e0064001804d036200040748e1f002e07fc00d8a61035e029404f8229005e00c4187800b002200aa005c00b03f6331a018c01f015a06c409b800101d2006401f8003009a065c00b81ff003629840d780a5013e08a403780f700232054714801103fe00c2008c60303860e3c09b91e10076095c030846d137e4e840138010805f007c0568137007e0064001804d0362065c000804301d1007e020803f026e06c40ff800101d20084096814f021e3da419f88f3032e26b419e806c8033010409b81ff003e0064052804501ae011a00fc1ff15fa006e09b804d0096010401f801f003608a469a802102d6071a00fc1b90316423414a401b807e01040cb81b1026e000407480170332047c0c480430dba1b6c00d85131d363a6431285fb0cf204bc4e8802f091204fa00dc1991ed63db42fd86790c4a36844e885670912047200cc03f0036000c00c401b807e04dc057807702610066000803f033200647a48f4f1c8601d42f088710eea41fc8268f551eb2233c6d081b3043218247a94019807e115420b81bd013e08a400081990032006c282806b003e2a7c04281710ec1007e00d803f003e41fc123401f837a000400f8ef50b8205c43ae401f8002065c0cc81ff047a495ca21820901ea17042df849f052a062c2b686d3123a138a00dc0012226092c0428701018a1d7200cc07f007e115420b80010122006400d87010ecd006e00d8199009d006600c807f0122006c0de8197026e00fc0cc830f047a007ca29812901c211b405d84b304f2252414b8049290606b404d8038809317e4024401f83320c3c03f8091003600fc22a8417037a00046d48097035a05c48be401980fe024400d803f08aa08a40d88137000203a40cb819903fe2a7c8988333061e0cb40338da9137e27b49238143003e025c0d6877f1b421e4c57f80f50031025e01f809b23ed019e09b80e100ce4e8a048c03f08aa105c04f8197026e021454f913101520ec419d83d506f20b7c01689bf01c2304c14b4085832e021203fc07f0056021e4d98aa301ad021619e89ad15dd01fe0ee815f033206f40c689b30f26013ea41830915d9010601f8199008201fa021cf690a263a5a020c041026e06c4227819700020b240744041836204dc00080e9007e3dcc09e8f67067e065c7bd8515009d00fe09b81b1010e00fc0488084807f142c8a0803f032e0b2201fc19708a6010c05280ad0a16450400b803f0cb606d201fc097008213bc16480170c3e04dc0ff80570cd61da401f8255007611ec111403f89de11c40af81d50392158c24a8aa3003600fc12a40979eb6144c7484091826e06c40ff845301d617d40108015206200140748197002d021e00080e8810b04ac041c0012281010e0cc8e45026e06c404b84510332000407481971c3d000e0ff8231031e1154114809f014a066403f80431c863914725877b047609040018e390c5e3bd42fe89b31c9a079c0db4043831e066403f8001026e010c7a48f4f00ea21c431d877520fe21dc7aa8f59112e06f46d081ab08e22ae4a29812923a1010e118818f013e066403f84550002029411480431ebe010427780830ed241fc04d862b22fa3e0a041c25503fa11e423d889f1efe373c8268aa3040217b400d4043846206640ff877b008608ec1208f0d1da618bc77a824b0bfa14147b18f6109e20bb436e8b39018a336203fcf5d1ee63d340218e4880eb3d247a7825f1c8501be9618a9f0c5a005a036caa702d63262035c1ff15f90016310800480d304040fb40618232113c16482230236028202fc13701d1016e0d78a4880a706c452a403ba1b601a201acbad208e065420f802c806307b40f780e70d6e4874572402f89b21c0418f4021837a05c2008c1bd0959003e30e8004801b01140af81ed1bde01c47ba85f10076031a000c00f001a065c09b804d041e01ac03089ed011600440008031005e2f5c26e856901d614ac0cc850b00421a249858333061e181413891e7061200d477f8e311e061dec0ba403580a639947f082e90069014e3bd800b0482399c1758bec80433cd471e8ec70ef6429c8408204802338a48f080d101a900060068137001e0134025819900be142c0cc8197001a04dc007804d041e03ac01780310002014c0088bd709ba14ac0d8808b040e016c79c8e8b004216ac2da86131e8640bc4e087691e8a081417684f10b5d00860108efb110a41e4102834d02e5016e3bd860d040a227445190b111aa07e40368e891d1a1b742ee821a80a73874720806d04c604f2008c001032e04dc007800d009a2f5c26e855b041e018429581990026338c11e875b13da022c0088e770a0d00463018e2923c203440a040018062065c09b800f001a01345eb84dd0ad214ac39e820f01d601840258199035e142c2f180750d124c2c19980af005a0c3c3028271011602c48f3830900221dec3068205113a42c40fc800100da016c0058ed71d0239fc36e85df00a5016e70d852f1c4d004628580111cde38cc3bc82eb1f962eaa008c0111cfa))) (q (ReplayFast.packedGroup 6 0x2b5a004c1b10022001435b88651ffe212c032805f0002000c81580e3002e057456b88ad15a9001e0008024800b0004002839d0f5a243c41f87df004a0044000839d07820d7c1ad834b19f607c40868acf15aa2b5c28f81f31a522b4c0cc82a9055a083407382590c621b8c027803d001a2b72002c39d29f1000e00e8003004206c400e804d000a0024028800720d6065c00c40078022006c01640038042003a000c0031b3a00840088015000206c4009803300b205b41d08b510b1e00aa001c027000606c40e28007005200bc02f858d006a007c0058039004605740bf81390296076a011c021042e02b495790f72236018a005c01100be14d45a84003802206c4013802900be00c401e8535030203940118b510e864da405b8b3d11c223ec5028b2d00060e4c192800b15e1008e02f8039006e000e01d8003004500e601080110736163406680590696059c194835d0fc1002e0be800b247900de00880b7064a21940f88034806300a40d8805f00222d3c3a19369172a042c5a08031166100d60088af126d22e5409d805915da00c628f8080805f0044016c1b1029e017a015c2ab002100a60108011008e00a46ce801502da2c82014c011008e06c458d805f172a255458b8a050a6a2c82013c011036200a402f802b004e0104940402b802206c4014805f005628b49b48b95122600c401687e3115607c40354029805e00a4018402f802206c4015839b0696163c14f40299b3a004a011c01100be0124940401b8042005200bc0210002105402a935e801b00840af86b3237226cc1f88465001a02d4811839303da0744848802f08321a1402281851cc6006c021814d0335003e002800f03dd00460d78029002e008ca6982250021008e0088017000e00a4010802307020e0c0408b3b15fe1acc0f990fd007100460108b6f002e00a41cd80350042008c1dc80111696076c9b4804700be2ca400080ed1b3a219469090c315fe2cec0f98b8f009500d60108ae7006a00840118017073600dc00881db0a3e00e60238b28806f00845b74035802e00a401083b916760e0ca69886501da400c7ff808d00bd00a60108ae68023008c01e801727ee1a3c01f886710d620cc44787ff0fbe0a142418039006a00a437280370bc206ec121805d0c120042028c0db0a56017a002c1ff0009003e0ff800e801307fc0478008805300a4004404f82d60022026c1ff02c5012e0ff81d2809328640044047a6ce0022022c1ff224d010e0de88dc808303c4004403f8192002201ec4c3001100ee09b80e08073049c004403582460022018c1ff169100b60ff8b38805707fc5ab402783fe2c9a011c021004500960ff8ae4804707fc5c14017836200845ac4009836204dc52a81bd02e204dc0048a6280171a1c00b4009835e04dc005800903b60204524858f108a00f452940178e1e07d2004c1370ed20ee4524858f001229441bd838306a21c5c074819f14a61adc0718012801304dc524800b0a3e0022005c137149207fc09b8a61149e4a5448987e304422944005802303e204340b28a4a8017009c0ff813700160ee40708025071e461c84c8a6100120b5c66d90db131a00ac1aa8a4b1a5242ac32a8157149e296c49c853502ba1cdc39280e9076e005c7c8402b83fe04dc00580e114c2072c28f8a4e801304dc529834b0012080a012c025004f04dc02d4025826e0ee40128a510182296a012c137077205b429a8d9d01d1008e0ff813714c2294c527834b0395007600181148017002c012802307f217e42f8801d0a09009609b800b004e0ee4012944123020dec52e4023804a04dc359802302b201ea011c1ff004e071435981db070a1e4c00584d909b6075c01583fb122e008a015c0d712ca141200fc1ff038a11941b080b523820fb4006801f0f2603f4282896503ad00960d381c4801700b40d7802b001606f4232815f0002033c4d990cb01b203440188d9d0069002e0de813708ca057c00080cf25f226cc86581070016014425780250ada056c28d819a805b04dc015802d019e26cc86581072122282c06f402d838a000443980cf21960364068802d244e107c0ca878300a900ae0d7802b006304dc524402b804e0e740ef886527ee076c01581bd026e05c481186b31366432c2ff8051141600bc0738917208203fc0d0402f837a11940af915f095e02244c9402b83fe06f409b8027073a077c43293f708ca05c40ed90230d6626cc86585ff01a227ec50586b7224e48749bc873b01ce057425784190a5a054c0cd4027826e014a011c1ff026e06bc04582af030e039c9d9813b14dd005e00b87a6803f06e407d401b8302170a00bc18112e100363599202801704dc9d84009826e0372003c00b046200240ff8fbd003e001c789400b800e08c404380f70462021c4d98009038a001c31086ed1ab211440694009802e07bc0f681c502be08c400691b91a66035c00481951f1e0fc406386728013071409b815f0462005c00691b901160abc06b8d3303de07b423280711b76065c013800b001100360d7813703de07b400d801901260034a45401b835e04dc0f68051003606549ae807107de031c7ba401b826e07b49ed8051035e07fc0f781bd0bea187402b866d0e1a01ec0639127291e346c271401783da0714232815f046206940d189f30d0e46e44d98051005a01a403c807103fe) (q (ReplayFast.packedGroup 1 0x1c02f80030e8a1cf41438ad6800f00443a18005800206c456c8001000a002400386bd15a500260088001000a1adc00481f106b604341a58acf049a) (ReplayFast.packedGroup 0 0x35e06c40088001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36856 : (runProg 6 (evenMask 217) (s36856,get4 s36856 0) p36856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6249 := (m.poolC false [10, 27] [12] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h24 h44 h63 h64 h76 h78 h80 h88 h92 h103 h104 h108 h126 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s36856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3397,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z928,Z4504,Z928,Z928⟩,⟨Z1759,Z5376,Z1759,Z1759⟩,⟨(R u113 Z2557 113),Z7093,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3644,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1116 u24 24),Z4802,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1945,Z5666,Z1945,Z1945⟩,⟨(R u113 Z2720 113),Z7317,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3866,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1353,(R (R Z5088 u14 14) u78 78),Z1353,Z1353⟩,⟨(R Z2184 u108 108),(R Z6190 u92 92),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2921 113),Z7534,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z547 76),(R (R Z4172 u14 14) u78 78),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1500,(R (R Z5184 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z6825 u24 24) u88 88),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3080,(R (R Z7674 u24 24) u88 88),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3493,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z979,Z4593,Z979,Z979⟩,⟨(R u103 Z1810 103),Z5451,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2604 113),(R Z7177 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z179,Z3729,Z179,Z179⟩,⟨Z1148,Z4842,Z1148,Z1148⟩,⟨(R u103 Z2016 103),Z5713,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u126 Z2771 126),(R Z7343 u92 92),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3986,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1376,(R (R Z5108 u14 14) u78 78),Z1376,Z1376⟩,⟨Z2233,Z6414,Z2233,Z2233⟩,⟨Z2976,(R Z7582 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4234,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1565 29),Z5229,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u44 Z2446 44),Z6887,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨(R u126 (R Z3205 u125 125) 126),(R Z7693 u92 92),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3542,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1004,Z4696,Z1004,Z1004⟩,⟨(R u44 Z1833 44),Z5533,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2651,Z7221,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z233 65),Z3769,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1197 u88 88),Z4873,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2045,Z5758,Z2045,Z2045⟩,⟨(R u63 Z2805 63),(R (R Z7489 u24 24) u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4124 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,(R (R Z5129 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u44 Z2256 44),(R Z6493 u92 92),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u63 Z3004 63),(R (R Z7611 u64 64) u104 104),(R u63 Z3004 63),(R u63 Z3004 63)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4304,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5281,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z6959 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3307,(R Z7733 u104 104),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3596,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),(R (R Z4764 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,Z5593,Z1871,Z1871⟩,⟨Z2671,(R Z7249 u104 104),Z2671,Z2671⟩⟩,⟨⟨(R Z297 u78 78),Z3826,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1299 93),(R (R Z5067 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),Z5978,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7510 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z525,(R (R Z4148 u14 14) u78 78),Z525,Z525⟩,⟨(R u29 Z1471 29),(R (R Z5152 u14 14) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2318 109),(R Z6622 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3048 u127 127),(R (R Z7647 u24 24) u88 88),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z896,Z4442,Z896,Z896⟩,⟨Z1729,Z5330,Z1729,Z1729⟩,⟨(R u49 Z2525 49),(R Z6993 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3337,Z7784,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3424,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z933,Z4534,Z933,Z933⟩,⟨Z1763,Z5385,Z1763,Z1763⟩,⟨(R u49 Z2576 49),(R (R Z7108 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z147,Z3651,Z147,Z147⟩,⟨(R Z1121 u24 24),Z4810,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1956,Z5675,Z1956,Z1956⟩,⟨Z2744,(R Z7324 u104 104),Z2744,Z2744⟩⟩,⟨⟨(R u103 Z341 103),Z3881,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R Z1357 u92 92),(R (R Z5092 u14 14) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2188 u108 108),(R Z6250 u92 92),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2934 113),(R Z7556 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z554,(R (R Z4178 u14 14) u78 78),Z554,Z554⟩,⟨(R u93 Z1527 93),Z5198,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),(R (R Z6838 u64 64) u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3100 u92 92),(R (R Z7678 u24 24) u88 88),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z984,Z4608,Z984,Z984⟩,⟨Z1821,Z5467,Z1821,Z1821⟩,⟨(R u113 Z2614 113),Z7202,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3735,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1170 u24 24),Z4850,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2022 103),Z5721,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u126 Z2775 126),(R Z7350 u92 92),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z380,Z4004,Z380,Z380⟩,⟨Z1383,(R (R Z5112 u14 14) u78 78),Z1383,Z1383⟩,⟨(R Z2238 u108 108),(R Z6446 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z2983 126),(R (R Z7587 u64 64) u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R Z746 u16 16),Z4254,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5242,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2482 u104 104) u108 108),Z6907,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7702 u92 92),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1011 u24 24),(R (R Z4751 u14 14) u78 78),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1837,Z5538,Z1837,Z1837⟩,⟨Z2659,(R (R (R Z7230 u24 24) u88 88) u104 104),Z2659,Z2659⟩⟩,⟨⟨Z263,Z3776,Z263,Z263⟩,⟨Z1254,Z4891,Z1254,Z1254⟩,⟨Z2049,Z5783,Z2049,Z2049⟩,⟨(R u103 Z2819 103),Z7495,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4131 u14 14) u78 78),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1418,(R (R Z5134 u14 14) u78 78),Z1418,Z1418⟩,⟨(R u44 (R Z2267 u12 12) 44),(R Z6510 u92 92),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u63 Z3017 63),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4350,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u80 Z1648 80),Z5295,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2512 113),(R (R Z6972 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3318,Z7739,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1065,Z4774,Z1065,Z1065⟩,⟨(R u109 Z1906 109),Z5612,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2675,(R Z7267 u104 104),Z2675,Z2675⟩⟩,⟨⟨Z302,Z3832,Z302,Z302⟩,⟨Z1321,(R (R Z5073 u14 14) u78 78),Z1321,Z1321⟩,⟨(R u44 Z2140 44),Z6006,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2868,(R Z7516 u92 92),Z2868,Z2868⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4155 u14 14) u78 78),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5159 u14 14) u78 78),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2324 109),(R (R Z6719 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3052,(R (R Z7654 u24 24) u88 88),Z3052,Z3052⟩⟩,⟨⟨Z902,Z4455,Z902,Z902⟩,⟨Z1736,Z5340,Z1736,Z1736⟩,⟨(R u49 Z2530 49),(R Z7026 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3352,(R (R Z7807 u64 64) u104 104),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z959,Z4562,Z959,Z959⟩,⟨(R Z1788 u39 39),Z5400,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2586 49),(R (R Z7113 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3675,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1139,Z4816,Z1139,Z1139⟩,⟨Z1969,Z5690,Z1969,Z1969⟩,⟨Z2753,(R (R Z7333 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u103 Z345 103),Z3885,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1362,(R (R Z5097 u14 14) u78 78),Z1362,Z1362⟩,⟨(R u44 Z2197 44),Z6286,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2960,(R (R (R Z7570 u24 24) u88 88) u104 104),Z2960,Z2960⟩⟩,⟨⟨Z564,Z4194,Z564,Z564⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5205,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2409 109),(R Z6847 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R (R (R Z7684 u24 24) u64 64) u88 88),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3521,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,Z4662,Z989,Z989⟩,⟨Z1825,Z5499,Z1825,Z1825⟩,⟨Z2628,Z7206,Z2628,Z2628⟩⟩,⟨⟨Z194,Z3758,Z194,Z194⟩,⟨Z1186,Z4859,Z1186,Z1186⟩,⟨(R (R u103 Z2026 103) u104 104),Z5735,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2779,(R Z7362 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4016,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1403,(R (R Z5118 u14 14) u78 78),Z1403,Z1403⟩,⟨(R u44 Z2243 44),(R (R Z6458 u24 24) u88 88),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2987,Z7594,Z2987,Z2987⟩⟩,⟨⟨(R u80 Z755 80),Z4274,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1590 93),Z5253,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z6946,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7711 u64 64) u92 92) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3582,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1031,(R (R Z4755 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1854,Z5554,Z1854,Z1854⟩,⟨Z2663,(R (R Z7236 u24 24) u88 88),Z2663,Z2663⟩⟩,⟨⟨Z283,Z3795,Z283,Z283⟩,⟨(R u29 Z1266 29),(R (R Z5058 u14 14) u78 78),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R Z2053 u39 39),Z5803,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2832 103),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z495,(R (R Z4138 u14 14) u78 78),Z495,Z495⟩,⟨Z1426,(R (R Z5141 u14 14) u78 78),Z1426,Z1426⟩,⟨(R u45 Z2301 45),Z6546,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3029,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3029,Z3029⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4382,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5307,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z6977 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3323,(R Z7745 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),Z4785,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,Z5634,Z1924,Z1924⟩,⟨Z2679,(R Z7291 u64 64),Z2679,Z2679⟩⟩,⟨⟨Z308,Z3850,Z308,Z308⟩,⟨Z1328,(R (R Z5077 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u44 Z2152 44),(R Z6058 u92 92),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2888 u88 88),(R (R Z7521 u64 64) u92 92),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z537 u12 12),(R (R Z4164 u14 14) u78 78),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1487 93),(R (R Z5172 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2330 45),(R (R Z6806 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3061,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3061,Z3061⟩⟩,⟨⟨Z908,Z4474,Z908,Z908⟩,⟨Z1751,Z5354,Z1751,Z1751⟩,⟨(R u113 Z2549 113),(R (R Z7056 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3359,(R (R Z7816 u64 64) u104 104),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3465,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z968,Z4570,Z968,Z968⟩,⟨(R u103 Z1798 103),Z5436,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2590 49),(R Z7122 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3692,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1144 u88 88),Z4823,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1974 u104 104),Z5702,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2764,(R (R Z7338 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨Z354,(R (R Z3979 u14 14) u78 78),Z354,Z354⟩,⟨Z1369,(R (R Z5103 u14 14) u78 78),Z1369,Z1369⟩,⟨Z2229,(R Z6398 u64 64),Z2229,Z2229⟩,⟨Z2970,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2970,Z2970⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4216,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1555 29),Z5223,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),(R Z6857 u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u126 Z3198 126),(R Z7688 u92 92),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3534,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z997,Z4680,Z997,Z997⟩,⟨(R u44 Z1829 44),Z5522,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2645,(R (R Z7215 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,Z4864,Z1192,Z1192⟩,⟨Z2041,Z5747,Z2041,Z2041⟩,⟨(R u63 Z2789 63),(R Z7375 u104 104),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4038,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1408 u92 92),(R (R Z5123 u14 14) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u44 Z2248 44),(R (R Z6478 u24 24) u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u126 Z2991 126),(R Z7606 u104 104),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z776,Z4286,Z776,Z776⟩,⟨Z1606,Z5272,Z1606,Z1606⟩,⟨(R u49 Z2499 49),Z6950,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u126 Z3303 126),(R Z7724 u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨Z87,Z3587,Z87,Z87⟩,⟨(R Z1039 u92 92),(R (R Z4759 u14 14) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1867 u104 104),Z5574,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2667,(R (R Z7240 u92 92) u104 104),Z2667,Z2667⟩⟩,⟨⟨Z292,Z3813,Z292,Z292⟩,⟨(R u93 Z1286 93),(R (R Z5062 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z5847,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2843,(R (R Z7506 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨Z505,(R (R Z4143 u14 14) u78 78),Z505,Z505⟩,⟨(R Z1438 u12 12),(R (R Z5145 u14 14) u78 78),(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u109 Z2313 109),Z6578,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3041,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z3041,Z3041⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4408,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5321,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6982 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3327,(R Z7767 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,Z4792,Z1095,Z1095⟩,⟨Z1936,Z5644,Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z7310,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3857,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1342,(R (R Z5082 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2179,(R (R Z6122 u24 24) u88 88),Z2179,Z2179⟩,⟨(R (R Z2892 u88 88) u104 104),Z7528,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4168 u14 14) u78 78),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1493 93),(R (R Z5178 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R (R Z6820 u24 24) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u44 Z3068 44),(R (R (R Z7664 u24 24) u88 88) u104 104),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨Z923,Z4496,Z923,Z923⟩,⟨Z1755,Z5368,Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z7085,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z930,Z4514,Z930,Z930⟩,⟨Z1760,Z5378,Z1760,Z1760⟩,⟨(R u113 Z2558 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3645,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1117 u24 24),Z4803,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1947,Z5668,Z1947,Z1947⟩,⟨(R u113 Z2726 113),Z7318,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3868,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1354 u92 92),(R (R Z5089 u14 14) u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2185 u108 108),Z6242,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2927 113),Z7536,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z548 76),(R (R Z4174 u14 14) u78 78),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1501 29),(R (R Z5187 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,(R (R Z6826 u24 24) u88 88),Z2382,Z2382⟩,⟨Z3083,(R (R Z7675 u24 24) u88 88),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3495,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,Z4600,Z980,Z980⟩,⟨Z1815,Z5459,Z1815,Z1815⟩,⟨(R u113 Z2605 113),Z7178,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3730,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1161,Z4843,Z1161,Z1161⟩,⟨(R u103 Z2019 103),Z5714,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2772,(R (R Z7345 u92 92) u104 104),Z2772,Z2772⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3990,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1380,(R (R Z5109 u14 14) u78 78),Z1380,Z1380⟩,⟨Z2235,(R Z6418 u104 104),Z2235,Z2235⟩,⟨(R u126 Z2978 126),(R Z7583 u92 92),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4236,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5230,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6889 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z7695 u92 92),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3555,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1005,Z4698,Z1005,Z1005⟩,⟨Z1834,Z5535,Z1834,Z1834⟩,⟨Z2652,(R (R (R Z7227 u24 24) u88 88) u92 92),Z2652,Z2652⟩⟩,⟨⟨Z244,Z3771,Z244,Z244⟩,⟨(R Z1198 u88 88),Z4883,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2046,Z5768,Z2046,Z2046⟩,⟨(R Z2810 u39 39),(R Z7490 u92 92),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z455,(R (R Z4126 u14 14) u78 78),Z455,Z455⟩,⟨Z1414,(R (R Z5131 u14 14) u78 78),Z1414,Z1414⟩,⟨(R u44 Z2259 44),(R Z6494 u92 92),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u63 Z3005 63),Z7619,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4314,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5282,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2509 113),(R Z6963 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3308,Z7735,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3613,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1050 29),(R (R Z4765 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1894 u39 39),Z5603,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2672,(R Z7256 u64 64),Z2672,Z2672⟩⟩,⟨⟨(R Z298 u78 78),Z3827,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1304,(R (R Z5068 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2133,(R (R Z5982 u24 24) u88 88),Z2133,Z2133⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z7511 u24 24) u64 64) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z529,(R (R Z4151 u14 14) u78 78),Z529,Z529⟩,⟨(R u29 Z1473 29),(R (R Z5153 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R (R Z6625 u64 64) u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3049,(R (R Z7649 u24 24) u88 88),Z3049,Z3049⟩⟩,⟨⟨Z897,Z4450,Z897,Z897⟩,⟨Z1732,Z5334,Z1732,Z1732⟩,⟨(R u49 Z2526 49),(R Z7000 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3339,Z7785,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3427,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z934,Z4538,Z934,Z934⟩,⟨Z1765,Z5386,Z1765,Z1765⟩,⟨(R u49 Z2577 49),(R (R Z7109 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z148,Z3663,Z148,Z148⟩,⟨Z1127,Z4813,Z1127,Z1127⟩,⟨Z1957,Z5676,Z1957,Z1957⟩,⟨Z2746,Z7326,Z2746,Z2746⟩⟩,⟨⟨(R u103 Z342 103),Z3882,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1358,(R (R Z5093 u14 14) u78 78),Z1358,Z1358⟩,⟨Z2189,Z6254,Z2189,Z2189⟩,⟨(R u113 Z2939 113),(R (R (R Z7567 u24 24) u88 88) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z555,(R (R Z4179 u14 14) u78 78),Z555,Z555⟩,⟨(R u93 Z1528 93),Z5201,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6839,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R (R Z7681 u24 24) u64 64) u88 88),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3505,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,Z4650,Z985,Z985⟩,⟨Z1822,Z5470,Z1822,Z1822⟩,⟨(R u113 Z2615 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z186,Z3739,Z186,Z186⟩,⟨(R Z1171 u24 24),Z4852,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2023 103),Z5722,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2776,(R (R Z7352 u64 64) u92 92),Z2776,Z2776⟩⟩,⟨⟨(R u80 Z381 80),Z4006,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1400,(R (R Z5115 u14 14) u78 78),Z1400,Z1400⟩,⟨(R Z2239 u108 108),(R (R (R Z6449 u24 24) u88 88) u92 92),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u126 Z2984 126),Z7588,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z747 u16 16),Z4262,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1580 93),Z5244,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2490 49),(R Z6909 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7706 u92 92) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,(R (R Z4752 u14 14) u78 78),Z1018,Z1018⟩,⟨(R u44 Z1838 44),Z5542,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2660,(R (R Z7232 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨Z266,Z3783,Z266,Z266⟩,⟨(R u29 Z1255 29),Z4895,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2050,Z5796,Z2050,Z2050⟩,⟨Z2820,Z7498,Z2820,Z2820⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4134 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1420,(R (R Z5135 u14 14) u78 78),Z1420,Z1420⟩,⟨(R u44 (R Z2268 u12 12) 44),(R Z6526 u92 92),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u63 Z3018 63),(R (R (R Z7634 u24 24) u88 88) u92 92),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z830,Z4352,Z830,Z830⟩,⟨(R (R Z1654 u88 88) u92 92),Z5300,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2513 113),(R (R Z6973 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3319,(R Z7740 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1070 93),Z4775,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5620,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2676,(R Z7269 u104 104),Z2676,Z2676⟩⟩,⟨⟨Z303,Z3843,Z303,Z303⟩,⟨Z1322,(R (R Z5074 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2145,(R Z6026 u64 64),Z2145,Z2145⟩,⟨Z2871,(R Z7517 u92 92),Z2871,Z2871⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4156 u14 14) u78 78),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1484 93),(R (R Z5160 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2326 109),(R (R Z6736 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3054,(R (R Z7655 u24 24) u88 88),Z3054,Z3054⟩⟩,⟨⟨Z904,Z4456,Z904,Z904⟩,⟨Z1737,Z5347,Z1737,Z1737⟩,⟨(R u49 Z2531 49),Z7039,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3353,(R Z7809 u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,Z4564,Z960,Z960⟩,⟨Z1789,Z5408,Z1789,Z1789⟩,⟨(R u49 Z2587 49),(R (R Z7116 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z164,Z3679,Z164,Z164⟩,⟨Z1140,Z4817,Z1140,Z1140⟩,⟨(R Z1971 u104 104),Z5693,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2759 u62 62),(R (R Z7334 u24 24) u88 88),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u103 Z346 103),Z3886,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1363,(R (R Z5098 u14 14) u78 78),Z1363,Z1363⟩,⟨(R u44 Z2198 44),(R Z6290 u64 64),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2962,(R (R Z7572 u24 24) u88 88),Z2962,Z2962⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4202,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5208,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6848 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u126 Z3195 126),(R (R Z7685 u24 24) u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z991,Z4674,Z991,Z991⟩,⟨(R u44 Z1826 44),Z5500,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2637,Z7209,Z2637,Z2637⟩⟩,⟨⟨(R u1 Z195 1),Z3759,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1187,Z4861,Z1187,Z1187⟩,⟨(R (R u103 Z2027 103) u104 104),Z5740,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u126 Z2780 126),Z7364,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z406,Z4024,Z406,Z406⟩,⟨Z1404,(R (R Z5120 u14 14) u78 78),Z1404,Z1404⟩,⟨(R u44 Z2244 44),(R (R (R Z6462 u24 24) u88 88) u104 104),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2988,(R Z7596 u64 64),Z2988,Z2988⟩⟩,⟨⟨(R u80 Z757 80),Z4276,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1591 93),Z5255,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2494 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7720 u92 92),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3583,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4756 u14 14) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1860,Z5555,Z1860,Z1860⟩,⟨Z2664,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2664,Z2664⟩⟩,⟨⟨Z285,Z3797,Z285,Z285⟩,⟨(R u29 Z1267 29),(R (R Z5059 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2055 u39 39),Z5811,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2835 u127 127),(R (R Z7502 u24 24) u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4139 u14 14) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1428,(R (R Z5142 u14 14) u78 78),Z1428,Z1428⟩,⟨(R u45 Z2303 45),(R Z6565 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3033,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3033,Z3033⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4400,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5315,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z6978 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3324,(R (R Z7747 u64 64) u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1083 93),Z4787,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1927,Z5635,Z1927,Z1927⟩,⟨Z2680,Z7307,Z2680,Z2680⟩⟩,⟨⟨Z314,Z3854,Z314,Z314⟩,⟨Z1329,(R (R Z5078 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2156,(R Z6098 u64 64),Z2156,Z2156⟩,⟨(R (R Z2889 u88 88) u104 104),Z7522,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4165 u14 14) u78 78),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1489 93),(R (R Z5173 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),(R Z6817 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u44 Z3062 44),(R (R (R Z7661 u24 24) u88 88) u104 104),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z920,Z4490,Z920,Z920⟩,⟨Z1752,Z5356,Z1752,Z1752⟩,⟨(R u113 Z2550 113),Z7082,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3382,Z7840,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,Z4575,Z969,Z969⟩,⟨Z1799,Z5438,Z1799,Z1799⟩,⟨(R u49 Z2591 49),Z7174,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3694,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1145 u88 88),Z4829,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1975,Z5708,Z1975,Z1975⟩,⟨(R u126 Z2768 126),(R (R Z7339 u24 24) u88 88),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z357,(R (R Z3980 u14 14) u78 78),Z357,Z357⟩,⟨Z1370,(R (R Z5104 u14 14) u78 78),Z1370,Z1370⟩,⟨Z2230,(R (R Z6402 u24 24) u88 88),Z2230,Z2230⟩,⟨(R Z2972 u62 62),(R Z7578 u92 92),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4219,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1556 29),Z5224,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6862 u64 64) u104 104),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u126 Z3199 126),(R (R Z7689 u92 92) u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3536,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z998,Z4682,Z998,Z998⟩,⟨Z1830,Z5526,Z1830,Z1830⟩,⟨Z2646,Z7217,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z226 65),Z3764,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1193,Z4865,Z1193,Z1193⟩,⟨Z2042,Z5754,Z2042,Z2042⟩,⟨(R u63 Z2792 63),(R (R Z7376 u64 64) u104 104),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4040,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1409 u92 92),(R (R Z5124 u14 14) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u44 Z2250 44),(R (R Z6482 u24 24) u88 88),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2996,(R Z7607 u104 104),Z2996,Z2996⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4294,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5273,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2505 49),Z6953,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u126 Z3304 126),(R (R Z7726 u64 64) u92 92),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z4761 u14 14) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R Z1868 u108 108),Z5577,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2668,(R Z7242 u92 92),Z2668,Z2668⟩⟩,⟨⟨(R Z294 u78 78),Z3818,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1287 93),(R (R Z5063 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z5854,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2846,(R (R Z7507 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4144 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1468 29),(R (R Z5148 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),(R Z6597 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3045,(R (R Z7643 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4422,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5322,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,(R (R Z6984 u92 92) u104 104),Z2522,Z2522⟩,⟨Z3328,(R Z7770 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1101,Z4793,Z1101,Z1101⟩,⟨Z1937,Z5656,Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z7311,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z329,Z3858,Z329,Z329⟩,⟨Z1343,(R (R Z5083 u14 14) u78 78),Z1343,Z1343⟩,⟨Z2180,(R Z6126 u92 92),Z2180,Z2180⟩,⟨Z2893,Z7529,Z2893,Z2893⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4169 u14 14) u78 78),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1494 93),(R (R Z5179 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R (R Z6821 u24 24) u88 88) u104 104),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨(R u44 Z3072 44),(R (R (R Z7665 u24 24) u88 88) u104 104),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z924,Z4498,Z924,Z924⟩,⟨Z1756,Z5370,Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z7086,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3417,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z931,Z4526,Z931,Z931⟩,⟨Z1761,Z5379,Z1761,Z1761⟩,⟨Z2574,(R Z7099 u104 104),Z2574,Z2574⟩⟩,⟨⟨Z139,Z3647,Z139,Z139⟩,⟨(R Z1118 u24 24),Z4804,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1948,Z5669,Z1948,Z1948⟩,⟨(R Z2731 u125 125),(R (R Z7320 u24 24) u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u103 Z336 103),Z3875,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1355 u92 92),(R (R Z5090 u14 14) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2186 u108 108),(R (R Z6246 u24 24) u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2928 113),Z7554,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z550,(R (R Z4175 u14 14) u78 78),Z550,Z550⟩,⟨(R u29 Z1502 29),Z5193,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),(R (R Z6827 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3089,(R (R Z7676 u24 24) u88 88),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z981,Z4602,Z981,Z981⟩,⟨Z1818,Z5464,Z1818,Z1818⟩,⟨(R u113 Z2612 113),(R Z7180 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3732,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1167,Z4845,Z1167,Z1167⟩,⟨(R u103 Z2020 103),Z5718,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2773,(R Z7347 u92 92),Z2773,Z2773⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3998,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1381,(R (R Z5110 u14 14) u78 78),Z1381,Z1381⟩,⟨(R Z2236 u108 108),Z6426,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z2979 126),(R Z7584 u92 92),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4239,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),Z5232,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2471 80),Z6903,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R Z7696 u64 64) u92 92),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3559,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1009,Z4700,Z1009,Z1009⟩,⟨(R u44 Z1835 44),Z5536,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2653,(R (R Z7228 u24 24) u88 88),Z2653,Z2653⟩⟩,⟨⟨Z247,Z3773,Z247,Z247⟩,⟨(R Z1199 u88 88),Z4885,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2047,Z5775,Z2047,Z2047⟩,⟨(R u103 Z2816 103),Z7491,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z459,(R (R Z4127 u14 14) u78 78),Z459,Z459⟩,⟨Z1415,(R (R Z5132 u14 14) u78 78),Z1415,Z1415⟩,⟨(R u44 (R Z2264 u12 12) 44),(R Z6498 u92 92),(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u63 Z3006 63),Z7620,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4334,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5292,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2510 113),(R Z6970 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3310,Z7737,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3614,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1051 29),Z4768,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5608,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2673,Z7259,Z2673,Z2673⟩⟩,⟨⟨(R Z299 u78 78),Z3829,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1307,(R (R Z5069 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2136,(R Z5986 u92 92),Z2136,Z2136⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7512 u92 92),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z530,(R (R Z4152 u14 14) u78 78),Z530,Z530⟩,⟨(R u29 Z1474 29),(R (R Z5154 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2321 109),(R (R Z6626 u64 64) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3050 u127 127),(R (R (R Z7651 u24 24) u64 64) u88 88),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z900,Z4452,Z900,Z900⟩,⟨Z1734,Z5335,Z1734,Z1734⟩,⟨(R u49 Z2528 49),(R Z7013 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3341,(R Z7805 u104 104),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3428,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z936,Z4542,Z936,Z936⟩,⟨(R Z1786 u39 39),Z5397,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2578 49),(R (R (R Z7110 u24 24) u88 88) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z153,Z3671,Z153,Z153⟩,⟨Z1128,Z4814,Z1128,Z1128⟩,⟨Z1967,Z5677,Z1967,Z1967⟩,⟨Z2747,Z7327,Z2747,Z2747⟩⟩,⟨⟨Z343,Z3883,Z343,Z343⟩,⟨(R Z1359 u92 92),(R (R Z5095 u14 14) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u44 Z2192 44),Z6258,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R Z2942 u125 125),(R (R Z7568 u24 24) u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z556,(R (R Z4180 u14 14) u78 78),Z556,Z556⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5203,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2395 45),(R Z6840 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7682 u24 24) u88 88),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z986,Z4652,Z986,Z986⟩,⟨(R u44 Z1823 44),Z5476,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2616 113),(R Z7204 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3741,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1172 u24 24),Z4855,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5732,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u126 Z2777 126),Z7353,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u80 Z384 80),Z4011,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1401,(R (R Z5116 u14 14) u78 78),Z1401,Z1401⟩,⟨(R Z2240 u108 108),(R (R (R Z6450 u24 24) u88 88) u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 Z2985 126),(R Z7589 u104 104),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R Z748 u16 16),Z4266,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),Z5251,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2491 49),Z6918,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7707 u92 92) u104 104),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1019,(R (R Z4753 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1847,Z5545,Z1847,Z1847⟩,⟨Z2661,(R (R Z7233 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨Z276,Z3793,Z276,Z276⟩,⟨(R u29 Z1260 29),Z4898,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2051 u39 39),Z5798,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2823 103),Z7499,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4135 u14 14) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1422,(R (R Z5138 u14 14) u78 78),Z1422,Z1422⟩,⟨(R u45 Z2297 45),Z6534,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3023,(R (R (R (R Z7635 u24 24) u88 88) u92 92) u104 104),Z3023,Z3023⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4370,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5303,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),(R (R (R Z6974 u24 24) u88 88) u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3320,(R Z7742 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3618,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1076 93),Z4777,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5622,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2677,(R (R Z7271 u64 64) u104 104),Z2677,Z2677⟩⟩,⟨⟨Z305,Z3847,Z305,Z305⟩,⟨Z1323,(R (R Z5075 u14 14) u78 78),Z1323,Z1323⟩,⟨(R u44 Z2150 44),(R (R Z6053 u24 24) u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2877,(R Z7519 u92 92),Z2877,Z2877⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4161 u14 14) u78 78),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1485 93),(R (R Z5161 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z6778 u64 64),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R u44 Z3055 44),(R (R Z7656 u24 24) u88 88),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z906,Z4458,Z906,Z906⟩,⟨Z1749,Z5349,Z1749,Z1749⟩,⟨(R u49 Z2532 49),(R (R Z7041 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3355,(R (R Z7811 u64 64) u104 104),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z962,Z4565,Z962,Z962⟩,⟨(R u103 Z1796 103),Z5409,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2588 49),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3689,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1142 u88 88),Z4819,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1972 u104 104),Z5698,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 Z2762 126),(R (R (R Z7335 u24 24) u88 88) u104 104),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z347,Z3955,Z347,Z347⟩,⟨Z1366,(R (R Z5099 u14 14) u78 78),Z1366,Z1366⟩,⟨(R u44 Z2199 44),Z6350,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R Z2967 u62 62),(R (R Z7575 u24 24) u88 88),(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩,⟨⟨(R u76 Z593 76),Z4210,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1553,Z5215,Z1553,Z1553⟩,⟨(R u109 Z2412 109),Z6850,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u126 Z3196 126),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3530,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z992,Z4676,Z992,Z992⟩,⟨(R u44 Z1827 44),Z5516,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2639,Z7210,Z2639,Z2639⟩⟩,⟨⟨(R u1 Z201 1),Z3761,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1190,Z4862,Z1190,Z1190⟩,⟨(R (R u103 Z2028 103) u104 104),Z5743,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2783,Z7365,Z2783,Z2783⟩⟩,⟨⟨(R u1 Z408 1),Z4028,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1406,(R (R Z5121 u14 14) u78 78),Z1406,Z1406⟩,⟨(R u44 Z2245 44),(R (R Z6470 u24 24) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u126 Z2989 126),Z7599,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u80 Z758 80),Z4278,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1593 93),Z5265,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2496 49),(R Z6948 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u126 Z3301 126),(R Z7721 u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3585,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z4757 u14 14) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5569,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2665,(R Z7238 u92 92),Z2665,Z2665⟩⟩,⟨⟨Z286,Z3799,Z286,Z286⟩,⟨Z1278,(R (R Z5060 u14 14) u78 78),Z1278,Z1278⟩,⟨(R u45 Z2084 45),Z5840,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2840,(R (R Z7503 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4140 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1431,(R (R Z5143 u14 14) u78 78),Z1431,Z1431⟩,⟨(R u45 Z2305 45),(R Z6569 u104 104),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3034,(R (R (R Z7640 u24 24) u88 88) u92 92),Z3034,Z3034⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4402,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5317,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6979 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3325,(R Z7758 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1088 93),Z4789,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1930,Z5638,Z1930,Z1930⟩,⟨Z2681,(R (R Z7308 u24 24) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z317,Z3855,Z317,Z317⟩,⟨Z1330,(R (R Z5079 u14 14) u78 78),Z1330,Z1330⟩,⟨Z2170,Z6113,Z2170,Z2170⟩,⟨(R (R Z2890 u88 88) u104 104),Z7525,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4166 u14 14) u78 78),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1490 93),(R (R Z5174 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u44 Z3066 44),(R (R (R Z7662 u24 24) u88 88) u104 104),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z921,Z4492,Z921,Z921⟩,⟨Z1753,Z5358,Z1753,Z1753⟩,⟨(R u113 Z2551 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3384,(R Z7847 u64 64),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,Z4578,Z970,Z970⟩,⟨(R u103 Z1808 103),Z5447,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2602 113),Z7175,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3725,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1146,Z4834,Z1146,Z1146⟩,⟨(R Z1976 u104 104),Z5710,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u126 Z2769 126),(R (R Z7341 u24 24) u88 88),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z360,Z3982,Z360,Z360⟩,⟨Z1374,(R (R Z5105 u14 14) u78 78),Z1374,Z1374⟩,⟨Z2231,(R Z6406 u92 92),Z2231,Z2231⟩,⟨(R u126 Z2973 126),(R Z7579 u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4220,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5225,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2435,(R Z6873 u64 64),Z2435,Z2435⟩,⟨(R u126 Z3201 126),(R Z7691 u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3538,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z999,Z4684,Z999,Z999⟩,⟨Z1831,Z5527,Z1831,Z1831⟩,⟨Z2647,Z7218,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1195 u88 88),Z4869,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2043,Z5755,Z2043,Z2043⟩,⟨(R u63 Z2796 63),Z7385,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4122 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1410 u92 92),(R (R Z5127 u14 14) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u44 Z2253 44),(R (R Z6486 u24 24) u88 88),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2999,(R Z7609 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4296,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5274,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2506 113),Z6957,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u126 Z3305 126),(R Z7730 u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z4762 u14 14) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5578,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2669,(R Z7245 u92 92),Z2669,Z2669⟩⟩,⟨⟨(R Z295 u78 78),Z3823,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u93 Z1292 93),(R (R Z5064 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z5857,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2852,(R (R Z7508 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨Z512,(R (R Z4146 u14 14) u78 78),Z512,Z512⟩,⟨(R u29 Z1469 29),(R (R Z5150 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),(R Z6606 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3046 u127 127),(R (R (R Z7644 u24 24) u88 88) u104 104),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z883,Z4426,Z883,Z883⟩,⟨Z1712,Z5324,Z1712,Z1712⟩,⟨(R u49 Z2523 49),(R Z6987 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3333,(R Z7774 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1102,Z4795,Z1102,Z1102⟩,⟨Z1940,Z5658,Z1940,Z1940⟩,⟨(R u113 Z2714 113),Z7314,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3860,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1350,(R (R Z5084 u14 14) u78 78),Z1350,Z1350⟩,⟨Z2182,Z6182,Z2182,Z2182⟩,⟨(R u49 Z2895 49),(R Z7530 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4170 u14 14) u78 78),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1496 93),(R (R Z5180 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),(R (R Z6823 u24 24) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3074 u64 64),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u104 104),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z926,Z4500,Z926,Z926⟩,⟨Z1757,Z5373,Z1757,Z1757⟩,⟨(R u113 Z2555 113),Z7089,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3422,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z932,Z4530,Z932,Z932⟩,⟨Z1762,Z5383,Z1762,Z1762⟩,⟨Z2575,(R (R (R Z7107 u24 24) u88 88) u92 92),Z2575,Z2575⟩⟩,⟨⟨Z141,Z3649,Z141,Z141⟩,⟨(R Z1119 u24 24),Z4806,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1950,Z5673,Z1950,Z1950⟩,⟨Z2734,(R Z7321 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z340,Z3880,Z340,Z340⟩,⟨(R Z1356 u92 92),(R (R Z5091 u14 14) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2187,(R Z6249 u92 92),Z2187,Z2187⟩,⟨(R u113 Z2933 113),Z7555,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z551,(R (R Z4176 u14 14) u78 78),Z551,Z551⟩,⟨(R u29 Z1505 29),Z5194,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R Z3099 u108 108),(R (R (R Z7677 u24 24) u64 64) u88 88),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z983,Z4606,Z983,Z983⟩,⟨(R u44 Z1820 44),Z5466,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2613 113),Z7185,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3733,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1169 u24 24),Z4846,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2021 103),Z5720,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u126 Z2774 126),(R Z7348 u92 92),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4002,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1382,(R (R Z5111 u14 14) u78 78),Z1382,Z1382⟩,⟨(R Z2237 u108 108),Z6442,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2982,(R Z7585 u92 92),Z2982,Z2982⟩⟩,⟨⟨Z724,Z4240,Z724,Z724⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5238,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u80 Z2477 80),(R (R Z6905 u24 24) u88 88),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7699 u92 92),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3564,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1010 u24 24),Z4711,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u44 Z1836 44),Z5537,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2654,(R (R Z7229 u24 24) u88 88),Z2654,Z2654⟩⟩,⟨⟨Z257,Z3774,Z257,Z257⟩,⟨Z1200,Z4886,Z1200,Z1200⟩,⟨Z2048,Z5776,Z2048,Z2048⟩,⟨Z2817,Z7492,Z2817,Z2817⟩⟩,⟨⟨Z479,(R (R Z4130 u14 14) u78 78),Z479,Z479⟩,⟨Z1417,(R (R Z5133 u14 14) u78 78),Z1417,Z1417⟩,⟨(R u44 (R Z2266 u12 12) 44),(R (R Z6502 u92 92) u104 104),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨(R u63 Z3012 63),(R Z7622 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u80 Z823 80),Z4336,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u80 Z1642 80),Z5294,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2511 113),(R (R (R Z6971 u24 24) u88 88) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3315 u127 127),Z7738,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1057 29),Z4771,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1905 109),Z5610,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2674,Z7262,Z2674,Z2674⟩⟩,⟨⟨Z300,Z3830,Z300,Z300⟩,⟨Z1309,(R (R Z5070 u14 14) u78 78),Z1309,Z1309⟩,⟨(R u44 Z2139 44),(R Z5998 u104 104),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2867,(R Z7513 u92 92),Z2867,Z2867⟩⟩,⟨⟨Z531,(R (R Z4154 u14 14) u78 78),Z531,Z531⟩,⟨(R u29 Z1477 29),(R (R Z5158 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),(R Z6706 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3051 u127 127),(R (R (R Z7652 u24 24) u88 88) u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z901,Z4454,Z901,Z901⟩,⟨Z1735,Z5337,Z1735,Z1735⟩,⟨(R u49 Z2529 49),(R (R Z7015 u64 64) u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3351,(R Z7806 u104 104),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3430,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z941,Z4556,Z941,Z941⟩,⟨(R Z1787 u39 39),Z5399,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2579 49),(R (R Z7112 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z160,Z3672,Z160,Z160⟩,⟨Z1138,Z4815,Z1138,Z1138⟩,⟨Z1968,Z5688,Z1968,Z1968⟩,⟨Z2750,(R (R (R Z7332 u24 24) u88 88) u92 92),Z2750,Z2750⟩⟩,⟨⟨(R u103 Z344 103),Z3884,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1360,(R (R Z5096 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u44 Z2196 44),(R Z6262 u104 104),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z2946,(R (R Z7569 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z557,Z4192,Z557,Z557⟩,⟨(R u93 Z1531 93),Z5204,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6842,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R Z7683 u24 24) u88 88),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩⟩,⟨⟨⟨Z35,Z3512,Z35,Z35⟩,⟨Z988,Z4660,Z988,Z988⟩,⟨Z1824,Z5490,Z1824,Z1824⟩,⟨(R u113 Z2617 113),Z7205,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z190,Z3756,Z190,Z190⟩,⟨(R Z1173 u24 24),Z4856,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R u103 Z2025 103) u104 104),Z5734,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u126 Z2778 126),(R Z7361 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u80 Z390 80),Z4012,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1402,(R (R Z5117 u14 14) u78 78),Z1402,Z1402⟩,⟨Z2241,(R (R Z6454 u24 24) u88 88),Z2241,Z2241⟩,⟨Z2986,Z7591,Z2986,Z2986⟩⟩,⟨⟨Z750,Z4272,Z750,Z750⟩,⟨(R u93 Z1582 93),Z5252,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2492 49),(R (R Z6920 u24 24) u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7709 u92 92) u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3581,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1025,(R (R Z4754 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1848,Z5546,Z1848,Z1848⟩,⟨Z2662,(R (R Z7235 u24 24) u88 88),Z2662,Z2662⟩⟩,⟨⟨Z277,Z3794,Z277,Z277⟩,⟨(R u29 Z1261 29),(R (R Z5057 u14 14) u78 78),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2052 u39 39),Z5799,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u103 Z2829 103),(R Z7500 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4136 u14 14) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1424,(R (R Z5139 u14 14) u78 78),Z1424,Z1424⟩,⟨(R u45 Z2299 45),(R Z6538 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3028,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3028,Z3028⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4378,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5304,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3321,(R Z7743 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1077 93),Z4781,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),Z5633,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2678,Z7280,Z2678,Z2678⟩⟩,⟨⟨Z306,Z3848,Z306,Z306⟩,⟨Z1327,(R (R Z5076 u14 14) u78 78),Z1327,Z1327⟩,⟨(R u44 Z2151 44),(R (R Z6054 u24 24) u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2887 u104 104),(R Z7520 u92 92),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4163 u14 14) u78 78),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1486 93),(R (R Z5162 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R (R Z6794 u24 24) u88 88),Z2329,Z2329⟩,⟨(R u44 Z3060 44),(R (R Z7658 u24 24) u88 88),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z907,Z4470,Z907,Z907⟩,⟨Z1750,Z5353,Z1750,Z1750⟩,⟨Z2548,Z7054,Z2548,Z2548⟩,⟨Z3357,(R Z7815 u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,Z4568,Z967,Z967⟩,⟨(R u103 Z1797 103),Z5433,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2589 49),(R Z7118 u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3691,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1143 u88 88),Z4822,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1973 u104 104),Z5699,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2763,(R (R Z7337 u24 24) u88 88),Z2763,Z2763⟩⟩,⟨⟨Z353,(R (R Z3978 u14 14) u78 78),Z353,Z353⟩,⟨Z1368,(R (R Z5102 u14 14) u78 78),Z1368,Z1368⟩,⟨Z2209,(R (R Z6354 u24 24) u88 88),Z2209,Z2209⟩,⟨(R Z2969 u62 62),(R (R Z7576 u24 24) u88 88),(R Z2969 u62 62),(R Z2969 u62 62)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4212,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1554 29),Z5217,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6855 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u126 Z3197 126),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3531,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z993,Z4679,Z993,Z993⟩,⟨Z1828,Z5521,Z1828,Z1828⟩,⟨Z2643,Z7213,Z2643,Z2643⟩⟩,⟨⟨(R u1 Z206 1),Z3762,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1191,Z4863,Z1191,Z1191⟩,⟨(R u103 Z2029 103),Z5744,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2787,(R Z7371 u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z420 1),Z4036,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1407 u92 92),(R (R Z5122 u14 14) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u44 Z2247 44),(R (R Z6474 u24 24) u88 88),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u126 Z2990 126),(R Z7604 u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u80 Z760 80),Z4280,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1604 u127 127),Z5271,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2497 49),Z6949,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u126 Z3302 126),(R (R Z7722 u64 64) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3586,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1038 u88 88),(R (R Z4758 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5572,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2666,(R Z7239 u92 92),Z2666,Z2666⟩⟩,⟨⟨Z289,Z3800,Z289,Z289⟩,⟨(R u93 Z1281 93),(R (R Z5061 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z5844,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,(R (R (R Z7504 u24 24) u88 88) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4142 u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1437 u12 12),(R (R Z5144 u14 14) u78 78),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6570 u104 104),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3035,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3035,Z3035⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4404,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5320,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3326,(R Z7762 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1091,Z4790,Z1091,Z1091⟩,⟨Z1934,Z5643,Z1934,Z1934⟩,⟨(R u49 Z2682 49),(R Z7309 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3856,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1341,(R (R Z5081 u14 14) u78 78),Z1341,Z1341⟩,⟨Z2171,Z6118,Z2171,Z2171⟩,⟨(R (R Z2891 u88 88) u104 104),Z7527,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4167 u14 14) u78 78),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1491 93),(R (R Z5175 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2356 109),(R (R Z6819 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3067,(R (R (R Z7663 u24 24) u88 88) u104 104),Z3067,Z3067⟩⟩,⟨⟨Z922,Z4494,Z922,Z922⟩,⟨Z1754,Z5366,Z1754,Z1754⟩,⟨(R u113 Z2552 113),(R Z7084 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,Z4580,Z971,Z971⟩,⟨(R u103 Z1809 103),Z5449,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2603 113),(R (R Z7176 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3726,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R Z1147 u88 88),Z4839,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2015 103),Z5711,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2770,(R (R (R Z7342 u24 24) u64 64) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z366,Z3984,Z366,Z366⟩,⟨Z1375,(R (R Z5106 u14 14) u78 78),Z1375,Z1375⟩,⟨Z2232,Z6410,Z2232,Z2232⟩,⟨Z2975,(R (R Z7580 u92 92) u104 104),Z2975,Z2975⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4233,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1564 29),Z5228,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u44 Z2440 44),(R Z6882 u64 64),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u126 Z3202 126),(R Z7692 u92 92),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3540,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1003,Z4694,Z1003,Z1003⟩,⟨(R u44 Z1832 44),Z5529,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2649,(R Z7219 u104 104),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z232 65),Z3767,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1196 u88 88),Z4872,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2044,Z5757,Z2044,Z2044⟩,⟨(R u63 Z2802 63),Z7386,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4123 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1411 u92 92),(R (R Z5128 u14 14) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u44 Z2254 44),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3000 63),(R Z7610 u104 104),(R u63 Z3000 63),(R u63 Z3000 63)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4302,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5278,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6958 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u126 Z3306 126),(R (R Z7731 u64 64) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3593,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1042,(R (R Z4763 u14 14) u78 78),Z1042,Z1042⟩,⟨(R (R Z1870 u104 104) u108 108),Z5589,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2670,Z7248,Z2670,Z2670⟩⟩,⟨⟨Z296,Z3825,Z296,Z296⟩,⟨(R u93 Z1293 93),(R (R Z5066 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z5863,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7509 u24 24) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z524,(R (R Z4147 u14 14) u78 78),Z524,Z524⟩,⟨(R u29 Z1470 29),(R (R Z5151 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),(R Z6618 u104 104),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3047 u127 127),(R (R Z7646 u24 24) u88 88),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z894,Z4430,Z894,Z894⟩,⟨Z1723,Z5328,Z1723,Z1723⟩,⟨(R u49 Z2524 49),(R (R Z6991 u64 64) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3335,(R (R Z7775 u64 64) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,Z4796,Z1114,Z1114⟩,⟨Z1943,Z5659,Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z7315,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z332,Z3861,Z332,Z332⟩,⟨Z1351,(R (R Z5085 u14 14) u78 78),Z1351,Z1351⟩,⟨(R Z2183 u108 108),(R (R Z6186 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u49 Z2908 49),Z7533,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u76 Z546 76),(R (R Z4171 u14 14) u78 78),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5183 u14 14) u78 78),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z6824 u24 24) u88 88),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3079,(R (R Z7673 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨Z927,Z4502,Z927,Z927⟩,⟨Z1758,Z5375,Z1758,Z1758⟩,⟨(R u113 Z2556 113),Z7092,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3395⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36856 ok36856)
