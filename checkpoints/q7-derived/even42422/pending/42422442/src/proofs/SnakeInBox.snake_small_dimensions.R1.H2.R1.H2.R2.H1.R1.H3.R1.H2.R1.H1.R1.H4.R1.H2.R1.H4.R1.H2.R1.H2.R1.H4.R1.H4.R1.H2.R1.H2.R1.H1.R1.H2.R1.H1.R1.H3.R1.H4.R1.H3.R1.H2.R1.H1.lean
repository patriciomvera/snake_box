import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s33205 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 57349) (lf 57349)) (node (lf 4094009381) (lf 105564659515436) (lf 4094009381) (lf 4094009381)) (node (lf 128107132035269) (lf 1130512367248523272) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 9002947933666353479692) (lf 15638257863) (lf 15638257863))) (node (node (lf 40134926082057) (lf 13087473688) (lf 40134926082057) (lf 40134926082057)) (node (lf 93091568025198314593337380) (lf 16912449614) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7583965263) (lf 138001863180320) (lf 7583965263) (lf 7583965263)) (node (lf 62129856700463) (lf 1107967979624333334) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12147925139) (lf 954870334929666092) (lf 12147925139) (lf 12147925139)) (node (lf 4362543129) (lf 1135023662652096552) (lf 4362543129) (lf 4362543129)) (node (lf 9076798001593970114710) (lf 140754334580840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 1108015258624950304) (lf 2023543) (lf 2023543))) (node (node (lf 53330676293657) (lf 123155503644696) (lf 53330676293657) (lf 53330676293657)) (node (lf 140750441922748) (lf 8265096207105371308084) (lf 140750441922748) (lf 140750441922748)) (node (lf 12986944728738600452128) (lf 9076536749378697986056) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3547567) (lf 9076861041537218084932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 117659421818926) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 1130517865075179532) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957033582820) (lf 1098956382188863502) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1155085) (lf 13087703092) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 918828887084204072) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159329734856) (lf 1130534359360454692) (lf 123159329734856) (lf 123159329734856)) (node (lf 7584211053) (lf 9076870023447705403414) (lf 7584211053) (lf 7584211053))) (node (node (lf 10256777044238889312274) (lf 1135006073083625524) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 516123) (lf 8265006130714777223212) (lf 516123) (lf 516123)) (node (lf 778333) (lf 8559919828922833928200) (lf 778333) (lf 778333)) (node (lf 1112522164304265398) (lf 8781541981979301953572) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1026919682631049378) (lf 7084333434206809341976) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115943859833552900) (lf 918839882334961728) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 9002839845076273135624) (lf 1990885) (lf 1990885)) (node (lf 3260709) (lf 9076843033735778336848) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3162479) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664227982) (lf 112162400469046) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510062301381) (lf 1130534357884059662) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930605) (lf 9076626824669780443150) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 95667109314694) (lf 16912769148) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802505339063) (lf 1008905279020367912) (lf 135802505339063) (lf 135802505339063)) (node (lf 12544308438262509879316) (lf 1130517868027969592) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419347153) (lf 140748628738080) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 18143619768341) (lf 1080973874818842696) (lf 18143619768341) (lf 18143619768341)) (node (lf 8389140541) (lf 8264952088618760306734) (lf 8389140541) (lf 8389140541)) (node (lf 2056395) (lf 6789068426640514777096) (lf 2056395) (lf 2056395)) (node (lf 1711436585662906428) (lf 9076861025044543668262) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1035923583015338118) (lf 864774696573861912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 1080973869248528456) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258181) (lf 9002947931467330224136) (lf 7047258181) (lf 7047258181)) (node (lf 3522869) (lf 1153056760107286632) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (node (lf 925737) (lf 13422411848) (lf 925737) (lf 925737)) (node (lf 61028331806791) (lf 137998775877654) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104396091597) (lf 1153003977911222292) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 663561) (lf 5234819107) (lf 663561) (lf 663561)) (node (lf 31339772813353) (lf 954873077803057192) (lf 31339772813353) (lf 31339772813353)) (node (lf 65427317907527) (lf 1130531063107223622) (lf 65427317907527) (lf 65427317907527)) (node (lf 68727329415253) (lf 1062958370958917664) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 101715094462601) (lf 1080981571400237142) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362592303) (lf 8855401021365870575662) (lf 4362592303) (lf 4362592303)) (node (lf 16980353229) (lf 936823494652723208) (lf 16980353229) (lf 16980353229)) (node (lf 141304224686273) (lf 9002947957855609290808) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 31338833158153) (lf 11543085096) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 8855446078252865290324) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 7674485122781442850828) (lf 16443547813) (lf 16443547813)) (lf 3342661)))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 116559775957036) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 1130534357481406472) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 9076861010750892507148) (lf 16040911015) (lf 16040911015))) (node (node (lf 900803497552822404) (lf 878301993096364056) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 101716973740181) (lf 138552693194836) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223437) (lf 138004547862560) (lf 6510223437) (lf 6510223437)) (node (lf 110620845065368920025317422) (lf 7674674279463350894614) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12147957909) (lf 819750800632234030) (lf 12147957909) (lf 12147957909)) (node (lf 101717107974297) (lf 7084333445201925619756) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101255881) (lf 140754334613612) (lf 15101255881) (lf 15101255881)) (node (lf 974903) (lf 1108019656671526944) (lf 974903) (lf 974903))) (node (node (lf 1351843) (lf 819738698689347608) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 7896107283534492270646) (lf 565315) (lf 565315)) (node (lf 17248821471) (lf 7674593206973476683784) (lf 17248821471) (lf 17248821471)) (node (lf 3293449) (lf 8707800060372300988486) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 61026049810471) (lf 100067638165556) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162573) (lf 1130537656284774412) (lf 59928820162573) (lf 59928820162573)) (node (lf 131957033566408) (lf 7305649321597894688782) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 112711552835723) (lf 13087801408) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424767508519) (lf 864786790262095912) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167571) (lf 1130504672680280102) (lf 5839167571) (lf 5839167571)) (node (lf 62129722695761) (lf 747687700647411744) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118207768879251) (lf 900827140743299136) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548467) (lf 7822320301741961707564) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 639585916024897544) (lf 778315) (lf 778315)) (node (lf 7852597305) (lf 1153055656032239652) (lf 7852597305) (lf 7852597305))) (node (node (lf 1368103) (lf 7895990173451506008088) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 1008911876090347584) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 7674728314962298044424) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 9076861048134287851600) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074183301) (lf 3309935) (lf 11074183301) (lf 11074183301)) (node (lf 385069) (lf 123157516910646) (lf 385069) (lf 385069)) (node (lf 130306960629957) (lf 137998641659924) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623630630988) (lf 9002947934765865107470) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 122889) (lf 95668450738216) (lf 122889) (lf 122889)) (node (lf 100617327796375) (lf 918834384642424872) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916693) (lf 1130537659237564472) (lf 14295916693) (lf 14295916693)) (node (lf 1085498367919587536) (lf 1062950674377408544) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 31338296188951) (lf 1080976071694614604) (lf 31338296188951) (lf 31338296188951)) (node (lf 12953559221) (lf 7527136368864564609070) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 6789077433839769534472) (lf 6510321741) (lf 6510321741)) (node (lf 141304224719069) (lf 7305793459875714990136) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 31338833174565) (lf 900803493592891416) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035945575462789314) (lf 1008918473160114252) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693605) (lf 8781695088973470040072) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 1153056760509939822) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134610055) (lf 3473789) (lf 10134610055) (lf 10134610055)) (node (lf 3691421747) (lf 131954818023496) (lf 3691421747) (lf 3691421747)) (node (lf 61028197523471) (lf 1130511268676403222) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590573) (lf 140747420729364) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10134659219) (lf 123151745089571) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 1135017065582231592) (lf 35737953558553) (lf 35737953558553)) (node (lf 12618104422856248672278) (lf 1130538759688732742) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852433461) (lf 1044949469739221024) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268876937) (lf 1135039060579942512) (lf 10268876937) (lf 10268876937)) (node (lf 516143) (lf 7527091336166825705524) (lf 516143) (lf 516143)) (node (lf 6510338135) (lf 1098953083653980168) (lf 6510338135) (lf 6510338135)) (node (lf 141304157569216) (lf 9076861034940148318264) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 7046897705) (lf 12885426216) (lf 7046897705) (lf 7046897705)) (node (lf 12101532530700077006856) (lf 137999849668635) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7449944167) (lf 828739301008474124) (lf 7449944167) (lf 7449944167)) (lf 3293511)))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 1597573) (lf 1597573)) (node (lf 103915460010125) (lf 138550008840236) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012041) (lf 1130484879725854732) (lf 15638012041) (lf 15638012041)) (node (lf 1908841) (lf 1153003977508569102) (lf 1908841) (lf 1908841))) (node (node (lf 109961364447364) (lf 918841536568459288) (lf 109961364447364) (lf 109961364447364)) (node (lf 101716973625493) (lf 131956428636256) (lf 101716973625493) (lf 101716973625493)) (node (lf 7583965257) (lf 138005219033120) (lf 7583965257) (lf 7583965257)) (node (lf 1080995317913796782) (lf 1153030366324899862) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14295408773) (lf 878307492533633076) (lf 14295408773) (lf 14295408773)) (node (lf 864792845495992472) (lf 7084360466799689891884) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101239449) (lf 1130538762775740532) (lf 15101239449) (lf 15101239449)) (node (lf 7986667575) (lf 7305658340891777351716) (lf 7986667575) (lf 7986667575))) (node (node (lf 1351717) (lf 6420241640352802766872) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 963870381587415094) (lf 1663171) (lf 1663171)) (node (lf 141302345474257) (lf 9076545756577952743432) (lf 141302345474257) (lf 141302345474257)) (node (lf 3277077) (lf 9076861042636729712710) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971407) (lf 12080234548) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344237589254090412032012) (lf 137998239006734) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 7305658328797149446158) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758734477) (lf 1335374) (lf 13758734477) (lf 13758734477)) (node (lf 65424633159703) (lf 1008901980485435432) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 1130531060959739942) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 1098968476816801824) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118209782145171) (lf 1135012670153392192) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564843) (lf 7822338316140471222316) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 7674485120582419595272) (lf 1827037) (lf 1827037)) (node (lf 206716105719864) (lf 7305793449980110340134) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 88859811120682653817520134) (lf 7084360455804573614104) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172895966150788) (lf 8265105220901695832128) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 9076680864566774104072) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 1153055658985029712) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543577607) (lf 3375481) (lf 1543577607) (lf 1543577607)) (node (lf 7583834159) (lf 112163071557696) (lf 7583834159) (lf 7583834159)) (node (lf 8707854109071898132676) (lf 1130511268542185492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873101) (lf 1153049057485979662) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 663567) (lf 100066497314856) (lf 663567) (lf 663567)) (node (lf 7010591510958326464662) (lf 1008906378532012072) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14295802005) (lf 1130517868833275972) (lf 14295802005) (lf 14295802005)) (node (lf 7986913395) (lf 891820483057057824) (lf 7986913395) (lf 7986913395))) (node (node (lf 31337759285257) (lf 116561319460942) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685058221) (lf 900815588220796974) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 8707538817509052563464) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513899808129212) (lf 1153029269094957112) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2751782921) (lf 954846689524039704) (lf 2751782921) (lf 2751782921)) (node (lf 1035945575395639430) (lf 9298113888429124780108) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906709733) (lf 9076861008551869251592) (lf 15906709733) (lf 15906709733)) (lf 3408193))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 12282388627) (lf 117661435084876) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 1130533258909286422) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167084) (lf 8707800032884510294036) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161207443) (lf 810742501865848876) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 1008918473160097832) (lf 3825655833) (lf 3825655833)) (node (lf 14967038151) (lf 1130534362313244752) (lf 14967038151) (lf 14967038151)) (node (lf 139104664461525) (lf 1107999865461932064) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12684796045) (lf 98966247473176) (lf 12684796045) (lf 12684796045)) (node (lf 1581121) (lf 9298023803242437673012) (lf 1581121) (lf 1581121)) (node (lf 778327) (lf 6789140484234552836104) (lf 778327) (lf 778327)) (node (lf 1157563658807279808) (lf 1153030369411907652) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 11745468587) (lf 14227767336) (lf 11745468587) (lf 11745468587)) (node (lf 110514274869385) (lf 1130481580922486792) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986864231) (lf 7674584201973245181964) (lf 7986864231) (lf 7986864231)) (lf 3391821)))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 1597575) (lf 1597575)) (node (lf 1062952877763674276) (lf 109962840309806) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15772262603) (lf 1130494775330652172) (lf 15772262603) (lf 15772262603)) (node (lf 108807456308923179341512744) (lf 891790796242812942) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624254603) (lf 13087637548) (lf 13624254603) (lf 13624254603)) (node (lf 6936804533563976614036) (lf 810742494416699432) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 132505178579145) (lf 1130511269615927332) (lf 132505178579145) (lf 132505178579145)) (node (lf 131407344877742) (lf 8707908120375079010326) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1237015) (lf 954862087988478004) (lf 1237015) (lf 1237015)) (node (lf 516157) (lf 8264952087519248678956) (lf 516157) (lf 516157)) (node (lf 123159665344664) (lf 630578716770140168) (lf 123159665344664) (lf 123159665344664)) (node (lf 135805928259766) (lf 1153012775078117412) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 88255274414891845003001860) (lf 774702704026288152) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115943860034904130) (lf 7527172407557188288576) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876645) (lf 7674674271766769500168) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 1153055658313941062) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (node (lf 855780147877691534) (lf 131953475846196) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724082829) (lf 1130512367651176462) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 1153012773601722382) (lf 1941613) (lf 1941613))) (node (node (lf 9597698182) (lf 15033720928) (lf 9597698182) (lf 9597698182)) (node (lf 101717107957911) (lf 864790088797028392) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327672045637) (lf 1130538757541249062) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192074449) (lf 936839987327189024) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963870386017198226) (lf 109964249645128) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 2056363) (lf 1008900880974069804) (lf 2056363) (lf 2056363)) (node (lf 1827019) (lf 9076437670186895654920) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 8781587019075087368230) (lf 2056427) (lf 2056427))) (node (node (lf 127005338427527) (lf 819738700300075032) (lf 127005338427527) (lf 127005338427527)) (node (lf 98530627489893313900199942) (lf 7822338331533634011208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8929278100447367282850) (lf 8707754990291166740488) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391797) (lf 1153051262549065832) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764852231) (lf 3506553) (lf 4764852231) (lf 4764852231)) (node (lf 532525) (lf 123158187999296) (lf 532525) (lf 532525)) (node (lf 8707854107422429315212) (lf 1130534358286712852) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307900154029) (lf 1153056754067488782) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 270349) (lf 109962102112296) (lf 270349) (lf 270349)) (node (lf 9076653869361651826838) (lf 1080969471201902632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 1130537660042870852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880275) (lf 1107993268392067104) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330428900450345582600) (lf 963886881576763476) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16980091053) (lf 8855355985369596788782) (lf 16980091053) (lf 16980091053)) (node (lf 1843421) (lf 747672307484590088) (lf 1843421) (lf 1843421)) (node (lf 210014640521278) (lf 1153030368606601272) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 57727112241161) (lf 1134990677303214104) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 8855446073854818779212) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 9076897037348888281096) (lf 16443613413) (lf 16443613413)) (lf 3178821))) (node (node (node (lf 1677795335) (lf 3506559) (lf 1677795335) (lf 1677795335)) (node (lf 31339638464533) (lf 14227767374) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750412361) (lf 140754333909014) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007367613317292) (lf 9076861015148939018260) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10182836929063844724740) (lf 900827139401121836) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825639465) (lf 123151745400872) (lf 3825639465) (lf 3825639465)) (node (lf 14430036119) (lf 1130533264412213352) (lf 14430036119) (lf 14430036119)) (node (lf 1135041812513980596) (lf 1099005860212703264) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14765490316) (lf 112160387203096) (lf 14765490316) (lf 14765490316)) (node (lf 141300197744825) (lf 918833285265195060) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 8560027915313891016712) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 1153035866970128452) (lf 3350935) (lf 3350935))) (node (node (lf 15772016811) (lf 16912449576) (lf 15772016811) (lf 15772016811)) (node (lf 15638012103) (lf 1130493675550572552) (lf 15638012103) (lf 15638012103)) (node (lf 7986798631) (lf 8707691942095406694412) (lf 7986798631) (lf 7986798631)) (lf 3359055))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 286725) (lf 286725)) (node (lf 3020201997) (lf 109962706092076) (lf 3020201997) (lf 3020201997)) (node (lf 114912455598217) (lf 1130517864806744072) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 1153035863212032012) (lf 15638257831) (lf 15638257831))) (node (node (lf 79791760605869319544422404) (lf 107212584583192) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 93091568025198314593337364) (lf 117661971955796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 138001997414432) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449960527) (lf 140747554947094) (lf 7449960527) (lf 7449960527))) (node (node (lf 14295408787) (lf 1080971124496269356) (lf 14295408787) (lf 14295408787)) (node (lf 3825541145) (lf 1008923970718318632) (lf 3825541145) (lf 3825541145)) (node (lf 15101255893) (lf 1130534364192292972) (lf 15101255893) (lf 15101255893)) (node (lf 974963) (lf 140753326932000) (lf 974963) (lf 974963))) (node (node (lf 6510092321) (lf 131951596797976) (lf 6510092321) (lf 6510092321)) (node (lf 140750441922744) (lf 9298167918430513791028) (lf 140750441922744) (lf 140750441922744)) (node (lf 1585320401457250336) (lf 1153011673687425032) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3383707) (lf 1153051260133146692) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 3154436111) (lf 123156980039726) (lf 3154436111) (lf 3154436111)) (node (lf 42336231399437) (lf 1130531059214909452) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110461640) (lf 1107963581577822222) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5167751181) (lf 12215148598) (lf 5167751181) (lf 5167751181)) (node (lf 9002857885867424645268) (lf 1008900880973791272) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 131955422757064) (lf 1130537657895387172) (lf 131955422757064) (lf 131955422757064)) (node (lf 62129856913489) (lf 1153052356557783062) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 84023517546404981246148614) (lf 1135014320561684532) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 417835) (lf 8855301941074556616748) (lf 417835) (lf 417835)) (node (lf 761939) (lf 8707493781512778776584) (lf 761939) (lf 761939)) (node (lf 7986913385) (lf 8707908128071660404772) (lf 7986913385) (lf 7986913385))) (node (node (lf 1026915284114751620) (lf 7527055291976643887128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747322053) (lf 7896125303430559924288) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 9076626821371245559816) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 1153049061915164752) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3211631) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 12214452278) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323589) (lf 1130537656418992142) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722466349) (lf 8707745986390446866446) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 122893) (lf 16913031292) (lf 122893) (lf 122893)) (node (lf 101717107859607) (lf 1135006070465789992) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544308434414017740820) (lf 1130531062167699512) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303419314385) (lf 882806686598234144) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13745439023113) (lf 1135017070347386952) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074925) (lf 819750794927980590) (lf 4094074925) (lf 4094074925)) (node (lf 1126021967398977738) (lf 8707529810309797806088) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 1711436585126035516) (lf 1153052357631524902) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1035927981061849222) (lf 8265006119719660945432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 118210990497927) (lf 1135017065582280776) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047258149) (lf 9076734907762302648328) (lf 7047258149) (lf 7047258149)) (node (lf 3359031) (lf 9076870070726705397868) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (node (lf 925761) (lf 116561655005256) (lf 925761) (lf 925761)) (node (lf 44535523106831) (lf 1130493676490096662) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104396091565) (lf 828743699054985236) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 663585) (lf 13086867496) (lf 663585) (lf 663585)) (node (lf 31339772813337) (lf 963880277192015912) (lf 31339772813337) (lf 31339772813337)) (node (lf 52232641372183) (lf 1130533262130511942) (lf 52232641372183) (lf 52232641372183)) (node (lf 64329148440629) (lf 1071965570347876384) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10268893321) (lf 1135024766928781398) (lf 10268893321) (lf 10268893321)) (node (lf 532543) (lf 8855446057362144362542) (lf 532543) (lf 532543)) (node (lf 1810637) (lf 1044909887320227848) (lf 1810637) (lf 1810637)) (node (lf 141304224555201) (lf 9076734934150581715000) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 57728185999397) (lf 11677319208) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 9298167936022699835476) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 9076473701182937939980) (lf 15369543845) (lf 15369543845)) (lf 3162439)))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 1138821) (lf 1138821)) (node (lf 95119232770189) (lf 117659287601196) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638077641) (lf 1130537656016338952) (lf 15638077641) (lf 15638077641)) (node (lf 16577781959) (lf 9076897039547911536652) (lf 16577781959) (lf 16577781959))) (node (node (lf 109960357789828) (lf 864780748853870616) (lf 109960357789828) (lf 109960357789828)) (node (lf 134702322573461) (lf 123159664394326) (lf 134702322573461) (lf 134702322573461)) (node (lf 7583965261) (lf 138004682096672) (lf 7583965261) (lf 7583965261)) (node (lf 132507192090799) (lf 9076626829067826954262) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14295441557) (lf 864786796906020910) (lf 14295441557) (lf 14295441557)) (node (lf 106115288719513) (lf 783720898397323308) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101255833) (lf 1130537662861443182) (lf 15101255833) (lf 15101255833)) (node (lf 7986667575) (lf 140753863868448) (lf 7986667575) (lf 7986667575))) (node (node (lf 1368227) (lf 864774695634141208) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 918834384776822838) (lf 581699) (lf 581699)) (node (lf 141302345490641) (lf 8560036922513145774088) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326217) (lf 1153035867104346182) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3162467) (lf 1409359877) (lf 1409359877)) (node (lf 61026049777679) (lf 105565196386356) (lf 61026049777679) (lf 61026049777679)) (node (lf 59929625468997) (lf 1130538755796418572) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449976939) (lf 7674584203072756809742) (lf 7449976939) (lf 7449976939))) (node (node (lf 11610988677) (lf 13423370312) (lf 11610988677) (lf 11610988677)) (node (lf 65424767508503) (lf 900815587817930792) (lf 65424767508503) (lf 65424767508503)) (node (lf 7718215763) (lf 1130511269750145062) (lf 7718215763) (lf 7718215763)) (node (lf 7584194665) (lf 828752495148040224) (lf 7584194665) (lf 7584194665))) (node (node (lf 100615582834823) (lf 918839888039215168) (lf 100615582834823) (lf 100615582834823)) (node (lf 1548459) (lf 8855337969871575646252) (lf 1548459) (lf 1548459)) (node (lf 778267) (lf 6051171642093026263048) (lf 778267) (lf 778267)) (node (lf 206716105818216) (lf 7674674288259443916838) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 30239724216359) (lf 8855220865286147522584) (lf 30239724216359) (lf 30239724216359)) (node (lf 7822338331541218279556) (lf 1080969471202017344) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 8560172030501967134728) (lf 1892547) (lf 1892547)) (node (lf 3227943) (lf 1153051260938453072) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221666949) (lf 3342703) (lf 13221666949) (lf 13221666949)) (node (lf 7583686701) (lf 131953610063926) (lf 7583686701) (lf 7583686701)) (node (lf 121509793800333) (lf 1130493676355878932) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824881924623630630956) (lf 9076734911060837531662) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5435940873) (lf 107214061027368) (lf 5435940873) (lf 5435940873)) (node (lf 135801968418983) (lf 100060793061416) (lf 135801968418983) (lf 135801968418983)) (node (lf 117112149942421) (lf 1130538758749208632) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153054011731837136) (lf 1098979471933243424) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 31337759301641) (lf 1080976073842098252) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559213) (lf 8265006131814288850990) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 7231799291609604079624) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131228) (lf 7674728341350577111096) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 22542605918217) (lf 918817892102406168) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 1080976068271784012) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564549) (lf 9076842994153359736840) (lf 7852564549) (lf 7852564549)) (node (lf 3473723) (lf 1153056760912593012) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (node (lf 12282405043) (lf 138551887888456) (lf 12282405043) (lf 12282405043)) (node (lf 100949364644900102929465414) (lf 1130512368188047382) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307497500845) (lf 8707691946493453205524) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 138549404860456) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 112155421147176) (lf 4362543159) (lf 4362543159)) (node (lf 14430134471) (lf 140754334302278) (lf 14430134471) (lf 14430134471)) (node (lf 68727329169461) (lf 1062963868517138464) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12416393365) (lf 10200875032) (lf 12416393365) (lf 12416393365)) (node (lf 12953575607) (lf 7822239241346715402292) (lf 12953575607) (lf 12953575607)) (node (lf 6510338127) (lf 1107960283042938888) (lf 6510338127) (lf 6510338127)) (node (lf 141304157438144) (lf 7674737355146901635140) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 7046766601) (lf 13422362664) (lf 7046766601) (lf 7046766601)) (node (lf 114912455614661) (lf 138001057775643) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986815079) (lf 936825693675978764) (lf 7986815079) (lf 7986815079)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 130304812884133) (lf 98967723868206) (lf 130304812884133) (lf 130304812884133)) (node (lf 8560226109437932765320) (lf 1130485979237498892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584161865) (lf 747675606019473422) (lf 7584161865) (lf 7584161865))) (node (node (lf 80396297311661228071944203) (lf 1135014318682636312) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 134702591025317) (lf 138553498501216) (lf 134702591025317) (lf 134702591025317)) (node (lf 7584096337) (lf 17181925408) (lf 7584096337) (lf 7584096337)) (node (lf 1080995317913796782) (lf 8707800033984021921814) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14295670933) (lf 900827139937992756) (lf 14295670933) (lf 14295670933)) (node (lf 101717040857240) (lf 7379508371979579588652) (lf 101717040857240) (lf 101717040857240)) (node (lf 14295834777) (lf 140754334679156) (lf 14295834777) (lf 14295834777)) (node (lf 135805995245751) (lf 8560036937906308562980) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 29140078370853) (lf 6641602569237720039448) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 8265105215404137693238) (lf 1728707) (lf 1728707)) (node (lf 17248821457) (lf 1153012773199069192) (lf 17248821457) (lf 17248821457)) (node (lf 3162391) (lf 1153051260267364422) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (node (lf 105015105872015) (lf 116560312827956) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114947084) (lf 1130494775464869902) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 7674593210272011567118) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 1597518) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855654) (lf 1080959575597105192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134419) (lf 1130533259983028262) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363565) (lf 1107975676205760544) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118209782145159) (lf 1135014321366990912) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056383) (lf 8265060173910305767468) (lf 2056383) (lf 2056383)) (node (lf 1810643) (lf 8559928836122088685576) (lf 1810643) (lf 1810643)) (node (lf 206715971502136) (lf 8560181054193896308774) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 88859811120685952352403462) (lf 7527082313574408159256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 9298167925027583557696) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 1153029265873731592) (lf 1925283) (lf 1925283)) (node (lf 3178801) (lf 1153056758496673872) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617319431) (lf 3408249) (lf 2617319431) (lf 2617319431)) (node (lf 925743) (lf 12885540928) (lf 925743) (lf 925743)) (node (lf 8117504253868195217548) (lf 1130517865612050452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873069) (lf 9076861011850404134926) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2214699017) (lf 107214597963816) (lf 2214699017) (lf 2214699017)) (node (lf 9076653869361651925158) (lf 900825483422728232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443416725) (lf 1130531062973005892) (lf 16443416725) (lf 16443416725)) (node (lf 16577896691) (lf 936856480001851424) (lf 16577896691) (lf 16577896691))) (node (node (lf 31338296188937) (lf 117660831105102) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548469) (lf 8855337970971087274030) (lf 1548469) (lf 1548469)) (node (lf 15101305045) (lf 9076473698983914684424) (lf 15101305045) (lf 15101305045)) (node (lf 9335178535360133824700) (lf 7674737348549831868472) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7046766631) (lf 963853888912998424) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 8265105227498765598796) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 1153051256106614792) (lf 16443580645) (lf 16443580645)) (lf 3440961))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 16308953267) (lf 123158993305676) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412365) (lf 1130534358420930582) (lf 53331750412365) (lf 53331750412365)) (node (lf 8855504637150434525356) (lf 1153035863748902932) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 945853788350218387) (lf 878300894926897196) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 35737953542169) (lf 1080976068271767592) (lf 35737953542169) (lf 35737953542169)) (node (lf 16577716439) (lf 1130537660848177232) (lf 16577716439) (lf 16577716439)) (node (lf 139104664461493) (lf 140751447654432) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12617678988) (lf 100065759117336) (lf 12617678988) (lf 12617678988)) (node (lf 4362575905) (lf 900818886755680308) (lf 4362575905) (lf 4362575905)) (node (lf 778319) (lf 7231862342004387381256) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 8560226106682844512324) (lf 3187075) (lf 3187075))) (node (node (lf 11611234443) (lf 14362001448) (lf 11611234443) (lf 11611234443)) (node (lf 14027399367) (lf 1130484879457419272) (lf 14027399367) (lf 14027399367)) (node (lf 7449927751) (lf 8560036924712169029644) (lf 7449927751) (lf 7449927751)) (lf 3440973)))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 1062944631225090188) (lf 112161863598126) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980235) (lf 1130504670935449612) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404873) (lf 936826793187606542) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476787339) (lf 11678277678) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 819749693805658152) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 132506252353741) (lf 1130512369127571492) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 1153049058022850582) (lf 1974385) (lf 1974385))) (node (node (lf 47832447000599) (lf 954870335466537012) (lf 47832447000599) (lf 47832447000599)) (node (lf 499763) (lf 9297969755648862617644) (lf 499763) (lf 499763)) (node (lf 117661972889752) (lf 6124949611188743929864) (lf 117661972889752) (lf 117661972889752)) (node (lf 135805928128694) (lf 8560118002699601379364) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 99517413499013) (lf 8264916047727113371672) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926090784102505085681668) (lf 900825483825446976) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 8560117987306438590472) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 1153056757825585222) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3195245) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260774) (lf 138550545711156) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871749) (lf 1130517865209397262) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930667) (lf 7305739393590442262542) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 95667109314694) (lf 15033983072) (lf 95667109314694) (lf 95667109314694)) (node (lf 135802102669491) (lf 900818886352863272) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135043605) (lf 140754334040102) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363537) (lf 1044926379994693664) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7896026202252887867526) (lf 954873085252239432) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1126004373065187498) (lf 9298113870836938735660) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 2056415) (lf 1152999579059339272) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 1153035864956862502) (lf 2072701) (lf 2072701))) (node (node (lf 127005875298439) (lf 7896026202248525037592) (lf 127005875298439) (lf 127005875298439)) (node (lf 98531217785703672605851654) (lf 8855355999663247949896) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 1153030365385375752) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 1153052362060709992) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 3539321) (lf 2617434119) (lf 2617434119)) (node (lf 7583834157) (lf 131954281152576) (lf 7583834157) (lf 7583834157)) (node (lf 8707854109071898083468) (lf 1130537656821645332) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091621) (lf 675621310113693716) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 663565) (lf 109964249595944) (lf 663565) (lf 663565)) (node (lf 9076653868811560468630) (lf 1135012667535654952) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 1130538759554515012) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 140750642249760) (lf 16577880243) (lf 16577880243))) (node (node (lf 84122774184073) (lf 1080980471888609364) (lf 84122774184073) (lf 84122774184073)) (node (lf 2072765) (lf 954858784151945262) (lf 2072765) (lf 2072765)) (node (lf 14832804045) (lf 828737101985218568) (lf 14832804045) (lf 14832804045)) (node (lf 210014103650366) (lf 8560226100085774745656) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 3825541157) (lf 8265096191712208519192) (lf 3825541157) (lf 3825541157)) (node (lf 57729796874311) (lf 9298167931624653324364) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 1153055654153191432) (lf 15906676933) (lf 15906676933)) (lf 3195205))) (node (node (node (lf 2751668233) (lf 3539327) (lf 2751668233) (lf 2751668233)) (node (lf 64325255864357) (lf 14362001486) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465225) (lf 137999715434528) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 828744798566613014) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 918828892922937388) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3825639449) (lf 131948912164904) (lf 3825639449) (lf 3825639449)) (node (lf 16577650839) (lf 1130534363923857512) (lf 16577650839) (lf 16577650839)) (node (lf 1135041812513849524) (lf 1108013059601661984) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 120958896734348) (lf 10201186328) (lf 120958896734348) (lf 120958896734348)) (node (lf 106115624304824) (lf 7896125296833490157620) (lf 106115624304824) (lf 106115624304824)) (node (lf 1585320401457348688) (lf 8707601867903835865096) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3416479) (lf 8707908145663846449220) (lf 3416479) (lf 3416479))) (node (node (lf 8633859947400709554314) (lf 95669054717996) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13490512009) (lf 1130494775062216712) (lf 13490512009) (lf 13490512009)) (node (lf 6912794663) (lf 9076626823570268815372) (lf 6912794663) (lf 6912794663)) (lf 3408207))))) (node (node (node (node (node (lf 155655) (lf 3375445) (lf 155655) (lf 155655)) (node (lf 7315234853) (lf 112161729380396) (lf 7315234853) (lf 7315234853)) (node (lf 15638012101) (lf 1130531058946473992) (lf 15638012101) (lf 15638012101)) (node (lf 16577847527) (lf 8707908114877520871436) (lf 16577847527) (lf 16577847527))) (node (node (lf 110511187370119) (lf 878296495538143256) (lf 110511187370119) (lf 110511187370119)) (node (lf 93091568025198314593222676) (lf 123159530176596) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5436448841) (lf 138002668584992) (lf 5436448841) (lf 5436448841)) (node (lf 61030076637231) (lf 1153011674626949142) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 117110136283283) (lf 1135001675037114412) (lf 117110136283283) (lf 117110136283283)) (node (lf 94298575369917379513745432) (lf 1080981565829988392) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 14430150857) (lf 1130537662727225452) (lf 14430150857) (lf 14430150857)) (node (lf 7986896983) (lf 1108016358136594464) (lf 7986896983) (lf 7986896983))) (node (node (lf 303139) (lf 138548666662936) (lf 303139) (lf 303139)) (node (lf 140750441906360) (lf 8265006136212335362102) (lf 140750441906360) (lf 140750441906360)) (node (lf 1585320401323032608) (lf 6789149491433807593480) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3178761) (lf 1153055658179723332) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449468967) (lf 131953073193006) (lf 7449468967) (lf 7449468967)) (node (lf 59928820162629) (lf 1130533258238197772) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541542600) (lf 140747018076174) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11610988683) (lf 13087719478) (lf 11610988683) (lf 11610988683)) (node (lf 1499191) (lf 1080958476085461032) (lf 1499191) (lf 1499191)) (node (lf 131956429430988) (lf 1130538757407031332) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584211049) (lf 1153055655092715542) (lf 7584211049) (lf 7584211049))) (node (node (lf 10256777044238889312262) (lf 900827140072210486) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11584834534455200006170) (lf 9298023798844391161900) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761931) (lf 1152998479547695112) (lf 761931) (lf 761931)) (node (lf 7986913337) (lf 1153049058962374692) (lf 7986913337) (lf 7986913337))) (node (node (lf 1026919682161262724) (lf 783709903281045528) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907840344261) (lf 8265060184905422045248) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 1153022668803866632) (lf 1876131) (lf 1876131)) (node (lf 3326245) (lf 8781713142954398154832) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074117765) (lf 3244399) (lf 11074117765) (lf 11074117765)) (node (lf 3154485289) (lf 116560447045686) (lf 3154485289) (lf 3154485289)) (node (lf 114912724033677) (lf 1130538755930636302) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792429613) (lf 8560226076996030562318) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5435940877) (lf 94568939094056) (lf 5435940877) (lf 5435940877)) (node (lf 135802102669479) (lf 864791188308672552) (lf 135802102669479) (lf 135802102669479)) (node (lf 12544308438262509764628) (lf 1130533261190987832) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9445818464107210014928) (lf 936849882931986464) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 31337759301653) (lf 112163272900684) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107765) (lf 7896026214343152943150) (lf 8389107765) (lf 8389107765)) (node (lf 1810525) (lf 1153002877594271752) (lf 1810525) (lf 1810525)) (node (lf 14020088509751603462204) (lf 1153055656166457382) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 8486322024707295297670) (lf 8855301930079440338968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007083520135) (lf 9298113886230101524552) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852630117) (lf 1153035862943596552) (lf 7852630117) (lf 7852630117)) (node (lf 3424567) (lf 9076897092324469669996) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 11216124835161132335144) (lf 117661166649416) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 61028331806735) (lf 1130494776001740822) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057627309) (lf 1062930883167911956) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1204243) (lf 116559171977256) (lf 1204243) (lf 1204243)) (node (lf 3825655861) (lf 1008916274136809512) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 1130534361642156102) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389566549) (lf 1107994367903711264) (lf 8389566549) (lf 8389566549))) (node (node (lf 12416393367) (lf 1135030264486920288) (lf 12416393367) (lf 12416393367)) (node (lf 4228309039) (lf 9298167915131978907694) (lf 4228309039) (lf 4228309039)) (node (lf 2072797) (lf 1062924286098145288) (lf 2072797) (lf 2072797)) (node (lf 141303419248833) (lf 1153035866164822072) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 57727112224777) (lf 12080021544) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 8855446079352376918102) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 1153003977374351372) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 130303739125925) (lf 123156845821996) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027399305) (lf 1130538755527983112) (lf 14027399305) (lf 14027399305)) (node (lf 16577781927) (lf 6789077437138304417806) (lf 16577781927) (lf 16577781927))) (node (node (lf 900803497552822404) (lf 878307490654584856) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103916265447589) (lf 131955757547606) (lf 103916265447589) (lf 103916265447589)) (node (lf 62128917192777) (lf 138005084799008) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058031) (lf 8707745990788493377558) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136316053) (lf 107214061289518) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115288703129) (lf 8264925065921484406828) (lf 106115288703129) (lf 106115288703129)) (node (lf 14430052505) (lf 1130538762373087342) (lf 14430052505) (lf 14430052505)) (node (lf 7986896983) (lf 140753998102560) (lf 7986896983) (lf 7986896983))) (node (node (lf 1400995) (lf 900803493189976088) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 7896125297933001785398) (lf 1614019) (lf 1614019)) (node (lf 15101305041) (lf 8707610875103090622472) (lf 15101305041) (lf 15101305041)) (node (lf 3457291) (lf 8707908146763358076998) (lf 3457291) (lf 3457291)))) (node (node (node (lf 2483101701) (lf 3195235) (lf 2483101701) (lf 2483101701)) (node (lf 96218744414351) (lf 109963242962996) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132458639373) (lf 140754333827084) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040960235) (lf 8560027918612425900046) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758472325) (lf 13691543628) (lf 13758472325) (lf 13758472325)) (node (lf 30239992635415) (lf 95662746484776) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430150867) (lf 1130512369261789222) (lf 14430150867) (lf 14430150867)) (node (lf 7584194641) (lf 936838887815544864) (lf 7584194641) (lf 7584194641))) (node (node (lf 118207768879239) (lf 918841539252813888) (lf 118207768879239) (lf 118207768879239)) (node (lf 2056381) (lf 9298059827641410191404) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 6124958618387998687240) (lf 680011) (lf 680011)) (node (lf 1693418338862825528) (lf 8560118003799113007142) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 88859811120685952419553314) (lf 9297942723055982067736) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8412634141899923931268) (lf 8265096213702441074752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 8707745983091911983112) (lf 1892515) (lf 1892515)) (node (lf 3260711) (lf 9076870055333542608976) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 385065) (lf 138550679928886) (lf 385065) (lf 385065)) (node (lf 130305886822541) (lf 1130494775867523092) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 1153035863346249742) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 270351) (lf 98966985670696) (lf 270351) (lf 270351)) (node (lf 135802505322663) (lf 954863182198259752) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832803989) (lf 140754334187576) (lf 14832803989) (lf 14832803989)) (node (lf 1153054011731804368) (lf 1107986671322202144) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 18143619751945) (lf 1135019267223158860) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581245) (lf 8855301942174068244526) (lf 1581245) (lf 1581245)) (node (lf 6241820749) (lf 7674521149379438624776) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345131196) (lf 8560172056890246201400) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57727112241189) (lf 8855355973274968883224) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 1135019264605536332) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564517) (lf 1153049057083326472) (lf 7852564517) (lf 7852564517)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (node (lf 12148170899) (lf 13690847308) (lf 12148170899) (lf 12148170899)) (node (lf 100948774286038799349235726) (lf 1130517865746268182) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127393965) (lf 1153022669609173012) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161191059) (lf 138551552344104) (lf 14161191059) (lf 14161191059)) (node (lf 31339772715033) (lf 954875276826345512) (lf 31339772715033) (lf 31339772715033)) (node (lf 16577650899) (lf 1130531063778312272) (lf 16577650899) (lf 16577650899)) (node (lf 139104664576213) (lf 1071971067906097184) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416393353) (lf 94568200896536) (lf 12416393353) (lf 12416393353)) (node (lf 12953575599) (lf 8264961099116549947444) (lf 12953575599) (lf 12953575599)) (node (lf 794719) (lf 140746615422984) (lf 794719) (lf 794719)) (node (lf 1157563658807279808) (lf 8560181070686570725444) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 57728185999369) (lf 13690830888) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512069) (lf 138005084799003) (lf 13490512069) (lf 13490512069)) (node (lf 7047274567) (lf 1107962482066194444) (lf 7047274567) (lf 7047274567)) (lf 3408201)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 130303739076749) (lf 100067235512366) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 137998104789004) (lf 5302231115) (lf 5302231115)) (node (lf 7584161833) (lf 828740400520101902) (lf 7584161833) (lf 7584161833))) (node (node (lf 9597722763) (lf 1335336) (lf 9597722763) (lf 9597722763)) (node (lf 134702591025301) (lf 138554572243056) (lf 134702591025301) (lf 134702591025301)) (node (lf 101553901350691461298487368) (lf 1130494776941264932) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 131957436268718) (lf 9076734915458884042774) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 117110136283269) (lf 918833290969448500) (lf 117110136283269) (lf 117110136283269)) (node (lf 105565532897432) (lf 7527082324569524437036) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101141145) (lf 140754334695542) (lf 15101141145) (lf 15101141145)) (node (lf 135805189939383) (lf 8707610890496253411364) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88255274414894044227608610) (lf 7084324427007554584600) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 8855401025763917086774) (lf 1613893) (lf 1613893)) (node (lf 1153045214564942032) (lf 7231952413996934955016) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211543) (lf 1153052359779008582) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (node (lf 131404458746023) (lf 117659824472116) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082885) (lf 1130504671069667342) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 8560036925811680657422) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 14228676692) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 1135002771930857512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929188018558074372242) (lf 1130534359494672422) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107217) (lf 140748494503968) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 819738705199775878) (lf 918844286085726280) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1466539) (lf 8855355984270085161004) (lf 1466539) (lf 1466539)) (node (lf 1810635) (lf 8707502788712033533960) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 8560226090190170095654) (lf 2072827) (lf 2072827))) (node (node (lf 100617059360903) (lf 8264952076524132401176) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834058006599) (lf 9298239982621621616704) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 7674737322161552801800) (lf 1990851) (lf 1990851)) (node (lf 3244337) (lf 8781713156148537688168) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4764803079) (lf 3424633) (lf 4764803079) (lf 4764803079)) (node (lf 368681) (lf 116561118134336) (lf 368681) (lf 368681)) (node (lf 8707800064226900869260) (lf 1130531059751780372) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639757) (lf 1153052356020912142) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 106505) (lf 105564055535656) (lf 106505) (lf 106505)) (node (lf 9076653869361651925142) (lf 918839882200645672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330671253) (lf 1130533261996294212) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662547) (lf 1044942872669356064) (lf 16443662547) (lf 16443662547))) (node (node (lf 10330428900450345598996) (lf 131954482479182) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16980091061) (lf 918829986730311726) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 1153003977105915912) (lf 15101305037) (lf 15101305037)) (node (lf 210014640652382) (lf 8781541992974418231352) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 31338833174537) (lf 1008889885857792024) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453701) (lf 8855401037858544992332) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 9076870015751124008968) (lf 15638241477) (lf 15638241477)) (lf 3506497))) (node (node (node (lf 7305658333200028598407) (lf 3441023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 131955086458956) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843434573) (lf 1130537656955863062) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368015970476) (lf 8707908119275567382548) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1220629) (lf 819749701120606252) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 1135019264605519912) (lf 4362543157) (lf 4362543157)) (node (lf 14967038103) (lf 1130538760359821392) (lf 14967038103) (lf 14967038103)) (node (lf 139104664330421) (lf 1062977062656868384) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14765162636) (lf 105563317338136) (lf 14765162636) (lf 14765162636)) (node (lf 4362543137) (lf 7822320306140008218676) (lf 4362543137) (lf 4362543137)) (node (lf 15101321431) (lf 7305649318299359805448) (lf 15101321431) (lf 15101321431)) (node (lf 3195139) (lf 8707800059272789360708) (lf 3195139) (lf 3195139))) (node (node (lf 15772000427) (lf 15033172008) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 1130485978969063432) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927719) (lf 7231952416195958210572) (lf 7449927719) (lf 7449927719)) (lf 3457357)))) (node (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 1062952877763674252) (lf 11677581358) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1053954476615417994) (lf 1130511268005314572) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132506789388489) (lf 1044913185855111182) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624270987) (lf 13087653934) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759956) (lf 864785690750451752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 132506252353737) (lf 1130531060825522212) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946281) (lf 9076861016248450646038) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 47832446984211) (lf 963877534721294388) (lf 47832446984211) (lf 47832446984211)) (node (lf 499739) (lf 7527091331768779194412) (lf 499739) (lf 499739)) (node (lf 123159665246360) (lf 6789032397843495747592) (lf 123159665246360) (lf 123159665246360)) (node (lf 1112522164304265398) (lf 8707691955289546227748) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 125906229502117) (lf 8855211858086892765208) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 8265042170506912530496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 8707691939896383438856) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 8707908152260916215888) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 1071952929991475342) (lf 105565330604086) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 112713566560397) (lf 1130531059349127182) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478797) (lf 7674674275065304383502) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11678113930) (lf 16107462768) (lf 11678113930) (lf 11678113930)) (node (lf 105015777091751) (lf 918833285130780712) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262509879364) (lf 1130511270958104632) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419347177) (lf 1071947978161569824) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 963870386017198214) (lf 963880284506996808) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362575925) (lf 8855446056262632734764) (lf 4362575925) (lf 4362575925)) (node (lf 1728715) (lf 5534689829625983565832) (lf 1728715) (lf 1728715)) (node (lf 1711436585663037532) (lf 8707908129171172032550) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 819750800901554310) (lf 8264961083723387158552) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 9298077857433082495048) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315726437) (lf 8560226073697495678984) (lf 7315726437) (lf 7315726437)) (node (lf 3473717) (lf 9076897090125446414440) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (node (lf 925741) (lf 138551351017536) (lf 925741) (lf 925741)) (node (lf 44535523139655) (lf 1130538756333289492) (lf 44535523139655) (lf 44535523139655)) (node (lf 132507057823949) (lf 6789077440436839301140) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 270345) (lf 112155286634531) (lf 270345) (lf 270345)) (node (lf 1515577) (lf 918844280247222312) (lf 1515577) (lf 1515577)) (node (lf 65426781003847) (lf 140754334285892) (lf 65426781003847) (lf 65426781003847)) (node (lf 2007157) (lf 936857579513495584) (lf 2007157) (lf 2007157))) (node (node (lf 101715094462613) (lf 1135023665269669972) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564735) (lf 1080959575597367342) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 882780298318970888) (lf 16980353237) (lf 16980353237)) (node (lf 1720439936224313406) (lf 8707800052675719594040) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 2751766537) (lf 9298167903037351002136) (lf 2751766537) (lf 2751766537)) (node (lf 44535120453641) (lf 1080987063388209230) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 1153056753664835592) (lf 15906676901) (lf 15906676901)) (lf 3227973))) (node (node (node (lf 4899151881) (lf 116561319460899) (lf 4899151881) (lf 4899151881)) (node (lf 64325255864341) (lf 15033172046) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192783) (lf 137999849668640) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211023) (lf 936831191234117654) (lf 7584211023) (lf 7584211023))) (node (node (lf 10268876947) (lf 918841537910636588) (lf 10268876947) (lf 10268876947)) (node (lf 35737953443865) (lf 1008922871206674472) (lf 35737953443865) (lf 35737953443865)) (node (lf 118211661586583) (lf 1130537662458789992) (lf 118211661586583) (lf 118211661586583)) (node (lf 1103514964915290292) (lf 140753058463776) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 4362346521) (lf 116558433779736) (lf 4362346521) (lf 4362346521)) (node (lf 1153027620231151800) (lf 8265060178308352278580) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 12986944728738600452128) (lf 8781388844198808289288) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3449251) (lf 9076843027138708570180) (lf 3449251) (lf 3449251))) (node (node (lf 1417261) (lf 98967589650476) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 1130504670667014152) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 7674728317161321299980) (lf 16040927463) (lf 16040927463)) (lf 3457359))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315234829) (lf 11543363628) (lf 7315234829) (lf 7315234829)) (node (lf 13490495625) (lf 1130533257969762312) (lf 13490495625) (lf 13490495625)) (node (lf 16040911047) (lf 1153049057351761932) (lf 16040911047) (lf 16040911047))) (node (node (lf 83572078723204) (lf 878300893584719896) (lf 83572078723204) (lf 83572078723204)) (node (lf 101716973740197) (lf 131955623329876) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192781) (lf 138004279394336) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449731119) (lf 1153012774138593302) (lf 7449731119) (lf 7449731119))) (node (node (lf 10268876933) (lf 1135014320024813612) (lf 10268876933) (lf 10268876933)) (node (lf 106115288719541) (lf 1135030259721961512) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430150809) (lf 1130538762238869612) (lf 14430150809) (lf 14430150809)) (node (lf 974935) (lf 140753461166112) (lf 974935) (lf 974935))) (node (node (lf 319523) (lf 810731499300388888) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 7527172402059630149686) (lf 1597507) (lf 1597507)) (node (lf 15101321425) (lf 7305658325498614562824) (lf 15101321425) (lf 15101321425)) (node (lf 3211529) (lf 8560226107782356140102) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 7449468943) (lf 138550143057966) (lf 7449468943) (lf 7449468943)) (node (lf 44535388872717) (lf 1130534357749841932) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957033582792) (lf 6125057700878335901710) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13758472331) (lf 12886237248) (lf 13758472331) (lf 13758472331)) (node (lf 31339772698647) (lf 819750793317302312) (lf 31339772698647) (lf 31339772698647)) (node (lf 131956429430984) (lf 140754334023716) (lf 131956429430984) (lf 131956429430984)) (node (lf 7584211025) (lf 1153056754604359702) (lf 7584211025) (lf 7584211025))) (node (node (lf 10256777044238822162438) (lf 963877534855512118) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564861) (lf 7527172396562072010796) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 5534662808028219293704) (lf 778323) (lf 778323)) (node (lf 7986815033) (lf 9076861023945032040484) (lf 7986815033) (lf 7986815033))) (node (node (lf 8412526040113556504708) (lf 7822203197156533583896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 954868679756595264) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 7305793433487435923464) (lf 1925351) (lf 1925351)) (node (lf 3162407) (lf 9003074071839315427408) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 13221601413) (lf 13221601413)) (node (lf 4362461229) (lf 117659958689846) (lf 4362461229) (lf 4362461229)) (node (lf 130306155323533) (lf 140754333843470) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 8707800029585975410702) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2214715401) (lf 107213926793256) (lf 2214715401) (lf 2214715401)) (node (lf 135802102669463) (lf 900819985864507432) (lf 135802102669463) (lf 135802102669463)) (node (lf 14295916741) (lf 1130534360702631992) (lf 14295916741) (lf 14295916741)) (node (lf 1153054011731837160) (lf 1044936275599491104) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 18143619768329) (lf 954875284275494988) (lf 18143619768329) (lf 18143619768329)) (node (lf 8389107757) (lf 8264961095818015064110) (lf 8389107757) (lf 8389107757)) (node (lf 6510321749) (lf 675614713043927048) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719085) (lf 1153056755678101542) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2751782949) (lf 9298023787849274884120) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044231) (lf 963882476215320652) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693637) (lf 8707908112678497615880) (lf 7315693637) (lf 7315693637)) (node (lf 3277113) (lf 1153056760375722092) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 123158724870216) (lf 1466419) (lf 1466419)) (node (lf 61028197556295) (lf 1130504671606538262) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590605) (lf 1107966880112705556) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1543675923) (lf 116561319460904) (lf 1543675923) (lf 1543675923)) (node (lf 35737953558569) (lf 1080973869248479272) (lf 35737953558569) (lf 35737953558569)) (node (lf 12618104422856248672326) (lf 1130537660177088582) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389566517) (lf 140750776483872) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715094446217) (lf 1135039058432458864) (lf 101715094446217) (lf 101715094446217)) (node (lf 516151) (lf 7084369478396991160372) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 1071931485487104008) (lf 1826911) (lf 1826911)) (node (lf 141304157569248) (lf 1153049060304551992) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 3825541129) (lf 12214255656) (lf 3825541129) (lf 3825541129)) (node (lf 57729796874249) (lf 9298240000213807661152) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 738667307118886924) (lf 1892455) (lf 1892455)) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (node (lf 130303739125901) (lf 131952938975276) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 140754333794312) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 9076473702282449567758) (lf 15503777959) (lf 15503777959))) (node (node (lf 109961364447366) (lf 900827138058944536) (lf 109961364447366) (lf 109961364447366)) (node (lf 103916265447573) (lf 138552827412566) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223433) (lf 135247849324571) (lf 6510223433) (lf 6510223433)) (node (lf 131957436268774) (lf 1153029266813255702) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 12147925125) (lf 864790095440904244) (lf 12147925125) (lf 12147925125)) (node (lf 864792845495992472) (lf 8855220876281263800364) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101239497) (lf 140754334629998) (lf 15101239497) (lf 15101239497)) (node (lf 7986896951) (lf 6789149506826970382372) (lf 7986896951) (lf 7986896951))) (node (node (lf 1466531) (lf 1008889885857480728) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 8265060179407863906358) (lf 1630403) (lf 1630403)) (node (lf 17248821469) (lf 8781397851398063046664) (lf 17248821469) (lf 17248821469)) (node (lf 3195157) (lf 1153049061244076102) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971431) (lf 112162266251316) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928551661581) (lf 1130485979371716622) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 8781388847497343172622) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 13691805772) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307581975) (lf 963865983540641832) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916691) (lf 1130517866820010022) (lf 14295916691) (lf 14295916691)) (node (lf 7584161873) (lf 1044925280483049504) (lf 7584161873) (lf 7584161873))) (node (node (lf 118209782161559) (lf 105564055650368) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564851) (lf 918828887218683948) (lf 1564851) (lf 1564851)) (node (lf 12765570287955020955674) (lf 6789041405042750504968) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 206716105818168) (lf 9076626837863919976486) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 88859811084653856798556166) (lf 6715425574329711493144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 9298113881832055013440) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 8781532959386884407304) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 1153052360450097232) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 532527) (lf 109964048269376) (lf 532527) (lf 532527)) (node (lf 130306960629901) (lf 1130504671472320532) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091627) (lf 8707908115977032499214) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5436088335) (lf 107214463729704) (lf 5436088335) (lf 5436088335)) (node (lf 135801968320663) (lf 963870381587218472) (lf 135801968320663) (lf 135801968320663)) (node (lf 16443416773) (lf 1130512371275055172) (lf 16443416773) (lf 16443416773)) (node (lf 1153054011597586640) (lf 140749836845088) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 31338296188949) (lf 1135019269370642508) (lf 31338296188949) (lf 31338296188949)) (node (lf 16980123837) (lf 9298023799943902789678) (lf 16980123837) (lf 16980123837)) (node (lf 8389369941) (lf 8559964864919107715080) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513900345000124) (lf 8707746009480191049784) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3825541159) (lf 9298077831044803428376) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 7896161338824648720460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 9003074032256896827400) (lf 6778560549) (lf 6778560549)) (lf 3375425))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (node (lf 16308936883) (lf 116561923440716) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929465358) (lf 1130531059885998102) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368016167116) (lf 8707754996888236507156) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12013723795) (lf 783720897659125804) (lf 12013723795) (lf 12013723795)) (node (lf 3825655849) (lf 963882476215304232) (lf 3825655849) (lf 3825655849)) (node (lf 14430134423) (lf 1130533262801600592) (lf 14430134423) (lf 14430134423)) (node (lf 139104664576181) (lf 1098992666072973344) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 828746454143238280) (lf 95667712540696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819292335) (lf 8265006135112823734324) (lf 12819292335) (lf 12819292335)) (node (lf 6376054863) (lf 6125057697579801018376) (lf 6376054863) (lf 6376054863)) (node (lf 141303352131776) (lf 8707755023276515573828) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1400875) (lf 639016) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 1130480481410842632) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 6789140486433576091660) (lf 7047274535) (lf 7047274535)) (lf 3375437)))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 846771849111306380) (lf 105564793733166) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5302214667) (lf 1130493675819008012) (lf 5302214667) (lf 5302214667)) (node (lf 7047028777) (lf 882783596853854222) (lf 7047028777) (lf 7047028777))) (node (node (lf 11476770955) (lf 11544059948) (lf 11476770955) (lf 11476770955)) (node (lf 134702322458773) (lf 783720896249823272) (lf 134702322458773) (lf 134702322458773)) (node (lf 123709085556937) (lf 1130504672546062372) (lf 123709085556937) (lf 123709085556937)) (node (lf 131957436235950) (lf 1153035863883120662) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7822230218758660702340) (lf 107214463942708) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105565532881048) (lf 7822230229749414133804) (lf 105565532881048) (lf 105565532881048)) (node (lf 123159665344712) (lf 5239505895649074839560) (lf 123159665344712) (lf 123159665344712)) (node (lf 135805928259798) (lf 9076545771971115532324) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 88255274378863047984037892) (lf 7527046284777389129752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412161093) (lf 9298167919530025418806) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 7305739390291907379208) (lf 843877) (lf 843877)) (node (lf 3277079) (lf 9076897071433748742214) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 123157382692916) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323595) (lf 1130511268139532302) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224444023324234301610) (lf 8781397854696597929998) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95667109314694) (lf 14362894422) (lf 95667109314694) (lf 95667109314694)) (node (lf 101717107957927) (lf 819754091852234792) (lf 101717107957927) (lf 101717107957927)) (node (lf 1744981) (lf 1130537658029604902) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 828753594659684384) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 963853893275631750) (lf 918844288233209928) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 2056371) (lf 9298077842039919706156) (lf 2056371) (lf 2056371)) (node (lf 2056413) (lf 9002650693891923230728) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 8707800042780114944038) (lf 2056435) (lf 2056435))) (node (node (lf 127005875364007) (lf 7084369463003828371480) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768226848834) (lf 918844280381472840) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990819) (lf 8560181037701221892104) (lf 1990819) (lf 1990819)) (node (lf 3375413) (lf 9076861061328427384936) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 7583670313) (lf 117660629778496) (lf 7583670313) (lf 7583670313)) (node (lf 8707854109071898132620) (lf 1130533258775068692) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639725) (lf 9076897040647423164430) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5435924489) (lf 109955994943523) (lf 5435924489) (lf 5435924489)) (node (lf 9076626847213796245654) (lf 1008911876090232872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704470204565) (lf 1130534361507938372) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662515) (lf 1062957271447273504) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330428900450345598984) (lf 138551552344142) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1548461) (lf 7822338317239982850094) (lf 1548461) (lf 1548461)) (node (lf 16980386013) (lf 738665108095631368) (lf 16980386013) (lf 16980386013)) (node (lf 210014640652350) (lf 9076689898154307928120) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 57728185999399) (lf 1080947480969461784) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 9298122895628379537484) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 1153052355618258952) (lf 15638241445) (lf 15638241445)) (lf 3522881))) (node (node (node (lf 1122313) (lf 3473791) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 138552156323916) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 1130538756467507222) (lf 5436465229) (lf 5436465229)) (node (lf 9298226494919463764140) (lf 1153049057888632852) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46732801155093) (lf 878301994438541356) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638497305) (lf 117653516173352) (lf 31339638497305) (lf 31339638497305)) (node (lf 16577650887) (lf 140754334384208) (lf 16577650887) (lf 16577650887)) (node (lf 1135041812513980628) (lf 1071984262045827104) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14765490324) (lf 109961363914776) (lf 14765490324) (lf 14765490324)) (node (lf 11806208975238779568160) (lf 9298059832039456702516) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15034212566) (lf 7674584199774221926408) (lf 15034212566) (lf 15034212566)) (node (lf 3219847) (lf 9076734940747651481668) (lf 3219847) (lf 3219847))) (node (node (lf 11745452171) (lf 16107044904) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614601) (lf 137997836353544) (lf 114912455614601) (lf 114912455614601)) (node (lf 7986798663) (lf 7674674273965792755724) (lf 7986798663) (lf 7986798663)) (lf 3490125)))) (node (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 1062952877763625100) (lf 116559910174766) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679437) (lf 1130512367516958732) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461640) (lf 1071934784021987342) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 909820592747806859) (lf 12080930868) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 9002839869819446395028) (lf 900814488306286632) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1080987069898653896) (lf 1130533259848810532) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946257) (lf 1153051257046138902) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10256777027746147745798) (lf 1080962877555081268) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 516147) (lf 8264961094718503436332) (lf 516147) (lf 516147)) (node (lf 123159531028632) (lf 7674476113383164837896) (lf 123159531028632) (lf 123159531028632)) (node (lf 135805122822326) (lf 8560181053094384680996) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 810742502000967812) (lf 9297933715856727310360) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115941660810297348) (lf 9298059838636526469184) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 8781478916191355863048) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 8781695128555888640080) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3309933) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664260750) (lf 109963377180726) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871693) (lf 1130533258372415502) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 8781478919489890746382) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11678113926) (lf 16107724912) (lf 11678113926) (lf 11678113926)) (node (lf 105015777091735) (lf 954862082686615592) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544200348022960848916) (lf 1130512370469748792) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 132507057856721) (lf 1107976775717404704) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1253401) (lf 1080973872671359048) (lf 1253401) (lf 1253401)) (node (lf 4362575917) (lf 9298239971626505338924) (lf 4362575917) (lf 4362575917)) (node (lf 2056403) (lf 666607513789169672) (lf 2056403) (lf 2056403)) (node (lf 1711436585663037500) (lf 1153049059096592422) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1035927981531652258) (lf 7527136356769936703512) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217821735768159698950) (lf 1008916274136858696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7852597349) (lf 8707800026287440527368) (lf 7852597349) (lf 7852597349)) (node (lf 3506485) (lf 1153055660595642472) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (node (lf 532521) (lf 112163608428616) (lf 532521) (lf 532521)) (node (lf 52232238784583) (lf 140754333892628) (lf 52232238784583) (lf 52232238784583)) (node (lf 132507057823917) (lf 8707538824106122330132) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5436088329) (lf 112163272884264) (lf 5436088329) (lf 5436088329)) (node (lf 35737953558581) (lf 109956397858856) (lf 35737953558581) (lf 35737953558581)) (node (lf 47834326425623) (lf 1130517868967493702) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566579) (lf 1044943972181000224) (lf 8389566579) (lf 8389566579))) (node (node (lf 10268893333) (lf 1135023667417153620) (lf 10268893333) (lf 10268893333)) (node (lf 4362592311) (lf 1135002771931119662) (lf 4362592311) (lf 4362592311)) (node (lf 1810645) (lf 891787497707929608) (lf 1810645) (lf 1810645)) (node (lf 141304224686305) (lf 8781587028970692018232) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 7046766629) (lf 9298239960631389061144) (lf 7046766629) (lf 7046766629)) (node (lf 57729259986953) (lf 1135030259721961550) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 639588115048153100) (lf 16443547845) (lf 16443547845)) (lf 3293509))) (node (node (node (lf 4899282953) (lf 10939990040) (lf 4899282953) (lf 4899282953)) (node (lf 64324987297813) (lf 16107044942) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223439) (lf 138001057775648) (lf 6510223439) (lf 6510223439)) (node (lf 7584210991) (lf 1062931982679539734) (lf 7584210991) (lf 7584210991))) (node (node (lf 99516071190675) (lf 107213927071788) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362543145) (lf 1080980466318344232) (lf 4362543145) (lf 4362543145)) (node (lf 135804116066455) (lf 1130538761970434152) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041811574325428) (lf 1099008059235991584) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 6509830169) (lf 117657945423896) (lf 6509830169) (lf 6509830169)) (node (lf 1153027620231151800) (lf 7896161325630509187124) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401457348640) (lf 9002749773083725561864) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3482023) (lf 1153049061109858372) (lf 3482023) (lf 3482023))) (node (node (lf 3020251173) (lf 100067101294636) (lf 3020251173) (lf 3020251173)) (node (lf 14027399365) (lf 1130511267736879112) (lf 14027399365) (lf 14027399365)) (node (lf 16577798375) (lf 8707800028486463782924) (lf 16577798375) (lf 16577798375)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p33205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eba899c53908a113d627a84ef0a8544c63f18832a25f0374756512d844a06ba895c671225316bc37b512780e63f9a892c5df099e42ca7f4c38d1fd1445e1589116a24717dc27283bc8f13206c3c4512182c6429a16cc60b00ce0f3a16bc2d7065e0b6288fc03b21ed44762e98624a13f061484f5117830e445a88dc4f9079d04d60068009026944660048136a22f17bc02d81b087930e3c1e45115830e039c0a282a70362211e09187ad0f2f211c3cb503d8822023a151c06d07990a7e1518329053d3b1e039903c9d5f13dc1e44b719d5e2dc41a38b109d5f0d0419e833f163504f601d8087002602ca09cc13d002a04e2755d1151d563abc0f08ec69d5707940f68eaaa22b358c6ad81e31aad444e0c48045033d1bfe18182ff13611bee37f85a10df519e600d80a71fd919d633c859f0ce9444624b855508b5443e0ba80e91fd9275e88789d708ee2732887c48b0902272a886c5e3034d442e07980248997132c2a151098da61be2160c5df0df10aee16082bb0675441e883898290ff21fc0be88a6a20f05f452d510586de0b42881c0e9026d44064b7817f14452f26240849309162f220cbc185006208240cb50ff81d2045a87ec0e3019a03646f050fb82260a7287cc095016d43de04a80b28e3f1cd43b5471b8e3616a438f50f58cda1d9a879c10321d143c64c1817f152143be1b6904ca1db0ad4875c8750f8b215c3e250e98abe05da873c59d0d21439687190e5030625d2872c98121c705fc0be8a58a1c3025405c41f3831a07cc01250df8bfa1a3a86ec2a90361436e1b6837aa1b3088434950d7802e16e286ac5fb07770e2c1dd50d38c0e1a3a868c38b00be0ef2867c26b067543360678d32a197062c30485b881e303c427784b4a193182403281c0a1631824858479d8f3a217c3c347b5909e1ed2863c619035e431634a88328f6721743d947ff8fc61ffa437c86f10e22012861c7231919430667990bf8e4633d285ec3e707b6300285dc1f1047142e6664827918b542de3728c5aa16b1b9455f480990ae2022859c38d080e01041d74eef8e463bba858c6b30d1d1b662dc87370db2150a857c4050c3d218e2fe86208ef7218c3bd881f0afd2156433872f0efb1df442a50ad8a961cf21cec38907390ede1c583b68fc721743f14ea99d523aec0e38eae9d53077c0e98ea8a1570aa456350a9830a065a853c063011139760a6814702a63972852c2390d25428e1a2873ea1430e242e083e10739427e13c85c3006a066284ec1f1013602da84dd09b01b6030c70d509b9bbe03446f546f18dea1d3a376c6f10dda16e284cc7070ea9425e1a386470e85425641288270fa91d462b08750870b1cd43a787510da617642dc4383831200fc2f08293034902461c283270705023e0488009011d1dde02583aa8eeb006c00a80b8800f001c3bb8774a12718cc20e5091813210e4059508f8b0242363ad908b9fb620723ccc8570f3142262ea83a8a10f062c16181c2a10b170c0cb5065871e4192841c4d30a31420627b83cea0ff180c0e15069859e41a2116c09b045a02da83ec5d30c4141ee139833aa0f309ac16950778096045a83ac0e902751f1e42387c687970e3c1e55073895a150a838c3ef20cd41be0f882168f1f217c3c7484190ba2102836c5e3009a0eb23efc81b0fbd41ae42f879ca0d31b4c38e43cb89f20fcc1e550678c024172832c4f907e60f3a831c0eb06751e9627b871c8ef31de43d25061813a02e282fc38f079541761c783cca0b3181c307823a9fcf0e3c82c47fd9fce1ff282dc62d0d1d416630783cca0af18340e141c58316071282ac0e90269414e2ac8fcea0a30d5c7e6504f8222040c012504d83e208fa7e6c55f1f99412e30583d1871e0f42824d0390b01411e1c7860f07a141161a68380a087155424b8452907b0d3c1c047f990e21fe23c8c8470f211f06427883c8f031e043e050418aae0d5481fc7350ea11f6e42f87daa07b183c0e1503b907a213c3ee480d90e220323bfc77f0ff940e67ef881e9023209c40850378ac640d61a68178a0671f7c40d87a2a0630d2c8044fd18ac63f42816c565205940be3ed885f106940b61ad8178a0571b9c1a28740a047126c24b8555204540a61a6837aa04f18b433850258f76215c4335023a0463f44595825515cd408e130825d1fa22a7a36ac7370daa150a810c1f1047518a62ce87188c4f189c2ce8628a03f16a42d7868ea03b16742cf868e9fc715cc7f1501b8c0a1c6280ccfdb10c1405e2b9867d0ea940561a5837aa0270c347ec501185b6403e19a8242a01b02b40bc500b831a063c19d5007a00e0dda804c1f10439401e7e9875aa00b106c2a150038e6a0d643368752a00301a405c47838f061f0c15a4fff9fe60dda7fec7d10f7321943dc4ffb87220e4c2a14ff9895213027fbc26b1feb07c41a8833a9fe73f7c3e84ff192ee28b47f7c353021205da7f6c17902ea0d4c08b4feb8ba6187a7f4c5df075d1a5e3cd869590ba1e9a05fc6950b4e1a5a05ec0bd002602fa3ebc7810fad20ae33e85730e121d523b9c7731056166a7f3c84d10ed3f961298a189fc719f43ad4fe181d200927efc86510c53f7603080b89fb721c44374fd986920dea7ebc35104313f562cd883310ba20aa7e9c86f10e21f3a7e8c0b11f9f0d5c0bc4fcd821605da2c2c41908a1160e2c285210b05) (ReplayFast.packedGroup 6 0x132626684c88c631834834420f86160dea04bc33b041e18c404b437d86d60df2902c0e920ed480e1358298a40307e42dc51ff8e0e274a89cd1392315135e26b83b0a3fb18d404bc09703f547ee25b8518a3f34074431514f8bfa453a8fbc56323a947d625b8037073d428621290a0a3e7174431051f18aae1d2a8f7c36d06fd47b630383d0a287015c8a150c5a37e1abc86251eb883e0e628f4c2a50275041608280f2a36b00cc8da51e78da646928f2c5cb073d478e08d8a3ea3c340bc1cc51df82360ef28eec4d1075d476e11181aea3b317541d651d78bfe18928eac34d02ed46ee15391baa2e717fc8b951d38bfe45228e8c27101e5448e8918f1b03a63c3a5dcc4bb1771473e89c83bca39b135c7f451cb80ce417a84cc0672131472620d809ea38f326c2a1501186de40428e2d02f2379431686291bca38746f42e08037106a1f6c1cf51c18bda0eea8dfc057044617bc0d751bd8b8218628ddd0d5237344d48a351b5884e4282897d12f21a946362ed83aca3130dbc1694f218d6e189a717c36d205138a67178e2908ca3c828b2c1630111450e8dc85fb044644ba89fc765012144de2ac81749c5f118c2308e2ea25f1fac3d881aea24707a40e78f12a18f18240e050af8c1e0f3a84cc601079d42162f790c6a01b16f48c648718be644fa432c38d2369215e0b59136909f1a848a1484d80a644ba418c05f22c920be1c59122904f017c8c44825830a4212378c7350de1206e2b890989033175485748178ac640320cac185032906660c2819887330e241cc439b87120e6a1d0c389074106ce0c381b2877b0e2c1de41af830e06ba0d6c18703590ee61c583b8877f0e2c1df480b904e20923fbc82710151f3641387f68f171f343c547e990361fa2049c84d01251fd642687f48f77215c3dd478d90ca1e323f8c8650fe11f2e43887ca8f8721c43e14803909e200a2cdc8310b352056417859a8a5f205c2974813903214ba3e5c8130a5d1e3640a852e864b1f2c19240938f1a024a895c7470bb244aa8dcc5fb00be118c1dd51b78c0e0f228c5c0592315451e02f914685470e3c151510d831244320cbc5c9032d03c61c980f0a1ab017c86a50938722424a3a8c7350ea1427e0f1909e8eef0e343bb501586da40521e5c071079542261c69088a0cb01c4832422d80d608b20fdc18d03f507060c581c0837f062c0df441d872210720d3c189034d06960c481a4834306240d041a38312068a0dec18b03790eae1c683aa87630e341d846378e7218da3a7c7350e9d1d3639a874c8e971cd43a543cf871e0f3a13ac18f04e912d61c984b4833f06240cf47538e6a1d4a1d6c38d07590ea61c683a8a0af01bc82b44ff8c1613fa8a2c06f228941b61c6906ca007158480151b5888a0eb210fc33506620b4a10dc21b0656087a8d9c3f120b9431e0e990c6a3630fec8d7c0672193181c82e42d987f60e3c27b82d8a10318b43374ff78bb6420211ac36f1fed070e032818b219218241178235038546b613b8116a35701948ab47b18f9a1ec28c6c1e9231946a62b1841b08ad070e0e191a7856e0cea8d2c6050e2d431e0c382250d4a431a8d1d0c50c31468602084072241423e2b6908e901f14bc40784e8a33f021c8cec00b0175415e0c582cf20ad1e4e3c98832a3370b1418a519983160b1430681be8cf3158c33c51578316455a757c60b1d5d465e40f880790ca201a823c073208d1356076854289971354265439f87120e7a0d8c187036144fe0c3918b045644fa896c18722594656268816b0a35203e4078857102d464e03683d0a32317042f486a50c31455e3069156a31f183438b518d8d5618628c2c1672309446e3d8859b0f9a20c242fc07122351326264854289ff0e3c03884ff079d20b62cd884310be20b288ac05b222945c630083cd871e019c1e6503d82da40f241dc85f107521164278844a287081c2e3842f22d5211e02a814301ce211a8a0c16522e1211e15884e5108e451a756c4cf0a3538ae34487b10f9a212a6f8c5d509a2450a3e4c8710f920c926bbcdf11aee018471580cd1d5944be0c381d12281192e315864a9aef44bc6bb518b8be611a41dd5189854e451a8c3c169230b00f40444df19d5a033406c8e2b21c237c28c1c38f0c020ff41e64ec783163b1a8c0c15b011941fe0c5907ea2ff045c2af9034875f0e341d7517d8abe05d28bdc5d322f317fc3105177869a05ca3d9c33504711e9e3d987a6a2eb0cac11c51738c4a168438b485d8c0610248ae479390ba1e4a840c38d008e42028b8c4fb058e04e28b7c29509a61bf28b6c28f05120cea86ec18721b945ae315864ca2d3039c091511b8c020e3c1fc911a85730ae419d5167844202ea8b2c38b0562448c8a39135a26a1fa2840c44d0759112e225843d0a851b5e1c785ff07f24202166c6d706750b2e16582cd0675458e42f882d0b3545860c581c2a2bf18041f7915d8baa18928adc7e90d12206c42450dd8bf243728acc2250d11455e16281c2a2ab0e24017839ea2a7057483a51518d6217f4349514f8d62416a8a1c38d228544a6894866ea29b07e419d514b830e17e415881b0a2931b4c38b51438096450a8a3c1870bf606c28a2c603210d450e20283aea283088c0d7513f8fd244d40d7513d82da023a89dc0090032177c26783aea2731f6c3f2513789a60a5408b51359036)) (q (ReplayFast.packedGroup 6 0x4b0a970c7070eb14b7e10b92dd8bba069296dc2830f764b664338740a5af042414e52d586964a5a969c6e90e5d4b4636e829ca59f06ac15952cd84d21c240d582b30f8a21d49474b898e0e1c245c452cb882a11ba964c10d05394b1e30a872ca58b01ac0124b758dca1b9c5ba52c38cc640fa960c86b101615ea95fc709257b4a7494752bb8a9e40aa95cc2950df531d6605814718e94ade31f8a5ea56b0da450c52b3869e4a5a958c60b07914abe36a86fca55b1a1c3ad52ab8b4e187a954c873254f3f7c81552a595f61a1c55947fd8eb61ff423752a385420cd410c52a18a9e1b943a0529f822605da94ec72f25371df443a529981ea05da94bc36d07014a562ac91d4a5271c443ac52919fb64a3e1b3928d8e121d62945c603037d4a263be8866a50f00fc0464811902221e2942c7cd10d54a0e2f081a0a503219c3be8732a4ff10742a1527d8096463293dc5d90df216bc3374fd986d60c1c7ec527989a61bea93bc049033d49d608c870105a9483e2eb81a0a133156481a44178ab205e2192c07120bd0abe1b5830b06fd0ab62e79242840300fc0d141ff83b6490a08ec3fd2131024e074815f0086483a003c18507161e1c3c2906b0d2a1f8c854914707760ef410081ff055e0ab408e8325000e105c0494fe180d23f82939c5fb035d49c60758274a4df08dc05d526d80da4322935c6b90c45479625d91e490271dfc40952698bc60ffc432506980d641a2933c5af0df9499602281a2a497178c925520d80924832862c5cf2189498e2eb8862a4c3178c026921aa4bf070411a9160a10f01bc843525d8092178414b81a4a4b7011c1d551dd87da477292cc5c32485495e2f1804d0761495604c909283f718d40fd5253805e020a928c5af0b3e1bf2927c5c30bd21a949129242a49b03a41488116a49701341d7524989e213ac2a140fb81f60662780c3eb10c9374626887768b2f165c6e880dd1e01491e2e7839d2152107c0fe90f6a48b17542008864a473013490e51cd80964732432c04710c948de21987f51025487e2e69242a25b17d4896520d8bae481e14881a49f5309ec7d44fe780e2419a7dbc5cf07390fd630083f49f5317340cc4f91883218da3c8c26b05a903ee3c880fa9f03175420286249ed30a9c5634f418bae1892729c40b0c4d0fd61fa82a29a0f180c31247a18c1e0702108c28d0421165e68387a10076394c2cb8f6902da10447db81d31e823c9e03280869ca71e8401d85971ed205b47298f9100ce0fec0444e538f4200ec2cb8f6902da394c2f685fb1f6e3d042088e9d80ca0232729c5971ed2394c81e8fb69ca7165c7b4816d24723a7403280611e82394c8df869510663f147934e9d8f4200ec2cb8f6902da022491c87a107a610342038fa91f023f1474e88331e821a5402f9143035e394c11090f89f8f46740444fc58d5e0f6c30c4f279f523826206808e8f433824683840d0f41341e2cb913d1ed11e8606d8fa88b2f1e847d4921f0b2e10440308d071cf300ec0454d078f423ea406d8e088f43165c683920d0b2e104425345979f6e1ca47e291251f021e847c883d70b2d1e863d08f4100ca3edc7938fa9081a3f9a2cbc7a11e8201947db8fc71e4e3ea42c987291f8a44947c081e90b2e103491c91870942129c73c841f0d3600dc7e1c39d205e18623d0cfb71f8e3c9c7d48593081a1ca47e291251f0207a43d0804f00ce01847c88e5307ae21c47e147a19f6e3f1c7938fa90b2610343948fc5224a3e0491c91871cf21e847c883d700be42147e1cfc30d76129a3d0cf271f5210340f4859707961e848e54f278e523f148928f8103d2165c35783e1237a13344198e091e4e0fec7c88e9d1e8214d472991b180c202549034e9d87c21abc2668e09007646f441987e300ca48dc1dd805d1d3a058c0434f2783d21ca47e291251f02165c1f086af099a382401d8f271e824596032808a9e4f07a43948fc5224a3e042cb83e10d5e1334704803b237a20cc34a8535247a394c74e806122c9165e2cb8fb70bd217b47e191b11f21165e2f38411248a3ea42cb81db0c4a175c79352458822189c683c6c31f8d165e20885971e8217ec2fa8f91235e3f0a2cbc4110bce165c16e8d0700ca21749158f81230e447479380391cf20a7c7e2924104f212ec55d87a3157e0f543ef8f91074242bc24185031581490e01882032151490601b8279033148fe208803f224148f602d82a7036148ee27c91caa47317042df8f81224a3f1291bc06508c2118c7e190691ca514be404852ea46b17840d2523384d60dbc16a52318b3a4172917c351201148b609480f2a45700fc032921ca453175c0d15227852205ca912d06b106a1862911c60f23651de63f087790331488602f85fb22590846108819ea43f394c0678f00a43b180c2eb921ba2c207040d28235034548662f181a4a42f178c0d1521580c605840435183807e067a88ac06723051e8626d91151d391e463c887a0a4270104204808aa4230b7416b82a7159d483e2698116a41b164c7e3520b821248261a9856302ed46b601c85c30c3220d43ed906b073a42a420f81fd223d431601c839f033212dc8d645358bde431222dc5ef03b206ba22ac4550a6a116a8f4c695240e451c00d91e8a25f17ec02f822508c244ba903c5fb00be1a548b381aea38b19943645069846e431a266d1c52369) (ReplayFast.packedGroup 6 0x56c04353998bba08540d15397845611a450e4b5b89762d6a07dc5cd04fe03ea9bcc5df26f11a5e34b90a8a72b0f641dd539389ca254a9c8c5150a160f229c7c5bd03b218623d0c0730f414e361118a96a7170b440e79389854e2a9a9c3c6b9017d4e0e3528940855b00e42e7938305594d9e2ed804108064d9a9c2c40f0c4d4e0e819839ca44b49642e19224a7031af431051518c5a45429bfc27b15314df610b8674a6f30ffc9bc537b8c061882955c5d1255619ca9bcc4cf07514dde2d78676a6eb017c84253738c121a3a9b8c6b30c0a416a92cc1df24b14dbe02a83bca6db18b4865536b858a1c629b4c5db07fe4d9e22183aca6cb169c33b4ab785522ada24fc593093d4d8e41f87df073945a6028814322d14d8630181c0a6bf13dc16a535d83be489441246f18aba0d5437852618c1e01cc930535b852606829acc6510cba16e29abc18d031608e29aac32d02f14d4e816804326614d4628084ad0a3d4d3e0fb823ea69b0e341c88450a697152498553498cb6193c2dc46f38dde1bcc2dc53478ada4bd4845857ea68b16a42ce86fca68702b40bd53419ee636f41ec8f86a67f16a42d585ad0dfa43cc012533d87aa0f8c6cb533b8c5e107299cc35b0e9d4c5e2b29316a6631594998533382120a7a78acd7b1e46076478a42418aca4cca11ec241066208f297cc10b22f94b061a992f8a12f15249609096a66f1984228421f843e08ea969c75925360bd496953358ab23fba999c10926630d6c0bb532f86b640b42238750a65b02842194bc58dce1ba45e2528d8aae4a32995c67b03520db411d53298c1a06fa993c54b20554c961a78763055d4c8e1a7903ea6430d3c3b18380a63b0d341075305a60a219a989c7810e650a161a1819305f20a12987c7f1100e10cc29684c0a5f304240b952f38bba068a96bc36d2025499e2ec92670ce54a363b1903ea1d315443a15055836a0c4a7f8c2c300de4152532c349252d216e397929b0eb11ede050931c8e8b17740d04245a626293c97c8a69048a0b743a290e912ed1d1612282dd25f229a49898a4f10b609145328a03251a29ac1a39313149e152c16e856d0e8a28b41a492f3202621cc1978fdf0e821b7496b474585f227aa122d2f914d22994501928d14d64c4c527824512ee1d1453387b70ada3fc44308fdb251e28fc812c36b20513fc697c8a692626293c5328a03251a29ac122874514ce152c1a3902b212e4a8452f8a630ab63fc23dbc54b068e0c341858a2d13d628fc13481930dce40ac81282808e8b25dc50183470eca44fc186830b145a27ac51f826903261b9c14087b70f763f6c433874514be126c2aa85950ace4a3a122d2f914d24c4c527824521d305fc42dd13f14cd091697c8a6914ca280c9468a6b068e4c4c5278245147e0c1c9879321145a1eec373886725421d043a28a630a8a152c52f8a67206e0d343b280ad222643cc0bb88571e5109169898a4f25f229a45328a03251a29ac1a3870910b628b41a482450eca05fc533424593d64a5c1228a1890b743a4373826910b54c861a38307261e28b487486e7050943a607a80f714c60d34874531f886614a42bd531d81ea05ca987c307261e28b21bfc34d06fd4c6e3b08090a51b2994501928d068628b42b29313149e0d3c0bb92f914d21d843a7829501214be64f58a6504ae280a946d313149e4a3453292f8a633151c2bd52f98ec229a4501825713d54ad62f085dd0ea54ace1868090a51b4a349898a4f069e1d4433092b314d2286495a89eb0c4e185405f8fbaa5674acc527528da626297c97c8873251a299c5278763069e4bdc51f83670e120e041b68a190eae4ad63438a60a51b4be440f88732626293c1a785490ada15ec2438a690ec24a5c1c092b506d64a3451f530f832627aa946c56d25194be65328a0326324c4c52787f125f21d8c3b08a6714d215243218487261d4be69898a4f069e4be42b2874ea5f315949898a4f069e4be298cc0a120594be636e87b92626293c04882dd02ee03d414a8a2d050609a497c531394ca4c4a3a2c6470aa21d1298bc35b207d4c562a89096a6270964501531186b63f32987c433082a2982986c31f05054c2e20a8432a6131b9439753078aea165242dc2830e5e1e063c0885aa60b20242605303836a4412532ca652603097c4f546538cbe194c2dc52ff86c64b862b892e0a5fb1c1c97dc3630eb1083e1b5820ea5f328fc97bc36b070129965328a4ea5e73f649478a3e94cb29944bb8fd114be0d2c0bf8a6725e64b5450c838114c20dac05a84770ae610543438a3f08de1dfc43b928e9023204427452f38eca29a413089ea94cb3f4452f905114c6153409f8a6504ee3fc42ac8a67091204fc13b8ff10ab2299c7ec92f3147e20747ed92f58ada4a3a532d05114c628b497a8a6b0dd6299297ac34b0aca05dc0b59015143202443b0825314d129965168fd114be4144531854d06960d143a0886b14ca202c07a81770ab2299c24492f38ada15ea978c7090e5d29962a68867101213042548a650a16299c244886710d6202440584c10a4e15ea977c4a90e0e13044378758a5870d6496152ed8cfe1d6a975c5db075d4ba613486eb25b54a262a7872f25121d02973c53d08ad4b962ab874ea5c709a496dc34525b54b0e2ab92c290b315640bb472d8e121d6494d872c8fef1fdc42c52c38ebe))) (q (q (ReplayFast.packedGroup 6 0xd8c2b983771fa64a3aa52c11b1515528e4fa825514192ea65d49285174952862ec86708e3b183438e549f80de08f2a4ec18d031608eaa4dc1b5260601a411e549986a64fd4089948aa92f0a64a4281a2a92b0184870475d8e221d728a6c7392299524e2e886210b4e19c2948c8610ae64a42a04c7372811524611f82390c124582839c55b20e5523e00480baa8c7002c04341fba8c64ce204dc09b03f51b7e36f8772a687158c1a993428c531b4c31486f6a83b12cc2a14817a53e0d4c2b1920b102e19e4a0e93e0a91b15c438892930952046c408548ba90a499414c54899fbe4a82a43c7092511521614c85e1053951fe3f88807086214b425e4b4ba8fe2d2aa41c29b0bba5092a40c347254151f62b0947ca8ff093c1248b20a8fb19843a9547b860651e603d815884530d947ed87c304521f22a3bc061010d51d63058718a8e7183438c4b3d84a6092459e54719b0a35bc0f18d8aa8df2ac412a8b0ca8db149c40384c0a8c70a54998545d8ede40faa11c56526620a543a947fd8ae61ff2173c2e728ba2b5aa05c06100ca08e25e4d43517922962a00d40128152f7610a817a97932f2439a946317ba0db47fa828926612f764fa8bdd2845517e1a8828728bd2f765ee883d17912f76a318bc906620de45ee8663284551ae1d89257008e085a5eec35117ba1d32a33c5ab0b621a3aa2ec2ef060626f2a26c761287f198c98b5423849a51725e4d435179251341b68a58a7e7079c0f581d11e592f26a1a8bc914b1489e6e681df1b052f26a319467031651340f8835128b62f242d5860927e64b1491382169793518ca2681f1287e0c1ca33818b281e4584a0d801900ca508c252909b179235840648e1aa7e704049f994698a6e4f825c9c7071725519e1a89467070136d61eb8db4a8cf51340f8823920420d443b386b3245e086487081890032508aa32cd9303a63732a31d0152899518613582d0a8bf083419d545d84c22d8aa26d44d1445516e1a8810f015605caa2cc08728aa00f40b954579fb64a4aa2ac03b010d514e5fe81e91809514637b829aa89f427487c821ca89b09344fa544b8076022217ec2fd1b254f962af93e4a893183403581c0a88f17fc38c544586d24b828cfc061233d510e0329160a8474f7c345868d27861cdca1154418ae24bb2a1fc351064602c41488216a7bf197c9ef4157a4ea055aa1ec07d02b14fd62af93f485fb360c0e68dcc85cf0b9c17e82e915a10b9e4de82e7131d50ee1a08740a8731c7c64953f98a561d625eec293043108a6114875697932f249fc847717b92f4e2458bd2a7db3fec1c247518cc21d42956c573255921ee9f6887aa86f098c548543584be27d2a19c42f1e9550c62a28feea8430184045432381625082114c32304520acaa17cfdf0e854fce1368ff4a5131b949445285a62a4a149f95343821e4d0aa16c6f7053940ee81d864ca85704040878024a1f70d4c87d53f38aa2191c9f9542985d62922a13c33506564802a12c29b053a01240d1542386a23fd4805826f0b714f4603293d0a843158c0bd541fa7320a82a0ec1010049506e11d940f047d50667748d77039a3ae2a0bc177281a05e2a0ac1090541480680592010675504e1af8a48a8230114914540f80d64582a06c0430165502e5a5824d15ad5026137833aa80f16842ce871ca80b021c2095403808e0ec2a00c25f049e2ac29ffc5631de6111c0bc53fd888e12929fdc06503794fe60588bd887470e8c22853f7850e0cea9fac11302f54fce05193f188ee4c2a0fac1f51f214fbe1af8ffea7db1f5c1bb53eb86ae02c410e53e986ae02c4804463783ea18da94fc353253d4f9e29e8450a7cb0d4408980b102f543a631f90e8a7c71b848b153e186a605da9efc351033a4f760f88218a7871a2c34685b88e5b0d9c396538f8bde4e3a9d9c54709813f162f68fc4899b0f84266453587c214d233cc00b0cf14bb61b492ec8b9b17349d9539580aa4e529a5c4732695493e0ef924ea3b7015c8ed529386ce4a4a9adc06727853ede01c8fb6a4e7017c93951e58bc24d6a7f8c03723c905760ae8ff0a53f157c94f463189f618c28eec04b23b908460228210a37f074c8df4eaf871e3aba417c05d105d4f6e23486a10be6089c3158688a7b30d347e653c58bba4f1226bc5df09ad485e0269216a51b0d3c94653398aca4ce2857c073215d4436026910ca7af41b47fb8216a7ab05e49a980b2822304440bd52938ae24a4a9e9c56d0afd4f46030823ca79f0d4c7e6483d8ec220f29e6c57f21161d629e5c5230a420d8c38388110eb14b1611d823f012a4b129e4c34125414f1e332821ca78b011410a81a6889310ec224854288b7014c22d53c387ee39e29e0c5dd0426068a862c7db20d6431226bc04b09ad4efe01c85cf073d4ef603180e902b604ea9ddd3bb03d6074471a53bb9a5a074c69953b99a5a071c69551298bb244a29dbc747276b164c3b353b384fe06629d8c2770df54ebe3ed93a0a75b002482e53ab897609fc55f53a9a27641728d1d1a3035d40ce2e790328ef3173c01c8778a06700e4819487180be21c23bcd1e504fe1de29d3c0390b9e42a286bc01921ad40ce1ce9033215149062e79240a74b03dc0cc53a3883e4e862e0839c909b17ec426539f8c5a181c35a8692a09341243a1539da0721d0a9ccc04527314e062e89380a737) (ReplayFast.packedGroup 6 0xc2496444bd90aa50ea18ec6e50aa212a42b49319103a207c4038fdf097a1d0439e831d08421f2aacbc34b041d56561bb90950b05564e1a787610ea1564630083c8ab1f160c84a8230ab1b422c2c14f918caa3e42a2fc5690afd4c1695d86eb260943f61b493cc97bb517c29b8bdca13743f484d53b78d824eda29ac1d30a694ab61b492ac8b9b00d42e6549d8ba64deaa34c02d1aed001e02f8006a67f167499f51e980d247a2923c039248d4b16a4e92c4a5df15c4977521182324842824c54b20914b4e1b192d2a7ef0a44a3493f69e6b077c0e38f34ab174d1c4b9508d8ada42342bf43cf89f20f3aaaec38f03165572ac4c29b239a0a62ac3c3470e8156160f481e703b635e2a17d293147948b61a0942e81ff03fc91655658baa5592ac1d2f5148d5606267829caaff037c0678d389c97370c0638e4aaafb01bc8814d1f8192030c0688d1e9a2f038406d8d16879f01c41e74ddf8c1e16e268ccd191a5203546ef557ba96205e214bc56526620a5cabb5403889a500aaa1d5431a52038470d557983ca072c79a4bdd86a20a445ee426d84da1362abbc3550ea554b6a968878aaeb15b497d5573803600340595571838e07746c455638312558aa89c1832a2555be2b28752aadb0d8c847556b866a09aca0d53f586a64fd2257c3e7249d04162578104aad3198ca575453a8a6079c0f58cc2aacf50ac0bb5565808e0ebaab1c18d04312d5e2a4854716ad5586a91953784be54daaafc5dd0ced48b6259922caabb183c9ac555ba84a16a437b55598ba6175c14d554baa960eaaaabc5d5075d508e1aa9422aaab4d1c51e5553a0721d02aa8cd1d01b636624a3c5490a8e251aaa7c3550de61d4a9e6c56d279955360bf896aaa970d4c087804702e537ae6f5950581c654129f9d3f32a96074c0f48d84aa974fcc6c581cf1b354dde2d09376aa93158c228426da0da0a7a082c26d0209551e2d285b30ced55162ee8200a45b09b491653658b3a4d92aa1c0c901a2358208ac10d022a021aa19d4331eb94a8e1a892a2aa83176c1d454038bb6500aa9fc03d05415486a9082ff05d6279a68cc0c901863462885c16702c2442aa9ec0672a7700fc0455471807e50829fbc28d27ed26264c482eb131507260e4953d2a7607340f29470aa7b07240f681d728e154ee6b881d91e1d0726a9d953d03920784a38553d9e5a072c6cd553b9e363c4c0ea8d789bd754ec6f580d51ac154ee06d80e11a3154e62d484b4aa6f09644f055358a96152453b5533aa2e54aaa98c48f177954be27c85169d7b089c1118ebcaa5b202c2c0552baa3a2c2412a8aa8aa5316a42ce86f6a8a306240c79450aa4b5494a93c24f04be278aa92ca17049a27a2a28c5b70b4a51427ffd3c906823ffaa91c9e904aa2802a90c9e905de28f2a8fc8af11324c54461551d849228025e8c54b0a92151c5e8551b8af24392369c29d0da650b6a42942caa33202c2c1551784b2093c12f8a96aa2b0d1c944551382fe2232889c5b50b461bf2274c4e920551d1690b874522261152a88d2ed203243a2095c12b036a0b5aa87d11324ee05caa86c33b056e08e2a52d4a514914fb62b293ec97c7178437c4b8197022f8c5c14b818dce2e023cec0830f3a42a2a85c55f02f14b3ea7392cf0b713f1e0308fc6aa1301a409b54a980360034a5454a5a94a2602a83c0ab020e05caa82c0dd01b2347aa31c06128c602e2a47c00b291d540e0058009017150de01f8086816f006c00a80b6a59f435c00f80b6a1d709d419d4b3da86e2cf2237c573016a11ba092c3670e22049487592cea59b06f49fd806f02dd4a6e94d8730a5070b841b492cc86470d5c19141118abe0d5c0558110a21b07346de455ba5061d14889910d24ee156a5c0c6e5170153ee32094faaa030cf4141511b867a0cfc58c41ad830e446c0d654ff86821d0aa7ed02d26a64f5487b934e82433f6c090852b251d1b6630586d8a9f71b9c39f54f98cca4faaa7bc40d230d11be343846ea9eb002c00d8116a9e74cc49a98116967b2cf452c54f19fbe43a259ecb3d25aa53be548825314452cf61a69297167a2832a76d0270c5a439aa75c359067553a62ee866ea9cf007400b80b697c71ba45f154e586b219b4a5f9002a9c70dbc810500786c6401a701c3f70111349670180db01c23492726ce4d01923712701ce0301aa3712a70ce25019235b2a6fc5ad0b661a3a3aec76725a908a619e8230824b15c43ae412184d208a2002c125000a0482a6ec34521d111be20a847708dd43b608d90eca9b70d2c1c042298e1208a2118c363046153663e794d79fb64b825b1c67b04752cf612e8b3d16c5535630085b8a9a712a425f54d18da64d1438c423185ea0dda04dc231013543b61b3871121da4a4aa63c5dd298d533e0f89009299b0864a65c0452993175c0d254c7807e0692a62d01925c1503e301940ea433013490c54c38ba61be2a60c00d002a021aa5fc21d043248d60229234a97b51f43b74b938e122e4a41ec36d10794dce3169372a9771c2494e54b98b860662a5bd0e100da018420954b5847e08eca59c06b21c152c60098009016552be1aa86f50aba1d4aa56c6150e59156e2ad84590a7a13625dfc491177d528e1a9810929164b025e4cbc9294552ae1a490daa86b50d452c44e98a4613a26eacdd508ca34e2a54c0b302f5529e22386749fa7)) (q (ReplayFast.packedGroup 6 0x4da490b4305860a0f4c0474c698a6e4d52182c3332caa0184031806500322fd439c83390e6e0cdc0c48305187232b46358c6919c2175c2dc82390bfe088c16d8ce905622852634d65500c62fd463580650f8f32b419983370f8e05b465f47c785ba075c15382d113cd0c16b2a813f04ee0ccc030806300ca0ce419b965707ae596c16e82d12cbe075c6348827054e1eb43e38239060a093c5534c69865a0cdcb2e8c68acbf0cb419b8cab2cbb05a4b2c565b865a0cdc0b68169197a5966892829cacaf595419980610a76018c0328bf5067214fc11c96572cb217fc2fe92118a02596c5a2c333066e0b6c5a28c6518e6319c617822308d2073c5564b45968a30cc61a921118892d16b2e8ca9197232d427282ab044e2d12b2ed397198e3434908c1cf09ca4842b2dc537241a4f82b2cc333067208e461e8cb104464e2c1869524a71731bc6588333066e4e2c661565786660ce4b2a806100ca08e400c87390e6e06242dc819d202654cab2ac03f07a6022a311c6bf0c45594e670964d99a60f546765621854e0dd45625607865a14dc0bb4bf587a62fd4a9e964cabdb08945594bf597ea591caf68cd32c8e581aaf6cbf507ce588490b95bf2ca61c9c39195ed2c264da467956538a760e3c0c485370e7215042f186d9242e4da467a56218e6e5944b108cdaaca31c9c3918cbd2c263362b27c7231a151936315869d0c9959360c48bf517fe178c29d838f0a6e1ce42a086d9181a591c60283d32496133cb21c72318152fd6b2183e5031259346ef83d307c254f45fd87370e720e3c2dc86070a7614dc2a086d9181a300c199833707962fd416d82b118122fec19c83330476074cb22564dac860f941e992318bc217742ce85c107120a8c918804f00e201cc0338bf517f6301c6058bf10bde582c604862b0456166cb25d6291819166e0c386d10562166cb24c7b10365590eb239643180a0f4ca9e56478312175ca6a564387c60f4c19c833319da58a467f83cb18de590c7638cb10562582c67d823b03a259161128aa6ac8758a419983372c83449c16d535f9d8e4d7c857563f8d7633aab1ec0510296494ab1dc245190d58e606e8c829bbf1ce439b838f1bbd4f8e41d93e30c91560692584d12b0158de19683332c6b164cb19c37b0e3d58c639c86090d321a3c11b8c3d08c633b4b17c6bb1a0158b627d918f8e6e463a926c049249958aeb098cb72c521c8c65c56298e6e5882b13c723196d58965fd80dd18f951d639b9474ac470f5c7f856218c1613dc38b561f8b820f948aa561d8e46165ab0ad1bf225a5852b0dcce72c331c8c67456178e463432b0accf119be49b461d5369809a0ce41969368ac271cdc39a9612a3d3136c8f4507580d241d2b09c29317c55846355938eac1f32c439c8339066608e461e8699228658363038ce0ac171ce419c83330c0e49b411c8698a6d349a49b4821cac13037464356078bc603546118f0101c233b2b02c08302a6321ab01c7370e2e1c6426d82a5237158063838d14abff1c1c8dcd1b921a157f63618c0ea9ab1ce439b838f29a957ee0a89252abf31ce42a0853b0a6e336c667838f0db157de1228c80abeb1cdc39a86f6abe71ca467955f18bc61cdc39a95daabdf181460455ed8e6a1c8c66484cf2a514ed639a93b496a719f45a955eb8bde014c41988370d2a1f8c3c49147077a046c92955e9ab02492aaf3c42f0739576e26786f6a1a71ce4869525387ca494a3d2c38f0e721cdc0c485b90bc2579c3d295daabcf1cdc3d28cfeabcb0f7c1f28cceabc71c1c5a255e199ba0f6460749278e0e249aaefc32d06661cd41bd8768a88f1cdca2355dd89a61bdaad7d5af1996576e3948d10ab5f1c9cad755d999ea575e3938cc0abab1c9c65e55d3999a1c9c68a55d189f20c92ae7d5cf07b60f8466755cf99be0f5c66855cd8bc21bdaae5c4fb0e2d57261228c7cab8f1c4486855c5997e017c654523b87f648eaae1c59d0e2d57063028698ab7f1ce439b8189071a178c2dc55bd84421a62adbc7392b6e32a465e85ef232246f4663869b21a556de1c787390a821cdc29d8537031256dc36c85b90c0e56f43938cdaab7b4644addc7271a1956e6681919119a956de2ee85e12b6a17bc3948cb6ab6b4034ad9c7291a0956c62f685ef195956be3918cc8ab5b56b461c8c3326ea3102ad6c7e30d2a46fc65a918b195956ae63e91bf186156a66708cd307b23012ad3c5c10b7e336292bd24b092e495aacdc34f2b3554ee0e9805f2345483e10290a89acf015c0e982232345341e032953a90971634924484387aa10942e383bb00020e72146c5d7051a341c6ac428d8bae210c6b382250519210e2fe86b70c450a3631385d70d361af43618d651ac20a346af85c58c021892146c62b0bea017c23086891086212c424883b0f621fa493983bb039e0f546ad8d5d051a41b492581fd083e133c32685c51ad10a369069411241e0a340b951a38bde468aaccc3630a965662ad2c54727a5568e33f908ea0930d1c3209048ab4300bc2e3839eab3f103473c479d840a07743ce5235852648d28f5c517094212dc8f5518180c600f48c0559d854a451a3d3c05f044a44b43d38264a1a317ec8685363885e00cc9b1884eaa5b54b497d474d869e1d32acdc7630e9d43b613490ecab330d049e993cd103e20a47ef87d728761c941bb52c984d6) (q (ReplayFast.packedGroup 6 0x334c18284b718aa00dc2e3839f0fba1ed43ec87e3065a0cdc6808593276a1c7c35d869b06e233ec9b1918b184630f4a4581fd04ca08841129449196131469db8d008c6318c42e085bd2b4e33549db8cdc8c631a04270830518ca20d441988370fb61f8c3c4863119922fb466c81e9101e302c20682451919203e2f6802f22aa58f49b79395073a12a42b784150a9a203a318c7e30d02138418281890bc249743188c6719b632f46288e09081a2ffc02a802b1e8305440414e098fc61a5439c873711b616e430686051956335c86a868724e5319e92e85e10bda0c1439b87350dee12dc1cf961f000200dc1de8bf309b610348f585111c1131962f68681060a1cdc39a8c650bc2497431886190d364ed437b84b719ba333462f8037073e1f843c58c67181e1034665c2451925319e02a95fa8c6349742f085ed0d02138418287370e6a07a46658cbd189e00dc37b84b7073e1f643f18f410c62463c63384db00ba0ef27a0c5ed07660c1419983372b8a32a41de81d909b62ff438d966505a131961828cc903d23d02340c4e117ea0c14b09868119fa34442f695a718b232dc632883303a63d0630c869b276a344a632cc59196e017c2f687370fc60ef426d87170c0a4dd4685468189c21a046328c0d01ba3242632c305081a1a461228c908d032fd4182868118b21a446588c6518aa481c0b5859d1c12580c0e88c0498cb4934669469198b21a6c18285ed0d2232ac6328c4d0976470c0f58bfb081a44f2632c69118b205ac704962498b31cdc306936a8d23584cad3869b060a1a4435d8c6503a64dd4b018cd70b3a588c9038c5898cb17b43ed883503a61862348d613060a3d04b2e90d109b61c6c152960703a6451a340cbf5060a1ce439b93b51e8259842f696630e2e1c6426d84fb054a0b14632805f0d02434434887eb04425922632ccab189a31947f8805d239d598e9da860d197618143069613060a2fd49da8f412cc21a04152871b09b659748684681ac264ed4b03805f060a1a048e0965dacba1f92b03d65d0f511a0602f96132b4e17b49da830503661a04b0388352cbb1f6cb2e46818d02343ab03d607081a4844687566199a63154926cff10fb21a543f196610bce18343028cb119f6017c86890d509b6493438d56618e6e1c5c38c84db058a43446584f4197ea0c14903829102d6167418982c51c1259846028f41196159866078cbb03b2580ab03d6610c3149361528687036547ee5748ae10dd62aea8b1c03f21870a440b38beba982045a270cbeb09c22fd4b09840d2186590c60250c3acc613845f59669093a17dc5fa83052c0e481c0b585bb2186458c41a88330fb61f8c8aa882f096e493406e8c60a187481c2dd816b0e020ecc182853b0a7e430c2808c6f105e1f943ed91fb22a9430eb098cfd240e1674148816b210e430c65887d906261a5415281d1228d597e5e48ac097d72fac27051638d360c140f5861897d72fd45f550c38b960c147f8915518aa12dc9264beb860a09146438305048a584c86144e189c22fd4b1b8d0091d30c14a29870d881a58ea270d6692cc62fd427087272cbe170418286bb28a6331c9ba840d1a0e32a2270c5c10d3617dc238838b060a46f441a8833106e1f6c3f18789105e1c9c5f58c672cca2ff402a802f26de4e54929961f2742138426e854d082a1f2c40e966b0e1a333436086bb0b26331466388e90c56458ab35c17f0af959a65fa965119a5598e9da9662accf1cd43b35665807e1034890566397ea597c6805661981e076465d565f8e022584b0995d2acbb344c66e962318bd481e0249206abfb10340b4808c92c334043918d1292a7258433e895297eb102c5fa4f4183a2580a36fc6df0fb12fd65fa95fd0c4e175c93583050e720ce439b833303121b0c7a088db0b72180c11d8c6b19753d063618f410c06596e0e88cbaabfb2fd42eb926b2593037464552118d0e19fc5e04c6b844a2aaa5facbf50bae0ecc39c83390e6e14ec199853f007e103ca64926b28e2022c0318d070486435c2ff921097eb57f4729430587a60c1463592c920da2fd4b2b93c72bc1595eb2b83dd07b23342b2bcc0307aa2ffa5fac30507a64b248368bf518d6300466783e319be58e69e38ceaa59331ac1828bf507a60ce419996392b7e180c2fe86272592491411d80bd2c32595460180d117e159561ee80dd190958e66358bf5065a0cccaf296392caa0e049e3c593278d595639a8ceb0d861da2b1ccc6b2bca58e424d8e52ac730c1463595e5278e5782935c5fd24d55866b1c8c00a78f1cd49e355e58a8214dc229939908a14f1e3618766a593150429b92c9242e114c35f8458a5930ce419693c698d731ac1828bf52b52301467083dd19da49a406a8c2298d70c145fa83d3065a4e2c90c924b18d657941ef84cf0a0e339c964871b2c3157969c5832d099e141c60592c90e361c8c6064c6b97ea0c149c583d320da1f1c63595e50b26303aaf2c3df0b2633aa9c5d5e518020f5c5ff4c6b9fa231aa85ec6c1070131ae1e9832d0a6e05dca8781130a3d1f1e85e8c0307be337a182cbf507a600fcb2a830529924e2c670808f00ca018c3e38c6aa7170c1490c803f29925954030806300ca0f4c047938b2cae334a9c5c333067208e41eb8c3d1962088c0b6938aac9b573cb26565786660ce411c8cab186e088c0e989e2a6ab) (ReplayFast.packedGroup 6 0xe2c18287390e6e1cd40c4845f0a5e33b42128af511be23741ce8af30c7616e43ec869f0bce1a5467d8773219618146588cff0e1e451a297c45f08ba0754af2852f084a1aa4579452f8bda11741cd81d5060a1cdc39a86ab0d01117e22e85c7073600dc0ea83050e6e1cd434d845f0bda18648e18835096e12ec3ed90a10a5d117e34d845d0b8e18e41cd803703aa57941d983050e720ce439b832d19da109456e88df073a104c3ec87dd007e1f040d181fd22d633ec865821d2c1e46c4658445d87360754af283050e721cdc39a845d19de1774337869b08be33b42f68681a38612dc25d852f8dee33ca22ec39b03aa5794182845d0a5e1a043708bf509762b8447387cb19f2220c43847cb8e721cdc39a81892732177461185b90c3619ba370c42715da12ec68287cb229e33f2340c5ed0d021abc26646818736117429785ed060a2fd425d86af238514be39b87352b9911761cd80f503aa579418285370a7e13642f0961308ba14bc282850315ba2b942398ade8a5f0c1429786810e0e2b8c2878b0308e62bda340c70715dd14be182852f27321a0406d8c2a8d031cdc8e9918f0e2e32c4302912f19f514be67c91d30b2d117625b87390e6a17b48e1869b0d4619bc6848cc51a061d9c393850323ce165a1cdc1d52bca0c1422e84b70dc214bc019842715ba237c1cd85050a1e1f643ed8aef15e21a5441a870711d22b2434085ed099a11f45754ac98e721cdc39a81890bae16e42ff861b0cde165a474c30518a223a4340ccff231e1c6cace8cb08a5f1b84340925d08ba12dc0ea95e5060a1cdc39a8ac917c614bc31c842515ba0e64282850f0fb62bbc41a870718a2340467f8767234a1b22628c5ed0d5246f2297d25d15922f8c25b83050a5e481c2ee8cf91f8a20d441987db0fc60e7c1cc800108ee4702297d25d17ea2b2462893990a5d3146662872919f12fd6682939918512f8e2e085cb19f92b2602483b3299204344748871241a175c182853b06660cdc29f8411247e26348eb850105aa2b8c56391e30e2231da474c5d7060a1ce439b87350312109456e88df0a0a143c2dc8aef0bfe186c38387671a291b86340925d08ba01240ea83370dc233b490690fb29911b8634081d508ba579425b88e919de17b492e8cf30b96012418286ab0c3220d441987db0d2a4554601816915911176340925d03aa57941d983050e6a11746798be30dc230845fa841318a12fd692e8cf30e6a31745fa8cee98bb175c55ac7390e6a117c33746e1a4ba075467985cb2bca0c1439c83390e6e0ccc39a8189273233bc37085d7241a316c62e88ed0b72180c2fe8caf047633c41128ab498bb1ce439b8cf72bbe186c2dc86e511cd316e39a8c5195c2235e3728ae88dc30ecc1c5873519da104c2f686ab15c2235c5748add0c321b8431e8fd497c711745f1868097eb10bc5f6caf50dca2bb25f1c04921860754af288e924ba0124182816917c633b4208824519092f8e66085ed2b6a20cc34a8ac9810e01840328c3b019a56aa55ec0332bcd23a692e8cf30e721cd42ee866f240e330422f872919d9117e35e8cf688bb1a040ea95e50e721cd422e8425084e117c2eb887111064e6433788db8d7a30b2441c5d7060a1ce439b8189110616e430185fd196644bc68148838822236a438c78527320384603478581c22fba22fc427084a497422f852f24ba4e6466295b319f114be60d8c290e52308a22fd25d03aa0ecc1828735240e0a442ee8d0508be47ea22ec68103aa57941d9830515ba2bb422e920d08bf458c209445d83aa579439a8af50dca1a040ea95e50e6a2bd42a7830524ba1ce45f6878519fa17b422e8d05273217743378c290d36133222ec5c10bda1aa430c883510661f6c3f190a11086000422f845d077a12a42978ff88f97342c2308aea8f0b332446f87390e6e0ccc19b81890bae16e430185ff05a632dc68882a915911a060ea95e518a6203c3c2868115da1cd457a9613216d1e160ea8c53101e579418285370a7e12dc26c85e10f96584c62a8785189d203e212842718ae4e6460847cb95ba141457791d30e0e31723c2c7390e6a17b43c28c11099a1a6c354866f18ad1e162e083052732315c21291e120191a060ea95e518a61a0439b87350dee0754629832d066e0a740d2803f008a2fcc06b8c108d030cb429b8735066e14fc2ee85e1290a315c62d84d9084a2bb457a86eb157913860f58c0684cb0a9426d93bc83ab075413286810f0a1382233c4670f951e1634096368e1b20d441988370fb61f8c3c4880e8c630cb4199963289c31ca466641d589c22fd467f8cd30d020c1439b8333066e07542ce87170e32136c27d8c6f05a218c43868c048c6301746618305005e052c47480830f0a1f8c1de83b90be658c467d41d589c22fd467f86811986334c13283050e721cdc0c4863100920754306962d231e16e486b8c6f2bfa30140a588e90f6b236c286888283ab330c1828333066e32c40ea8c05081a599463782d111d23da20eac05f005e0754b01860519f621c461e87b50f0a58123dac6950fc6209c8a390d118de0a9426d815f20e918c66618cd30dba1ce439b832d0a6e0cdc29f8189053a136462a81a504fa12ec008803f157e16e4602860d03aa32c2132c68117ea18c4474863117ea1a0467e87350bc21cdc2708cff0dee314467c8be324ba))))) (q (q (q (ReplayFast.packedGroup 6 0x9c9d14883822a0624382ccd50bba5944afc46d9871e0c1439c85410a7614dc0c487052b7246442ee8ddf0db256dc68696132c9d1c164198695071e1ce42a0853b0a6e06243828d030bba377c36c8cb51a1a445c1e58c728e0b0c14352870507e62b9a43ec3f323f51c1641986950e0a203e1f991268e0b0ce4196833304761c14360821d19664d6c112845b180d1c161828cbb044a116c55583f7181d0ee608a8cdf2c8e33b41dc811519be591c676838f0e72150429d85370312178436c96132bb11b7e39c87352abd0ee6679839b8e460756b148cf4822b04540ea839b077233b436f8cf303d607a40e98c03198232bc8d590be8dbf07ac0f48c03070633021dcc1d5022a57942eb8ab50bae04541dc839b03aa0c1439c83390e6e0ccc29b853f031233bc4078cf10be618ac36f85b90bfe180c67a8caf0e0a3084a65823b044a07440e78c03198218f41c1920d187633cc62984d908d22d6a382c1870b8e0e2c55e87d90fc61dcc38290d08dbf0044914811503aa33bc4078cf10c5617cc1dc85c707360e2c1828339065a14dc39a853f043a220c660920d246a314c26c8cf309763fc44af887d0dbd220e2eb8011034a006419c833303ce073c6018caf0c7a08fc9b0480f822a075440786b719ed203e39c90de822b0e6c0ea95e50e721cdc0c48115101e175c2fe90d70b72004491481a511061a3c19c832d0a6e1adc10e80d1188e41a4b2d8c0f1fde5152441c7390e6a1ac433748498e720ce4199868f017e182411c480f822a0e6c42480d1187a41a465881d1039e30144078cc2909304541cd884901a2117c0f581e917e230d48d58383188a1c8c6214849873641a442481eb03d22fec4078ca89093074c1cd480f80c205b4a1b47e18c121a6222fcc3d03a630ca08ac11508be340c9cc80db184d117e08a845f0f170384604445f8772109431c845f022a0754af286c9007e1a6c18287390e6e06242eb94c90e1e118c620863d80c214dc3c5445f822a07541dc839b2bca0c1439c873703121664681842508be33ec2eb86ad12962eec2dc8603196a07442088c0888bf0ee408a81d52bca1664681842507660c1430886a917962eec2318413188200fc22f859d0346018419c832d21c2087222fc61103aa0ecc18295e51776104c1cd853b0a7e07a40e98cc7196a421c8d5850118e634342728bd4822b07541dc95e508c2045422f88490b3233e43518bcb03aa57941dc83b3022a118422f83051092166467c86a31782104c1cd8427184a1f840f48065198a05b4a2a45998e721cd4a74445f83aa57941dc83b3022a11841cd83050e721cdc29b87350a7e062434d845f2732177433b86cd0f9616643298939128a104c21381e91836481c1c184d9101e30a425d89508b330ee49cc87cb073616ac2cc842703d207ac0e98c1b17de30641c1860d18521c8c6154599877211849cc81d52bca17743e585c107360ecc1828bb7082618f401f839d034a1f6c2cc47cb81b6308a31ec5dd273200dc0198c110f96481c0f48c1a8b3311842f9830506661cd43f28801077612540278579286e404c3b5445f83aa57941dc81150d910ede2138944822b11842f983050e721cdc0c485d70c7a16e486b8945084a109c438869b08be220c0e08221022a0edc26d8707231e165a08ac4250022069418287370e6a1f943f387db108a1a242cc81151a0a497437b91f5101d0456212873512ae0c147f886e5101e45544a88115180d220e19c8333196608ec112890c90e31a9c4aa463d8bae118439c87350c0618f433788490fc30ce4199823b0fc12126212869f17951f8665986a7044a2d7231ec6030bae0c1439c83390e6e0ccc0c4869b0c361c3c212842708be32cc11d822516a1117e9cc88da87730754af287390e6a117c66985d70772335433786bd19b90ee622f8cd303aa334439c83b90d361a7c86f8cd68773075466887e119ae11843f08cd70be607541dc845f19a6175c66895e5060a1ce439b81890e1e18f42148849183a1fa404a83bb009e02e23f0c3b908be334c2eb81890e6e1ce42fe85b9002206948348cab21ae0e6c29b81d117fe1e2e7f794368c7b117c66985d703aa579418287390e6e0624387863d0bce17f43018cd7195618ac8ac463d8e721cdc39a85b921ae255c4aa863d19ba1adc66b85f30d120884112936119551c3e5e58bb7128a186c2dc43b988be334c0ea8cd1060a30dc23183b90e1e1f9a1dcc0590e6e0eec1dc85e70bee136c38b8cda8e1f1ce442293db19ae17f434786b719b9117e1cd81e903d6074c65e8bff195601948ab845e873707541cd86e199a218ee0718c808a5f016423191c088bf594466d445d8fc61a54ae3914687370754af2838b060a1ce439b873503120e6c01b845d0b8e117c2eb852f084a2b7457a88df11ba0e742dc87d90bce17f42ff861b15e61a7c31d8d0d0e061dca297c45f0bae11742e3839b006e0754af28305031214bcafa84b7073e584c3ec87e119821f8c3c586e1180600fc208912123ae31b44178cf48dc301547a0452f81ea1ce439b85370e6a14fc26c8cf318b612ec5f68b0111ce18fc2dc861b15fd117e22e839b006e03d40ea95e5060a14dc39a853f08be178426c852f0bda1a0467984bb16022bb431f91c28d0342848178c508a5f33b467e842509762bb222fc45d0b8e0e6c01b81d52bca) (ReplayFast.packedGroup 6 0x2984236863d88c611846204599980230245fd862b08c208948ad90d48857574c68043cb98fe32443938c8687731aa434f8cfa822b1d9428e4027822a03840134115804e11c4af28115060a1ce439b81890772175cb238ccf180200fca6483cb0856338c212859919ca1c3c31e87048b331ce439b85fd0b72252c35b8cea88570454b23802708e257942cc86bd19d50f2e08a83b92c8e009c23895e50d361ab42cc8ce2877304541dc8c01004e04546678ce10856338c212803f08e25794182832d0a6e06241e58c1f0db232b40e9853511be30e403086de8e0b119461c46d9822a009c6678ce10856338c21284712bca0cb41998705197e07a436c8c828e0b045455a43cb8d5217049b180c3079633948348c3888570454667802708e2579418293990b32307c34d91b50fb620d40618c39079641a4672919103d22ad465f43cb995a56c438243b9804e11c4af2818907720f2c2158c0717fe4e642ee85990f962fbc6ef869b0bd21c145fd47cb871e009c23895e50e721cdc0c493990bba16646ef85b90d36179c3038c27196a1c160e984cc885704540c48705007e009c23895e5060a0ccc19b83fb05b2203c2159121048a3b1c2138c61170e31f41588c9088570c141fd824519124e6460a43cb8772009c67c93990f950ee618283b9079610ac1fd963a88570c1421583fb2bed10ae01f8333066e10ac763880f80ce0fec16c808d224205b416a46d986f60dd456a442b804e10943548639071e11c4af283050e721cdc0c4842b0c0e16e42f086d9196e019c29b853f07f6461c62684d917711b660e986d88f4b05b404646d98bde181c35485bd0e72186441a87db21420004ade91a2885732d436481d315e50f2e1dc838f0e721cdc0c48c051812181c2dc85e118161c8cb2543b9804e0ee45ff8425180a1a7c33d863908e2579419c833308561b245ac8af30f4a08eca29806d22ae584cb218c0c8773009c34f867b0c7211c4af28305031200fc1e586c90db210941dc47a595e619ec19c8333047e1e845ac822708bd1b662de80670d3e19ec1c78339065a0ccc29b86d90dbe08fc61b87a11ace32aa36fc095010e009407e81768db318e419c832d043a3074214820716690f2e013869f0c72334c212867b004e11c4af283050d920ee61fd8bba804f04541dc802707961b644418ce08db3175cb238c01081e49ac236c24319c90f2e01383b9022a0f2c67081152c710f2e1dc802708da591c1e58cfb060a0ce4199880f196208ec11283f3155511b6b2381d1101e32c21e5c0272c8e0ee439c86072c5e1a3a013c3b9022a0f2c0138ccf19ae434c35d8cdc804f0f2c1dc802708d912ae031939a88db1ce423686d91812181c34786bb181d11b608a8c01060a1034210c2451905009e1e583b9004e0454672963f276a33aa013c3cb0772009c2de83050842584c2368d0b09561a6c9da8d0e89571cd42558cb503b24e3c41a87db07e6235cad044ab9d8e0b14b0b446d8e72181c34c868f04421a6c40781eb060a58ac02991a288430f2c1dc83f309c20fcc308830506660cdc66381ed084241949af82d118e62b1c15587a48843182cadd4243807e19ec18283390666341ca108cad1872090c1158a1887970ee446d86d90772236c2f480270d3a16f418283cb17fe07ac30c88330d2a10844078caa8843089422d43cb8772236c01385bd060a4d8c1e5842117de48d4605846d0fb620d48c886df0e463164606446d860a3fc45f9920707e648c2210c3050b7a4d8c31c81eb232220d43ed95a1096e108491a80dd191a0c147f88c49060a1cd4148887c88430c1419c832d043a47946148ff118220a4493b43cb8772009c18285bd26c6236c3089453232220dc3c4846d08422fbc60d963d0796304a236c3050c22514c8c88833108220d43ed83b911b617a4013869d0c560ce419995a108d91086182861128a6464441988410772236c2f480270d3a18ac19c8333084211b6215868907e612aa215c221044a1e845fd4421860a0ee4013869d232220d43ed802f274219ec46d80dd019210ac2108833071217a431585bd022a0ce4199882308da2374a5a87a091bb19ec19c833304764a92411c33906662b7c255c67b0d0e449c11d8aaa88db1cd424e84ab0ae611b446e877f160e208c2c044ab908223843448af90ee60884112856d0b0212ac3d0881f17d21e3246ec57308da1fec3bf8fdf10464aec2c0965e91b7009c33d85bd022a0c146679363183e236c8c888332c32009c2de83052b3e018403295ac91b704540f481d303d632fc6568ab51801009e08a8027199e338c46d8ce111ba300447381e903a632fc6568ab5a3560e0cb0d48e98e46339a473d399183e00cc46d8ce111ce33941829191106a1f6c9d0841f0b321b0467548e791ba30049cc8c1f0e6a1ad42cc80c3187251c424b876719d523769cc80d5183d236e9cc8c1f0d7e4e1406a8c00804f591c0138cf92732308c06a88838db23012013c38f0e721cdc0c480270c0e16e434785dd0d763422270d1272c15009e0c480270dbe377c2ee912707ee138236fc1d303d62fec36cc3f72a79009e44186d9004e340c9cc9545184e03546044027860a464441a88370fb61e2401383050dbe068c0cf859d0bc234147f88c5705220fcc8328cc5246258f463846df865a14dc024804502f5009e18292f30dbe)) (q (ReplayFast.packedGroup 6 0xdac1684685871e3b9c57783d71df912e61b4908c8047008c7fd43878dce246a011c337065a090c0119415070e090c653838d19ba0e4c62f84d911c10e1e1218ca7071e33ac1c6816902d657846668c9304f60914286868480471cd42d585b5070e008c38b8d150dca1c1c4b14023870e20bc284832d04860cdc25b802300220e3466e84bb18be045c14d84b90e6a16ac2da86e512ca224c48e87010e320c1c499836303024f3248ec735065a090c19b829b194e0e3c1c985011a2a25848a284111976303c0e588ec905f1cd460886e512850e1e1c68cdd0b96090c1968337070e2fd448d829b105e24741e98c10923b136c1c68cdd0486329c1c78ceb0b560e4c1e587d90fc6434465d8c59210e1402417c5ab0b6a256440ac7172c010e1e1c6839309b2044c1c386850a0a304448946858b5616d438b960112390e1e1218ca7030a0e3466e85cb071e33ac2d885ab070e008c00c85b504f6333460983d30a0a0f2c38b87d90fbe345434a87e30bee1b44417881518f204ec16182a51976017c0d990d504421a1434c8d0e98271cd460886e7128530461c78ceb071a006400880892bc12fd61218ca70046004413b827f022e317a5f9c3910726344c2a14bef88fe25525f6c563016211625f4c4890b012f8e845857a97730e441c69336970f05f44544b5b96b611a42308e3296b73ce42318e3696b33f4433848fd91fa252c323890291fb18fc32088fc96871cd43b44b078d36187a581c36d21750e8620f83a095ff17249074ae588c218ac5724af7840a4e9a572c5f315c92bd6104842f11f92bce10286a112052bc64af86e912452b26223902c91c312ec13f891a8b234b44ac3458ba39e4e8222fc73b0ecd009e2ac873b0b16117c2c888e10b56168c0118019002216d41c688df0a1e14542848337065a009c37b87170ed232440bb811705360c1c8b09153124e31f41588c6090e3118443845918b223bcc455838f1dce16c42d58023003216d428a85090e2e3c3434781371e0e3a0c230939288bf1564564838f1dce117c39d85910b56168c0118019072216d41c985430aea22ac28785150e2e1bdc09b8f0d1e163a0c27286e512b12b2622f88de92a315549a649398c5640ea471c25f11c51a06383859688bf162c2c8873b0b460e3c2da838d004e32046498c8318f6321422f8c8b08c224e428789510dee1b94646445f80721adc3598c8708be1a04644458b8b1623862c888aa8b1716c42d58497093a23844a589450b161a3c33e8c8a91c31cec24b85b10b46127433788e1071a191c31f890312aa0d5c2c58339004e08622c5c49d0b6216ac347838f0032007c2c58ee71e0e11a405c8e2491c33c0c644858a8b2323842c8838f19060f5c5778c868b23237c564458b87220e4c2c585910a852b2656488e691c30e3464088df1db513ce27988e095df0f4c576c5ab0b461892572c05f044a38ac8964ad5871e0e3456a8ed107b63b5256ac3d507c23b7a564c38f071a3b6c1ea8ee6957b16ac2d1861e956b0f946da48e791ae321446f8ef291c316ac2da871691bf163c2c48ffa91bb0d8c1bb48db88fe22ca457c489115d235e2c985870b1a324c7fd4883a1ae02ea43ec4bb07411c361f285c10e191e762e4879c90470af48d3480f8b3a169c33947cb80ca461236fc0510dbd1c3e34a87e323be06c2382c5c30c311b7e016814b03c2020a36cc34d252d1aa61a386410a961d0a31ec427055916fe2e38abc8b33185c30989f688db02441bd834f0ecd117e0ef8c8688bb18b4873866e879700e41cf43058aae566a146d2610487009c90c832d066e0a3412183ff2b01090e1e58243060a33b21e5c28d004e48641968337080a37c4af44305851a090c66095f32be2009a146c243004e56fc90c8293051a183418290c126aa009a182c0272b7e0a343018243242e4da4676428d8486009cadf9217060a0ce41999369195e0f2c67685fd080a33c411d906d0c4e08943328aab0d9640f40e8824505190f2e1e58243004e485c9b48cf524320a4c3918cf28797009c90c8293004e56fc30285ff0c16090c90b830526d2337c6798caf19da33c42df93748773074c0f48ca88487090c01384070486009c90c924b07720f2c086808e87970cb419b9658877344f4121c0e10486301c9cc80db17dd090e23880272b7e178c0c4863901c211b41218c050d520f2c1dc8c008797301419c83331bbe181c5fd86c9181208ec0e995ec8773009c18295bf01c211b41218c050d5216f42f383b307722fec2cc81d30c0a1864606845d10650ee623680e1048630143548027242e18e419c832d043a11c4adf85e3071a1ce439b90cb0c1a1b246048c0d08c22beca2992352c85090e2368027242e18e419c832d043a56fc18286d904861824a4a88490d360ee461c8ce1195a16f46b343b98486009c90b863906720cb410e94952b7e1814304846d060a0ee42318c33188a117c41891a1185d0ee601395bf0486181430492170c720ce4196821d08da0134a4a80e3077248541e543b986660ce411c833705b60ee40688c33185e0ac462243b9968609345654243804e485c31c8339065a0874236847106660ee43648243292a08fc31e8b5d049a2bea121c6d90486339236cc0270d3f0fc4a9e4243804e101ca9e824288db009c07095bf0bce0c14b2385fd0c061ab42cc840928e2) (q (ReplayFast.packedGroup 6 0x33e435281df0be600e42e783d71f8523fe47f8537206924a619683330d860e0247fc011003e02ca46dc08b1c55220e85e8670876f14dc39a80c111760e1c1c78391071a0edc228863910e233c466f8883187611a44ab88ff0ada152c1a3939d0af5220e43883b7071e337c1c38cf10be60e3466882431aee1cd42d885a30a6e0e4422886710d36107c19685ab0b6a007c44192970d7a33b4b268af090e3030446d88ba876f0e1c1c78735018222ec2d885a300220e3400f8677016621c46718d0319aa33bc6128461076d21c6008801f0166090c39a838d10e211fc6bb8cd115ea3082493c243040a35da438c957128a191c47f40c1870e16c42d1838f01821d943b1858f0b12164c493867112a223f47fd8ce31a0621c46774927869603042c4858f0ec61d942d885a3124e3f4433749279ff6248e19c8f4081831564060490d87b60f9c6d348e1870e0e3c76e8e1908ca3b8a465c16b012103062d885a3069a05dc465890d01822d6433740c1924623842ba85a30b6a0c148b7837f06d616ac06049238b62168c2da836d25aa0dfc338916f060924361a681772132168c00885b5003e248c46588bf0032007c05d890d1166249c05a889c924f0e1c72a490d8cfe19f4486492386da4b541bf80b322de2b544a848cb8db224b47fd85750b5616d446594db06d6030639089270181232e4968ffb0b0e15d436c834d02ee0e1c3668091070240f4906836b1195071623488b2818300642d581c5003e03041c3838f1f923e6c72c93971e8d232e00c801f018222cc49188cb0492231a491c0190b5607142ae8387071e248c0ee8e28924716ac2da8717070e249c6ea455daae235da1c3c5b10b56519c2ae88bb070e1d946544751a0324c521c3c3871102157445d8751170e009a489c54f095203dc98247519186157445d855928ce007c961835b0ebe1d44a0b43878aba22ec2858511266a444c489896526720e1c499895f12c62fcc4914387870e244e2ae88bb266a1454288850b125224ec489893d17e71c1c2b892d2870f157445d8511266a444c2ac8965070e2b562c3802380462fca4b2c55d11761564a33838f071a1adc46f832d1c5605a40bb43878aba22ec288933522260e3c1c683871f0a3ec41ea8f98925b0ccc1968380912307740e381df1b151a1678781d11ae115762ae868512ca2b542a48c5d112224b256ac55d12ca19ec817906492cb25941c9810b266231424b2c55d205e1a1433d89471b5225922aec55d28ce20f479c455d9e720db42ae902f0ada1a1400c801f0172382481d81f129211576817856d0aba1a14a33869b0cf60e3c1c68ce71de63b4c76e8c8517ea0d3435b8c5d1c122b54774908f0b820d741b4836706f62274a9d88a503e2208c75c5065aa262592704cc5d1c1215ea71bc34b1c6d2246a338bf5205e1a1433d856d06c61d6c43c880b20ca22442a495132ad941960c08582a0770c2c80a502f8d0a22ba7e5c489091e24da7dfc32f20253d16aee82988f6b3de47c583d91b8915762ae8da90aba1a14a3386bb0d6a1ed4238867b12cb55b4454474d8a6214022aec55d06921d321bec34906f9157633d868508e22594a3386bb0aba1ad43da908f06ba41124b2c8a90cf6519c34284710d761ad42ae956d0f6b4c5c62e455d8aba544c1a6874da8ce1aec2d885ab252e1a622aed4670d6a1ae435d89650f6a1d34991855d22253ca679281d31e311ed62d185b50df2004404881a5061604fc3da93d912d11ed62d5801922c216d438c838f071a3efc7c28f991f963d1479483d7124e07343da4965a8ce1ad435d84710d0a4c5c62e8183122224cc2b68c6c87270e341c9810b12c93ce62d885ab0d3132a636c86988d0b236c20f94670d360e3c1c8838d1952158c342954908a61acc7bc8f8b1f463ce42f68af1273235da342d46711b616c42d586bb09321a6434286d91b511a16a3386bb0b5616c434c86d928ce1aec35a93170cf640bc2a5908f06c61a14494502f8d0a250a578c5c10072077c7e14969870e2bc24a7cfab11fb23f44b489070c86253a7eac969120e095c4764f87a6723da626993309e5f16ac2d1838f003200441c68f2e924f1c244934f418486086279cc38f071a3de47c583d71f453cbe31094049c6f2c0c0e190149c670c648744e2ba71656a2704c81f1fbe547a6dac24306720cb410c4da9830622a2688d13521a12b5656a838f071a3b4c76e83d71dd12fbe2498bee99cf05fc4404cc984d6525a342c38d0d0a3b6a663c493091e250265fc38f071a32fc9a083d7198b0f7c6d44cbf871e0e347b58ab51f0d32a61c8838d0d721ac4aa44c7da1064cc263bd09506ed31b62bd8c67a54e207a632c661262d31762a58549129d316e2b588b298af11fc4ab4c538ac63fea5facbf5205931462d185b50df24a7c37b4c4d8486486a622c6e91ff1310e2b2835b262e1d446204bb98ac22ee2620c66327a930d61ad85651867007c9ea4bed87220e343328bec985f11d49854c2b8ec2309e3319322983b198c9ee4c1b8ece0e02609c7610de130461ad86f884630d8c1184bf58022007cac98761287e02ca577c35b02f50df6183837c92cb157c26c429d86920a724acc38d07261bd42ae84d884630cf4a6c8230923b1dbc59e491b85de06ac79748e18e6a15947fd43878dca0e1a14ec26b060e0a72417c26b060e) (ReplayFast.packedGroup 6 0x30441c940278ae212a42a3857b103a3f6c40687590eaa139c190846680470e1c3da4011818222ec00888d7004e1cd446f8022804f009c46f81c4802300442d88b87111916c60be8880871b1b942a792ee81832264673959901820e34ad293d30b06257c4a3847109262ee44ad438d99ce16c44408735103a3f6c97a8301115e096412f838d11a608d446345b184be23b2060cce72b320304449830118ae160c94f88ae8183339c2d880c1115e160c238847f115122be1b188290fae0ddc12f833d119d22a648b833d2b1e2fbc5dc88ae9133004445448878de255a43b747278926160a2d8c11312b1123619e82f306ed0e3e2468be325d9009e1c3838f004e239c6418c8b08c2255a0e2c02711ce1c9c4ab40c18182004418082fb12210306008888d05ea221a011cef30e4e22ca008c01127b2008c7e880c111764c742d84011818222ec67383870046007c00c80b9018222ec0088bef071e3f442528e1b1dda071476e4889860e41e2442c56d25d921c6249867386d2568a2d5c36d204100462d580c1117600440118bed27b216c645788a525ea422c33945ab8022565c011438d91664ab444e41c18ada2fa2008cbf5018222ec438856d117e0064008838d00460dac0438fd90b460694a6d83870b56007c5f68c5d0b02207c7ef85b1017243bc0e0855d0d863aa22d8c8ed2056233a1c6cbf5018222ec438856d00462fb462e838d02fe22241c8cbe325e90e3606088bb17ea008c5f68c5d0ada21c42c0881d1fb6030446188ba80470d342d88565186603041c688bb19ce0d342d88565110a1d4c1c8911301822fd4011836b060e11b2011c0230182236a442c023159216c606085b107220e34011851f081a126406088bb071a004400f80b30032339c05c8d188b63226406088bb004611c41c8838d19ce160c40f8fdf1faa1aa41a392a112b50e461c8855f069a007ca0b43918abe0d341c6802308e2030445d85a3003200442da8177253e03d40d38087072223845fa86c30df2339c2d8858310421e6447b8eab05ba51e412a888491ef233c37388ec91c30e441a6855f02ee008c81a844711c223fa1c8c38d018222ec673839091e70bf40e581e51e7d0e461a6929707212386269875291b722ec2388583103a3f6c461d2f51149223e89181db03be071c7964749a5ea13ce8459318871b00442d181a3004611c406088bb27b20e3462884f312d2230c2a588992b0e21ac4058673916a15b498c45b18022168c0d18f0b1d6216c436188c703be3be22d8cf0b1d621b041028efe89e70c3499943918b5616c42da85a3259e0e1c1c78f071dce0714712438da7b20d340118011003e40b42b282410166111c889875280470e3433984f300460304629850d0aed0e363398f2f09e61d24442888f018222ec1c8838d2b26241c2a5856d2a9218e42bf9347103e23dc7ef902b215a23cc36e86e504d60c1c87d89008e931d2445fc0c119ce22ea447c0c102fe22ea441c56308a51d2612e88bf018222ec279959307220e34aa486390046314c2b388830e92255a441c47f0b06207c7ef88c30a960d1c3a147b58f6a238477684691c351ed61c388e108c2118c70f4727870e0e3c77384611e0d19ce33987271282097447c47278ce61ed455e8727197d1ed62798019230e47da393c0c1117611e424689548ce713cc39386728e930d1c2a5877b0e851c9e1c8838d2a920d342b180c1117600640bb9187091e0e3c1c68cbf0d7a1ed2339c0c1117613ccac98391071a23e44a1854b068e552431c874310c221ac7ed880b018222ec2a5856d251e249498e888f02fe15fa279c0c1117613cc7e584f30b56168c31286728d8b36fc1ec82451dd51a760ed8d768ce716c42d186c50d3a19ca362c6c509e60e1c1c7838d1f123e947ba8f9d07ae1a749c146c591b61d2435588db09e60e1c31c88fd0d8a220c3a485a300220e3400f894b12061c9c1038d77034e52bc4ad8397016637f2362c7610d8923f646d869d11f9236e2798aec8e9313cc34e83871f3e0e343a48f72910723e449b864312811d2647e86390b460044350894b1282240c1cb820512b635dca5781a689e7168c008888309e6068c6bb44f38b62168c46d867312664c5c49688db11060e1c279874915e63e7a3a4c4f311b61c9e10286ab120513ce1c685b10b46236c33988831eea173c4968f9d070e3e941c78f891266104c1e9802312723e9c3a48ffb12763d7439384f30b2d24ee49987490b460d3c2da916f02ed24ce46d888301821d9c49949398e521c8c7ae859723564dd479b49338b62168c339894e925b004400f80b3082216c42d188db0ce6220c61a88fd1bfe36fc0698eea91ff03043b348db91b623fa494c5c726c523fe008801f016637aa46dc4110d39220e06088af11751a761c385b10b461b3436487610ced0ede1b48687016a1ff2011c53b0a6e16ac1db869d08164f1c4948feb00451a761db832d06661cd42d885a3110623fc20f83b70a6e0e3c00c801107220e3422c892d0d3a0f4c46d469d883e090c1c3838d1266335c64c8cd30d3a0814481849911f124ce1218387071e24e44998ce519361a742f48af09273171c1218cfb193a1a847db8205127124ce00c85ed0b8e090c3558af112663f0c0f5959f17f124ce121802f006e2fe4a7b8c4a925b090c1c3838f071a338c6818c9f19aa)))) (q (q (ReplayFast.packedGroup 6 0x5802167c1951a0201741678d0f0bfa136c39b8814859f19ec0d48339066608ec635405d832a34040f08ceb03762b8c1678d0f0be601743f587b10582488465d43cd8d0e2b7a160c53b0a7e0b0202ed0d1077a32ec02e914518f10b3e0088ae3032a34040f08ceb0376090c65387390e6e14ec39a853f0bfa2364574911d0b72344c2dd85d519ba0aac3f290d119760b068a28c590a010aae01c87db20d60f2c3758198832b07846758243194e170c30881bb06721cdc196873505560b3c62c8cbb079a303c21583d707b6337467b912526ce344c68482190d56081425d901b054a451c3d4906b0582065462f86e70dd2134459d44bb8486329c684820506720cb410c8cbb0666343c11d86c7044a2c3a215c1bb059e316465d82ab0486329c2e181e119d6580c30293751a1d0f360f083cd19d50b3e0f08ceb059e303c1e6c3df19950e763848ac6859f345466581e119d618441eb839d19b90aae12181df194d07861218ca705560b3c68081cd03c10b3e15585b118be58a468a8243194e0cb41998537066e14fc300911d1a260a8413f8f8119ba136425d885f0e1259045b542ab859e0aac8af8d0085570b3cb148d150c22332c1558cf707ce303c1ced12512c10aae1678243194e170c1558c5f05821e7c3e096291a2a138468783cd088a0e7461643cd8c224de44b0439d8486329c2e1841f08863424104864c85570b3c8ee859d055630b415180c3188d0aae16784d10eee47742ce8ccb088a33dc1f382aa8583090c65380350e6e1cd40cc85cd04ee0b0468942cf999633740dd82cf1a020f94607806702da512c61680d919250b3e66e82cf181e0f8c67b83f511190b3e3008cdd0486329c1968537066e14fc0339187223a317c1508d1309b24eaa155c3cd181d07868938cba837706ec66681e1288e345439288811a25078666682430e6e0cb439a83371a021ca4ae98d130e3218a42ce87b483770aac0f08ceb215e06ec68084f72ba506ee15581e119d6183c0dd8333066e1b5c1e782d483c30044155818b073a33341218ca70e720ce439b832d066e078468086030b72174c2ea85d12ab2344caf08d09043209ec1028b1283c333341218ca7073a303c0f0802d07be170c1678c790dbe1e1c835842b03310b3e15582cf2ba50aae1528ccd0486329c1ce8c0f03c200b4199833719760b4c16884ff19d6451c3d4906b1f52344c21584fb0332474c2e18d00837733341218ca7073a303c0f0802d06660cdc15582a50e4206ec65d82d1026601c467591470f5241ac7d48d1323a610aca5c8d0083770aac6668243194e0e7460781e10e721cdc03981bb19d6435c3f98d0107be27aa3f9cccd0486329c1ce8c0f03c20cb419b85d30baa556468995e104f62aea390c333066e0b4c03782d4855733341218ca7073a303c0f0853b0a7e1c84039806f19d631e43f98d150a020aac2728ace8fe71cdca3947218fe63454390947519d51c863f98d15197633341218ca7073a303c0f087390bf61c843d79273247a088463c8069188e08acae08d0e8e4332ec2fd87f31a2a33341218ca7073a303c0f0802d0e6e1f7c44c8d131f521e6c34a9273247a31e403484fb188e1c8411586051a1d226639a86292276511c25b8cdd2c3e34023f9ccbb009e33341218ca7073a303c0f0802d21ba1ea48358fa91a2622640388ceb0fe616d244ccccd0486329c1ce8c0f03c200b465d804f21ba1ea48358fa91a261ebc3c48c790dbe1fcc675806d111b032462347f3a27657821cecccd0486329c19c8333066e076c1ce806100ca018c6238239197631e4168822327110e76666839d111a1fcc1218ca703b60cb429b8735066e14fc4408d130536224c42e91871586136485a48938e6e0ccc19b82d305a217fcae5488184861cdc1968735066e2202446c243194e1cdc39a827704f6530c68947f3873a090c19687370e6a0cdc3f988818ba63d14a6147f3a88e345466687251a250e76666842b07391ed688484d3053110ae1218ca70e6a09dc13d82791a2649e462f439d9a0210ac16c8ceb0bda090c65385c3199a076c39a87b5224a337401c83d703321e8c83587df106a0f2c1ce8619201a12dc20f869b225234223dacd01199a1ca468945b586660cdc38082d3215516c61218ca70b62076c66645b18486329c0ee81c7181e1f2c65d45a38e6a1bec6468bc516ea2dda289c5131cf6356c0a18e628a2739746a081411a910e1e1c3898b05ea261a1c3c2fb06022ae2060c0110bba4db2011c00d2231006600c8d6303a23aea00cc1eb03a63562008c023003222641b180c111760e1c00888ab0a0e22d42a395a5279a207438085a31fb604bc4598479255a227423388a109cf0cf4ac74467861248ca011c4e7018222ec44c8c5b25f621e4405801906c60e1c9e685830a9611c47e58cc71772315a00fc48f0b05006623383870032007c05c802311c62262233c467018222ec62d8387002211c424c85b10b0220747ed850d1132030445d84e72ae9119e23380c11176151c0088513116916c606088bb0022144c4a345a38e122292233c89906c6030445d8387002214349e9908d103a3f6c23344e78e0e22da233c0c11176226462d92fd12a50e1e1c380c180224cd428580c1113222d445b8bf311410e4e38392d2870f22ec0c18898838b20243f940c1a53e00442d185b51f9a) (ReplayFast.packedGroup 6 0x2fea160c24308a60b0464f4453840a080c61243a18f361a541d08caf0316377c2ef84ba8743014cb0a439b83c21ce439b87350bb63fdc33886770d6655740ea839b18060354610439b86720ccc11d83a103a60e6a1d0c24317f6325465a84af18310e6e121839b07422fe406a8c168743080c3c2439b953e2a5c1f38225181107560ea8cec83c3090c19c832d042e3fdc49141d581c230120c2c115030a33b40718c86830b075402e82430e721cd40c28d7719a200e42e781df03c233c42f486a508a60e6c8c88af1106a107c3ed906b0cee0f2c0cc85d9096e2f14679439b848635dc0ef81e119e2114c66895cf07ca300c033816d073649642d8439b848635dc2e780390e721cdc39a87a30fbe0e6c67985d90dee19dc25b83a088a7090c6bb81df19a200e419c832d03fa085c412906b106a4644ae783e5180600ec03387a483c333441218d770e721cd435981e118060f942d181fd0cea53b4a50841f044233cc7db87d90d2a116c22945a387ca1acc1218d7700721ce439a9033104a107c3cd845d0cde1a5411085d908b612ee67984538e46171a0f0c1e10e720ccc39a80bf097616949ab90270cde49b40fe841f2b9e40ca0f0c2430672150419685370e6a114a0c2c1d500ba090c19c8541065a14dc39a86af0c760f840f081850d6624fc25d845388a64df225dc4bb1092004401d83370a7e02548858088897701844244185830a038c6454185830a0f8412182ab848a31ea0c2c5e907c2170435787390e6a077c5788705083e20d4419906b274e07f433b85d9048a323401c906b03321f6c1e5818507121cd415586e317861a0c3b941e180ba075431d83e10d5e1ce40f080e1097642c460444bb84862fe40ef80390b821ce439a85e923222bc441a841f0fb641ac1e593a7033207f433b85d90dd2302a0f0c1e101c22fea0f0c3e10d5e0ce419981d315ce1acc11d8aab044a1e2a0eac6e10a6e150422881150486078425d85e503aa168c2e68d7719e60e2c1cd95ce8b9b00442d186ab04861ce439b842507c22eec1c589350d92328c2dc86050e4632922d1c01104860ce419682190e721cdc64e8ced040a10943568b27166a23ec1ea86c92c1a16e20eac0110a6e1504228824306720cb410c87390e6e179c2dc81d5193a33b4102842511f507560c585eb0bde07546578425126912ee08a81e10a6e1504228824306720cb410c85a3097617ac2f781d50b8e10945938205194a316464a45c799ea316465741d587c20754ae745a384860ce41968219022a32746768205084a281225dc5370a8211441218339065a086425d83e12b9e0f946bb8c0303be019c0b685a3085e16c6a258c208b47249c55044bb8d56171c121838b1aee1094593825504861cd430c8fc3106a00dc3ed8c4b07320a5425b86fa87171aac2e38039040a4d720f0c2430e6a33bc64f8cf90d5e00e42e781df07c207841c591bd106a1f6c83583cb033212dc9d8438b8bd617bc2cb8c59196507860088cf904861ce439b85e51a0a07842f385ef0b72062c65941e18486327c2e78039237a20d43ed906b07961ba40cc41158022017412187390672150439b832d0a6e07840c586030b72189c9c0911d0baa1adc361821908a204541c58245190232241218c7b040a2a7c59381dd084a10bc601911f18410e2e03585370a82114425d838b2cae449c66744bb802214dc2a084510e6e1ce40c585b90b76316425d8cef19e633d43688cf1048635dc0c283890c5617c43b988390f36213c57b8c2103ba447c60144bb87aa0f8c035838b224e30021c5c32d0a6e461488f817a8583081c60b411583c2180c02e862706721adc199823f037e449c1608243065a4e0410c9533041e04520f0c05d0e720ce4199838b09764f1c0f0459b848a168a25dc60124da1adc85241e1ac520cdc199885f05b618041218339065a457c9c0911d0c4a506c10c85bb032a328464a8c9f194a318c64c8ca3044a17d4315805b0712166a0cac5370a82114419b833305b606546578cb9196632ac10284250e122c720cac1c703c206541588c9101c633d20cac1c718e6065463841e1954e2a6c11281e0871701740dd93c70c4e1a6c35b86bd207a12ea0c3c24306720cb410c833304760e2c39a8ca11aee325464f8ca50be611840c382250c562c2c5af86890e06191441644bb848612ec27d8c9503a22fe227dc1c703ba2fea25dc24306720cb410c8333047612ecb2a8aab15be2a7c34381e08977300c5fd8c0915ca301a215d21116a62d420f0c2431942081468141bb995a090c64d8339065a0ccc31386b70d7a071c11d8ce50432338c0cac225040a2a5a02ec05d0486329c0ca81dd181d06560ca8d01037610ac02e85b103c2090c65385370a7e05b40e38cbb0c060b0488e84d90a3510ae02e81951a02090c6538f810c06071c65d405d80ba065468081e119d606ec21585ff0b9910ae02e81951a02078467581bb0a7614fc215850109f6468460783dd19ee491406a8c2c885706ec0f08ceb032a340402e84bb1a2a10ac19983370e122b3c16d86030b9b3e0427d442b832a34040f08ceb0376451465d8709228e1ea4835805d032a34040f08ceb0376059421584fba07a5782215c1bb048610ac65344bb832a340426d82cf2c0110ae75691951a26173462f42cf8e6e17fc38b405d80ba136c1678cbb231e)) (q (ReplayFast.packedGroup 6 0x175402083af10ba140c2888b430d6e04741678339066608ec04681bb00c22d120c3c05d0666035c196837b168645c40ca85ff0c06061a0cac05d01ae09fc9e38333065a0dec5a186bd0a6e150422886b722e2065439a8737298614fc26c8243067208645b8876b066e0dd416882d500ca4d843808717047e142c88f82c113262c6c58b8b1106024a221bad4472886061a0cac333065a0dec5a18df1035a224ca239171030f1adc9e38339066608ec121832d0d7a086434d81bb032a061a13fc333065a0dec12183390a821cdc29b873504ee530c13e8df1278e2d0c35e821908a255ec8c3827d848609fc64b8ca304fa312a13fd0b904f609fc62742a98ba206120f0ca77068e28120d6c065230d06a63019442830b1af4338411581ae01740c28cd3022a58ea0c2c243193a330c0ed832d066e0614ac481ac830b090c64e827b04f233f48e68c54822b04541968333072a58d41554115830a090c64e8cc303b60cb419983370352045413c8c55230231bc8938c8706f632c416896208353019c1218c9d1986076c1968333066e0a6401e9181011a31bc8099127190e32c4a309620822b090c64e8cc303b61cdc1998337224e04546588cc306660cdc67f82d3156d06161218c9d1986076c1968337180a00b40d4829b19fa09ec7d48abb0f361a540c281ad224e38aa0d6c243193a078454c8205040606b20c2cc050486327466181db0e7232c402990dd225a33fc67d83cd0c0a33840c292730d7643620d4c243180a327466181db055206a46768421224e32c41e685b519fd0aa61218c9d1986076c196833309c2321c1bd837515a506a619983370352449c1e682d28353330c76383cd196233fc15481a889c30e6c71541a98486327466181db06720ccc0d493b50d7633ec11d964488430f8c1cd8cd2879b1cdc1998337022b13fc30582d10e31035e08a80d72c1244f460241ad98463fdc67c40d781ae017439a85e7035a10841e686bb0ece408c25143cd8be20ce4199823b155613841e68cb4884301dc1ef83e5276a1aec360961906720ccc11d85f12c5210842f98cb888431084270c225259110861218339065a086454b80dd18f6081464441ad835a017406b85e709c2108419c8333047617c4121832d17f63024352822515661b0410c84bb152d10860b68067065a14dc2d841ad80ba035c34185e70be20ce419981ad0a76173411d8421181a32e46488d0d02da19dc11285930d4a2c340c187a68843017406b84210bce17c4341853b0b9a0f5c39b863b0e32167419c833304764ed42c9869b0d821c7c1b8862902da147c34886d100be1e9c89682c10f5621944228fc719aa4f6c61b46d1865a14dc3228caa8d230cb429b8cd70c8b13440bb463b80ba035c2f385f10d0614ec2e6832d276a164c34d86c10e3e0dc4107808f0c532fec60484bb0f4d14ee29d85cd8d764ed229dc63b195a0ce4199823b19ca08944fd41ad80ba035c21086830bce56c42f8824306720ccc2e686290a76326c2e1863b276a1aec360823b19ca338c315822511de1c2438181ac8c77090c64d8735040a080c6718c1f0d82529a29dc70101ae017429d853f0c764ed42c9816d0c891a0e19689230d824ed233bc53b0a7e4ed42c986458d821474160850100c6512a31dc3d700ba035c2f386290be2184c39193b50b261aec38f83710f4e342c1cd8cd68c5332b41eb85f399560e6cb1344218bce035c2f984212b921c242f385f12bfd17ce2f882430be62fec5fc8c0d1802170cb0193752bdd17ce2f882430d2257242f985c30b8216f464c9367193d17ce210960326ea18141228c8a8be3090c0ef81d31929179e62c913d224e179c60685cd048a2fda2f3d127227a31642f380dd00ba035c62c85f109b6324464184e50b2631840b2851c8be3017406b913d0b8e316412193b518f63244641869b0bd61c14898936e8bcf0f7c9c58ce9073623a22e6d38b0736590a2e3c24303be07ac5fc416182c2023a2d8d44b02f10e6e39b87350bbe576a155d5cf2ca506163e38ced180a0f7467040d7830a035c7fb8c6883ab090c63d8c8b190e493c60a40d7830a035c0209165055604540c280d703aa078419c83330736088411d823924da280c229820519f2338c65985c30d5e54ea1cdc115030a035c0ea85b1055607842e6839b0b8d173612285410a6e43e422b82c1164e322464284291829171e61f8205140516c61558115030a035c0ea806500c20914618839b81a20e6a2d1c1df038e32c21cdcced19de32bc2e186ab1acd0aae08a818501ae078419c8333055601940338061073608e41d0822313f6034422943a1874230f2155c1850556035a1d0cc3b07b630e21cdccb1195a0f6c65742ab8082022a0eac2430a8214ec29b853f193a07548e39629224a32943918ca283ab090c6bb83db0555035e0c281e1022a090c1cd80d703aa35dc64e8bf907ce07ac54f41d587420752257c5ed0e090e863e381df153d035e12183a11fee12bc6bb8bf901ae305a257c2030f0a30821d0c45301c212ea1cdc185022a01741cd83a1095e12ee1218bf9040a301a257c05d022a06141cd83a101c2114e4938cee87430ecc12181d508a635dc60181df005a0e84412445383aa090c0f0839b01c22fe40ef86af08a649b43648aa488a7075412181e101c22fe40ef912717e20ce41998239271a) (q (ReplayFast.packedGroup 6 0x16943e342a9831a06241ab82170162558c2d985a505521f1e00e866e855306340c48357042e02c4ab187850c720aa41b183770fa23f7c46088ad0aa253fa154c63905ba22343e388731fbe0aa4460488d8ae622c23e3c2dd25f61c043e382eb11450aa60c781890e7e53fc36e855105360aa23d5cebd0f55220602d912d1e0a445c77b485f838e077c79f46858d0a071c0ee8d848fff1dbc98b401d8ffe0074453483985be09a4a8047ff84c622f412c835b112e198cab1478586b2307200ec01d0f0a1d84ac9834f0aca309ca0b47858f0a0db444d825311791fce1b687fe8f57384c1128e1e8f4f0dbc16d478b8d6a08f23bdc4932b451c964538183117119c66c381cd1b6d191e1b18ffe8be307345fd44bd8a9e1b9425e45a3a072517a2a0c207040a379a229cfdf264d0e8e2b28aee830b06141b6878b112d089e11382251c710b06263844a85531b9c48a41858b4a003c2db801d0e4a1cd429b832d0a82061437c85f108a60e043b3805d0d36191c3b982a905820e8c05942a9830a1c9439a85a50b6e1be42f8832d0702114c3b3869b0c8e16cc15485a30f4d0e8e24c83a28c8f01741e987350b66062c0c48ca3196e080c1028c291a0a551c154841f089a33f466c85ef15e1114e392832d070217c40c285a50e4a1cd42d9876500ba19c41e987ab0c8e1dec81189670d5a114a3d5c5a50b6e1cd437c8d0504ba1fca3bdc5a50b6e1cd437c81890c821fcc1028ca28be306240c285a50b6e1c9439a86f90f56328c0c58cb7038e23120c2c725065a0dec3bd8725060e17c439285b70b5a1c642d28621031606240c28cbb038e329a0c2c7350b6616940c5818d03121adc0c2823b1072328464a8ca5044a1c2448448398316071c65c8cb30e12081447a45f1860e17c23bdc7250b463f641968735031e06242f8829b0532134ca2845f185ba4a7c3bd45a3831606242f885a319391dee39a88eb11ca23144688347290d191e32389670c862532323c6470c8225223b9c77b0dce1dca416c1d31af1205e1f08fc2902b3c741018df88fff06340c7834b06751fce48f86e712cd1fae0a78d3c8fc316cc2d28fd106ae19bcab147c78316063c8c447b586c64aec7f9848c8f63153420a92368f0b1cd43c247ab91e21b9c48247a7919a1b9c475478b8492226a3c2c35b20151dee49086e912b91dce37289188e4b0d34805472186de07c411f8357067609c413980c1014a02ac012447588ea4b2a38fcd1f1a2e34c406a8de08e0708fc22882388de7124c23f8a7e8ddb090c19c8923042e1acc25d452d886214b425f46eb83f23e42371c6e925dd1b8695d903926311b7e2b485f28daf19b49f446d18ada151c3bd92ba8d2f12a42be9197098103060f882392012030410b469186c64f32341c02d0396014c34b81b084270834109833a8cef0744896465387b612543ff91c08c7701ac9374631812a010c00843cb806a1f6c83593a5079518a6036905e8c4755fc72545f38a8e15fa2f3c5d10c45173602394030762177c3a945b98c5e026420e401180223f822dac0112acd16c6008954e8b370044a15453f8022205a29dc01124011386008942689770044962445180224db2210c0110ca50f3600893c2877300449a443a180224d621cdc0110de50e16008904e83e700440f943758022432a155c0110dd909fe008838484f300442dc4025802200920ddd05d0b4e10720cac7671679045603391b281af134428d405d80ba035c08a8195037658dc13c427d89a2057c902427984f2574413c8333066e0b44a3a827d073609fc67a83e119b509fe13f83e12bad09fe1cd95d484fb09e4199833705a251d4ad7427b89a241da13cc337065a1f1c30882ab224a1cdc199837b23421c7c16895af0e321c6c2ce8503216507562a5856d279a15fc18c95528377035c08a8195077227aa0cac27b04fa09ec0dd80d7022a449c3088243065a0cdc032837502d20a64122827f18f631fc62481d504f243e40ca437580ca09ec08a8611048a09fca2581d484ff06ec167427b8376017406b8115065a0ccc13f96350c22449c15595df065a0ccc1bd871f0082019413d82cf8e721f8213fc115224e1f1c02e859301ae18c20ddc05d01ae0454893832d066606ec13f96350f8d09fe0dd827d822a184406b94530e6a2ba402e832d06660dec38f8ad304fa2634180817d18fd09f61b185110a162b8457194c5279106ee02e80d7022a090c1968333066e0194b1b81bb06f61c7c8c38299011e14442cd41bb8c22449c155804100ca577c196833306f61c7c0dd823704f71b249758511011906ee8938611074203340688c84832b09145b98c83191611a461841878952056e2a79304823b03a40ad803d2189045608a80d700ba090c19c85410e6e0cb429b8735023a061ca6193c72bbe1af410c8195037609fc13e8df108a20b3c6bb8cc104f633ca167c2cf06ea0f8c65e827b19b10dd639a8ae9153e1b9c1028d04859f090c64c8c9f07c6109456e427f84860ce4196821915762a6422983e307ba09fc1028c9922be326a13fccd522be338a0ddc19504862ff45fc84bb26fe302a0cac243032a2ff40ed8bf8832b090c0ee81e7192d061e121832d066e061a08ec11501ae090c1968337023a061e440829a823b04541968537023a018c8c38176823b0ccc39a805d01ae0cb41bd876b030e) (ReplayFast.packedGroup 6 0x20c76c816180820fc4033808a8107020c0b08ef08107020c711802d1ad6001c77281c703fe3c1493683d307fa18f477d8ded0bde1abc8d641ff8106388c0168d6b000e3b940e385f50d4e07fc31e8ded007646b477d83fd09bd07fe0038ee5005a35ac03383d307c2419c77d41618106388c01c802d1ad6001c77281c707ea1d0c77d8161104a1e6c34a8881036348ec740416183fa081410185971bda111c88f4083800e3b940168d6b00ce030c6f6803b01a23bc41fb808a80a71d0c782402d805a058477d402d805a3b642e78053000e3b942f783e50716020c84280e10b2e0884782939f1de100b602980071dca071c0b08efb0bde00b489691bf1e0a388c93683eb01f500b601687a90d2a41ac324925915fe0f4c6f68ff70b2d06be0648e2282c3001c77280c91c460fd407dc0e11de1020e0e385ef07ca116c34a8648800f001c04180fb1ad60f741ec8ef11db2047692282ac81f7020c1e980070bf6017c0e380fb1db200e42e783d51de240f4766811d0f5241ac9218aff274e3ea46f6859703fa3c2435f8447101e3faa08ec1af23b648f41108e231d0201848ce912081f7001c2ea808307a601041d784b7038e448481e91251be23a047668f091cce00d4073814501f5020e00385fb00be071c0c880831ad606c4778840f023a3b649b392450b2e086c6f68541032e1e6c34a912d035e3c1412986b91655047600380831ad606c4778840f0766071c0ff811d02c23b32041c0e11de2020c156c0d51bd9020e0168007038e491476c85cf01061e6c3ec80c915fe42a47db8e230b2e07f420f862a810717ec02f8695225a06bc7828221270d001e77d84e3010635ac07080d5000e3bc2041cefb0b86138c9ba85fb038e323c0d88ef10106496444b879b0f461aac34a87e30fbe165c8df90d521a24d9c2b78ed9055a4efc216842308ea12a440944e39df617ec0e383d307be0f6c1eb8d6b1de23b64041804101164964030879b1c461a548ed40839df637b400383d307be0f5c6b58ed90076111404594b124b6157c1ab8644800f37b42e185fb00be071c64784e31ad600b43248695109a116c7118221012a02ec0348e810e1e001c0414649805a170c3cd88332152097430c44e38b8617ec0e382650f361f6441986190d361aac2cb8f0d26ce3b6401c93a7277e06640fe84b70dd244ac78442658d2a46c48df8e22836317ec0e391431c46099477d85c31f8a06c441991b11bd909960e391431c4601841328ded007646c43cd87d9248e484c76c4265838e44bc78285fb00be0644050863d04063b64204826509c61e6c34a81af0442454410d8b2b0d6e3c32271c0310bfa2bfc90f85971e121ac47f542658bf606c477d85fd038e18f476c85d5160d06c63578896823b047473392410f361e8c3f187df21a24efc26d84b702c6146a08ec5fb00be04743d487e50362099486844dfa2e244840ffcee5207a3a042e781c7191e3b3441391bb054e1ea48dc87db20d6137c27193bf1f6e2bdc0ff84770f6118ae35f90f726a619d21c4c7291d99000e212862b0d4617a41f085c107121184324884321423edc1cc87e5000600dc75993e31cce4974784464988c218ac3ec87dd10821f0440186890c9212541b4854b279922a60708d6a914f002482f48a5813210e484948a386b655ba450c3ad075e227e2208435098e150a44ec4d12805226e00680090275226601f8e9c912f077c912489586de4d5c0f88239036a1c841b781f10472413439b87391b6a0dd432f901c911b522440f42138486084a445c56d25f921f601b887c8c9b07b4b1e45bd8b7a1932444c3e1156921fe17190ec8fe70194a2a47e1848648e23d5c243243919de0298676895700f4255477386d622220d6c411035914be1ed852e86730cc419c4659848648aa2dcc43f0b7107d632c81f48e870fdc8d7473f84863252392c24317f11be61218c9c800f071c003466f85ca4a722dbc73527d916d61b7950c8b670d4c2da45a5865e55aa270c34329f50dce94f954a86730ce427042a986b64ffc98b410b82160c8a0c7c47f09262bea0c6c18d15b20964552418d84c6097454e40218a9627e200ec1f129f1005e63b857e801f00740c68017112e063c1ab800f00420dcc154889a86e7226c43f87252ac618e482885a50b6e156499a81770df21dcc07a88c10b660dbc451889f114e0dcc39f88670f7620e22d9c00f0042402c3768d1285534a5c1b686ed0fe5063e3f08896831b093444a4017912e005c0c7801d0319089e1138e5504463d0a0c6c34b2ac606340c48217016216cc2d2866f1136062ca7382a90d661eaa154cec1044638920c7c0170552063a2d6c73529d50aa6127825f1191063e00b890b049a235200bc8970552005c2d6818f06ae558a0c7c01d126206340c4863911161994495855106ae085c050818f10d21fd49f8892e831f063c0c487430e7a0d1436e9415121d222e00e85b30b4a06340c4866f01620d5c10b45ad912e062c2d594df0fe636d40c585ab0d661b6200bc01d112e062c0c68017031216b41a58b0321c2085a2d6c2a9112e16cc2d2818d0312222c1ab9563042e02c433788d50b5a062c007801700f6021c44681c711224e046c9488d831606246c18d6f0d7a20b23e3d22d0fa10aa644b825f031a06241ab9563042e02c415483410f8e1e1447547c78b66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24a41568e2280070104648821103863c14001805987f63b92001c0410006014e2068ef08007020c77d802d00063b62020c0411ad600b476c80831df6170402987db2c3e12dc0458ee501f604540d681b11e1201642cb85bf1bda075c30c88370f1206bc766864d1e1a3a042c9952e835f022c77281ad005a3b640418efb00b2165c0d7838b1d6506be0458ee5005a3b640418efb008235ac0d88f0900a61f6cb0f84b705264d140d741d781063bec0f681e51d9a48d4759405983623c2408a80831df600b476c80411ad600bc02987db2742107cb0f84b71e1a1b0402c41b1822a020c77d80411ad600b476c80530fb6587c25b87291fe23b347868e670b2605ac28f41af854606ba0d6c0831df617bc02641158082045207dc0831df603ec3578ef081f701046b5805301063bec0168ed9005e1f6c9d0841f01f5022e0418efb0bda00b476c80411ad600bc02987db2742107cb0f84b70b8207ac0458fc5237a3bc407dc69b093e3c32045c5ed00aa20cc41b87e30f124dbc92984db027e146a02cc7472251014e41a87e50f0e00b476c80411ad6020c77d85c103d646440648f051c4649b477280550bda3f141de92531de2136c09f80fb0a3901060168ed901063bec2e080531d7e01940458ee50bda01040d687e5106a3f148c88ef11e0a39e48348f0d1c46164c02c83bd09b6145c97c851c835b00b476c80531d7e01948c38e67006e01040418efb0b8220ec3ed906b073e3fc425b8f09035a3b340b68383131a0f2c75941ad80ca00b476c80831df6170484f8eb31e1a00fc2f081a3189a07f430495291e0a1cec3a386a50c96165a020c0831df601040c5c1df1d6501060298ebf00ca020c77d803f008104360ef8041007e3aca045c04d00a7020c77d81d30116165c0418efb005a3b642e080531dca4dd478280571de21ad425380fb8b263c3202bc0831df617bc0168ed90b823f143578833099a09946f6405380a603ec7114053805a3b640418efb0b8214d402b8ef1210a014a07dc0831df600b476c85c124da3c14842805b0361022e0038eb3011654f4772408b805a3b640418efb0bde17040458619106a1f6c2df8ded04ca20ca045c0830d563bea041c08b1d7e062c07d80831ad600b476c85d7007e44547728411035a399c086816d070602343128f0900c217f47f88e2322723c12086c0831ad648fc740841101f6022c0868ebe835b020c6b5923f1d02104407d808b1d7e4834086cecd05ae0a9c0e78ac681f70f4c07d8eb30bae04342e28ee4821b022c75f810d1d9a020c6b580fb1d6600fc2eb83d3005a3b641ea8ef124d650847828e2308d2073c04580831ad63afc766923f1d020a9c16b8aca821b020c81e8d6a81f7075c045c1e31d6606b4086808b1ad600b476c80fb1cce00dc06481dd1c460fd477283d900aa1e743bc85971e121afca4e41e3811635ac06a80c91bda388c022806b0f5506b60458114821b022c6b580fb1cce05440a18ecd228a3a02045c08b1bda04340618e22821b022c6f6802d1db2196475985cf0c0603ec73390691e0a036c778840f0bce165c217884f107e1f7c88e887d1e11022e01d80650822022a07dc083035a35aa041c0fb1ca61b0c786402d805a020c6f88efa8107043404184071ad5020e0f180831df5078e08683ff01f5062e0038eb2821b00b48e68f090e5200b40868eb309a2492a086cecd03c635ac0038ebf021a0f7c146410d800e3afc0c5810d005a4734784804b02d613443bb83af25d62b842ce859f0a3e155437286e915d216c455d41e3805a1f2c0ebc0071d7d0436016810d1d9a047475981e5039a35ac3e58ebe823b178c903410d805a012c0f681e303ae35ac7598ebf1132178c925810d034901368938ebe808307a40ff402d805a3acc0208407023a388c030804d0115045607d8d6a808335ac0168eb301c2035477892691bd900b608e8e23005a3bec733803503be01041f58597022a20d48359259104a37b40fe8047089a43da08acd6b000e3afc77d81df04063b9408a80d50d4a37b478280950c75080e0038ebf1df6077c3078203044a183c11b862d0d310fae6b580071d7e3bec0ef80350d562bfc8358835022a3b9430782030e0a17a4156d0691e09080e1e982a2822b0f7c2574041800e3afc77d81df0082080c8358835022a165c35582ad1dca17b438283d328410ab60359222822b001c75f81df0b864d9c7788fc51dca183c08a420383be49644128aff1bda07f42cb844d223d04760168efb04063acc2e181df023a03246b583f108063b94778852f22623f12112cf050bd21a94382411d84063acc112811c851b449c77242258082001c8b28ebe8407178c026802d1df603246b5820300ca0a346268ee50c12016478284691a0e0f4c8e080c30fce37b4422939927b6165a101c0c91ad6178c0168efb1d7e46fc3d787e90d3e3b942978ef108062194101411d819235aa016c02d1c46047477892450407030c6f6411d805a0344711402d805a01846b58083823a03ea016c02d1d660134202906d0fc241c47729229299208941018ef1248a50840418dec844b17f47c042039d7e3c1410186270cca43849174203844a11845a88aad07ba073c6b581ff8f4a3b32016c02d1de249142008ded01aa35ac0209420810703546b5402d800e3afc42e88a8800f00b46b580071dca) (ReplayFast.packedGroup 6 0x1dfe93d94be8ef7407c87547798a9e15445e7476d8dce1b945bf474986ae541a002c79700091ca62b687488e4307c435d86c1283608642ce81a48e1f152c2c0903926291c3651080b514f51c1638495e28d3f0d1c2b685a28d2b124c5e94689820e02ac8bb45bf8b7e2a3a341c08f039119662b990068bdf1cdc83d45bf8bde16fa326c709172111d6309873085730db41a581f105724052215c47508561fec18c94f08b7f16fc52b864d0a7e19647e885b68cb329c451084e314f519363268fd10cab2a3412e8a0a8c9b16fc84c80a1151a29c453d864b8c7e15449f887ef0fea3f6c4348e331fc5192692d8777226d19162c98eda89c7138c237463d8ad6274a31dc47f09122f1a318d4090e2d18b67ec9347171918ae249848917a9186623f83888b7f16fc2faca570bdf097c4f945ed84b2282a2dfc5bf1515179e1b68c1a8b7f15b4547854b0b7e174e0bf897e8b7f16fc7ec9347148d1716505825513e516fe5478a350a96145a2dbca0b049228820d5c70903563d1a2d9c615050a0be49894329844a0ca2270d2a120324bd2164d51910d504ee7ef84e081df0b24077813a8b630c5c16b40178602005a2d1d2a1207217ca09dc06f0275166e23986872ad915be41487d70451150610a94b48a7f1d9436c429385263f5a29ac61d0d9d14be18394aa815b1f1c24640a7814e02b401245258ba6174445143a18dce0e8228ec2df0741145e633857e89c71dfc43b92ac89b312b42af85050dea52bc08993f51fee136226fc807103e12242bd44d58a96168c81544cd8dba10c63838430898707b48be44bf8eda2cf2257c35b0aca17341d1804b09ae0ec42ed88a2881f03dc207443185f61cba0e2c431038a12fa24fc49b0b29103e374840e88cf011c7f4445b8792417c2ce80090759113e0bb817924aa13220c4c2a5031110be45383aa801f15641ab9053001e05da0c4c71b031110b63b294da885719f424087fc884701ec17b815888430d24867440f8986148c26244038602055493a872e8803289405a8a7e87fb0ac434143f784164fda1fac6dd0e650fc6a5786f5283d0fae135926505410ca60f8832904e20864804804500490f36a988bda876f10d426a907687130e2429283b6879719540e143bd86b61594a7e43b985d60bc417289b087430d049f7943a8737155c3a9438b8a964aa497a438986d211fc343908e870b15240e0438383a2077478b42fd804a045c052950a859b0cbc80742ad88563c1a007c00f0c610aae00787208023003c00842a7801e5352146c00f0b6509fe00785b084f3003c2cd4265801e16da119c00f0a7d08960078420842b003c1e64213801e0ee2101c00f074107fe007839a83db003c1c241e3801e0aaa0ebc00f04fd070e0078278804b003c01241b18426068a0d7c05b229506b6166874e83174ee40e881dd1c4d06160e781db1add003e0c28255001d06263858002830b06240c288d48313062412c88c4830b06140c4c1fd001d045678a81151e7a072c6e3411583ca07346c6410d86aa1bf207dcefd039a3b02045c8f305fa3c640ec8f2481070da42a5877a80b3124c82440578e12000a029c707000501369e4804190c23f6c97f403981e2150a019c5610ea500b6366862d0d9d001e383929b25c1000e00380831df600b476c800307ca35ac1eb8ee500ce0f4c086400781063bec0168ed900060f946b583e11de20f5c77287431e0a0f4c03380331d9a001c3d4883b0e523c3478493b70b2e213c73c8dec800f020c77d802d1db2000c1f28d6b07c23bc41eb8ee5000e3acc01f874300ce0f4c01c84f91d02220475f860f0546510c3d0808d08ce22548c1403981063bec0168ed900060f946b583d71dca0f4c8e5400780663b3400183d3005a3b640418efb07ae3b940d683e51ad6001c0b181691d02399c84f879b0d2a48f4026400780060f4c0168ed901063bec1eb8ee507ca35ac033944b1bda020c77d802d1db2000c1eb8ee507a6001a019c0831df600b476c800307ca35ac1eb8ee500ce0f4c0b6944b1bda4a1c7598007800e3afc30780c30546388a001c0331d7e000c6b580c91c4601ac06a90e11bd900ce0018d6b01c23bc4020803307e63b92019c0031ad6020c77d85ef005a3b640458c8f006620ccaf5870d0d2a1f8c7408ecd237e4dbc0b291e91c4500ce0038eb3000635ac0418efb01c23bc4b08859701aa03246f68e23008a085422390f68007010402980330b2e000c75f80071d6606240418efb0bde022c0168ed90d5e133402b85351bda3b947118095278a0854033911f089e16ca019c0831df6000c75f85ef011601040168ed90b821aac30c8d67106a20cc71187db00c216fc6f691b1012a3b941fb8ef1214200048b391a2800701040418efb000617b402c40038082020c77d80030d5e014a001c003011601040168ed901063bec2e086191f8620cc20f87e300663bc421284cd0b2e37b41fd8ee50a5e388c8d6911f042a3aca019c40d0081000e0418efb005a3b640198037007237b47338eb324ba4e64784859700060e22045c0fb011635aa07dc08303d63bea045c0831df6062c045859701f63afc0418efb19224e642ee803f2a8a37b40d293c1041a07a47668bdd1046030c9fd82331c4503ee04181d31df5022e0418efb005a3b640f581d303be07a46b58ebf1d663b340018ded0186)) (q (ReplayFast.packedGroup 6 0x98c1278a248e930ee43a4478f826604c4012474986020bd44d74721936e0bec5b345eb85e22b122e2c1271f9d16fe13582da881f103c012456f86c61232260c6e5098113ce249847f09122f2a262d341111233147b5440f83e6472217ec48f08fe12245db41c1a24e49b48104159807a0e8a0aac01b096649fa094c12d0251049e05285c4823f198c80440f984e216b2073c3570a6612cc7e781770156045a03cc0671c0500ae0158fd104ce01e4073929f006a56649a3825f13ce27e439a82352a49039e03c8fd10af2039c07c8301062e0d5c2af81771d9e1dbc3b584d30cc6228a07cc97912e215242b781c081cf00d49e988290fae08a412f89e480f33f444ba8a510a920704410879900f2039c99880f528f627a2073cfd114a215249a38a3d0af21dac6498235142e186452940799fa229442a481c110421df43cc881f1fbe201c4ba93470912136c51582fb2056297499880f528f605540ac943d00f2293c282902d01424cc407a897514560bec52a94f30dd2103c07287e70e661cbc093869b0bd61e4c8de408588fe12244e5403788fe12245d0402b9fa2099c2bc802b0d36124c2df40358a8e1524537402b84ce1d2409f8fd10af2136c17e84f3098a090408480ff25821dac73480a5004a013c0968e8301ce047c3ca878f01f200ac01a80371ada3ad476d808520d913161ab8fcd1fa228bc51c8a330a92070440f9599100e28ec998866301ea228c36e84c5072e143451644f384ce0bf47e8857914a228ac24482410ed613ca17ec3571f9a3f4417e82290faa202cad2838514dd0bf62b683571f9a3f4452a8a5105fa29742a386e90be64cc440f80f5100e13141cb850d149d13ce779850d094110ce23f848914d90bf62a58a5514a24aec81c81c084cf13cc219951b202a4b541b681f11fa20d5c2bc817f12f21224133845f130a1cd4998902d26a616b4075916d05fa12eca059055094a40740d2855d2a99117e2bc845e84cf3f440bf89790a92405416e92d506da07c41ab944d130a1c844be855f253e43cc08891d512e21bb407a86e70676099c96d472182fe51344c28fd112f212243f287dd12e110ce3db83571f9a13cc7e8843325ae1fbc3fd903b25ae0db43a481f1266240b42d680fd0e411fee54a826113f11fbe1b681f10af21cec37d86f3094a1fbc37286e714651fbe06680d901ba39247008dc128164382219c1830f6e0d5c7e68fd114b62954528849308662974998902d048203d40508a2b0dd21f9e2a385790ada1dbc98c9317103e18e498747b786ae13cc7e68fd10f6e405496b903b289a0b743f3872994ee2a2452684890e511f9e1ab8fcd0fce28cc1c58a448fcf15b47e886e5257e28a452084890dc11ede0c1835709e63f340f88fd114aa29442a384890ada15ec3db881d14ba3f6c12087850cc64bd44518a3d0bc20dbc2f786fc8f6f0d5c7e6818314aa3f4452884890a8e15b4370857b145620747f78fdb0a6e4bd411a8a3c825304a40124433890e1524372863f215a219c434886b10121fd4405857b0a52149c21987b727651f8e37487cba5ea1c2433744f38f963f440bf84f3253e1f8c4bc897d02fe12243f2cfd90e5225ca3f1d45b253e0d5c7f7824102120c3407f92c10a6614c40528025025a05bc03385010fc33efc36944f382fe3f4427987d992de1f644bc47dd8a9240ac435880b02fe11cc4bd44f38f963f449ec87dd289a13cc50d8a6f14ea15b43d2c7a5110913ce9ec84f3150e094c50f44f389121f843f18a130ada13cc44247e38a92122499880f50dd215b498c881f100e13141cb850d04891f8651284e314fd1f767e887cb27b22f443ee87df94ee12242b6857b103a3f6c97a931d14991f763e58fd10fba28bc1c5931d14811f763e593d9091215b43ee8a1f0dc2284a3eec7cb27b212242b684e314f21b8451847d989c625ea239c56b08e64c623e5cfd103061f1e52887b1942e1eae2718a5282b7149c0ad47a7939e138c4ec46698b7219a4957444f82ce1e9c2fa844f11964cc23d3c44f0bea4c740b385f5089e1d849ec8763151615b4546958315061e9624984f28f3707c419d87218976407c938444f82ce113c2fa8655ab26159461590350ec24cc499c93532ae6215c98d462ba5ee0c4a227c44f0ca9174e2c1908b1109113e0b385f5069e113c1c0809106d607ec189444f82ce17d47e893310aca0d3c39a87630e420db480a81f10ba63f64411833b047603aca798577089d174e3b1862b1516174c3cd47a3904617bc10a823a8f3b005400481168f37160c40e8fdb2b051a5601e8bea8c571a543158be48f1307c48b690148ef70854365476d8ebe319231dc1b70f4d17b637487328a7740440db853a8b8b02ac01245bf894a16de3b78ef2885b19a432b81c282cf2a3c2e281670bda16dc29f865502cf17142df85f50c760db4216901525ae07c41a5820f27b2426494a86890eda1bec07e816709761e2406e8c0b0ef51e26646877a8c7717d439085bf0b8a44fc18693d9252a1db437d81670c751e1e3848b948c7718ec06680dd017a34da31dcd69019202f471045c58c7617123bcc709159d1c863908aaf04c22d82390c253049a2c1231dc63b15151c7639084a48c7716fc38e8fd10c764c745238fd127b21de41c8c56d072117b62f68a568e3b2a2c52b81832b310b2e16586db0e39) (ReplayFast.packedGroup 6 0x4a7c4d34817933a4c544ef47f38c361b32237c489004211bc3f3c9fb04aa278a237c5490ada160440e8fdb255a281c12a846e8d2f0cfc1a08b3683e7012c43b409f83e6027a1f8c35507e106c62ee81b08b5b15a434b43fd87fa16b23d1c6ad10511dde1ab888088430dac210418989b606222b7c1810add047e1ac811e8eb70084227475380c25152054d01503e20db41a580a88ddb0ccc37645c18b82205a34bc5470d2d09961ad82648e3b0d6433187528e274a7c4be45b58e3a008438985b504b22cba2dac47f0b69078e0f188a28e3b12242da4713806e16d2360c35503fe1d3a35bc63f29fd16d63598a170b6a1ace01095168b6b16d42a48a508b6b16d42b68581103a3f6c9568a528cbf15ac50e461f860256522cdc5490b3516d60c185b488e74f2481c84728bf30da43438be30eb516d6010817f134209244ca45ad8a4a2d3412e8b088a4b094c1248b2287fb098c1278259161d0efe13c83a2871303546ad41a7834e012402283a282b300ec0ac405583e201520fac1f103ea506a1bdcf351aed0de683693d704310ae6292861e805717e41fe40218056008496a82b8865307ac0e88f3e857707ac0ee8f2485730084015834b06520aec030919f0572513c95994c68577008415d8329109a0de4332849908221b3a1bcc02104ce389441a8898865302f4010826729c10bf66e28e97028639ca15dc02104ce02f43f384331c4a3bcc064840d1ad90ae684e90f9042d09ce2fd83be84471c8c7d840af86d617ba02dce4d01c2034469d40219fa2008202ac1b500aa0cea010c021015e00ac81d805a815f00ac010805b25ae0db40f8834b04ce15e405795030eea20dca5a827304ea168480f81f5834a1acc10c40af86964b5c0f8836d21de2c0ca4886092886002438e954280b700ac010836d03e20d2c133857900b607d48188db504320ca47ec94b529ca533c90c87670d76088ca5b8531015d088e58187f32a85016e015802106da07c41a582670af20ca480a8fd900b607f4a8187750dda20dc15d87a3296a000c32f86bb0d6e0864a5f9219296e0bf442241fda1de2c0c15b827280b70ca40158021202a3f6415281f104420d2c13381fd0af21d9c25284f30e6a208c11182bb057216ac75c9503000639f480e886300b617e40d98837034a50643d482191aee41ac99893a7113a3b4a155cb03036a0aaa194c02b00420db40f8834b0af24054194837927ee50249ef854120dd0de61899014865340541b681f10ece1cd4189916d266109ce1b681f10b5a09cc346876684e70db40f8834b229a0cec34786b31b69088e8778e372a8507d633290f4815f40540f8834b05760ae42da882326a249b42d5405584e606dc1944021909a143405e822300aa00ac3b0847104ce00847ec8583103e3f7c1c4884e8043099c1118471005601543b0884d0932008436080af037e4fec28295291a32160c3bb8bd110420de418983f70f324a8c07a947b2b1502be133822308e200ac02a8761109a1264453802080ab02f402a40a9a7ee085a02ac2230af2129420f884d00560d2c13384db11520dac7ec837b017e1d9c44c81f50cda400ca728335015202bc8cc8054815f0b6c389871522f6070c2f08ea8815304cc05480af1a3250dc10d48a9844615e4252841f109a099c26d889911524ca402ac003106a0152454c899114f10342058018913322644534777915610343618777265206fca94807b0606366c4548da2915709344b748a98e463682111c0bd0056088c13388a908fe12247e888aa8a6314c489948ab849a2d52454c34b2136550c01d88ab1d72073c7628379115122ae03293fb041e021a454c1c703a635dc77485d707ee0692111c22308fe12247e88aea844700ac426834b04ce136c70d909b2a8622a410793fb1d72088c4f148a987a65154032806708223ae476e8ee91a2246fa44ccfd111310086010846f13c5229e0c78672913315244f6489789621122426c0bd0af221340158899011e0d2c133820f27f6229c23f848f112e09345a848a7a136386c75c822313c6073c0e381d31d8a35dc774830d2995226613385792a86346405884a0912f11fc2478ade912b38f40648d98910343cc093487d8cfa287243bd18d239a1d4a1c4c389264e217630c8a80909f289c9938a12909b3f4425048459dde3ba2421c70916d1210671080c91ad120fe8158a88904b11fc536438b88fe12245c58bcd07162de210ed4cd04391e563ca81e7104920ee0a58d3e906f07c41a592df206120d613084008b17162c512483390523e743528fa490531a843558f9e8d3301ec414457d8a9615244e7402d8d9a00b434c446f8ada15f440e87f913de11bc4f6482d816a25ea2e3c5c7180920a6448882d1add209e69081d31a3520960e78d88902736240e98dbc8ce7278c33989f6900702dca4781168bef08742ee821681cf12b4073409f804a049c04f458b8c3229fa02ac3d3081a0fcc1ff840b1a52386470b8e1d00aa17dc017858a8ffb11fc2498baa8ff7294c05a8a168fdf14cc9f340a9826604c405447e78af2128417e8ef28fcb158413f438994620e2450947dd8ed63bca3dbc56d2a59103e23f848f09262f02054c40f015200923cacd9903a23caa3bbc6c327e51d261ab817682e71ddc92d81728caf195c92888a28e4318cc04e841c87731d241dc87208f27))) (q (q (ReplayFast.packedGroup 6 0xe8e3f8932d074520961aa945c85b70cec11782da8fcb199c3f247b38f660b6a0d3c35b0aca4ad40d3426f866a09bc38148118cb61bf23ffc3090f6d1f669a2907c8f6f09aca51478d80864b0c182957310ae44fa3a8c82d12dd13062ab87630b2912a625484c08e4f1d4497046ffa5c221bca69468b8a9a1b8a291c52313021a2c37f87d90eca4b52388c9b90e22274a37fc68b1302148c352c53f0d2f25b4124896e8d231c1c4d4468b8d1625d2346c32b03ee505a316c62d079110b687794b52a0620da07cc87b25f502be0f8834f01f202bc0db81b5024e10b4818468b84be25aa339c317115a0c52316c6290c3d03e60f8836f01f1187e303912704790e1e1c382f90dfd148e4c1826112d50fc61f88974899b049c82943f184c6260a1f5d573296204da02ac56d06ce1c4402a8523279906060c08577004e21340138a750e4e009c40e8fdb0e0e405c53641d58e0e1d520c0c17f03aa060400b8027089e15142bc803507d6294426683f12796135608d8a40899b08c451743eb86b61d8463e874e853b184435e83ea80ab4a4c08d805483ab06042a5802714ed06060bf818103aa028c2bb41d586b6009c00b81d50c3e517c40e8fdb14a222bc3b08307288a47bc50d41d5804e005c1ad856514e2517c5288a2f10421d843be84cd0e9d06060ea8027002e0604051959917ad07560bf84d5004e005c30f945f103a207c7ed8fdf14a229dc970870706320a740ea461f8c5a2e8a26ac17f004e28bc01380170c3e135453b461f8ada2f5c28b8b7a8b6f07dc01245b584f205ea169c11b147909c61698271026d15de00b844e87e309ac08983f127e913762bc851885973cac0ec8f5a842707dc4564027804e06041b88549002e122410985f485571cd411a42138e0e1eda051c7070d21009e01380a32ac1055e8318116814705fc1c2881d1fb60d5c00b80270bea4a4c2bc8a3d042650e41b781f10e0e206c19d80030cf60b2c11d40278146009c422810584ba22aa013c0a302fe0e1440e8fdb0912009c2a48017089e05fca228053205a02949988735002e0d342bc836b020a07c415590150b6a208c1fa8577099104160bf8a2504c219ca051c017004e15e43b08c7d2671009e0bf802680ab1c4440840278a92005c227856d0afe20747ed92930912009c454836b10421df43cc881f1fbe055a013c017089e009c2a4856d0afe20747ed85790ece511496a881f1fbe20747ed8a2509ba289a013c0170912113c2a4856d0afe20747ed9293004e0db40f88055149a04e418e84d510362914514867b27ea044408284ba80ab07c41b6881d1fb60d34057881b0cf616ac0db8225206236d40528054804f12242a4844f0ada15fc40e8fdb03c6207c7ef80a306d21c1c513884f143a0754013830704d61b7487d8a1e89bb43a418c92e088d728f4a2b881c879b1c1c40d82fb0d4a1cc2190c4150cfa405c7f1846b09ba0c843c641e3a526078a141d35321fe4cc2109d445142d014e38d805283c7511450a41e18e0e43f2051d08f25c229ec3438a20802f028c0f08017137e008412c8996802f005c051882503c60c04010818104260cfc1e68b1d09b222c49a3421386c6060446e861f0f9e3f6c97a847f1715078e2bc81e1104a06040f18017205a1ffc9fe84f30b6d005e41280a3002d078e141836f0af2078441281812872008405180170aca0d6c81694172ae607dc2f788ad29e60ef4346868b0426078a1e6c33f067a2c5200bc021030215e434b83632b32187c00b83cd0a0a2f42458c547166120960f080a314a1078601081e1014629d412e8a0483c3028c41281e088a7114c40f48afa68e29020f0c1e10db20a0a390c34709c10786051884d00421d842c1881f1fbe54d4502884d14ee0784ac3829d8dba0a72387c33f002d0fd639083f50839005e2b68363002d028e38780a312ea008412c896c81470a0c387802112da028c45889830c8622ba458c8b1107a2612458d28512f522be4bd84870ada15249a587f1103e15ea3aec5790eb90ef61b783bc8e1f1c3c12e870f004222aa387c0210e1e2112455c26113c11c3e0bf838500425584244828310421df43cc881f1fbe20f401085490ada22ac2b6836d02af22bc183826b0e1e526412a807b141228441818157261122be2b68549115e425c12a89f8915f284481589fc8e1f27e438789e0915b0dbc86748aba68e22a23f9c68d0fe522a64ff870f14990fd60fc823a87d70fd445143bf8486015213fc73506b60dbc135833b03ee45342b281b7036a09fc0ff83bf04f2196c1f548a7aa423b3a43bc3171d9e0bde1c382f70dfd20ae41589e688bf0db422f904488df4a04815428388de0a0c43b817f134521360bf897885072134141846f004205fc4d5825d132122660bf896e909b0a0c426802104a609244ce47cd8af243c23dec54910161f3498f45b5a6621cd41a6836b0842418ca7942838b6a21dc44c902d01424cc407a876126721b7498b8639289a27ec822809106d60b740fd8a1514260d0c13482830f7a1fd49a58a1c913321dc237802102fe26b44c89285134921de426802110ed2206a5d92f490ef09244b6484d82fe11ba3aac56d17c61d52422c9f70d530954507446f88de211450d45d38926174a164c49305921aa214ec56d268e168c9938a4114de28bc089829c908b11bc30c8a6c9053) (ReplayFast.packedGroup 6 0x14bc0294055830200cc1a88277048e07c402a86650eb636d411b4055830200cc1a88277048e07c42bc80550ece4b543ad9439046f22b4029405583e22094801866d052652aa019d29f00aa0604019897506c6005c2d681ff806a1cba019c05504ee091c0198181107a18d202ad29f00aa18d40198277048e0d54a3e826f0dde08540ff920905160a5422782372936014a0ffc355006651f413b82470dde09bc10a86eb03fe0154904829504fe0d54a3e86dd067e21344b9427f86de09fc207433fab2625d212dc36f036a16fa02ac25b00aa152c2b6857f103e3f7cacc8a01068e4a8494f8a5484b7015490480f5253e0d4c0198277048e096c2a3852514aa2824a3e8301067e1b7414a828b11ba21343e98a450f321df41b7840284b701540198277048e4d1c12d8a5d0e1e284212dc26f06a651f4377821524120a2c14a929f046e526c51e825913fd01567ec80550a9615b42bf881d1fb64bd44ff825513cd015601995931fb20154526934725ea149443c880b0a0a007c535405580aa2a3a019c0330a3e06042be85770ad2517c40f8fdf09ba19fc1b2825b133e1adc4cb451f8066005c2cd84dd9fb200cc0c08017088f014c38d80571375103e38a907884df16742cf87e4831f1614347409b8eea5422019c03304ee091c5329560806715e401984dd1fb2026c019857909ba3f6428284a7081e023c3138d610b063ba440e81eb1fb6063a11bc5630cf20a32019d5611fb200cc04dc053089d00ce13b824706da0d241c0803304ee091c1b6809b045a08dca5a9036831f09bc4f7409b8eea4d0ca3b85790ece599c13b824706da52ac81b9331088e508c870844d273245b4036809b031e1bcc2ae418f831e3ae46b08d771dda3b74769867707b243143d4426f905627da019c277048e0db41a48033070107de42f8f28806715e43b385612cce09dc123836d06921bc4019866704de520c183833b03ee4d0c1469037088e068c21f851f047a06e4a2195428a3f15e4b338863045e3aa428f84f524920f4c9b8818f1dba000c73e88311d711bc62bc87670e8e508c2bc8277048e0db4236429b84d622b4121829a8d6714cc97342bb8576489a34fc03f2a7d0ca619494648b6f01bc8b04145828a20ea2d1c4990fe6080c29a877a80a7136c02945198b6e52420fcc1f9047d1376406876a888f40dc223942286c30d8404144b98ad2124c5f1944086c3136c4374247848e3f641b04365902e27321b0c361048e020c13384b912e626141b288a8897312e426d85791826146225cc98309265634a2043618106091c1b0826680ab01545264361a53e06041b095930a4a07821b0c69f0971078e7ed81e2848f099c041824709ba0d8439785470e2513764ba8247848e020c13384dd049e060452e8fd114024a7c1a385690b46295226ec18106aa51f437a84db09b91a7e2a381e0848f099c12388ab049e25d2123c24704cd19fe4e2899500b2271a2cdc5790ede166a041c083089d166e37884dc8107020c01082670b36138c503459b8492099a125c9ff09c22822041c2670496020a128ca0714861c8453c424b8042482c1248a04810709441338083002e564c133824b0592166c32fc56d0a962202125c24b04cd18d64b689850d3e25f2125c021049218645034083804215e404190f1049611ce0bf896c859305fc4c2408388e600841648a0f01062842164c5790ece02fc1648505081e129c7d7856b8d0e19fc53f42c98c6a15ac1648a7e8ad70d1c2b5824b0b462a1a31ac24b152911ce26c84730ada15e40bf90f10f4a25f22cdc17f12f511ce26c84b90a8e11ca25cc5d3150d11ce2b6857f103a3f6c956887114fd09462fa84b90306094413384b92b32060c2398a770b362a0225cc26700425472239c241002d094623982670bea1acc12884b914ba4a7c52a80210d3e280225cc6b30cc252bc52a85470c6a094425c46358d0e294a2d6c18112fd14962a5854715110946905951a848f14941288247141d11ce38285f484cf284c013c0270c6a11cc2d6920b27b2286c50f8489063a288432f8267212e27ea2d6c0270c6a11cc2d6865f068e168c9ec8a1e88e718d40138a17279e482c50f8a1b08e6287231ac635004d1c1601083fc8c6b09045134591ab260602013ca13004e22c444c896f0b2206022d6c63513f51646ac98a270b2227ec3ad93e50646287c45980f50b5916462a58349068e15b49a3857f0b46285440f8a1f04d60c1c7ef81130b2118d60108fd90e090dd631a83749163289413089e2905309744fd40a38a921cba013c8b12a661d6c01388b5030226b44d18489063a20a2013d51b2a661d6cab488b5004e2d5c05148b59fa254ca3eec4990fb922ce23f8a1c91630ff4010886e841b08341058454804f26840138b48915f0da41c648ab9fa20602454c54b0e5d14d624c853491034ab423f8be290f70bc4978486fa53e13722d6c6e50b5911e62b584790af5213e94989b68e0b1c6c3828002909b0bac44047878e0e1e1a31ec5690c791c2e38584bc904b15843368824901b0d5437a94bd0de11cbea2f94d7103913a6373872f10a2214c4068fdf09d1209e41381d103d637ca41bc1d91c4d1e066ce8ec9029a39aa399c8530e6517b63c085ec905b187c82e4773860e09acaac862126f617fc3b9466f8cde1d623c1c71b1726000a18dc31b0f05)) (q (ReplayFast.packedGroup 6 0x2d8c0ea40358722042c1b1851f006a54d43974189a0420efca5a81b5036e002c83785f7189900d60c4810b06c60dc407d8579037a152401a8887145d06f6397851e831306f4085c0fb1fa2028c07d851f02160a2c19092d7031228a2145c1f106ae4c74515811f82120c2490182431159042e08f85610a3e0a2c19093d9021606241b2432194a250bc155d08b07090a2e28f931d14ba10cc1db411f8722028c07d8561023e0a2c41e8a2b05565552145c11f0146158428f856909e60c842c0881d1fb64a4ca1792d71451047e05180fb0ac215941ab8567107a1e1438e811f14a2178405284890a2e0a2a2b3c56109e60c8414545618a9200d49ec8a508517147c2b48581103a207c7ed8807252650bc9ec828b14890c8628f8569263a296c5288a53070a152440e881f1fb61fe4190451783e20dbc2f78215077f07c41b785ef204206dc1df82250431099e3ae80fa83ff198c38e81f1297d06f607d82310eb5028e05181bd144e078413341bd814615840de80fb13f625bc1078259142d06f605182670ac21d6c118944d142d042e1c286df14dd028e30c810b037a028c51881e18a9615b428b40a38ac2042c05181e12b2621720f0c619049e294a051c369030215dc05189788217158407d875b03fe042c9ec85672a6a07822b3c75b06d255a42b380a3145d159e0f08549046229420ffc0fb1fa203ec1b481ff0eb515862c585610eb6174c41445618926160c40e8fdb02b6206a085c10b01f5151e2b486e08a6b05fc4e3452f81da045a00bc017004203ea292c0fb12d910b60f8842c8a3f1d6c07d43b78a960eda05aca27016a2a02270c1931aad137e126824913c112a61298828890f018c09b44838306285a041c4db010511e60c089d708f1020e4d28691010511e61b48017030218f42bd881d1fb617e48ff8758880706f44b8415b8ad6056c51243b78ad231b21cec7070ef10d9681c8364824b09a409243919fa203ea10fc36f043d0e3e1a4877286c3153c254424b8a9e4ba2107c13f0b21007e0bf801e83af197429a4085810a148a0e2c2671681015609f8054837b09dc1b04181827e06020d6c441076d06ae39b81ac834f0ffc450412b865a1bb207dd56127b203ec50480fb2ac2009c4fe86e9025628441a2931d049504ae07d802713fa55841a7820f0f9627fa07dc0270256558407d8a330a4a20fc4308fdb263a149a095c12b2ac20d3407d80270aca40b43b0883d207e4ce41578c430bb2026437e86d50ace137c519412b81f6097454340fb81f614340959561004e059c2b481a70356061c37080f508fe12248ea856314d906ae1a385690a8e100c372886710d620244058ff90af603d424491d50ac628ba0d3c38f1475056e2b5887c825755841a7812b0ec2564c998902d0db2310c15780f5014252c40de80992672159401393170cb61bf436a856729a21b7431c815b0a3e122498c87bd103e1efc3f88285269627ba0adc9e504ce06ac514412baac2009c095825d0dd21f2c98e8a4a825728e4249854707224c7451440fb804e04ac07d8245145a1b4453540fb82560914ab0834d004e15940d3902d02b61d84ac9883d262e4ce41578eb52962196c3279345037a075c31280fb073a000a0add33101ea09145168a690dd2124c2c1881f0f720a144f5412b804e04ac2479561038a1ba40ad80f523aa45dc2b180a10ada151c2bd86e1103e121c53b415b82b60e3e98e84e0838b151c51d8347254221ac40584791461056e0ad86e08257558499880f5205a02840e280270256564c517848313d904aeab08027091e151c296856d0af6151c99880f5205a02840e2848313da1ba4410877d266203f4816848f014e0e442cc89f713ce1cac1c7830b0e0204ac4f1452d84ba28e2293d2f51489147e53787e314810e3e2b68871071e0912270ca890fc6293226fc9f1143e4a0c52244dda6222972243c39728fd11f652a8a510bea11f42a48a2b09be3112241c6e905f2185c2f6828484a3152423e8a2b14ae296c52a848704a111f62b48a5688e7077c0ee8dbc838b1524241839708a6207c2bd85290a4e0712229c7f1100e14b2207c2f913d1100e9508a3a86cb40ac52643519472221413342e188a61602092c2e102490b262b6854704a309442bd428ba66203d46224251a32e311211bc3690dc5020e23e867d0ea9009e11b80270a8e020c94f817f12f9020ea188026806f0c3486d4027804e00dca8d8236806f009c11b824124164a7c2b68083030600da041c18314ba28041b28a54804f08dc013929f08e609dc1b08083107a52ac1648307068e05fc4be84e112e5020e01382372a9a11cc2bc825721e1009e905929f08061cec13b828b004e020c26d8569263a103c1a8857b08fe0942207c65f140d0a2e39d85790515100e120920b0fbd0d961a3888d0af50a4e42a958685170c341458090846f0d9413b8237010615a414985250afe20747ed9445004d0d969e7803286a3207440f8fdb1fbe0d4498a8a41252629c21a8ca4d25262a3a19fc565262e193c360429593f209545084293848200ca11bc033046e0c34ab0428ba9561daa034c069293d091e7a984e51ec508de01994ab046e0904123427faab21892123c5790ed6229a11bc7b70065014e0f481e71b7900ce0198277048e15e411b9439046a00cc029875a846f00cc3ad8277048e) (q (ReplayFast.packedGroup 6 0x840de9335142606f4010820f010a4a5407a93d9266a0da41c68a32810b00840de9335147606f41079295213206fc042876d0f1902160de8305251a4f6499a808524cd06fe0de9335041e4f64182934524a21d8c98e944d0d1e06fc05e8226841f06f4010824f266a28aa0f1c4e314f906f600b8a230042083c0de8121002e0c3408484db0e3604949668a49123627d20dec1e3037a060c013420fa63a07fe00b940083c7078c09041bd802e06f20f1c01704822a4a0dec1bd06a607867e68a84837b005c1278b6e8307005c52494290e1504ee00b8bc88243005c51b410b85ca0482041c01712390086010808320a2545a041c24f02150086010813b01064a540b5913e8043285ca8e8021037a04ee01382770042005c9ec873b09b62e0437d931d0e361e0c09280cd01b2037472b8e0b03063762092c0171725020e01080830276285c9ec9295024a287a09dc083004207849ec929501ea07fc0f1929501ea4f64010857125da061c439813b1411078e94a80f527b200840f181ff915e2a1a0f1cfd100424a5407a93d9068a15c41b49511071a29ba0f0c0830042296c0de81d584ba28020dec55906ae41440cac177024a29520c1c06121f1049607a81868107005c010873b032900860418a270042020c988810b8ae20e4c50f4083849e008601080830216289c010808302160d340c08765055e29345408687024a27e20c0c0171525042ea26810b0fcd05fe00b946e8217513426f40838042020c0518085144e008404180a3010a3f441298249167d02162b1808523a903ee38386230005028e00b94ee8107008404180a3144e008404180a3252a03d49ec836914ee1a2c54440a3a52a021607e81070ec60c1442b80908107005c010808317ce094c5b24083802e4f6451180170106094c5ec408386d24cc407a868b002e094c5f0402180423f4402a80850eda020c5a74085802e00847e88b4a80ab3f441fe40218042015452e408384922c9202ac027258654aa013c01714b100860108b4f04a62ed2010d311266203d45288a55142e153411b401f967a005e00f81830042020c00f8085014605fc00b8fd1004e25c400b856323aa03d47e8854b0e76007c29280550dce219c3dd82852a99005e22f801712e2009c1a6836d03e202a49ef94090a8102160108083003e05fc0428fd10d2d021620180178a96005c31e808518d9028e085802181f63f44051834b01061cec0c090db25ae4c7416e838b01f641440108fd10e76059c2b4854b0af6207440f88211fb63f7c3be852725760c7442193088303007c051808301c603ec39d802102ce15a42a5857b103a4c740f140a381061cec07d802102ce15a42a590511fa2060452a8a510912028a0c0c0fb003e3f4452887ab0905028e2a3857b051611aa041c083003e05fc0518985014603ec8288fd114ba4c7439440a38af24cc405181812b261d8400b908326710606051810baa36007a051d33101ea03ec82882411fa25134010847c8107020c00f817f014614d41a6810b135a15e42f3410b803e05fc0858fd10492267a085c01f02fe1e9a051c0fb20a23f440108bd1089e29741338a950972289a041c0a30302007c3e6817f0216007c9a99331205a0d3c39a817f0af23f444eb808306da07c480a906322da12ec0939055094a4074a0581a50aba25aa041c021089e007c7e8817f037a26ac4d18549010506f600f817f04a627342a4847883034d4c998902d069e1cd407d824101fa06041b6903b0f350606998839127b2090407a80fb0042113c2b684f30ac215ec40e8fdb06a251141648a1e8147007ca8d933101ea03ec82882411fa203ec010825114a10166218885110a63f6c3dc930d0eb1015681589848067096458d401f814600cc0c08059003a015400f89fd003e00cc02a825513c902be12c89fc80b300cc02a801f015e15b40c08a3900b23f444fe40af803e00cc02a8a3b0066060405186d70066015400f80358a5a27f200fc1e10066060405780350ade1f54405801f0af20dc40de8a8114d611fc3ee41bd806a00cc2b787d51016160c23880af030215b43e9877d05e60cf4803867b0cc2319414e86c8820b27ac03d84e0806b07840198035014602bc1078181003a0a52057c033030202bc7e88844815f02bc0108104815f00cc249858310421df440e8fdb079a113a01ac1e114ba02bc0198181006a0d6c7b4947c815f00cc2b680af175e03dc2f988210f32108c56d40af8ada02bc2f9858308fe2e9a057c033266203d44108799084627a201aca5d006606042bc876f0ffa0aa2019c035006625c401a80af037a11fc4bd41bd8a9615b417040af806a261405181bd0dae02bc01a803303fe1f3c0ea8fdb08fe123c11482311116113a118c505139108a601a8033015e028c0de86d703fe075423f87d5101615b42f989d083ff0964114899283ab028c0de86d7015e00d401981d504b2264a0eac4e7015d06f60578035002e113c1b1803304621cbc2a489b2815f02bc0de9593006a25d20dec0af037a20f405141bd806a26fc2448549002e113c0de8033015e0d6c2b280a303aa19ec0ff83bd014502be0578035130502be05780a30dae042a0dec84f055626fa057c035037a02bc4c141bd802e00d422340af806a275c057810b84ba1492057c0a306de005c227803503e225d44bc80af0a92) (ReplayFast.packedGroup 6 0x46c52145cf828e350a2d9c5a12b850be62d982fb05f20e2a2d9c38906060ff22d8c73f03a21c920c9ca3913ee064c50745ad86de1eca2cdc67b0cb20c222ccd2c1044d16462e781988b1705340a38e608b0735140a08d548b032ef43218b2c8aff163427a457d9e963d4c1ec8d9885e70ba417984948797199c1e5457b9d3637340a18e768af315e46998e35039638b22bcc5791a5a0734695457983ca20da2bbc5771e66072c78f457783ca076478844578c66115a2b7cd772af244346c4456d860217aa2b5c5bf0b6115a6150826b0629159e17b88771cda05346d242cb859636622a5c4050c4d13162a584c5111224322b0ce7f1aca050c7324007800e295a213cf4f1eba109c6fc44d589aa29c21cdc5df0735152e262854b07c60f546db454b9b560f747b645498b3a556a2a3c213046a505a07cc36301f113a617d84e8895b12b425981168a770dbc29d437d8ec60df22a0c6ad1f5914d6383864c8a670bc429944e98ae21c1c27445338e120d9c18dc6e510f64a2418d8850893f15d43b28555093d054628981510fd6351a0a8c1511cba396a0c7d05b031d14b608d8a4a8a4f126c36743858eca4a5a14cc33704860a621bfd5930ec2149c0bfc17f070a09241bf417f849a05fa293c34d0aca1d3c94a8417008655cc42b40d39dd6034c6ff414f8f02149c6b2814f1a85149e0a881531cc90bd63b586fb09c23c2a097c027025e0bac235412f804e149c09782f507fa078e872813a825f078c16e826b004204241a9929f0482113c90186d3025e0b5c0b7850d1a0d149e18082fb079a1496871813a8a4717542ed86ce8a3f1e8c41986a70d5e3ed228acf1303a235e204bc8a306b6025c8164017802e148a279c0170ca5139e00b94a489c3005c5c042e7802e0b9a26fc0172825137600b8980897f005c4cd44bb802e288a25cc017168d125600b8b6c8927005c5c7448f802e2e12244c017172d120e00b8a8488ff005c4ed447d802e2eb223cc017176111ae00b8a4888bf005c5484447802e270a219c017176510c600b8ba48847005c5ce440f802e2c62201c01716f90ff600b89b4879b005c5b743bf802e2e0a1dec01713790ede00b89dc8743005c58f4393802e2ce21c8c01716650e2e00b898e8713005c5604385802e2ac21bfc01715450d9600b89f486bb005c5684351802e2b5a190c01715f90c7600b84948613005c5ef42e1802e2be2164c01713a90abe00b8a7c8557008422742a980e2018c209429d8b26104a14ac1df03ba3012149cd6d028639a2145c339047d0a1639b8739038509d62eb862084cf0e246f44207802e12045df4205902a08141038dee84a315649f0423180da47b207ec0fd14661b9451d412d825a2102114c0210a16113a113c021089e142c0f1420f813202ca0fac01716422ea45d941e3808206f20d5c01714cd065600b911a830f225406880e11a5d0106083804125aa405498e835706da07c43448021089e142c286816b00ba4cc43b3833b030e089c13a41878b4216a40fa40418042113c28580408307060c58086e7157d060e37286e9158505a607180cd1c9104b606e80cd1a6d0496096816900ce05dc299874c823f18dc0e141078042113c28580ae81fb1ba43738a88815f005ca1a40419fa200ca01bc551074100ce00b8a2303c629ca010c03306a6008401b8035808200d4019933503024a7c3ff801714b2060c5424041802e00d4019933506a6008426d81f1023e2f2496080a5024a1c6c3b580cd01ba39647ee8ddc806b0904019c0210082041c019853f015e3f4401a40af8042010401980fd020e0654010804100664a540b590148067041c0198fd1015e083a019c107030e083c0d58363006627f43938a2e835701040839311266203d428a81aa841f041c5154187830e041c020855906ae41440bb80f5145606ae5178a33145a0d8c1cb854d0dfd065651d89fd14624a1451741878a2a0102083c19527b2008402080fd252a03d429f931d020e1b9c0c381ab05ca4b8c2908a87295a27c20d5ca4b04c22b32083ca95151227e452685710dd2185417c872c81fb4a5407e810706da1d8c182885706fd06560ca820f05ea06ac3738250835701042b8839304b206ac9889051046106ae54492c3141106560ca81ab0dce15c451e82e5257d06ae52e80210082083c98893310eda06ac52a80f514a20d743454195832a083c11486e705ea09462b88363046f1c1c42d4229804201041b781ab046215c41c990511511065602085590452144438386e7032a2954500854f081e0a4a114c0210082083c1b78a5d035715641ad931125861db43af868d03564ce44089316841f08a40208511041e098c0268a8684530104288820f0ab206540ea8a5a832b0d5c0ca420f841e08a45f98a8684630964508422984c6083e26e8a5b041e297452a8a0126621ba407a85b313d1083e020855914b60d5c0bb80f51fa2295452889e90e0e1ba42a682f9258e1fdc6224041802e28dc107804127b2005c26d812514922a1417286e90ae24af2113c0150eea5242107d31d0081078600b8a0d14e64a1453e404180420784020801d037b009c12c8085802e2832020c1bd0dce009c0de808504b2005c1a28b330aa201043a04085804e0d5c04241e1837a005c39d84be837f1dc400f41bd83020d6c0138085802e15c41c981e08043))))) (q (q (q (ReplayFast.packedGroup 6 0x1bec27080ff1d9638bc0e244c18d3608a40ca873b0556141c09d816d090601fe03f8364877702641dd440388061302241c4e1090513066ae8d6307ae357a1acc3590e8e52fa25cc6db0e2d0f4e3c983d2895312a425c8b0f04aa2aca25cc249049a2a92220c707089d06360c6825f04c20954591440388063b541ec8ede88070f7c1f28ed0877710e420e439f8aea41ca1ccc497002d00061cf8399000211dc1dd435f888211140ba42eb80120eba0fcc49302760bac1af834108061b9c0fc83770a3a1f442a287b906ae4a6441c41f9808207e2248c1471df912367e08fb30d463f22242c52320390e2e09c8023220633221a3c07f00fa0e2a176d29f010a0e14235834705da521a010c3970041120e37d8d68870b0e1452a825f13e10e161c28a0904aa27c21c2c9f1070a0984543438589060d2c4f88385049a287a229c7a125164fec144402184ae008422987ec863320144048fdb10ce4b8418c874088fb27a41308a5a87d30e5c21489f687a70f4c223825315510f4e2238ad881f315c438380f887330f4c1cc439f87a60e7a1ddc3d3077500861f4802087cb0f94010407f80fe008223dc485004111d623d802087eb124401043e387c600821f0c3e100410f7e1ef802087bb0f7401043db87b600821ecc3d900410f5e1eb802087ab0f5401043e787ce00821cbc61700410e4e82c8392863b0f6c18e43438b16160a17fc1f10d190bde202847c85e704fc17b42758c0609d214cc32d05310b961cb957685b70dbc16d42df813a0fd215ac559226e00f47f642af85e60b7a134cfd1002d04360868d631dd2032c70e410d821a39140638dbc821b037c866410ba07e04343a54105824211ac13480ff010a0d0c085810484d31dbc3b5869b05fd04160828573055d04164308121020a1374134873b25421dac9ec848284d3065434d876f01fe06aa082c46b0e120d9c17282690eb221d43e282b510a204fc244810509ce0654374847509061414010410b86ce1c247ed93f902151226384873b0dce0d143b581050a4214ac3a0810b10c111f600b8511211111e60f8834b06da0cea03ec07d0041114e2a6845284bb005c23c8fd104ba25b223cc0171fa21a944c1438d871a0d84372854f0632202496c446d81ba550a22ec0d11a4d035606a9550872310c412c8390888f097c223430d80420bdc18b808f0619111e130824d169902360068015011910a63098020884b0bbc11a82f688274d1482e440f8c1e180c14443b5861a00821d8c4110c4d0e862149432873746341cd83ac872f155c1204393a08e464c11c437f876a008218ec31d09e6200400093ae869f148c1d84331912e080a084c10900050c6e6fd80db1ec5035607080d51bed0bfe39d819485df0c6c18182ff05de26da18dc56d13110c362be933d1b2a0f747a440818102008216fc3bd05be0ff2156c4271bea10946fb42898826131401042418e760ab40ca869b048204ec39a90e526620c341b6846d05123fd40d5430d8276440439d825303290ab6120813b1fb2439212bc397004108de2b88236848b0d4c2da41ab810a095c1b2415186ca09540424129898e1fba082c3670cdd016617d87070ae2016202bc36702a1008618d81ab0252015c01093250a16059a02bc977063606ac02b8563048a29ac3b1932f260e041428d4245855a298c082d29f145a015c7e88a03048a023c2ad8104855b0c6c0d580571fa2280c94a80f5048a5204433879928f627aa094c057063606ac7e88245147e04a42ba850b0a060ab4501897714d6298c38482f12a290ab63b1932f0981015e9808a4f00ae297c2718a6080af06ac02b834d070a286202bca6903560c6c02b82ad1fca297c535836d252a01742a8830d262a1cf4a6e86e506622dd43c48b2886634a7c516430d8aa2426405088690fea30bc1308ade855b0ab402bc0570ec60c6a156d2b714d5015e9808057069e0c9c20b80a1055a2e645cf864b17350ab62ac834f064e05dc198805706da091404882ad1e060c3410c920d0d563bf2156c69b08ba0ab21a7d04506374c045274057848a1a6c98080571732122c2518ef280af3e1c99c835b070202441b581fb147e534402b430d8b0218fc3208b2685d3199429342b38e0e17d20fcc17d002d0546178870910f6216c429852128d905162898151029205120f7c2f1063507362b88707060203e20cbc41d0c6607e20b7c503075504a638d8b89000504960e6819704121e7c3e085bc821303740718dc281ff1a249ec834b00820084120810925820c3422780a501fe04a4012816f0fc20492085c70906ce0b941348fdb0f86042c3e48757056612ec0f7932a832b117c0ca818105d2005cac9844704b23f4425f42e988be060412080410482089c3b086d906fe02420e2c1c504920e84172840e838b12e417281c4832b0ba41a7845f08f20c24292847d05c6009c0be8259032a3f4c1c9447d879a096420744798aca1c7436e802708d6438c26f9331027603d409088391ffa1232184c48f04b20e82174c34f091210cc174817d02760efc19e83090ae610cc38480f8869f117c1a7876103010d3e0c0845f289a0d3c94b817e8847027426440358a8a10cc2af856308fa10c42ef8599006a028423c812f0dca0d442868423090a0e5c30b947f0e65177e2af844721c604ec17a45db8b2e150635085408ba7) (ReplayFast.packedGroup 6 0x9e285850701060c2c01340838a16141c81281e3025d009e0138082825f04bc013820683f30b840fc421d87960b920e0c1f1038208e20dfcf59043a3d42020d335008102a600e80a8804f06fc013822721ca0bd4113933129ea028412781bc81430d6c2b28661188100862a9850f09a2131c267826c800f04ec1a984170142094407a929f266a005c0be838513d2294403d80210a1204ec12880f506a6105c050929f266a005c1c2817d13d2294403d824114ba008418185590b9a1cd41648007220e1d7c961833f03f604f4529861b081e11dc165400794ae0c0c1a98615000e52341b48a3d0a8e285a164c03301fd090609d9335002e05f4528929f070a0d4c20b80a104a203d40be89e900f6153437280210a12295c18c8360804311ec010413b810a0b2409d929f0482439400b838503023f6423586e50a66050402b42c98276482c1b28fd1098243947ec929f0d36065416490e51fb21a6c1768194859312fc23f83bd05924a44a40433d867a0e42219c317063d10c61939458885b2274144435d87ea0d721c4c3891da507e60fc8f78884f3d2c7a983d91b310fc605a87fb1ffe0e121e6cfd104c60752139d0e120c2116202fc05f04e50e461c88f74877f13c41e441c580fa07121d0d4b10e3d0e463628f88871335841ec8edc86ef3a4c77581471b7d0dc6373846e86bb11ec53a43599aba0f74768435187c6359219ec33d07aa0f746d6433d9ede0f8c6dc43258ad20c5a190c3091b4a3d941ee83e71eb2457c7b3431f86420c7c1f183e11b350c867a58d9907ca3d6a18dcd5b06363b1218fcd9507ce3d3218dc3e31d850c266d28f5107c63d92173cfaf1bae3eec1ee95911f290b8e95891b7064a4042026c38513d227cc02689f885c30b841ea83dd1b650b866dd83e31ee10abe7ce83e31b8d0ab61f083e51b7d0a066e98f9307b23e0a085c5a90b3a203c0854267884e0e8415642258ac208940a681411aa108962e78e5e83ff07fc1128ed507aa3b7a112c3e107b63b4210ec3d91b49085e274814100b106f698b8217043a1d840de421d8982085e25d81f1262e228c120835883df416c0c44105869a0db4235929706ce1c2408284dd0912048494f83850dca07bc02b8141027504168098104840f117c25382071d8907fe76e8ed307ae3ba20fccdc507b23e2a0fac25d09b9078627d85b083230fc412e845e82af07c41b7823502ad06261b681f1069643bca5a95032012085c9fb92dc823f10d426540f7864e45d2056c46108c638fa054c033094100de8bf9176806b089408f40338066087424e80351fb2099a01ac49d006608740ff81bd06de0d5c0f881888067087424c849d010a1a6c0ca8035006e4394019836d03c2408482694b3015100de24c849d006a0874042869b032a00cc87281f503c100d624e8035049e12ec24e803506e21a6c0ca8499006e07e41c84037893a04ec090849d0276021401a82af015a1a6c01b8194815b127401a837102760214157869b032a126400b8493061203dc2a88357015a4f740c886e706821d04433886d0f761f5c140831f06ed02b61b880f70d36065431c8363015900d624e821d006a04ec133c24b02a207d61b6842c806b127409d83cd0d36065437380850932005c24782e30862154439d803503ea4b8c1ab9298843b126424e821d0065092e25d824d06c9087610e86bb0db1087635d86b509321274042801721c604ec98b812f0cf608741df8433067a166a10ec0270682097c32c82e083c7021487241bf810a078a07bc48f092a05f409d40c9819203446e140d986de07c4a05400f801e036407b849d01fd03de08390e5043a0c6c08382e708ba51dc6ad80f700d63adc0e8836481ef0c6c08382e702761174a3b82671ab607fc0de81f101b2003c0df801700f61ddc1a8835d07120c8413180f7049606520dfd4e5093206fa22ec1bd020e0b9c004835701565164133431b820e439410e810705ce03640078e15019210346ad40d9820e0364173831b21ca087470a80d11d890c6e22e810706361d4c262445d820e03640f1830e8637041c06c82e72a0651dc06a95050439036608380d908ba11f4a2a831a88fb041c18a80d900c211742fa810705de11f222ec509001d03660078509020e0c5406c85f5020e0bbc22e44c585de03642368ec488fb1c6c3838e4101a23d8a22ec71b0e0e3d8a18dc10705de0c542fa871b0e0e0c6a10ec08502760c3a06cc16b01c2038c1778d5a801f05ac12a952108ba005c03e800f01b205ac18a40d988da356a007c16b062a03fc23e952102d6117400b807d04aa356c0668d2f01b205f4ab080bd13d228f487081f1001e0d5c0358d4927e6361435f821d05624f7c8eb8da288fb128422ec45d1fa206f2236c0dd01c6366222ec16b062a11740c6952104aa02c413380d981ba036468e445d88ba5582160c2c12aad117612a849b2a4205ac18a80b101a909560b5808e838b550c06680e31a6105fe22e8d4c82db01dc23640ff88fa098c12f89f6810b041c042825506c9021607f808482d705ac28682aa82d7041c11480ff0982041c11481c5098a038c06e869b032a1cec0b580ff02fd05ae1a693d906da436c809816d02d6138437d8dc123ee1282262d31d020d0716083822901fe0714260c1ab08bd0716083931d0556141c1148107098204ec34d81950e76)) (q (ReplayFast.packedGroup 6 0xb5e17b800085ab127c00042b5856a0002169c2e900010b2e2bf800082df05bc00042c9a60e000215cc52700010a961be800084a3094400042a18eda000214ec64900010a0e322800084db14fc0004265a52a000212ec3050001092e42580008483495c0004229a7220002113d28d0001088696180008433105c0004207a13200020fed13f000107ee89b800083ef444400041f3a08600020f7c575000107b62c4800083c7161c00041bd8a2200020d9c50b000106c628480008357154c00041958ebe00020c7c7650001062624d8000830b125c00041818b2a00020bbc593000105762c7800082b7163400041598ab200020a9c5570001049e2aa8000820b07dc194803f25ba09ac0d84103800218242aa845108ae070a074d193208e08f2057c0010aaa17f40c740ab815602bc6e183e11b9502be1f283e31f4102ae7be8db107ce3dda052c3db07be370a044c00101124a7c99a853702ee01741cc80010b261cd4649805d081a102c607814702a631e466692b912c2450468a408980020224287805c81130004114853702f205dc02187350f3a43fca7b805d092e1bec08280168083150c264852e802300042ac835702ee0004052808906ae07c4008836f20c61332008c001008202bc18b80e901120d5ca2c801103e245841dc80010b3a01041ab85591fa205e43bb801728d6146c0888033081d02960008041015e0c5c074808922060d5ca2c8011066e1cd4199918f02060b5405280b1015645840f68017267e0412073c127027502267e880010082039c3ce80af002206d41dc830f00ca01bc07485f5002e143c04440e980020d5c2ac81770002010407485030f3903a600080e90999040e0f8833b048641ba074c001002201041ab800d002a12cc08180e902b614240ac415b800215d4306860f0a0105668b0805d02ad042642c8000811301f40ae40118002056c0208fd1002e056400880af07720c4404485f50272057403e849d021105766ad8d4902fa0b4a044c00100820044057831107723f4400b81590112140c28486fb00fa03f46d0415b80020d5c2ac81770002010400880af06220ee40ac815b0a1e1e7406a90e1030d056e0008041002202bc18883b902b20d5c0f88fd106f211b418d4159800201041ab8559011e143c34a817681cf00041ab885881130044073815b0002056402085030a120604044415b80020104057831107721b5c00b92c3022317d4084c71b02721c1c74582d304c614b2073c011015e1b5c0ae80e700021c6c020831106ae1564088850f095e056c2058179299602141ce810882b7000428783570ab20a2414e858725ca4c5c33481788223000402080170222146c18685931f0d039e000815d00820044057831107721b5c00b92c306ae15d428185090cae12bc18686270b26056c073828304ca14020aec15d07da00040ae83570ab20614300860707e605e4a5b823c830b00040ae80410a1e14241e88181802a53ca0aec00100820044057831107721b5c961811103020ae40ae418180020444020831107724b0c300815d89460c7a088c00106ae12bc088839a82b700042ac815b0b2605dc0f9831e82b700049728f872689004600083570ab200440bb4151847608c411c413ba0a60002097c7250be23012008c001002202ac829412d8a1e0002090c503000100460008041015e0c5c00083570ab205e405281f106de17bc020823b0472004416b82d1066e055c28191a4815f00041ab81f1252a0db429f90151fa24c84057812129c64074840920704310486000853f06ae0db49908fd103e202bc3bf90990156029480a804104ba4a5479381b5104605740f6810581fa31d464640af800240540208312813b0d2415040858d0a079c0c2406180ca431a027c88f298e4fca01bc6e72502428a00cc6cf00325514754401f9ba63eac1ee8f928003092c057807f0126088409d812d0eea540c042803721c2013c030806d00d604bc00f82a5013a0004071812103021b9c6e04001815e01fc04984831abe35646b08d69096e157c2fd91d503661ea43d787db0fd213446ae83d50b96000200fc0af003e1a6c082412f815e04ec04986fb0abe49e48ea4105820a0652096c085015e1b6409d834d21b605440fe831281d705d40bb83570279007e00f80eb0edd043694a807f011e189c1f48dcd0a36164c268810d0c520a2207dcd551ada05246d240a1823629341c68a4480ff01fc15580a109ba01ec1b240eb81261d9a03fc0a101d601fc28683650142024c09d82f900f60edc1fe847f0a9e07ac1b8407f814201fa075c0a127b214141a340a980da4182050c0a104520972050c07d0a120282051c0fd02590286050809302ce1c6c38380dd0005028603e807b252a03d40499025060e0164284816680b327944fc83450dce016204ec36502a20984126845f015212ea049c34d012a1cec1c0836b0126007c34d8194812740b404a93170b720d341c0836d017a0dac04881fb0aca1d3c99885d90452097426994f5014202fc269809322de534436a85870aea113c07d83b102b61c1c246852d1d41025604e8095014607c439a84790ec608840de866d06da1d84998902d205203ac09384a5031207bca05806d0bfa10b2051c7630ec2130204ec7630ec2117c04a8221037a06ac8779373160502563b187610145020e04e80952085) (q (ReplayFast.packedGroup 6 0x60c1ce80a4805302ac0b18001011a00a485340ababa20a22010c021180a0f845ff402187ce0f8c6694001837a04840968021253e0d3400081fd031e18aa010c02102ee0664096807d037a023c94f8317070e3692010c12d033201f40698021037a023c090929f062e0e1c05591731b45066609085f501a600840de812d011e06ac0cc929f070d06ae00b8611085206440c4929f015506662b8873110a23f6c97d897481a704842204021825a131c268802103da01740698021025a01740f684d102df131c0d5917d0e92150c023820e81a70bd41d3831a804300842688264804306f40b780d3004105be0b7808903c6227a010c4d1037a04b404780170042159a0b7c16f09a2133c0de8323242e07940b784d10646485c26781bd025a06620d3c1e7061e069c1ee8dcc83cf3e8c7c583df1b8905be26884cf037a04b4836816f03cb0c5c1a98324834f0f6c187416f837a04b4047802102dd0666047829f02df0e1c190414f86b20f541f18d5e8253099c5024115862e0bcc21340d3a53e0c5a067c1e703b635ca006c00d005300ec15a401f822a039401480cf067a053c1ee8cef003e07b409480d2803f033c014801e829f045401480cf1f12037c7704129808e4764aab81290895045601480cf067a03946f88c07022a374c0f681fb008e0b0208ac029019e0cf40728df105ae47648448121089e04fc112814f11360b1c34040e5819e00a40728db91b7e0f6c6e340e581ca0f9c1ee8f8c81cb3e741ef8f88819f00a406780e5060e04540a6816f002d05361af80518112056c0f18dd1009613442228435034e05242d0805101da06cc25a41158332056c0f1813f029a04546e884d1088a10d4028814883333b841ef8ef482df056c0f181b3037a0ea41d585a10b3e002c006841d096a052208ace7507be39ba072c029050249146f881fa819f05dc6e940c582d60642028c04b01da3fb2014c02900a203140bb8dd307ca05dc7dc40c580a200a415682ae80a300a430091271fce0a8c02880e5018a08a4790823d0ea20ddc067835081cb01443618626818b34d41f18e4680a356440f7860120ce056427581810063189c0ac80130292062420e859f0c4900a6062803101ca0144893811502de3cf40e891271e7a0cfcae88eaf1d32165c15881af0f521eb4835879703ca136c0f784eb024245a4225924b1cea381479191dd005216ec2ce819920ba09dc3ce41e585ee3e7431480cb1c9d05be08a8123ab22419c00481212aad04560188f7b018a0c440188f7b0c020a8c721805101963dd2062c031022a3decac88fe70189045622d816f001241742ce81210751039667c8cd50baa0a9a062c1b30652005a028c0311b5a371c2ea860100a24eb41d640518c021754603959120ce0a8c0048d35075e0b9421a843d1b7e0314691403180a236b407284f900623744112833680630394090924b1af6170c27c8d5109ee165c27581ef180e18442258d23224e00c46c68115035e1ea4835819904ee1c8c6e7913b0825039617584cf068e373a028c32d00fa0f9c19b82f7067e0d2426d812109ee13e492585971d2635dca34912700a2170c0f28f37056206bc3d487ad20d61e5c0cc9169024609dc73880e504f50d2619b82f705d6133c7d383479d5e5872175d05f05d60f2219fc1b3037a08a482f82eb8b3a0baa19bc017037a06cc21742f782b6078c21a82f7029213ac82f83c9002a54e2196c3e71eea05dc7c14307860e3dec6d683df1edd0c1e18383e507ae36e2194ce8d1dae051c6d6431b83561d248be844b01650c6609f808e862710dc0dd43118312189a052cf97014a3ef2187cf8f07ce36ea186c3170b7e0c52185c1ab024e496a140c17705010bde0d582f6860f3e341ec8dc68383449c0e042f783c6131c0a4415d82ee04ee09d8f8f1ee20f946dd413b82760f5c1ef8db28293150c044c32d011104ee6e683d91efd043674783d51d2d01de03b82fd07ce15ea055c3870865018e0a495d1015605248908063231a05dc313828881570bdc031814902ee02ac93e80432ba20a2409d92aa81570c2c031c14902ba05dc02e86bd060e018c09084f52a820a24890800b2675018e0a486bd060e05dc086828900c602ac8c0944b03f50436055851b03da057402e810c860f57440a440ab8d7a05240bb81b3037a058caa0828909fe1104055414982920c320ffc1fb0846130a0a4c30f060e1af40f6815d02ee05240ff83130622472caa1431180ba07fc0909249027e0174188431380ba05dc0ae83070d7a0c3c0a481ff00da0c4c830924886270c1c35e830f02ee052431481fe82930c1c35e830f02ee063c09f808f0626146c94f807d0632052421943199a9a352c1f08d4e86270c1c09f86bd061e05dc02e815d03da023c144812124920c46317933b0b7205560aa800b1fd90c3e6e88ff703f50c1e183830d82d6005a183c627027e07b4183815d02ee0174047830c86170c2c0ae8748861b0a24aa0810da31a131c005810c86174cc433a43079d5e05dc183844f08b6472cac8870701550c1e02e815d060e004c99d9248860f07b40ae805d20ba169c40781550b890c1638383831122360217cce1d01c6391217bc03d007607ea002c0050f590bd60939004821b4cec2a14001821a0002041c08300010bb6820800085d347c4000402180420002172c39f0001) (ReplayFast.packedGroup 6 0x5ac1fd8025048a1d12012d39903e6106c29e818501760c5c18a819b17ba0afc8e88024817716ac05d871e808b481c0c281f72a921fbc022841b034a068c0b58025050e0fdc0798107857e04e2045c021030a022c06280270486070c2ee81f7042205ac0d89193020e411c099820d160619ca099c5dd03ee06141088132820f00840c280c5004e022c0e185dd03ee06c48c983fb04221e8408381338e8a0a440844107830a17740b5808b033a0c5c02a93bb0d26147c200408b824e022a062c185024e18041f785d70386022e20c85852732220a025c7071b45009e01083fb0362411c9f94021a24e04cc010953d27e6009c010953d0266012c00490c90152540c04540a9806206aa045d127105a20d49dd404b9fa2012a02ac18f05a5012e0108027033e0a4413240278266008401391272a7a4fca013c047020e07bc0108243062a0c5c01384fd05ea4d0c3c74027804204cc18a953d224e3abc0138055017a4eec3a8808101a2204a010c133224e011c0b58eaf2ba200840a28683062a009c05e85790ea20e5c04088911af100860258133008e05ac8938127028a022c2b78021249202a42bc889102921d441cb80c482930db40a4861f04060662045d12702ee022a0a4d1270c3e08f411c901d067105160d9808e8287091418b4027804e0dbc18641338c0218942eb8133026b00c43134133a22a449c2ae80f98c4e11d4020404ba2be012c2218ff701f2449c0b0856f01b6209a062c0811af1012e0b0912700960314364851f016a03e6000924a818b03140008240818b031478084350062058489381e1043612a4316823d03de41cca8183ae818b449c0b0859d0bc60a8c0c582f701f1012e893816124da4eec025859f0bc6031407cc0d10add031630380310d1d012e8648009002a46dc0f7912702c207841d7804b20e502e62b788910d5e145205ac699018902ae14a85c703d61be2052d585014a35c40f58f1a814b07740ef8d9a813f050c050407583da1122024c13307a50106020816b002e07d44e0824f134a007403a4041809200c40b5804102be0d341c0836b02721c6c29a844f0ba63a9a020ca5306c60c04024803102b20b242fa82370dba4ce40be804080fb1b9c1a2821680eb09644cc404982d625ec024817d00e9012603e8195031e05ac024407d80fa0654540407d80ea0d8c0b5807d02420e1203ecfff060225ea03ac18f14a501262278a5312f6010618080f906822a0201ac177019a02f469d4033894600c603e826d000200c40ad80a500fa01240218033212202641468010806702940248043006205ac019851b006a056c0f18177011205bc05a81890082027c98b86bf00e9027e03e816b014a0124021808902b6078c020817103120bfc456831500fa02d40528089006206240ad82ff00924384021816b03c60104019851b283a05c4456816f006a1464197809f000e152413f840280eb001c2014049806205ac019851b00fa06240ad82ff03c60224052816f043240b4193835329ea1bec05c807502920104258804901561ad411f40ab847e1ae42f2821480eb00c4052816b04320d4ca7a80b9064e01f40c48196806b056c0f18089031200cc0b5905d0496169c0dd83bb02a900c60ad808900fa00cc0b58015001200d4893806d0f1601d428d8fed049613ac1e388a5006101d6090862c806b029405a807d0156004c0c480350a7a424c20e933b0b4e00c60f18177006600c4363403580120054009815b03c602240c4803302d6052426480410a363fb427a84b1281a01d49ef81b9042a00d2055c00902b6078c0bb8089014a05bc05a807d031200cc0b580ab05fe01041a988ad062a0bbc0df40ab802600e40ad81e3014a01f40c4803301560dbc16f40ab883a169c2d7853d007240040b587190a02146c16f8327282e044c00840a582b6078c04480a5016a05ac0c48017015605d41288013003602642a18135062e051209ac4ef026d0296a81800b00fa06240b581e302b60294102813509de0dbc0cb8148840b02d40b58189002e05140b581cd84a20c5a052c16b006602920b7c18900660a7404481e31ba205ba05ac16b0066023a03ed525031e02d4019816b0312005c03e80bd011e34ea05ac03302d6062400b807d019a02d40c7808f1ad902d60b580cd0312005ca9987fb044a088405a834106c607341f881210e1904a610d8205025108a69b293770e2d089618087fa841f119471d41fd88c211a471e41e79c1a38f426a84770ba507960d8904682db05b40bf41bd816a1fec25e8384821b15dc08641ab831e1b320ccc18f0571053e0a7838882cb1c6c30287170db60b420b1cf9b1f660f746ee415f82b2063c1644133846a0632098c13108ee29fc245813194ea1204536410d8ce235d2078c89101e235d41ed8d7881e30f742bb40d39b660f9c7bf40ab8e9202cc0fd405583120152053ce9707c23a6a046c10d1d2101ae4f4817d12d5012e20c841b03860f1c012403980d602e2014c0010052023402381ef026604c4025815900ba0a7401c81fa8097374413e804b04f2029c05540478556029201cc047087a0ebc2d0803881574bac8d440a58002146a046c029011a46846f5408d80524684000924b0616011c7fb925b08ce10f41d785a10b3a03c41e7805d09ea112c0f6940702720ba40b2815f053e02342db81c8811b)))) (q (q (ReplayFast.packedGroup 6 0x38441188ea30bd21704823805280c3017c20f8e9b08e2029c0b583fb1d220c7423187531c21017e23880a7008a0fec09880411d22118ca4a8e10808b01146aa405581b63792029c1d91d0d012620383ff1aaa3a5c022c0df1d0500ee6aa83f307ca3a3c01d82f7066e0d0c741403b87e601441f28e8e80730a74014c445043207ec1a9811f0359009e8a3913500bd0086020837f089d007eab286b280330064010801f004e0a240c2815c804f009c0c2814c804f009c01283a50362007c00c8029016a06ac0c78055234a0ae490b8451060900a600c801f015605ac01281b1004e07d400080290076011407a8049089e081c33c844d0072089c050816c80930dac7ec812704f60d3410380ed070210f40f68542808b0994013403b827201bc07782c32206029490b9219054a0d2ca1640298032007c01283a5008a4fcc90b92070645009e0148025004e05ac0e6803a805305ac012802700760c5418b826b0032007c05583a522de481c147804510460b0c8cd82bd045a0dd400c801f015614ec15d80970ed1009e01283a50362007c000801902d60084020802900920724013810d0ade0c5c150835308c61bdc1928579020202f425a82150d9a01d436440498052007c00c816b0092471436480a504060c540db9532809300941d281b1003e000410a84510206431c1678015096a1b3c0f6844a805300941d292170052012405881028093199400f86c88053199400f86c9044206c42fa801f000200640b58215017a4eec0308750804b007c000801924960094014847507ea29fa014c4731aed009600f80290002492c00c816b0042049c05280ab004a012430482030d9e063c18a831723360af415b8fd104a20d4c0bc916d05b647f2024c0f10ab9009605486c9062e4d0c975401f804a021c02382d5004a021c01880190042007c79085fd22ba07e200fc025010e01248ae8603008200c400f801908ea1572024c025010e011c0f780410062007c00c816b0042014c20782030fde012418a82c5228a1402029c55d00a60f741f181d11e61014e0298d75038e361a029c46107aa36ba024c3b5010a033c0ed8d7707aa35d2012c627030a152c034816b00760c5400c809d23f201240128053058a103c8f985da813b189c0d8806905650126313806902d600ec18b831500320124137937b00a501263b48c0f009101a631381b1030a152c00f8001003205ac0fa80a3071e1c6c8fc80af081e114c83f940f20fa08742d28069089e027407a80a100f605fa057c0af00f636440e38d80815f09843c340a380021f6412e8fd12926152c12e8001003205ac093826501171e7413980a2803f02bc045801f0c4e09d49cc820700a5007e0578019024e00c4043801f008e1af416440af8c72175c05c86270c42218c0578185036217fc220854081730004018808724961154a08820b27d5021e0188405010d02be2eb801902d6152c313862104ea218c0fb8185036217fc02994cb28220e3c2d58787017a00940648d388117175c1218019003e0614202808708aa09d48bc94cb2822165c105826103621e1c2108053888e00640b5803b062e0c541b781e104d63fd40c6403b80a600ea042c1dd01c235da029c16b04c2009201dc019030a05ac0428053017e06140b58019001e02141c38053007641a4424826b06de08bc1a9833a80a7022c05786a70f2a014c13a869c815f076c0f481cf1afa372413a8d8e81170c0c0c84085803200840c28d991b2e02146cf84610d4e097c5d54085807641a40c3403ba7e6498c042402580f6064200cc03b02d602bc012808f0116006445a40618e0e0c0c0de40198356063c030805503ae006410080e306f502d62fa959302cd022e0578083010d00ee130816b004a467c1d880af0042100484d803b1e4e02fc17c824d03a62d745ad8e30810f186c30e808a80cb139412384631c81013e3838f56805b00040be8385071a2972012c02502d6101c047402582d600940168753040d00b612a8025005a05ac027836d03e243bc1a5940b28aa0302027c2610d5100b60c785a2804b09540b580af005a06c4012845500761d4ca2a8f27047a0aa400791a50b59009612a802502d600b4032804f000203dc05a831506de09ac05c80870d3e176437b8747020902e60b580af04aa00b40d88065016a0c5411e804f0552469412d40b580ca09540b5802d0362223caa2943701b21994177811104d1013e18b804e80cb05ac03280b5086202e419587030cba19ac0c640b982d60194a2c40b582d63c9c0058038805b02bc041802c815f061404740838812023a016c083005a02bc11e81a90c060dbc14540af824e1d4c22a88830a7210440c086bd0c4d020e09385d10a6211543a9945500ca08f40418f210301020e30e80ae805b0854057402581063f72010c021016a00b405c8025030a07941fd8044817318041f791f303ed00b601083f900420fb4010802d02d602d4012812703e607dc20d82032aba0f141fd8143039102d6058956102d602d40339454816b008405a802d004a06140d89047008900b60c281ab031e181c2d1802c8117049c04540b587f20082045c1c30b0a19443104045817202d2013c12f03d61be40e58cb0804b009401080c5004e485c08e8322804b00840628027011616741e083c5008a4e640f9841b240e183c3038185024e) (ReplayFast.packedGroup 6 0xfc18a831e8017001c00e800102e6010423a816b011e005c0188025022900268308542800f003c0158007001600240d89047209647b410f400b8012001c015816b00e20f1403983c301d2003c1b781650ad50026003801d02b200ac0b5831506de002403983c305fe0542004c16b062a0c5c1a9802b000e00740d8836f0036007a003c01d005605ac0d88007001a00240098015062e0d4ca2c802706a600c43f98159048a4fd400582130032008c142402782d6005418b8353000e00ac0d8800d00260564004945921c20a3401887f3269e084c142848500471874144401b82b2026c011813722060b0c11c801b02f607c405940158056001c01887f303620034004802702d600340098015005a00ac0089560805b0d4c3c8910307160a6492f40278056001c01887f30362004c2d9914909720a140138353046a5092013c007005606c401887f322924ce425c87170b66004c006800902d6007400b8011070e068411486cb0d9e009c882822f0bde00b409e81710a2500b62028128804f0564015816b013604dc881905701ee52a200ac2710ad5004e2fa816b003a005c0208031062a0bbc09c871b009e004ca3180270e0e27b423b8f62802701940f384631d110036015836f001d002601581b1001e06d400e800d000e00c43f9815902d60004004856b02ca0c5c17f83530c61002600e80070012006401581b1001e06d400a8013006205ac04d8487055203dc30e851707410066018834e801b00ac00380310fe600240b5801d27a2003418a82ef2836006406a81f121ed00360ac81b505fe08ea003c00d032a06c400e8159005600c40b58001008a001c0168023221e012400883ea8093056417f835304a20a6c45691032afa135c44982a8800f0074015815905fe0104018816b062e001c1a98251021e040433981790256320c64290f708c630c2016c02b000201141b7801d02b20bfc0b5802d070e0d4c9199461231e22b2016c0010bea05ac00e80170a2603d40168d5b00f60132022c5f502d6007400b831505de04e438d8027009601ac04f8e7a801b06540d885f502d6007400b815900565304243800105fe0ad400680eb027a03d40b88021025610940ab80a10ce639ea00ec02b003a558201fc02b02d60b7488282ee803300c40b5831505de0062017c02b02d60b7498182ee805754940c78091000200c40b5802b04ca07d40af834d089e03d41c0836b020e0284019402b8caa5492014cfd11401009e18a82ef0e3601ec0254025800e053a010c0070021007e1b783d120960e4c19a863a8033010400c8f5303fa3d7a00cc0ad041e3d52002c16b011e00140ad80210b3a0064028886502e90066002816b0032056c0f1805d003e04ec012806d21c2540c3ba81ff1fd9007e09a80048033001401880330032189c0134019800a0064010859d0b5200cc3088029027603ec305916f003e3772010c00502b600c40b5805d0c4e008409d84a307924174090824b002a002421c8fec80530f940a38282804f12446e64025806206442148dcd1dfa031c7284021800a078c0b5805d00a200640148016803300cc1a18292800b001430881a7003200946e283e11b6618440d3816b0042146c27b8ddd20ba44ec00f402587ca0f9c7bc8eaf1f661c8c9d48fb0804304841e44019800a18440d3805d0c1600841f283e71ef23ecc00c8222804318440d3860b00ba37146ee83e11b66006400fc7231bb500662ce85a902d6133c9a286f70a360ea40a982ed08764922002c033000a37146e6801f0c02006417080012111007e0028dcd003e371431380211b760a8c0028dcd0c4e00943588dd71b8a00fc69d4025800a373400f8dc50c4e00846dd802524da016a012c0051b9a1b2c31340218766008417081212111007e0028dcd0c4e371402e802505c236ec00f802109da07bc2258d24804b049c02240199b8a16a430185fd0c0217fc00c8d931bae36ec0b182b108c21394013400580ba00cc0158fa3000a37c473982fd05ae048c7c5802f1f66007c2d48603004a211c79d401f8246206401081ef02420cc400f8500805f17548eb400582d600cc0fc8601224e56447578f3b09b63ecc158802f002e012400281ae809300642d08624805f07e47578fb32b2204848938f3b20ce3de4017816b006602040a582fd035e0c243ce87a9241a09dc83585911aed00ae07c802a808b0efc0c0403f88ca0102015c3e302d6034c01580171ba201da015c3e301a6069c0b58033005642bc06b8f3f00ee18a495891b71ca23f04173846504561c4417186908057069c02e81ef024213dc275844b24963f042248e071e4a449c0728f3f0b920824015403b82d607d2019c03b1d36011474b8033030a012201dc0451d2e00cc0c28c7902d6078c01d8e9107ae00a4747403b82d6011474b8033030a107c63c803b0e86019c893807923963a8ca258e87001600fc1258de51d0a0c4c0928e9e8067011474b8e830066103406e8d54806701140198e968093011409a8e96808b0114747804900a6015474883dd1aaa05ac041405580a6012402281231d1d014e02480451d1e3a6c1f383db1aaa3a4489282d91d4a1c8c7534049808a01247474045808a014c1ca847107c6023488a8d54808b0114208805380aa014c3578e9a80a711c40538e9b072a017c20f81b100c23554144802f0196)) (q (ReplayFast.packedGroup 5 0x20bc0d8800e800f0fd423a801c800b002402383cd00122944002800700161364a9180110f61002e003929f0bea002402380050e6a28ac43f8a3d2a4600c41298a16800b00ac0048a5d000e04b409080050bea046427480148013001c94f95370022549a003c007070a00240be8263001a012a004c0070016001c00483850042007c131804b0f6a011200fc00700120e1452e8a2b008e153c48982fb003e0dc2010c009070a001c09f817d009e29747e88a2b1402244c32082fb003e00da004cfd1000e00ac004401f807210a2004c353268600bc0c281770012001410c90910041001e00f835500521cd40a98385000e00fc50b80270bea52342a38a3c804f001c02381d50362001c014801f007e285c013835500c60a5c9ee403f8f562942003d5270052007c1aa873502a6151c0be83850052007c1aa804d04c600fc003948d007306c42274027870a007c0149317267218e436e8039004e01441b18053009b098c026405386024ce436e82630e12216c2b9801c80a32944023854d091628f4178870906ce015c43d885b01ea214c29483a2804f4ce437793170bb20d5439a88ad0062009c19c40398052549c3e3401f80521cd40a9813f205a4cc400f94f52ae603b432b841d008100a601495270dae54da014c039142e09240144039808e1b5c0ea402f824e00ca003c007005d000e0018038800f001c1ae4027800e009a027c007220d01360038a4a8097001c54a4049800e2892023c00714b501160038a388083000c2a1403f800e29d2019c003030100be0b9802e8017001c5298a5d14b6294433e8573082a002c2154031846a0042017c25705063b4a016c177051100ae0038768804f054c0854025800e064a011c00707d1008604482ca803f05aca79401d808229fa00dc0070c4d00660b58974802b4a7c5154013821208640218116801b0c04323400b8186192a001c00b03de0034001836b00160d340f68380801b1c1c006400f8882000a006c1ef089d002e00380fe801305ac28d40038e360024001803b0282113c08d80930142293494f807d1451002638d816b0272002474a80e101b603446a98de3292a383a004c16b027205dc0194007805609b4015803102d6056400e8007011e003400581f100224f7c1bc8047001e070427c8009065e0ccc01783c70ce6189418f400f80560074003816b011e003400581f106f20084018814e801307bc0e084eb105a0ccc004400d86a60d6c020801d000e11d40b5808f002e00c40008317070e1bec6cc8f610102060a005c01d02b255ec0b58007011e007401580310002011c0b9821921c2002c89390c920ce3abc27c82cd2022) (q (ReplayFast.packedGroup 3 0x1fc004813f036208cc003800d00da008c00d802d000636f2006c00902ee0712000c00500160254004813f000205641a68207008612b4008805d008202640069417024210fc21e86fb01150036002807f00020484006401183620006005844f000a025407a800100b20984126801100910036002834b00160254004813f0df603f40098d69002205dc05b81688003002c2278005012a03d400480010df603f403f834d2a1e35fc02c82610049002e0058009000a04fc03f90451ada0dac1b680cd001e34ec090880280170024002815900fe00cc6b68a650069002618c812d000a099409f800506321a54255803d1e4e) (ReplayFast.packedGroup 2 0x2000c00c800104b205ac00b8fd112d9000e01d8001800a099400080051fb2003c00181b100b9000e000800500163f640078009000605dc0d881c48007000c002800b00023f64007810f0202081c00490f701ce01b40d88373003600b2001c001022600140058fd9001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33205 : (runProg 6 (evenMask 217) (s33205,get4 s33205 0) p33205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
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
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h15 h24 h60 h63 h64 h78 h79 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33205 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1106 24),(R (R Z5211 u15 15) u79 79),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1856,Z5996,Z1856,Z1856⟩,⟨(R u113 Z2604 113),Z7013,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z161,(R (R Z4056 u15 15) u79 79),Z161,Z161⟩,⟨Z1329,(R (R (R Z5290 u15 15) u79 79) u103 103),Z1329,Z1329⟩,⟨(R u8 Z2040 8),(R Z6312 u80 80),(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2797,(R Z7305 u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u78 Z491 78),Z4344,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u60 Z1432 60),(R Z5401 u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2241,(R Z6672 u64 64),Z2241,Z2241⟩,⟨Z2999,(R Z7481 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z796,(R (R Z4932 u15 15) u79 79),Z796,Z796⟩,⟨(R (R Z1656 u80 80) u88 88),Z5633,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2459 u64 64),Z6804,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3339,Z7761,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,(R (R Z5229 u15 15) u79 79),Z1148,Z1148⟩,⟨Z1930,Z6072,Z1930,Z1930⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z7079 u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z247,(R (R Z4204 u15 15) u79 79),Z247,Z247⟩,⟨Z1358,(R Z5318 u84 84),Z1358,Z1358⟩,⟨(R (R Z2078 u72 72) u103 103),Z6388,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u24 Z2844 24),Z7393,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z535 u15 15),Z4462,(R Z535 u15 15),(R Z535 u15 15)⟩,⟨(R u29 Z1475 29),Z5459,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2297 45),Z6725,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3051 u127 127),Z7535,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z931 u84 84),Z4968,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1737,(R Z5717 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2508 113),Z6836,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3493,Z7806,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1199 u88 88),(R (R Z5249 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1961,Z6156,Z1961,Z1961⟩,⟨Z2749,Z7126,Z2749,Z2749⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4246 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1393,(R Z5347 u84 84),Z1393,Z1393⟩,⟨(R Z2159 u44 44),Z6504,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2880,(R (R Z7422 u64 64) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z566,Z4576,Z566,Z566⟩,⟨(R u29 Z1504 29),Z5516,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2325 109),Z6753,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7625,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R Z985 u84 84),(R Z5004 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1799,(R Z5764 u103 103),Z1799,Z1799⟩,⟨(R u49 Z2525 49),Z6860,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3570,(R Z7842 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u8 Z1220 8) 24),(R (R (R Z5269 u15 15) u79 79) u103 103),(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z1983,(R Z6236 u80 80),Z1983,Z1983⟩,⟨Z2774,(R Z7187 u64 64),Z2774,Z2774⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4281 u84 84) u103 103),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1415,(R Z5375 u84 84),Z1415,Z1415⟩,⟨Z2206,Z6580,Z2206,Z2206⟩,⟨Z2952,(R Z7456 u80 80),Z2952,Z2952⟩⟩,⟨⟨Z599,Z4680,Z599,Z599⟩,⟨(R u29 Z1555 29),Z5573,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2363 109),(R Z6785 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3305,Z7709,Z3305,Z3305⟩⟩,⟨⟨Z1003,(R (R (R Z5193 u15 15) u79 79) u84 84),Z1003,Z1003⟩,⟨Z1830,Z5843,Z1830,Z1830⟩,⟨(R u113 Z2557 113),Z6893,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,(R (R Z5215 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1860,Z6016,Z1860,Z1860⟩,⟨(R u113 Z2614 113),Z7029,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4076,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1336,(R (R Z5296 u15 15) u79 79),Z1336,Z1336⟩,⟨(R u8 Z2045 8),(R Z6332 u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2810,Z7345,Z2810,Z2810⟩⟩,⟨⟨(R u78 Z497 78),Z4374,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1442,Z5420,Z1442,Z1442⟩,⟨(R u108 Z2273 108),(R Z6688 u64 64),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7486 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4940 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5666,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u108 Z2467 108),Z6810,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3357,Z7771,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1161,(R (R Z5235 u15 15) u79 79),Z1161,Z1161⟩,⟨Z1940,Z6092,Z1940,Z1940⟩,⟨(R (R Z2680 u84 84) u124 124),Z7086,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z283,(R (R Z4212 u15 15) u79 79),Z283,Z283⟩,⟨Z1369,(R Z5329 u84 84),Z1369,Z1369⟩,⟨(R u45 Z2084 45),Z6408,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2852,(R Z7398 u80 80),Z2852,Z2852⟩⟩,⟨⟨Z542,Z4516,Z542,Z542⟩,⟨(R u93 Z1485 93),Z5466,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),(R Z6733 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3067 60),(R Z7565 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z936,Z4973,Z936,Z936⟩,⟨Z1759,(R Z5727 u103 103),Z1759,Z1759⟩,⟨(R u113 Z2512 113),Z6840,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3500,Z7810,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),(R (R Z5253 u15 15) u79 79),(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1967,(R Z6176 u80 80),Z1967,Z1967⟩,⟨Z2755,Z7149,Z2755,Z2755⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4258 u84 84),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1400,(R Z5354 u84 84),Z1400,Z1400⟩,⟨(R u108 Z2166 108),Z6524,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z2889 u88 88),(R Z7439 u80 80),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z571,Z4606,Z571,Z571⟩,⟨(R u93 Z1527 93),Z5533,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),Z6768,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3196,Z7688,Z3196,Z3196⟩⟩,⟨⟨Z991,(R Z5013 u103 103),Z991,Z991⟩,⟨(R Z1812 u103 103),(R Z5791 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2529 49),Z6870,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3589,(R Z7851 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3877,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1255 29),(R (R Z5273 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1996,Z6256,Z1996,Z1996⟩,⟨Z2778,(R (R Z7201 u64 64) u80 80),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z434 65),(R Z4293 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1419,(R Z5380 u84 84),Z1419,Z1419⟩,⟨(R Z2212 u44 44),Z6596,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z2962 60),(R Z7462 u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u108 Z606 108),Z4716,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5589,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2383 45),(R Z6790 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3312 u124 124) u127 127),Z7725,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨(R u24 Z1007 24),(R (R (R Z5197 u15 15) u79 79) u84 84),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R Z1844 u44 44),Z5902,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2576 49),(R Z6935 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1138,(R (R Z5220 u15 15) u79 79),Z1138,Z1138⟩,⟨(R u108 Z1864 108),Z6036,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2628,(R Z7067 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z4088,(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1347,(R (R Z5303 u15 15) u79 79),Z1347,Z1347⟩,⟨(R u8 Z2049 8),(R Z6344 u80 80),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2835 u127 127),(R Z7369 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u78 Z503 78),Z4428,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1462 u124 124),Z5432,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u108 Z2281 108),Z6704,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u63 Z3018 63),Z7492,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z883,Z4952,Z883,Z883⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5681 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2475,Z6816,Z2475,Z2475⟩,⟨Z3417,Z7789,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1190,(R (R (R Z5239 u15 15) u79 79) u103 103),Z1190,Z1190⟩,⟨Z1946,(R Z6112 u80 80),Z1946,Z1946⟩,⟨(R u113 Z2714 113),Z7098,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z293 78),(R (R (R Z4222 u15 15) u79 79) u103 103),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1380,(R Z5335 u84 84),Z1380,Z1380⟩,⟨(R u109 Z2121 109),Z6428,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,(R Z7408 u80 80),Z2867,Z2867⟩⟩,⟨⟨Z554,Z4546,Z554,Z554⟩,⟨(R u93 Z1490 93),Z5474,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),Z6740,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z7588,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z960,Z4980,Z960,Z960⟩,⟨Z1763,Z5738,Z1763,Z1763⟩,⟨(R u113 Z2516 113),Z6846,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,(R Z7816 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3858,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1210 24),(R (R Z5259 u15 15) u79 79),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1971,Z6196,Z1971,Z1971⟩,⟨Z2763,(R Z7162 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z4266 u84 84),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1407,(R Z5358 u84 84),Z1407,Z1407⟩,⟨(R u108 Z2177 108),Z6540,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u49 Z2895 49),(R Z7444 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z579,(R Z4624 u103 103),Z579,Z579⟩,⟨(R u93 Z1531 93),(R Z5543 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),Z6774,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3208,(R Z7696 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u24 Z995 24),(R Z5029 u103 103),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1817 u103 103),Z5800,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2549 113),Z6876,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),(R (R Z5279 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,Z6276,Z2030,Z2030⟩,⟨Z2782,Z7267,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z447 65),Z4318,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u60 Z1423 60),(R Z5385 u84 84),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u108 Z2220 108),Z6616,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2989,(R Z7466 u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4924 u15 15) u79 79),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1606,Z5606,Z1606,Z1606⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6795,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R Z3316 u124 124),(R Z7740 u64 64),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5201 u15 15) u79 79) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1848,Z5960,Z1848,Z1848⟩,⟨(R u49 Z2586 49),Z6951,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1143 u88 88),(R (R Z5225 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1905 109),Z6052,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2651,(R Z7073 u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4196 u15 15) u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1354,(R Z5314 u84 84),Z1354,Z1354⟩,⟨Z2068,Z6364,Z2068,Z2068⟩,⟨(R (R Z2839 u103 103) u127 127),Z7383,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z512,Z4442,Z512,Z512⟩,⟨(R u29 Z1468 29),Z5438,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u108 Z2291 108) u124 124),(R Z6716 u80 80),(R (R u108 Z2291 108) u124 124),(R (R u108 Z2291 108) u124 124)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7500 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z907,(R Z4958 u103 103),Z907,Z907⟩,⟨Z1733,Z5708,Z1733,Z1733⟩,⟨(R u49 Z2491 49),Z6831,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3434,(R Z7795 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1195 u88 88),(R (R Z5243 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1954,Z6136,Z1954,Z1954⟩,⟨Z2734,(R Z7106 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4234 u15 15) u79 79),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1389,(R Z5341 u84 84),Z1389,Z1389⟩,⟨Z2153,Z6444,Z2153,Z2153⟩,⟨Z2872,(R Z7415 u80 80),Z2872,Z2872⟩⟩,⟨⟨(R Z561 u79 79),(R Z4560 u103 103),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 Z1497 93),(R Z5483 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2319 109),Z6746,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7608,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z981,(R Z4994 u103 103),Z981,Z981⟩,⟨Z1787,Z5754,Z1787,Z1787⟩,⟨(R u113 Z2521 113),Z6851,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3564,(R Z7836 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3863,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R (R Z5263 u15 15) u79 79),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1975,Z6220,Z1975,Z1975⟩,⟨Z2770,(R Z7172 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u24 (R u8 Z367 8) 24),(R Z4274 u84 84),(R u24 (R u8 Z367 8) 24),(R u24 (R u8 Z367 8) 24)⟩,⟨Z1411,(R Z5369 u84 84),Z1411,Z1411⟩,⟨Z2187,Z6560,Z2187,Z2187⟩,⟨(R u113 Z2933 113),(R Z7451 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z591 u44 44),Z4652,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u93 Z1535 93),Z5555,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6780 u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7704 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z999,(R Z5034 u103 103),Z999,Z999⟩,⟨Z1822,Z5807,Z1822,Z1822⟩,⟨(R u113 Z2553 113),Z6881,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3885,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1321,(R (R (R Z5285 u15 15) u79 79) u103 103),Z1321,Z1321⟩,⟨Z2035,(R Z6292 u64 64),Z2035,Z2035⟩,⟨Z2786,Z7285,Z2786,Z2786⟩⟩,⟨⟨(R Z480 u14 14),Z4332,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u60 Z1428 60),(R (R Z5392 u84 84) u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u108 Z2224 108),Z6656,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z2994 u124 124),(R Z7476 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R Z4928 u15 15) u79 79),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1639,(R Z5617 u103 103),Z1639,Z1639⟩,⟨Z2435,Z6800,Z2435,Z2435⟩,⟨Z3328,(R Z7747 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5206 u15 15) u79 79) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u108 Z1852 108),Z5976,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2590 49),Z6987,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1107 24),(R (R Z5212 u15 15) u79 79),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1857,Z6000,Z1857,Z1857⟩,⟨(R u113 Z2605 113),(R Z7015 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z165,(R Z4060 u84 84),Z165,Z165⟩,⟨Z1330,(R (R Z5292 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2041,(R Z6316 u80 80),Z2041,Z2041⟩,⟨(R u63 Z2801 63),(R (R Z7306 u64 64) u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u78 Z492 78),Z4356,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u60 Z1433 60),(R Z5403 u84 84),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u108 Z2269 108),Z6676,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7482 u64 64) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u8 Z797 8),(R (R Z4933 u15 15) u79 79),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5645,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2460 u44 44) u64 64),(R Z6805 u64 64),(R (R Z2460 u44 44) u64 64),(R (R Z2460 u44 44) u64 64)⟩,⟨Z3341,(R Z7762 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1154 24),(R (R Z5230 u15 15) u79 79),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1931,Z6080,Z1931,Z1931⟩,⟨(R Z2677 u84 84),(R Z7080 u80 80),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4206 u15 15) u79 79),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1359,(R Z5322 u84 84),Z1359,Z1359⟩,⟨(R (R Z2079 u72 72) u103 103),Z6392,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2846,(R Z7394 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z536,Z4464,Z536,Z536⟩,⟨(R u29 Z1477 29),Z5460,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),Z6726,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3054 60),Z7552,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z932 u84 84),Z4970,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1749,Z5719,Z1749,Z1749⟩,⟨(R u113 Z2509 113),Z6837,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3495,(R Z7807 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1200,(R (R (R Z5250 u15 15) u79 79) u103 103),Z1200,Z1200⟩,⟨Z1962,Z6160,Z1962,Z1962⟩,⟨Z2750,Z7132,Z2750,Z2750⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4248 u15 15) u79 79),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1394,(R Z5350 u84 84),Z1394,Z1394⟩,⟨(R Z2160 u44 44),Z6512,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2883,(R Z7434 u80 80),Z2883,Z2883⟩⟩,⟨⟨Z567,Z4584,Z567,Z567⟩,⟨(R u29 Z1505 29),(R Z5524 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6759,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7629 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R Z986 u84 84),Z5007,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1800,(R Z5766 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2526 49),Z6861,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3572,Z7844,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u8 Z1221 8) 24),(R (R Z5270 u15 15) u79 79),(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1984,Z6240,Z1984,Z1984⟩,⟨Z2775,(R Z7191 u80 80),Z2775,Z2775⟩⟩,⟨⟨(R u24 (R u8 Z373 8) 24),(R (R Z4284 u84 84) u103 103),(R u24 (R u8 Z373 8) 24),(R u24 (R u8 Z373 8) 24)⟩,⟨Z1416,(R Z5376 u84 84),Z1416,Z1416⟩,⟨Z2207,Z6584,Z2207,Z2207⟩,⟨Z2956,(R Z7457 u80 80),Z2956,Z2956⟩⟩,⟨⟨(R u108 Z600 108),Z4688,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5577,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6787 u80 80),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3306,Z7710,Z3306,Z3306⟩⟩,⟨⟨Z1004,(R (R (R Z5194 u15 15) u79 79) u84 84),Z1004,Z1004⟩,⟨Z1831,Z5845,Z1831,Z1831⟩,⟨(R u113 Z2558 113),Z6930,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1127,(R (R Z5216 u15 15) u79 79),Z1127,Z1127⟩,⟨(R u108 Z1861 108),Z6020,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2615 113),Z7034,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4078,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1343,(R (R Z5298 u15 15) u79 79),Z1343,Z1343⟩,⟨(R u8 Z2046 8),(R Z6336 u80 80),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2817,Z7351,Z2817,Z2817⟩⟩,⟨⟨(R u78 Z498 78),Z4378,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1445,(R Z5423 u103 103),Z1445,Z1445⟩,⟨(R u108 Z2275 108),Z6692,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u60 Z3009 60),(R (R Z7487 u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4941 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5672 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2469,Z6812,Z2469,Z2469⟩,⟨Z3359,(R Z7775 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3765,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1167,(R (R Z5236 u15 15) u79 79),Z1167,Z1167⟩,⟨Z1941,Z6096,Z1941,Z1941⟩,⟨(R u49 Z2682 49),Z7087,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4216 u15 15) u79 79),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1370,(R Z5330 u84 84),Z1370,Z1370⟩,⟨(R u45 Z2089 45),Z6412,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u24 Z2853 24),(R Z7400 u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z546,Z4518,Z546,Z546⟩,⟨(R u93 Z1486 93),Z5469,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2305 45),Z6734,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),Z7580,(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z941,Z4975,Z941,Z941⟩,⟨Z1760,(R Z5728 u103 103),Z1760,Z1760⟩,⟨(R u113 Z2513 113),Z6842,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3501,(R Z7811 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1205 24),(R (R Z5254 u15 15) u79 79),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1968,Z6180,Z1968,Z1968⟩,⟨Z2756,Z7150,Z2756,Z2756⟩⟩,⟨⟨(R u8 Z360 8),(R Z4260 u84 84),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1401,(R (R Z5355 u84 84) u103 103),Z1401,Z1401⟩,⟨Z2171,Z6528,Z2171,Z2171⟩,⟨(R Z2890 u88 88),(R Z7441 u80 80),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z573,Z4608,Z573,Z573⟩,⟨(R u93 Z1528 93),Z5537,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),Z6769,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3205,Z7689,Z3205,Z3205⟩⟩,⟨⟨Z992,(R Z5021 u103 103),Z992,Z992⟩,⟨(R Z1813 u103 103),(R Z5792 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2530 49),Z6872,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3594,(R Z7852 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),(R (R Z5275 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1998,Z6260,Z1998,Z1998⟩,⟨Z2779,Z7243,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),(R Z4306 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1420 60),(R (R Z5382 u84 84) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2217 108),(R Z6600 u64 64),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2965,(R Z7463 u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u108 Z607 108),(R (R (R Z4921 u15 15) u79 79) u84 84),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u93 Z1580 93),Z5591,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2384 45),(R Z6791 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7733,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R u24 Z1008 24),(R (R (R Z5198 u15 15) u79 79) u84 84),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1845,Z5910,Z1845,Z1845⟩,⟨(R u49 Z2577 49),(R Z6938 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1139,(R (R Z5222 u15 15) u79 79),Z1139,Z1139⟩,⟨Z1867,Z6040,Z1867,Z1867⟩,⟨(R u60 Z2645 60),(R Z7069 u80 80),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z218,Z4116,Z218,Z218⟩,⟨Z1348,(R (R Z5305 u15 15) u79 79),Z1348,Z1348⟩,⟨(R u8 Z2050 8),(R (R Z6348 u64 64) u80 80),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2836 u103 103),Z7372,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u78 Z504 78),Z4432,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R (R Z1463 u84 84) u124 124),Z5433,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u108 Z2283 108),(R Z6708 u64 64),(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3041,Z7495,Z3041,Z3041⟩⟩,⟨⟨Z894,Z4953,Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5693,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u108 Z2478 108),(R Z6817 u64 64),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3422,(R Z7790 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1191,(R (R Z5240 u15 15) u79 79),Z1191,Z1191⟩,⟨Z1948,Z6120,Z1948,Z1948⟩,⟨(R u113 Z2719 113),Z7099,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z296 u72 72),(R (R (R Z4224 u15 15) u79 79) u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1382,(R Z5336 u84 84),Z1382,Z1382⟩,⟨(R u109 Z2122 109),Z6432,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2868,(R Z7409 u80 80),Z2868,Z2868⟩⟩,⟨⟨Z558,Z4548,Z558,Z558⟩,⟨(R u93 Z1492 93),Z5476,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2314 109),Z6742,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7599,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z962,Z4982,Z962,Z962⟩,⟨Z1765,Z5745,Z1765,Z1765⟩,⟨(R u113 Z2517 113),(R Z6847 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3545,(R Z7817 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u8 Z1211 8) 24),(R (R (R Z5260 u15 15) u79 79) u103 103),(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1972,Z6204,Z1972,Z1972⟩,⟨Z2764,Z7165,Z2764,Z2764⟩⟩,⟨⟨(R u8 Z364 8),(R Z4268 u84 84),(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1408,(R Z5363 u84 84),Z1408,Z1408⟩,⟨(R u108 Z2178 108),Z6548,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2921 113),(R Z7445 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z582,(R Z4628 u103 103),Z582,Z582⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5547,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2356 109),Z6777,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3209,Z7697,Z3209,Z3209⟩⟩,⟨⟨(R u24 Z996 24),(R Z5030 u103 103),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1818,Z5802,Z1818,Z1818⟩,⟨(R u113 Z2550 113),(R Z6877 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),(R (R Z5280 u15 15) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2032,Z6280,Z2032,Z2032⟩,⟨Z2783,(R Z7271 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R Z455 u77 77),Z4320,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1425,(R Z5386 u84 84),Z1425,Z1425⟩,⟨(R u108 Z2221 108),Z6620,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z2990,(R (R Z7467 u64 64) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z4925 u15 15) u79 79),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u24 Z1620 24),(R Z5609 u103 103),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6796,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3318,Z7742,Z3318,Z3318⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5202 u15 15) u79 79) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1849 108),Z5964,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2587 49),Z6965,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1144 u88 88),(R (R Z5226 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1906 109),Z6060,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2660,(R Z7074 u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4198 u15 15) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,(R Z5315 u84 84),Z1355,Z1355⟩,⟨Z2070,Z6368,Z2070,Z2070⟩,⟨Z2840,(R Z7387 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z522,Z4444,Z522,Z522⟩,⟨(R u29 Z1469 29),Z5441,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R u108 Z2292 108) u124 124),Z6718,(R (R u108 Z2292 108) u124 124),(R (R u108 Z2292 108) u124 124)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7516,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z926,Z4961,Z926,Z926⟩,⟨Z1734,(R Z5709 u103 103),Z1734,Z1734⟩,⟨(R u49 Z2505 49),Z6833,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3488,(R Z7796 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1196 u88 88),(R (R Z5245 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1956,Z6140,Z1956,Z1956⟩,⟨Z2736,Z7119,Z2736,Z2736⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4236 u15 15) u79 79),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1390,(R Z5342 u84 84),Z1390,Z1390⟩,⟨Z2156,(R Z6448 u64 64),Z2156,Z2156⟩,⟨Z2874,(R Z7417 u80 80),Z2874,Z2874⟩⟩,⟨⟨Z562,Z4564,Z562,Z562⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5492,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2320 109),(R Z6747 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,(R Z7611 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z982,Z4996,Z982,Z982⟩,⟨Z1788,Z5757,Z1788,Z1788⟩,⟨Z2522,(R Z6855 u64 64),Z2522,Z2522⟩,⟨Z3566,(R Z7839 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3864,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1216 24),(R (R Z5264 u15 15) u79 79),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1976,Z6224,Z1976,Z1976⟩,⟨Z2771,(R Z7173 u80 80),Z2771,Z2771⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z4276 u84 84),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1412,(R Z5371 u84 84),Z1412,Z1412⟩,⟨Z2189,Z6564,Z2189,Z2189⟩,⟨(R u113 Z2934 113),(R (R Z7452 u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z593,Z4660,Z593,Z593⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5559 u103 103),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2360 109),(R Z6782 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7706,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u24 Z1000 24),Z5037,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1824,Z5809,Z1824,Z1824⟩,⟨(R u113 Z2554 113),(R Z6882 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3886,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1322,(R (R (R Z5286 u15 15) u79 79) u103 103),Z1322,Z1322⟩,⟨(R u8 Z2037 8),(R Z6296 u80 80),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2787,(R Z7296 u80 80),Z2787,Z2787⟩⟩,⟨⟨Z483,Z4334,Z483,Z483⟩,⟨(R u60 Z1429 60),(R (R Z5393 u84 84) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u108 Z2225 108),Z6660,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z2995 u124 124),(R Z7477 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R (R Z4929 u15 15) u79 79) u103 103),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5619,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6801,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3331,Z7754,Z3331,Z3331⟩⟩,⟨⟨Z1091,(R (R Z5208 u15 15) u79 79),Z1091,Z1091⟩,⟨(R u108 Z1853 108),Z5980,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u49 Z2591 49),Z6990,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3707,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1108 24),(R (R Z5213 u15 15) u79 79),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u108 Z1858 108),Z6008,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2612 113),Z7022,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z176,Z4064,Z176,Z176⟩,⟨Z1333,(R (R Z5293 u15 15) u79 79),Z1333,Z1333⟩,⟨(R u8 Z2043 8),(R Z6320 u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2803,(R Z7319 u64 64),Z2803,Z2803⟩⟩,⟨⟨Z495,Z4362,Z495,Z495⟩,⟨Z1434,(R Z5404 u84 84),Z1434,Z1434⟩,⟨(R u108 Z2270 108),Z6680,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u60 Z3002 60),(R Z7484 u80 80),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4935 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5658,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2461 u44 44) u64 64),Z6807,(R (R Z2461 u44 44) u64 64),(R (R Z2461 u44 44) u64 64)⟩,⟨Z3351,(R Z7767 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1155 24),(R (R Z5231 u15 15) u79 79),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1936,Z6084,Z1936,Z1936⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7081 u64 64) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4208 u15 15) u79 79),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1360,(R Z5323 u84 84),Z1360,Z1360⟩,⟨(R (R Z2080 u72 72) u103 103),Z6396,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u24 Z2847 24),(R Z7396 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z537 u15 15),Z4476,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5462,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2299 45),(R Z6730 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3056 60),(R Z7556 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4971 u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1750,Z5720,Z1750,Z1750⟩,⟨(R u113 Z2510 113),(R Z6838 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3496,Z7808,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1202 24),(R (R Z5251 u15 15) u79 79),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z1963,Z6164,Z1963,Z1963⟩,⟨Z2752,Z7146,Z2752,Z2752⟩⟩,⟨⟨(R u8 Z357 8),(R Z4254 u84 84),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1395,(R Z5352 u84 84),Z1395,Z1395⟩,⟨(R Z2162 u44 44),Z6516,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2887,(R Z7436 u80 80),Z2887,Z2887⟩⟩,⟨⟨Z568,(R Z4592 u103 103),Z568,Z568⟩,⟨(R u29 Z1507 29),Z5526,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2329,(R Z6763 u64 64),Z2329,Z2329⟩,⟨(R Z3183 u61 61),(R Z7631 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z988,Z5008,Z988,Z988⟩,⟨Z1801,Z5772,Z1801,Z1801⟩,⟨(R u49 Z2527 49),(R Z6862 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3575,Z7846,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1223 24),(R (R Z5271 u15 15) u79 79),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z1987,Z6244,Z1987,Z1987⟩,⟨Z2776,(R Z7197 u80 80),Z2776,Z2776⟩⟩,⟨⟨Z406,(R Z4286 u84 84),Z406,Z406⟩,⟨(R u60 Z1417 60),(R Z5377 u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2209,Z6588,Z2209,Z2209⟩,⟨(R u60 Z2958 60),(R Z7459 u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u108 Z601 108),Z4704,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u29 Z1564 29),Z5579,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6788 u80 80),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3310,(R Z7711 u64 64),Z3310,Z3310⟩⟩,⟨⟨Z1005,(R (R (R Z5195 u15 15) u79 79) u84 84),Z1005,Z1005⟩,⟨Z1834,Z5853,Z1834,Z1834⟩,⟨Z2574,(R Z6931 u64 64),Z2574,Z2574⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1128,(R (R Z5217 u15 15) u79 79),Z1128,Z1128⟩,⟨(R u108 Z1862 108),Z6024,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u113 Z2616 113),Z7057,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4080,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1344,(R (R Z5299 u15 15) u79 79),Z1344,Z1344⟩,⟨Z2047,(R Z6340 u80 80),Z2047,Z2047⟩,⟨Z2820,Z7357,Z2820,Z2820⟩⟩,⟨⟨Z501,(R Z4392 u103 103),Z501,Z501⟩,⟨Z1451,Z5426,Z1451,Z1451⟩,⟨(R u108 Z2277 108),Z6696,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u63 Z3011 63),(R (R Z7488 u64 64) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4942 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5674,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u108 Z2472 108),Z6813,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3366,Z7782,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3767,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1186,(R (R Z5237 u15 15) u79 79),Z1186,Z1186⟩,⟨Z1942,(R Z6100 u64 64),Z1942,Z1942⟩,⟨(R u113 Z2708 113),Z7089,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z4218 u15 15) u79 79),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1374,(R (R Z5332 u84 84) u103 103),Z1374,Z1374⟩,⟨(R u109 Z2110 109),Z6416,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u24 Z2856 24),(R Z7403 u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z547,Z4520,Z547,Z547⟩,⟨(R u93 Z1488 93),Z5471,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),Z6735,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7582,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z958,Z4977,Z958,Z958⟩,⟨Z1761,Z5733,Z1761,Z1761⟩,⟨(R u113 Z2514 113),Z6843,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3503,Z7813,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5256 u15 15) u79 79),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1969,Z6184,Z1969,Z1969⟩,⟨Z2757,(R Z7151 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u24 (R u8 Z361 8) 24),(R Z4262 u84 84),(R u24 (R u8 Z361 8) 24),(R u24 (R u8 Z361 8) 24)⟩,⟨Z1404,(R Z5356 u84 84),Z1404,Z1404⟩,⟨(R u108 Z2175 108),(R Z6532 u64 64),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z2891 u88 88),(R Z7442 u80 80),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z576,Z4614,Z576,Z576⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5538,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2334 45),Z6771,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3206,Z7691,Z3206,Z3206⟩⟩,⟨⟨Z993,Z5025,Z993,Z993⟩,⟨(R Z1814 u103 103),(R Z5794 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2531 49),(R Z6873 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),(R (R (R Z5277 u15 15) u79 79) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1999,Z6264,Z1999,Z1999⟩,⟨Z2780,(R Z7247 u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z441 65),(R Z4308 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1421,(R Z5383 u84 84),Z1421,Z1421⟩,⟨(R u108 Z2218 108),Z6608,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2978,(R Z7464 u80 80),Z2978,Z2978⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4922 u15 15) u79 79),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u93 Z1581 93),Z5593,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6792 u64 64) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨(R Z3314 u127 127),Z7735,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z1009,(R (R (R Z5199 u15 15) u79 79) u84 84),Z1009,Z1009⟩,⟨(R u108 Z1846 108),Z5942,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2578 49),(R Z6944 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1140,(R (R Z5223 u15 15) u79 79),Z1140,Z1140⟩,⟨(R u45 Z1873 45),(R Z6044 u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u60 Z2646 60),(R Z7071 u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4190 u15 15) u79 79) u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1349,(R (R Z5308 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2051,Z6352,Z2051,Z2051⟩,⟨(R (R Z2837 u103 103) u127 127),Z7375,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z505,Z4434,Z505,Z505⟩,⟨(R (R Z1464 u84 84) u124 124),Z5434,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u108 Z2286 108),(R Z6712 u64 64),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3045,Z7496,Z3045,Z3045⟩⟩,⟨⟨Z905,Z4955,Z905,Z905⟩,⟨Z1712,Z5694,Z1712,Z1712⟩,⟨(R Z2485 u80 80),Z6829,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3424,(R Z7793 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1192,(R (R Z5241 u15 15) u79 79),Z1192,Z1192⟩,⟨Z1951,Z6128,Z1951,Z1951⟩,⟨(R u113 Z2720 113),Z7101,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4228 u15 15) u79 79),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1383,(R Z5338 u84 84),Z1383,Z1383⟩,⟨Z2133,Z6436,Z2133,Z2133⟩,⟨Z2869,(R (R Z7410 u64 64) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R Z559 u79 79),Z4554,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1493 93),Z5477,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z6743,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7606,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z979,Z4986,Z979,Z979⟩,⟨Z1770,Z5748,Z1770,Z1770⟩,⟨(R u113 Z2518 113),Z6848,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3547,Z7833,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3860,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z5261 u15 15) u79 79),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1973,Z6212,Z1973,Z1973⟩,⟨Z2768,(R Z7169 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z4270 u84 84),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1409,(R Z5364 u84 84),Z1409,Z1409⟩,⟨Z2180,Z6552,Z2180,Z2180⟩,⟨(R u113 Z2927 113),(R Z7447 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4636 u103 103),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u93 Z1533 93),(R Z5551 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),(R Z6778 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7701,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z997,(R Z5031 u103 103),Z997,Z997⟩,⟨Z1819,Z5803,Z1819,Z1819⟩,⟨(R u113 Z2551 113),Z6879,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3618⟩⟩,⟨⟨⟨Z139,Z3883,Z139,Z139⟩,⟨Z1304,(R (R Z5281 u15 15) u79 79),Z1304,Z1304⟩,⟨Z2033,Z6284,Z2033,Z2033⟩,⟨Z2784,Z7278,Z2784,Z2784⟩⟩,⟨⟨Z459,Z4322,Z459,Z459⟩,⟨(R u60 Z1426 60),(R Z5388 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2222 108),Z6624,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z2991,(R Z7474 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R Z4926 u15 15) u79 79),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u24 Z1623 24),Z5610,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u109 Z2409 109),Z6797,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3319,Z7743,Z3319,Z3319⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5203 u15 15) u79 79) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,Z5968,Z1850,Z1850⟩,⟨(R u49 Z2588 49),Z6982,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1145 u88 88),(R (R (R Z5227 u15 15) u79 79) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1920 u103 103),Z6064,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2666,(R Z7076 u80 80),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4200 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1356,(R Z5316 u84 84),Z1356,Z1356⟩,⟨Z2073,Z6380,Z2073,Z2073⟩,⟨Z2841,Z7390,Z2841,Z2841⟩⟩,⟨⟨Z528,Z4448,Z528,Z528⟩,⟨(R u29 Z1471 29),Z5445,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R u108 Z2293 108) u124 124),Z6720,(R (R u108 Z2293 108) u124 124),(R (R u108 Z2293 108) u124 124)⟩,⟨(R Z3049 u124 124),Z7517,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z927,Z4962,Z927,Z927⟩,⟨Z1735,Z5712,Z1735,Z1735⟩,⟨(R u113 Z2506 113),Z6834,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3489,Z7803,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1197 u88 88),(R (R Z5247 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1957,Z6148,Z1957,Z1957⟩,⟨Z2742,Z7120,Z2742,Z2742⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4238 u15 15) u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1391,(R Z5343 u84 84),Z1391,Z1391⟩,⟨(R Z2157 u44 44),Z6496,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2877,(R Z7419 u80 80),Z2877,Z2877⟩⟩,⟨⟨(R Z563 u79 79),Z4568,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1501 29),Z5499,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2322 109),Z6748,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7618,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z983 u84 84),Z4997,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1789,Z5759,Z1789,Z1789⟩,⟨(R u49 Z2523 49),Z6857,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3568,Z7840,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 (R u8 Z1217 8) 24),(R (R Z5266 u15 15) u79 79),(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1978,Z6228,Z1978,Z1978⟩,⟨Z2772,Z7177,Z2772,Z2772⟩⟩,⟨⟨(R u24 (R u8 Z370 8) 24),(R Z4277 u84 84),(R u24 (R u8 Z370 8) 24),(R u24 (R u8 Z370 8) 24)⟩,⟨Z1413,(R Z5373 u84 84),Z1413,Z1413⟩,⟨Z2203,(R Z6568 u64 64),Z2203,Z2203⟩,⟨Z2946,(R Z7453 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z594,Z4666,Z594,Z594⟩,⟨Z1553,(R Z5562 u103 103),Z1553,Z1553⟩,⟨(R u109 Z2361 109),(R Z6783 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7707,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u24 Z1001 24),Z5049,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1825,(R Z5828 u103 103),Z1825,Z1825⟩,⟨(R u113 Z2555 113),(R Z6883 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3946,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1323,(R (R (R Z5287 u15 15) u79 79) u103 103),Z1323,Z1323⟩,⟨Z2038,(R Z6300 u80 80),Z2038,Z2038⟩,⟨(R u63 Z2795 63),(R Z7299 u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u78 Z486 78),Z4336,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1430,(R Z5398 u84 84),Z1430,Z1430⟩,⟨Z2230,Z6664,Z2230,Z2230⟩,⟨(R Z2996 u124 124),(R (R Z7478 u64 64) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u8 Z794 8),(R (R Z4930 u15 15) u79 79),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R Z1654 u88 88),Z5620,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2457 u44 44),Z6802,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3333,Z7757,Z3333,Z3333⟩⟩,⟨⟨Z1095,(R (R Z5209 u15 15) u79 79),Z1095,Z1095⟩,⟨Z1854,Z5988,Z1854,Z1854⟩,⟨(R u113 Z2602 113),Z6993,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1111 24),(R (R (R Z5214 u15 15) u79 79) u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u108 Z1859 108),Z6012,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2613 113),(R Z7026 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z4072,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1335,(R (R Z5294 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2044,(R Z6328 u80 80),Z2044,Z2044⟩,⟨(R u63 Z2807 63),(R Z7331 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u78 Z496 78),Z4364,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1440,(R Z5410 u84 84),Z1440,Z1440⟩,⟨(R u108 Z2272 108),Z6684,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7485 u64 64) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4939 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1659,Z5663,Z1659,Z1659⟩,⟨(R u108 Z2466 108),Z6809,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3352,Z7770,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R u24 Z1158 24),(R (R Z5233 u15 15) u79 79),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1937,Z6088,Z1937,Z1937⟩,⟨(R (R Z2679 u84 84) u124 124),Z7082,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4210 u15 15) u79 79),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1368,(R Z5328 u84 84),Z1368,Z1368⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6400 u64 64),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u24 Z2850 24),(R Z7397 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z538 u15 15),Z4492,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R u93 Z1484 93),Z5464,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),Z6732,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u60 Z3061 60),Z7559,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z934,Z4972,Z934,Z934⟩,⟨Z1756,(R Z5725 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2511 113),Z6839,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3498,Z7809,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1203 24),(R (R Z5252 u15 15) u79 79),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1966,(R Z6168 u64 64),Z1966,Z1966⟩,⟨Z2754,Z7147,Z2754,Z2754⟩⟩,⟨⟨(R u8 Z358 8),(R Z4256 u84 84),(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1396,(R Z5353 u84 84),Z1396,Z1396⟩,⟨(R u108 Z2164 108),Z6520,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z2888 u88 88),(R Z7438 u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z570,Z4596,Z570,Z570⟩,⟨(R u29 Z1509 29),Z5527,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2330 45),(R Z6764 u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3195,(R Z7632 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u24 Z990 24),Z5010,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1811,(R Z5790 u103 103),Z1811,Z1811⟩,⟨(R u49 Z2528 49),Z6869,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3585,(R Z7848 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1254,(R (R Z5272 u15 15) u79 79),Z1254,Z1254⟩,⟨Z1989,Z6252,Z1989,Z1989⟩,⟨Z2777,(R Z7200 u80 80),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z408 1),(R Z4288 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1418,(R Z5378 u84 84),Z1418,Z1418⟩,⟨(R Z2210 u44 44),Z6592,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z2959 60),(R (R Z7460 u64 64) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z605,Z4714,Z605,Z605⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5587,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2382,(R Z6789 u80 80),Z2382,Z2382⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7722 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u24 Z1006 24),(R (R (R Z5196 u15 15) u79 79) u84 84),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1837,Z5864,Z1837,Z1837⟩,⟨Z2575,(R Z6932 u80 80),Z2575,Z2575⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1131,(R (R Z5218 u15 15) u79 79),Z1131,Z1131⟩,⟨Z1863,(R Z6028 u64 64),Z1863,Z1863⟩,⟨(R u113 Z2617 113),Z7066,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z4084,(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1345,(R (R Z5301 u15 15) u79 79),Z1345,Z1345⟩,⟨(R u8 Z2048 8),(R Z6341 u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z7361 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u78 Z502 78),Z4426,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R Z1460 u84 84),Z5427,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u108 Z2279 108),(R Z6700 u64 64),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u63 Z3012 63),Z7490,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4947 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5675,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u108 Z2473 108),Z6814,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3413,(R Z7786 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1187,(R (R Z5238 u15 15) u79 79),Z1187,Z1187⟩,⟨Z1943,Z6108,Z1943,Z1943⟩,⟨(R u113 Z2713 113),Z7091,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,(R (R Z4220 u15 15) u79 79),Z292,Z292⟩,⟨Z1377,(R Z5334 u84 84),Z1377,Z1377⟩,⟨(R u109 Z2116 109),Z6420,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u24 Z2859 24),(R Z7405 u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z548,(R Z4522 u103 103),Z548,Z548⟩,⟨(R u93 Z1489 93),(R Z5473 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6737,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7586,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z959,Z4979,Z959,Z959⟩,⟨Z1762,Z5736,Z1762,Z1762⟩,⟨(R u113 Z2515 113),Z6844,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3505,(R Z7814 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨(R u24 (R u8 Z1209 8) 24),(R (R Z5258 u15 15) u79 79),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1970,Z6192,Z1970,Z1970⟩,⟨Z2762,Z7158,Z2762,Z2762⟩⟩,⟨⟨(R u8 Z362 8),(R Z4264 u84 84),(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1406,(R Z5357 u84 84),Z1406,Z1406⟩,⟨(R u108 Z2176 108),Z6536,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z2892 u88 88),(R (R Z7443 u64 64) u80 80),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z577,Z4616,Z577,Z577⟩,⟨(R u93 Z1530 93),Z5540,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2335 45),Z6773,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3207,Z7692,Z3207,Z3207⟩⟩,⟨⟨(R u24 Z994 24),Z5027,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1815,Z5796,Z1815,Z1815⟩,⟨(R u49 Z2532 49),Z6875,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),(R (R Z5278 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2001,Z6272,Z2001,Z2001⟩,⟨Z2781,Z7260,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z446 65),Z4315,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u60 Z1422 60),(R Z5384 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u108 Z2219 108),Z6612,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2979,(R Z7465 u80 80),Z2979,Z2979⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4923 u15 15) u79 79),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1590 93),Z5603,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2393 45),Z6793,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7736,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z1042,(R (R (R (R Z5200 u15 15) u79 79) u84 84) u103 103),Z1042,Z1042⟩,⟨Z1847,Z5956,Z1847,Z1847⟩,⟨(R u49 Z2579 49),Z6948,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1142 u88 88),(R (R Z5224 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u45 Z1886 45),Z6048,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u60 Z2648 60),(R Z7072 u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4194 u15 15) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1353,(R Z5313 u84 84),Z1353,Z1353⟩,⟨Z2067,Z6360,Z2067,Z2067⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7376 u64 64),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z509,(R Z4440 u103 103),Z509,Z509⟩,⟨(R (R Z1465 u84 84) u124 124),Z5436,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R (R u108 Z2289 108) u124 124),Z6713,(R (R u108 Z2289 108) u124 124),(R (R u108 Z2289 108) u124 124)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7499,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z906,Z4957,Z906,Z906⟩,⟨Z1723,Z5700,Z1723,Z1723⟩,⟨(R u49 Z2490 49),Z6830,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3427,Z7794,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,(R (R Z5242 u15 15) u79 79),Z1193,Z1193⟩,⟨Z1953,Z6132,Z1953,Z1953⟩,⟨Z2731,Z7103,Z2731,Z2731⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4232 u15 15) u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1388,(R Z5340 u84 84),Z1388,Z1388⟩,⟨Z2136,Z6440,Z2136,Z2136⟩,⟨Z2871,(R Z7412 u80 80),Z2871,Z2871⟩⟩,⟨⟨(R Z560 u79 79),Z4556,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 Z1495 93),Z5479,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2316 109),Z6745,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7607,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z980,Z4991,Z980,Z980⟩,⟨Z1786,(R Z5753 u103 103),Z1786,Z1786⟩,⟨(R u113 Z2519 113),Z6850,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3563,Z7835,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1214 24),(R (R Z5262 u15 15) u79 79),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1974,Z6216,Z1974,Z1974⟩,⟨Z2769,Z7170,Z2769,Z2769⟩⟩,⟨⟨(R u8 Z366 8),(R Z4273 u84 84),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1410,(R Z5368 u84 84),Z1410,Z1410⟩,⟨Z2182,Z6556,Z2182,Z2182⟩,⟨(R u113 Z2928 113),(R Z7448 u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4644 u103 103),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5552,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2358 109),(R Z6779 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7703,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z998,(R Z5032 u103 103),Z998,Z998⟩,⟨Z1821,Z5805,Z1821,Z1821⟩,⟨(R u113 Z2552 113),(R Z6880 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3619⟩⟩,⟨⟨⟨Z141,Z3884,Z141,Z141⟩,⟨Z1307,(R (R Z5283 u15 15) u79 79),Z1307,Z1307⟩,⟨(R u8 Z2034 8),Z6288,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2785,(R Z7282 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z475,Z4324,Z475,Z475⟩,⟨Z1427,(R (R Z5391 u84 84) u103 103),Z1427,Z1427⟩,⟨(R u108 Z2223 108),(R Z6628 u64 64),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z2993 u124 124),(R Z7475 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z4927 u15 15) u79 79),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R Z1629 u64 64),Z5615,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),Z6798,(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩,⟨Z3320,Z7746,Z3320,Z3320⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z5204 u15 15) u79 79) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1851,(R Z5972 u80 80),Z1851,Z1851⟩,⟨(R u49 Z2589 49),Z6984,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1147 u88 88),(R (R Z5228 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1924,Z6068,Z1924,Z1924⟩,⟨(R Z2675 u124 124),(R Z7078 u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4202 u15 15) u79 79),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1357,(R Z5317 u84 84),Z1357,Z1357⟩,⟨(R Z2077 u103 103),Z6384,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2843,(R Z7391 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R Z534 u15 15),Z4454,(R Z534 u15 15),(R Z534 u15 15)⟩,⟨(R u29 Z1473 29),Z5449,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R u108 Z2294 108) u124 124),Z6723,(R (R u108 Z2294 108) u124 124),(R (R u108 Z2294 108) u124 124)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7533,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z930 u84 84),Z4964,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1736,Z5715,Z1736,Z1736⟩,⟨(R u113 Z2507 113),Z6835,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3491,Z7804,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3816,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1198 u88 88),(R (R Z5248 u15 15) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1960,Z6152,Z1960,Z1960⟩,⟨Z2748,Z7124,Z2748,Z2748⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4240 u15 15) u79 79),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1392,(R Z5345 u84 84),Z1392,Z1392⟩,⟨(R Z2158 u44 44),Z6500,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2878,(R Z7421 u80 80),Z2878,Z2878⟩⟩,⟨⟨Z565,Z4574,Z565,Z565⟩,⟨(R u29 Z1502 29),Z5504,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2323 109),(R Z6749 u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7622 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z984 u84 84),Z5003,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1791,(R Z5763 u103 103),Z1791,Z1791⟩,⟨(R u49 Z2524 49),Z6858,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3569,(R Z7841 u64 64),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),(R (R Z5268 u15 15) u79 79),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1982,(R Z6232 u64 64),Z1982,Z1982⟩,⟨Z2773,Z7183,Z2773,Z2773⟩⟩,⟨⟨(R u8 Z371 8),(R Z4280 u84 84),(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1414,(R (R Z5374 u84 84) u103 103),Z1414,Z1414⟩,⟨Z2204,Z6572,Z2204,Z2204⟩,⟨(R u60 Z2947 60),(R Z7455 u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u108 Z595 108),Z4668,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u29 Z1554 29),(R Z5564 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6784 u80 80),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3304,Z7708,Z3304,Z3304⟩⟩,⟨⟨(R u24 Z1002 24),Z5052,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1828,(R Z5830 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2556 113),(R Z6886 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4054 u15 15) u79 79),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1327,(R (R (R Z5288 u15 15) u79 79) u103 103),Z1327,Z1327⟩,⟨(R u8 Z2039 8),(R Z6308 u80 80),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u63 Z2796 63),(R Z7302 u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z488,(R Z4340 u103 103),Z488,Z488⟩,⟨(R u60 Z1431 60),(R Z5399 u84 84),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2235,Z6668,Z2235,Z2235⟩,⟨(R Z2998 u124 124),(R Z7480 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u8 Z795 8),(R (R Z4931 u15 15) u79 79),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R Z1655 u80 80),Z5632,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2458 u44 44) u64 64),Z6803,(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3335,(R Z7758 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u24 Z1096 24),(R (R Z5210 u15 15) u79 79),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u108 Z1855 108),Z5992,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2603 113),Z7011,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33205 ok33205)
