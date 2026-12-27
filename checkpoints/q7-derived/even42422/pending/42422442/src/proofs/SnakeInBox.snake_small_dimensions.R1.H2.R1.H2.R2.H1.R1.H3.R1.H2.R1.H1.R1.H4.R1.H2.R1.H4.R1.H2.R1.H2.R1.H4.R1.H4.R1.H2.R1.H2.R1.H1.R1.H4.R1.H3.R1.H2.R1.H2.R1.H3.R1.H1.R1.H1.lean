import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s37177 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 57349) (lf 57349)) (node (lf 101715094462601) (lf 7526956208386795044880) (lf 101715094462601) (lf 101715094462601)) (node (lf 2056383) (lf 137997836943368) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 1153059507275825232) (lf 15101305045) (lf 15101305045))) (node (node (lf 1122313) (lf 3440993) (lf 1122313) (lf 1122313)) (node (lf 6641602578041397330052) (lf 7084333434206809341976) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15369609413) (lf 85221681463310) (lf 15369609413) (lf 15369609413)) (node (lf 7315693637) (lf 101164465455116) (lf 7315693637) (lf 7315693637))) (node (node (lf 7526974222789667537028) (lf 1008913528579162128) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 33538393350181) (lf 7527136360068471586846) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436432455) (lf 16845832248) (lf 5436432455) (lf 5436432455)) (node (lf 140753462198480) (lf 108862657576996) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 83418980732527781374738436) (lf 1008900880973979692) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716973740181) (lf 7896071250339426730030) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 138003205521456) (lf 48934106488855) (lf 48934106488855)) (node (lf 3285391) (lf 8781397866791225835556) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 3506497) (lf 1204363) (lf 1204363)) (node (lf 221195) (lf 6346436645261274316816) (lf 221195) (lf 221195)) (node (lf 12953559213) (lf 10403020812) (lf 12953559213) (lf 12953559213)) (node (lf 14967038111) (lf 140754333728872) (lf 14967038111) (lf 14967038111))) (node (node (lf 84122371432581) (lf 3506539) (lf 84122371432581) (lf 84122371432581)) (node (lf 8486285992611741450374) (lf 123155503644696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13356277897) (lf 137998641790996) (lf 13356277897) (lf 13356277897)) (node (lf 7047274535) (lf 130851414065166) (lf 7047274535) (lf 7047274535))) (node (node (lf 96217938927759) (lf 774708756574732316) (lf 96217938927759) (lf 96217938927759)) (node (lf 1062952877763674276) (lf 7084333443002902364200) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1513262256791060496) (lf 15973179502) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 7852564565) (lf 12348489776) (lf 7852564565) (lf 7852564565))) (node (node (lf 117110136348821) (lf 116560313475156) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424645268) (lf 1008923976355545174) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 1130517868027969592) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3457291) (lf 9076870031144286797860) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 4630814725) (lf 4630814725)) (node (lf 8117414155484147122316) (lf 95667175669776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105565935485086) (lf 85221547245580) (lf 105565935485086) (lf 105565935485086)) (node (lf 1013431976714764496) (lf 9445372551661757775880) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 11476787339) (lf 3219847) (lf 11476787339) (lf 11476787339)) (node (lf 57727649128485) (lf 7895990175650529263644) (lf 57727649128485) (lf 57727649128485)) (node (lf 7181279307) (lf 1153059503249293332) (lf 7181279307) (lf 7181279307)) (node (lf 197919140266024) (lf 107762072190996) (lf 197919140266024) (lf 197919140266024))) (node (node (lf 26939175837705) (lf 878296495940796446) (lf 26939175837705) (lf 26939175837705)) (node (lf 96218744414351) (lf 112161460944936) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309199059) (lf 1062939682415673380) (lf 16309199059) (lf 16309199059)) (node (lf 17249001717) (lf 140749837434936) (lf 17249001717) (lf 17249001717))) (node (node (lf 87421443301523) (lf 1008911876090257472) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543129) (lf 123159530176596) (lf 4362543129) (lf 4362543129)) (node (lf 14564384981) (lf 1130522266879852612) (lf 14564384981) (lf 14564384981)) (node (lf 3391773) (lf 972878680487821360) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 4764803079) (lf 4764803079)) (node (lf 1368227) (lf 85772107743256) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 10403037198) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 9445471630853560107016) (lf 1925351) (lf 1925351))) (node (node (lf 95117487743115) (lf 774698305241579536) (lf 95117487743115) (lf 95117487743115)) (node (lf 828755251310133384) (lf 7895963155152276619294) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12249124497688531386436) (lf 85222218334230) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906726061) (lf 134150485868566) (lf 15906726061) (lf 15906726061))) (node (node (lf 114358941237384) (lf 918826693899681832) (lf 114358941237384) (lf 114358941237384)) (node (lf 26941189333009) (lf 7822284272944942678060) (lf 26941189333009) (lf 26941189333009)) (node (lf 12544182333624451366932) (lf 137999850209318) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2056435) (lf 134154915053656) (lf 2056435) (lf 2056435))) (node (node (lf 48929945346069) (lf 14227767331) (lf 48929945346069) (lf 48929945346069)) (node (lf 499739) (lf 10402988040) (lf 499739) (lf 499739)) (node (lf 1558297153620230170) (lf 1062958374113345606) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3326245) (lf 9445705851019532632132) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 286727) (lf 3359031) (lf 286727) (lf 286727)) (node (lf 119309428007061) (lf 6346382602065745772560) (lf 119309428007061) (lf 119309428007061)) (node (lf 1400987) (lf 1130534357481406472) (lf 1400987) (lf 1400987)) (node (lf 14832803997) (lf 1071975468972752984) (lf 14832803997) (lf 14832803997))) (node (node (lf 22541666230281) (lf 3539297) (lf 22541666230281) (lf 22541666230281)) (node (lf 8412526040113556504708) (lf 95667712540696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 1071941932995690510) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 140746884644876) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582788) (lf 734173610880778264) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 59926403915789) (lf 105563719991326) (lf 59926403915789) (lf 59926403915789)) (node (lf 7449747471) (lf 13288128539) (lf 7449747471) (lf 7449747471)) (node (lf 17181802704) (lf 129753378816036) (lf 17181802704) (lf 17181802704))) (node (node (lf 117108257235091) (lf 98967724777518) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859493557) (lf 7896125293534955274286) (lf 134702859493557) (lf 134702859493557)) (node (lf 65427317907527) (lf 138004547862576) (lf 65427317907527) (lf 65427317907527)) (node (lf 3350935) (lf 972867685371478052) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 1269899) (lf 7822176171160722800656) (lf 1269899) (lf 1269899)) (node (lf 12684992669) (lf 85221546786828) (lf 12684992669) (lf 12684992669)) (node (lf 12987084341976450662480) (lf 1153059509154873452) (lf 12987084341976450662480) (lf 12987084341976450662480))) (node (node (lf 10268778629) (lf 3309933) (lf 10268778629) (lf 10268778629)) (node (lf 26940786663461) (lf 7084261378811794538524) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564335813) (lf 891797948303196180) (lf 14564335813) (lf 14564335813)) (node (lf 6912794663) (lf 747675610448707598) (lf 6912794663) (lf 6912794663))) (node (node (lf 711647915559436422) (lf 878307490923020316) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1062952877763625100) (lf 95668786282536) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15101206733) (lf 16510050422) (lf 15101206733) (lf 15101206733)) (node (lf 134706483601589) (lf 14496235568) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 7822230220957885309074) (lf 123157383241824) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7986421799) (lf 7896125303430559924288) (lf 7986421799) (lf 7986421799)) (node (lf 9076798002144061472918) (lf 1130533261190987832) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293453) (lf 972868784883105830) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3408207) (lf 13221568645) (lf 13221568645)) (node (lf 10551960982613777399822) (lf 7822284257551779889168) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 70922862534705) (lf 1071941932861472780) (lf 70922862534705) (lf 70922862534705)) (node (lf 1153045214430691536) (lf 91268592222216) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 15944059559947) (lf 3441021) (lf 15944059559947) (lf 15944059559947)) (node (lf 31339370061833) (lf 7822284264148849655836) (lf 31339370061833) (lf 31339370061833)) (node (lf 13758980235) (lf 747682760361295894) (lf 13758980235) (lf 13758980235)) (node (lf 13355938164705535279146) (lf 134150351650836) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 10035244958226898321416) (lf 918821190502998046) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 131403384938639) (lf 8265105207707556298792) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309182611) (lf 91269867372582) (lf 16309182611) (lf 16309182611)) (node (lf 17249001657) (lf 134153572876356) (lf 17249001657) (lf 17249001657))) (node (node (lf 118207768879239) (lf 12885450816) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703129) (lf 137998775836694) (lf 106115288703129) (lf 106115288703129)) (node (lf 14564384921) (lf 1130533261996294212) (lf 14564384921) (lf 14564384921)) (node (lf 3522845) (lf 972891874627551280) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4764917767) (lf 3277145) (lf 4764917767) (lf 4764917767)) (node (lf 88255274378863047984037892) (lf 86871619387416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 1130494775464869902) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 972852292208689160) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835723) (lf 98965710725136) (lf 112711552835723) (lf 112711552835723)) (node (lf 3154485291) (lf 7084324430306089467934) (lf 3154485291) (lf 3154485291)) (node (lf 121510062301381) (lf 1130534358420930582) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 7969732112650693017622) (lf 15906480301) (lf 15906480301))) (node (node (lf 10134659219) (lf 11274616867) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605713) (lf 7822338316140471222316) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307415701) (lf 1130534359494672422) (lf 119311307415701) (lf 119311307415701)) (node (lf 208915800162364) (lf 17180917864) (lf 208915800162364) (lf 208915800162364))) (node (node (lf 31337759285257) (lf 14362001475) (lf 31337759285257) (lf 31337759285257)) (node (lf 417835) (lf 1130494775062216712) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 1098987171132375110) (lf 2056413) (lf 2056413)) (node (lf 3326247) (lf 9445705857616602398800) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 1138821) (lf 1138821)) (node (lf 972878684850667668) (lf 6198817656675055681552) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1548349) (lf 1130538755527983112) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 1153059507812696152) (lf 6510338135) (lf 6510338135))) (node (node (lf 9740061028098951421958) (lf 3342691) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 6912598055) (lf 7896071238244798824472) (lf 6912598055) (lf 6912598055)) (node (lf 6912925767) (lf 1130538755930636302) (lf 6912925767) (lf 6912925767)) (node (lf 16443547845) (lf 9445705820233207054348) (lf 16443547845) (lf 16443547845))) (node (node (lf 3154255887) (lf 918841536568459288) (lf 3154255887) (lf 3154255887)) (node (lf 90673421238059478307651596) (lf 117658348077086) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12322920488879407054918) (lf 16846028880) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16577896691) (lf 101166210285606) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 11678277678) (lf 86321931657349) (lf 86321931657349)) (node (lf 103915996881045) (lf 8265105211006091182126) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 138005084799024) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3514795) (lf 1107975676205858852) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 1409359877) (lf 1409359877)) (node (lf 1279055281468424212) (lf 6420241635954756255760) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362592303) (lf 882790748511567884) (lf 4362592303) (lf 4362592303)) (node (lf 1585337444088873040) (lf 1153059509691744372) (lf 1585337444088873040) (lf 1585337444088873040))) (node (node (lf 11342585993) (lf 3482023) (lf 11342585993) (lf 11342585993)) (node (lf 31339370061863) (lf 6420223628153316507676) (lf 31339370061863) (lf 31339370061863)) (node (lf 118761216065732) (lf 1130522263658627092) (lf 118761216065732) (lf 118761216065732)) (node (lf 16577781959) (lf 1152999578522746894) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206178758790) (lf 1008892084880957468) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026184060967) (lf 1008905283852566568) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712273) (lf 17181925504) (lf 1712273) (lf 1712273)) (node (lf 134705544077493) (lf 16375513136) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1237015) (lf 1474723) (lf 1237015) (lf 1237015)) (node (lf 7986274327) (lf 116561118134336) (lf 7986274327) (lf 7986274327)) (node (lf 48934106603545) (lf 1130537659237564472) (lf 48934106603545) (lf 48934106603545)) (node (lf 3490065) (lf 8707691956389057855526) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074183301) (lf 3162451) (lf 11074183301) (lf 11074183301)) (node (lf 999903581552459926) (lf 117657408552976) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806492703664705601584) (lf 1107970729880502284) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 843843) (lf 114358336749576) (lf 843843) (lf 843843))) (node (node (lf 24740957921293) (lf 3383707) (lf 24740957921293) (lf 24740957921293)) (node (lf 89462576903014139050622984) (lf 112160655638556) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 59928820162635) (lf 1130504671606538262) (lf 59928820162635) (lf 59928820162635)) (node (lf 9224444023324234301610) (lf 7969930269934786052116) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389090457605734408) (lf 10940039198) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1071952929991475342) (lf 7527055302971760164908) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135158341) (lf 1130511269750145062) (lf 64327135158341) (lf 64327135158341)) (node (lf 16443449529) (lf 135253218738246) (lf 16443449529) (lf 16443449529))) (node (node (lf 7895918115861830975622) (lf 963882476215304227) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 138005219033115) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 1130538759554515012) (lf 14564368537) (lf 14564368537)) (node (lf 3473695) (lf 140746079141936) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 11208302727) (lf 11208302727)) (node (lf 95119098552453) (lf 7822176175558769311768) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 882790748645785614) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 7969930263337716285448) (lf 1990819) (lf 1990819))) (node (node (lf 95118293082253) (lf 918823943845543952) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745452171) (lf 94568603549726) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 11007123492) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648378493627318318) (lf 1153003976569258006) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 14161436819) (lf 878297596391964716) (lf 14161436819) (lf 14161436819)) (node (lf 11215908654132547092496) (lf 116559775957036) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 9003002018649834406084) (lf 138001057775664) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8657838145) (lf 135255903092846) (lf 8657838145) (lf 8657838145))) (node (node (lf 10330428896601853558792) (lf 15033983072) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564861) (lf 1130504670667014152) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 972891874627551259) (lf 2056415) (lf 2056415)) (lf 3457325)))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 1138823) (lf 1138823)) (node (lf 1269787) (lf 7084261372214724771856) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 698139315498287116) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 138004682096744) (lf 6376054815) (lf 6376054815))) (node (node (lf 9731907719) (lf 3260777) (lf 9731907719) (lf 9731907719)) (node (lf 127004935774343) (lf 112160387203096) (lf 127004935774343) (lf 127004935774343)) (node (lf 14430036103) (lf 738675560972320788) (lf 14430036103) (lf 14430036103)) (node (lf 1892455) (lf 91268994875406) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365067) (lf 13087473688) (lf 87420906365067) (lf 87420906365067)) (node (lf 130303739125925) (lf 7084324435803647606824) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510223437) (lf 1269864) (lf 6510223437) (lf 6510223437)) (node (lf 16309182643) (lf 11140923430) (lf 16309182643) (lf 16309182643))) (node (node (lf 117108257235077) (lf 105565196410944) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424759972) (lf 1008911881727639616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164807) (lf 1130511270958104632) (lf 135804116164807) (lf 135804116164807)) (node (lf 3211529) (lf 891802893152731172) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 2483134469) (lf 2483134469)) (node (lf 846763051944411276) (lf 94567664025616) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228243487) (lf 936833944040112140) (lf 4228243487) (lf 4228243487)) (node (lf 123709890961617) (lf 6124958618387998687240) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5033271307) (lf 3309941) (lf 5033271307) (lf 5033271307)) (node (lf 57728185999399) (lf 810742501396021276) (lf 57728185999399) (lf 57728185999399)) (node (lf 118761216065672) (lf 1071941933398343700) (lf 118761216065672) (lf 118761216065672)) (node (lf 197919140266084) (lf 82473304375316) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 44531361898509) (lf 13087506460) (lf 44531361898509) (lf 44531361898509)) (node (lf 91277957943850287122169894) (lf 8265006128515753967656) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7718215763) (lf 891802896575283236) (lf 7718215763) (lf 7718215763)) (node (lf 7986798679) (lf 118759604551736) (lf 7986798679) (lf 7986798679))) (node (node (lf 2080563219) (lf 954868679756505152) (lf 2080563219) (lf 2080563219)) (node (lf 11437512781245633052694) (lf 116561923440716) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 1549287205854937112) (lf 1130512371275055172) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 3375385) (lf 9445669805729839185958) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3473749) (lf 1105927) (lf 1105927)) (node (lf 319523) (lf 7084252369413516525592) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 1130484879860072462) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925349) (lf 135249057988616) (lf 1925349) (lf 1925349))) (node (node (lf 42334217805837) (lf 711647910458277904) (lf 42334217805837) (lf 42334217805837)) (node (lf 101716168319113) (lf 123155772080156) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162629) (lf 1130512368188047382) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315693645) (lf 108861718052886) (lf 7315693645) (lf 7315693645))) (node (node (lf 114908697043081) (lf 878296496611885096) (lf 114908697043081) (lf 114908697043081)) (node (lf 26941189365801) (lf 864790096044884012) (lf 26941189365801) (lf 26941189365801)) (node (lf 48933972254741) (lf 1130517866820010022) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153056760913395896) (lf 135253889826896) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 963857191810515078) (lf 13690830915) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 864792845361676440) (lf 1130481580922486792) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1777817) (lf 972886381565771846) (lf 1777817) (lf 1777817)) (node (lf 3195173) (lf 972878681561825336) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 13355835527) (lf 13355835527)) (node (lf 125905424130181) (lf 6420241640352802766872) (lf 125905424130181) (lf 125905424130181)) (node (lf 11953940561512599404548) (lf 936833944174329870) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852597349) (lf 78074720927756) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093893) (lf 954870333050617872) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055131685) (lf 95668115193886) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 1269808) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17248936173) (lf 1153003976569716758) (lf 17248936173) (lf 17248936173))) (node (node (lf 46731190509587) (lf 878307491996762156) (lf 46731190509587) (lf 46731190509587)) (node (lf 16308936883) (lf 963869287981432878) (lf 16308936883) (lf 16308936883)) (node (lf 9003002017000365523092) (lf 138001997414448) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3187075) (lf 6789149506826970382372) (lf 3187075) (lf 3187075))) (node (node (lf 10330573028832560971784) (lf 6346364587667236257808) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056381) (lf 1130512367248523272) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 1071971070926241872) (lf 1728667) (lf 1728667)) (lf 3408175))))) (node (node (node (node (node (lf 286725) (lf 3244337) (lf 286725) (lf 286725)) (node (lf 119309428007063) (lf 7822104113566684741648) (lf 119309428007063) (lf 119309428007063)) (node (lf 1466539) (lf 1062934733338279944) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 118757658525784) (lf 15101305037) (lf 15101305037))) (node (node (lf 13745036271623) (lf 3473761) (lf 13745036271623) (lf 13745036271623)) (node (lf 8412526040113757855906) (lf 7527055291976643887128) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 13758931077) (lf 137998239596558) (lf 13758931077) (lf 13758931077)) (node (lf 7315693605) (lf 114358605185036) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046280383705464964) (lf 10939924496) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 7822284265248361283614) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005703) (lf 13153894427) (lf 6376005703) (lf 6376005703)) (node (lf 17181819116) (lf 114360215797796) (lf 17181819116) (lf 17181819116))) (node (node (lf 10182981044251920580612) (lf 11544059948) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 99517816152213) (lf 8265006131814288850990) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254295) (lf 10402725936) (lf 65426915254295) (lf 65426915254295)) (node (lf 3293443) (lf 828752495148138532) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3522881) (lf 1335435) (lf 1335435)) (node (lf 1286299) (lf 6420223621556246741008) (lf 1286299) (lf 1286299)) (node (lf 12953559197) (lf 738675560435449868) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 1071986464089030764) (lf 1843297) (lf 1843297))) (node (node (lf 92918464454789) (lf 3178861) (lf 92918464454789) (lf 92918464454789)) (node (lf 1035920284480454790) (lf 6198817663272125448220) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564335815) (lf 1130504671472320532) (lf 14564335815) (lf 14564335815)) (node (lf 7449927751) (lf 135249460641806) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911371) (lf 878296495806578716) (lf 96217938911371) (lf 96217938911371)) (node (lf 1062944631225090188) (lf 7527055300772736909352) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206733) (lf 16846274670) (lf 15101206733) (lf 15101206733)) (node (lf 1675403390463279188) (lf 13153894448) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 117110136283269) (lf 116560312827971) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825623079) (lf 14362771542) (lf 3825623079) (lf 3825623079)) (node (lf 8191327264458147414166) (lf 1130522266074546232) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3178765) (lf 828753594659766310) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 1302559) (lf 864790094165835792) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 137998105378828) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 81372987424776) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 13624270987) (lf 3375485) (lf 13624270987) (lf 13624270987)) (node (lf 31338833158153) (lf 95667980976156) (lf 31338833158153) (lf 31338833158153)) (node (lf 876619) (lf 10403102742) (lf 876619) (lf 876619)) (node (lf 197919140249640) (lf 114359142055956) (lf 197919140249640) (lf 197919140249640))) (node (node (lf 44531361882121) (lf 98966986539038) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384971431) (lf 7896161319033439420456) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916691) (lf 1071946881670430756) (lf 14295916691) (lf 14295916691)) (node (lf 16577896665) (lf 114362363281476) (lf 16577896665) (lf 16577896665))) (node (node (lf 118207768879251) (lf 1008913531800387648) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825541145) (lf 123159664394326) (lf 3825541145) (lf 3825541145)) (node (lf 14564384981) (lf 107762542248004) (lf 14564384981) (lf 14564384981)) (node (lf 3440925) (lf 101162049536048) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543626759) (lf 3473751) (lf 1543626759) (lf 1543626759)) (node (lf 1400995) (lf 6346391613663047041048) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 16845488142) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 747672308155727880) (lf 1990887) (lf 1990887))) (node (node (lf 112709673787531) (lf 878296495001272336) (lf 112709673787531) (lf 112709673787531)) (node (lf 101166412513416) (lf 92369580261406) (lf 101166412513416) (lf 101166412513416)) (node (lf 12248998395249496195084) (lf 137998776467478) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 130307900154029) (lf 135249997512726) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114358941221000) (lf 918841537642201128) (lf 114358941221000) (lf 114358941221000)) (node (lf 35737416622097) (lf 7896071249239915102252) (lf 35737416622097) (lf 35737416622097)) (node (lf 12544308436063486623764) (lf 1062940781927301158) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056427) (lf 135254426697816) (lf 2056427) (lf 2056427))) (node (node (lf 31337759301641) (lf 14227767363) (lf 31337759301641) (lf 31337759301641)) (node (lf 516147) (lf 16845438984) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 1130533262130511942) (lf 1827037) (lf 1827037)) (node (lf 3162407) (lf 9445669823322025230406) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548871) (lf 3408183) (lf 548871) (lf 548871)) (node (lf 119309428007049) (lf 810733704497561616) (lf 119309428007049) (lf 119309428007049)) (node (lf 2056363) (lf 1098963530357309448) (lf 2056363) (lf 2056363)) (node (lf 14832738461) (lf 1130534362850115672) (lf 14832738461) (lf 14832738461))) (node (node (lf 79790579942186610048679940) (lf 3162467) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 864790094702706712) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 1130534357884059662) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 828739301008605196) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 98966986489880) (lf 1171471) (lf 1171471)) (node (lf 90671650296583557193433100) (lf 7896125284738862252062) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7449698375) (lf 13288824902) (lf 7449698375) (lf 7449698375)) (node (lf 7986913395) (lf 135250937036836) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516339626131) (lf 918841538044854318) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 112161863598126) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 130852286480432) (lf 65426780905495) (lf 65426780905495)) (node (lf 3416479) (lf 90166933192740) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1286173) (lf 7895963147455695224848) (lf 1286173) (lf 1286173)) (node (lf 864795044384964764) (lf 137998104920076) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1585320401457315920) (lf 1130537662861443182) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11342520453) (lf 3342701) (lf 11342520453) (lf 11342520453)) (node (lf 31338833174565) (lf 7822131141761518780444) (lf 31338833174565) (lf 31338833174565)) (node (lf 14027366537) (lf 1130512368053829652) (lf 14027366537) (lf 14027366537)) (node (lf 16577847527) (lf 828740400520232974) (lf 16577847527) (lf 16577847527))) (node (node (lf 783705509597364358) (lf 918841536836894748) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1433647) (lf 864790095776448552) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 16846340214) (lf 14027432081) (lf 14027432081)) (node (lf 16443547861) (lf 852016) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230218758660702340) (lf 123157382692931) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7986421783) (lf 112163071557696) (lf 7986421783) (lf 7986421783)) (node (lf 9076798001593970114710) (lf 1071957876786708536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 91266444820518) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000375941) (lf 3457359) (lf 10000375941) (lf 10000375941)) (node (lf 105014031999119) (lf 105562780467216) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806208975238779568176) (lf 1130534357749841932) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 843877) (lf 9127198728) (lf 843877) (lf 843877))) (node (node (lf 24740957888523) (lf 3473789) (lf 24740957888523) (lf 24740957888523)) (node (lf 57728186064937) (lf 7896071240443822080028) (lf 57728186064937) (lf 57728186064937)) (node (lf 15772246155) (lf 1130494776001740822) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 135249863294996) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035389073414974177288) (lf 954849988058832926) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 131404458745999) (lf 117659019165736) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 137999849750566) (lf 1744981) (lf 1744981)) (node (lf 16577667257) (lf 135253084520516) (lf 16577667257) (lf 16577667257))) (node (node (lf 118208171532435) (lf 13087801408) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526453) (lf 2056219) (lf 12953526453) (lf 12953526453)) (node (lf 14564384921) (lf 1071964473856475204) (lf 14564384921) (lf 14564384921)) (node (lf 3359007) (lf 114356189265968) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3293529) (lf 4765048839) (lf 4765048839)) (node (lf 10773348921001831055364) (lf 6346436649659320827928) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630403) (lf 85221681004558) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 74773770403848) (lf 1925315) (lf 1925315))) (node (node (lf 86321394720901) (lf 107214464483344) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745468587) (lf 7527046288075924013086) (lf 11745468587) (lf 11745468587)) (node (lf 130306155323589) (lf 1098963531296833558) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 7969741119849947774998) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 11275624488) (lf 12013707411) (lf 12013707411)) (node (lf 35737416572945) (lf 7896125292435443646508) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704738771093) (lf 1098969578946330662) (lf 134704738771093) (lf 134704738771093)) (node (lf 208915800096828) (lf 134156257230956) (lf 208915800096828) (lf 208915800096828))) (node (node (lf 48929945329673) (lf 14362894422) (lf 48929945329673) (lf 48929945329673)) (node (lf 417819) (lf 85221278351368) (lf 417819) (lf 417819)) (node (lf 1810587) (lf 1130537660177088582) (lf 1810587) (lf 1810587)) (node (lf 3457321) (lf 1153035862406922320) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204357) (lf 3473723) (lf 1204357) (lf 1204357)) (node (lf 7969822186296669536392) (lf 6346391609265000529936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362575917) (lf 1153059502443986952) (lf 4362575917) (lf 4362575917)) (node (lf 794719) (lf 129752774836328) (lf 794719) (lf 794719))) (node (node (lf 9740061028098951421956) (lf 3178857) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 88859811084653856798556166) (lf 8265006119719660945432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839052807) (lf 698140415546802196) (lf 5839052807) (lf 5839052807)) (node (lf 16443547813) (lf 6124985643284297842702) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080497675) (lf 1008913529116033048) (lf 2080497675) (lf 2080497675)) (node (lf 90673421238057828838834188) (lf 123155906297886) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322848423588385046542) (lf 14496235547) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16443662547) (lf 107763280150566) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516339658901) (lf 11677491246) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702859460773) (lf 117659421818926) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804250415303) (lf 135250333057072) (lf 135804250415303) (lf 135804250415303)) (node (lf 3547567) (lf 1153011673150652452) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 2483101701) (lf 2483101701)) (node (lf 1279055281468424204) (lf 810742500590714896) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4362592287) (lf 1130511268005314572) (lf 4362592287) (lf 4362592287)) (node (lf 123710025179345) (lf 76974940848136) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11342651529) (lf 3178869) (lf 11342651529) (lf 11342651529)) (node (lf 26940786663433) (lf 7527028272577902870556) (lf 26940786663433) (lf 26940786663433)) (node (lf 972891882010476680) (lf 85222084116500) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16577781927) (lf 7969930266636251168782) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 1008913529384468508) (lf 1187857) (lf 1187857)) (node (lf 61026184060943) (lf 12080971816) (lf 61026184060943) (lf 61026184060943)) (node (lf 15101206673) (lf 747687708499165220) (lf 15101206673) (lf 15101206673)) (node (lf 1103514964915290292) (lf 16509747248) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 2080579607) (lf 1474627) (lf 2080579607) (lf 2080579607)) (node (lf 11437260579666500304918) (lf 8265105220901695832128) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 53332287348761) (lf 1130538758749208632) (lf 53332287348761) (lf 53332287348761)) (node (lf 3522833) (lf 8781478932684030279718) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (node (lf 999903581552459918) (lf 123154966773776) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11806492703664705568816) (lf 1130538755796418572) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 942187) (lf 118756383326216) (lf 942187) (lf 942187))) (node (node (lf 42333143965709) (lf 734170311808974864) (lf 42333143965709) (lf 42333143965709)) (node (lf 101716168335525) (lf 7896161312436369653788) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710789) (lf 882790749182656534) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 90170020102166) (lf 1941613) (lf 1941613))) (node (node (lf 79724190736521) (lf 10603749406) (lf 79724190736521) (lf 79724190736521)) (node (lf 1071961176664260750) (lf 7895990184446622285868) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 46734814781461) (lf 891803996086911014) (lf 46734814781461) (lf 46734814781461)) (node (lf 17248755897) (lf 140750776959046) (lf 17248755897) (lf 17248755897))) (node (node (lf 963857191877664914) (lf 1008918477656555596) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12953526441) (lf 698134917183275016) (lf 12953526441) (lf 12953526441)) (node (lf 14564368537) (lf 1153059506470518852) (lf 14564368537) (lf 14564368537)) (node (lf 3490079) (lf 7969930289725995352120) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 13355786375) (lf 13355786375)) (node (lf 125905692598437) (lf 7895963151853741735960) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412128261) (lf 1130511268139532302) (lf 46734412128261) (lf 46734412128261)) (node (lf 8929278100447367282850) (lf 9445669789237164769288) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479126669) (lf 918813493921603600) (lf 112710479126669) (lf 112710479126669)) (node (lf 15772016811) (lf 7084333437505344225310) (lf 15772016811) (lf 15772016811)) (node (lf 130306960629901) (lf 11141341222) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943791) (lf 7674728322658879438870) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 98967590559788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 117659287601196) (lf 1466419) (lf 1466419)) (node (lf 8117540287063797563540) (lf 107762541953072) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2105569) (lf 135256305746036) (lf 2105569) (lf 2105569))) (node (node (lf 10330573011789929414664) (lf 5756068777307456864272) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548467) (lf 882790748243132424) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 1130522267685158992) (lf 1826971) (lf 1826971)) (lf 3506477)))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 237595) (lf 7526983229984559317008) (lf 237595) (lf 237595)) (node (lf 499757) (lf 1130484879725854732) (lf 499757) (lf 499757)) (node (lf 778271) (lf 138005084799080) (lf 778271) (lf 778271))) (node (node (lf 92919001325703) (lf 3309929) (lf 92919001325703) (lf 92919001325703)) (node (lf 127005338427527) (lf 7896161310237346398232) (lf 127005338427527) (lf 127005338427527)) (node (lf 1035945575395639430) (lf 747682760227078164) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 9529851918) (lf 7449944167) (lf 7449944167))) (node (node (lf 96216999387275) (lf 734173611149213724) (lf 96216999387275) (lf 96216999387275)) (node (lf 130304812884133) (lf 7527046293573482151976) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436448785) (lf 2056296) (lf 5436448785) (lf 5436448785)) (node (lf 9224480056519836713138) (lf 130853024677926) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136316053) (lf 107215270084672) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759956) (lf 12886376512) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068487) (lf 891813891691561016) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227913) (lf 972867686445547556) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3375437) (lf 4630618117) (lf 4630618117)) (node (lf 990878240020267148) (lf 7084333429808762830864) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575599) (lf 1130517865075179532) (lf 12953575599) (lf 12953575599)) (node (lf 141302345474265) (lf 639585917098639368) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 80396297311661228071944203) (lf 3252619) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 57727112241161) (lf 7527046286976412385308) (lf 57727112241161) (lf 57727112241161)) (node (lf 118761216049288) (lf 1130534358286712852) (lf 118761216049288) (lf 118761216049288)) (node (lf 1621353597059760168) (lf 90169885884436) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 26939175854089) (lf 878294296917508126) (lf 26939175854089) (lf 26939175854089)) (node (lf 91277957880799342247591950) (lf 105564391079976) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 7718232147) (lf 1130512369127571492) (lf 7718232147) (lf 7718232147)) (node (lf 16577880279) (lf 12348883000) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838659603) (lf 954870336271843392) (lf 5838659603) (lf 5838659603)) (node (lf 11437512784544570589206) (lf 117661435084876) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1549291054346977304) (lf 936856485035114564) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3408153) (lf 972868785957175334) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1006706695) (lf 3539285) (lf 1006706695) (lf 1006706695)) (node (lf 352291) (lf 7526974227183351070744) (lf 352291) (lf 352291)) (node (lf 140750441922748) (lf 675618011243266062) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990885) (lf 140746616209416) (lf 1990885) (lf 1990885))) (node (node (lf 80999653353768227677749252) (lf 756694357259911184) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 828755251310133384) (lf 6346436652957855711262) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535388872717) (lf 936833944711200790) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 114359276273686) (lf 7315497005) (lf 7315497005))) (node (node (lf 79724123619464) (lf 783718705078321192) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737416622125) (lf 918833291573428268) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327403610133) (lf 972868789379727398) (lf 64327403610133) (lf 64327403610133)) (node (lf 135256306548920) (lf 140751448047696) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1253401) (lf 13691805772) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 698139315229851656) (lf 516157) (lf 516157)) (node (lf 778323) (lf 1130522267014070342) (lf 778323) (lf 778323)) (node (lf 3227941) (lf 7969885260326791331908) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 99517413499013) (lf 7527046284777389129752) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565910645915652) (lf 1130517865209397262) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 7969633027961332547596) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835717) (lf 963877532305375248) (lf 112711552835717) (lf 112711552835717)) (node (lf 59926672416811) (lf 864790095105359902) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132620) (lf 2056240) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960209) (lf 91270471270436) (lf 16040960209) (lf 16040960209))) (node (node (lf 15944596496389) (lf 918828892922937388) (lf 15944596496389) (lf 15944596496389)) (node (lf 16308920467) (lf 1008905284255219758) (lf 16308920467) (lf 16308920467)) (node (lf 9003002018649834291348) (lf 114359611818032) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195139) (lf 7305658340891777351716) (lf 3195139) (lf 3195139))) (node (node (lf 84122774184073) (lf 6420151563962208682000) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564851) (lf 1130517864806744072) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 1130534362313244752) (lf 2056395) (lf 2056395)) (lf 3457327))))) (node (node (node (node (node (lf 90119) (lf 3309873) (lf 90119) (lf 90119)) (node (lf 101715094446217) (lf 83572547584016) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466523) (lf 1130533257969762312) (lf 1466523) (lf 1466523)) (node (lf 15101304989) (lf 138003205652568) (lf 15101304989) (lf 15101304989))) (node (node (lf 22541129293831) (lf 3490145) (lf 22541129293831) (lf 22541129293831)) (node (lf 8412490009117514285188) (lf 7822203197156533583896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15369674949) (lf 1062934733740933134) (lf 15369674949) (lf 15369674949)) (node (lf 7852564549) (lf 118756651761676) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980976582794) (lf 9664225296) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 59926672416805) (lf 7896071241543333707806) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449747527) (lf 13154607172) (lf 7449747527) (lf 7449747527)) (node (lf 15973843152) (lf 118758262374436) (lf 15973843152) (lf 15973843152))) (node (node (lf 86321931657363) (lf 11543273516) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702322573477) (lf 105564793733166) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426781003847) (lf 16845176880) (lf 65426781003847) (lf 65426781003847)) (node (lf 3318163) (lf 882795691481890852) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 1302683) (lf 7084306408210998558736) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 747682759690207244) (lf 12685058221) (lf 12685058221)) (node (lf 53332690018385) (lf 1130534364192292972) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9731907717) (lf 3195245) (lf 9731907717) (lf 9731907717)) (node (lf 1035923583015338118) (lf 6420178592157042720796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027382921) (lf 882790749048438804) (lf 14027382921) (lf 14027382921)) (node (lf 7449927719) (lf 140747018862606) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911367) (lf 878297595318222876) (lf 96217938911367) (lf 96217938911367)) (node (lf 1062952877763674252) (lf 7895990182247599030312) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1712333) (lf 16846323828) (lf 1712333) (lf 1712333)) (node (lf 16443662549) (lf 13288128560) (lf 16443662549) (lf 16443662549))) (node (node (lf 6641530511650192507012) (lf 117659825102934) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825623063) (lf 15033860192) (lf 3825623063) (lf 3825623063)) (node (lf 9076798002144061571222) (lf 138001058168888) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195149) (lf 891803990382477350) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3539277) (lf 10000343173) (lf 10000343173)) (node (lf 10551960965571011592206) (lf 12080775184) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 70922862583865) (lf 1062934733606715404) (lf 70922862583865) (lf 70922862583865)) (node (lf 1153045214564942032) (lf 7969669054559328321544) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 57728185999397) (lf 963869286773473308) (lf 57728185999397) (lf 57728185999397)) (node (lf 614411) (lf 16845553686) (lf 614411) (lf 614411)) (node (lf 7449976939) (lf 118757188632596) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398541) (lf 98966650249246) (lf 44533509398541) (lf 44533509398541)) (node (lf 131403384971407) (lf 8265096200508301541416) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 1098968479434702884) (lf 16309215443) (lf 16309215443)) (node (lf 16577896633) (lf 118760409858116) (lf 16577896633) (lf 16577896633))) (node (node (lf 87421443301511) (lf 12885426211) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953443865) (lf 137997836312584) (lf 35737953443865) (lf 35737953443865)) (node (lf 119311441764505) (lf 138001863475268) (lf 119311441764505) (lf 119311441764505)) (node (lf 3473693) (lf 972885277557686320) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3211609) (lf 2617368583) (lf 2617368583)) (node (lf 1466531) (lf 7084261376612771282968) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 738675560569667598) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 7969741112153366380552) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049483) (lf 783715955024183312) (lf 95118293049483) (lf 95118293049483)) (node (lf 101166412497032) (lf 6420241643651337650206) (lf 101166412497032) (lf 101166412497032)) (node (lf 12249124497688531386380) (lf 1130533258909286422) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906676941) (lf 140747555733526) (lf 15906676941) (lf 15906676941))) (node (node (lf 1543675923) (lf 954870334661230632) (lf 1543675923) (lf 1543675923)) (node (lf 35737416605737) (lf 8265006130714777223212) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704470319301) (lf 1130533259983028262) (lf 134704470319301) (lf 134704470319301)) (node (lf 8658002029) (lf 140751984918616) (lf 8658002029) (lf 8658002029))) (node (node (lf 48929945346057) (lf 14228676692) (lf 48929945346057) (lf 48929945346057)) (node (lf 516139) (lf 738675560167014408) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 1071965573368102982) (lf 1810643) (lf 1810643)) (node (lf 3211559) (lf 9445705852119044259910) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 828746454143238280) (lf 7084252365015470014480) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056347) (lf 1130537656016338952) (lf 2056347) (lf 2056347)) (node (lf 1008927826794610844) (lf 1130537661385048152) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 9740061023700435124228) (lf 3195235) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154452519) (lf 12080840728) (lf 3154452519) (lf 3154452519)) (node (lf 8412670172895966150788) (lf 1098963530759962638) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 972854491231944716) (lf 15906676933) (lf 15906676933))) (node (node (lf 25840603766799) (lf 878307490654584856) (lf 25840603766799) (lf 25840603766799)) (node (lf 90673421238059478307651620) (lf 112160789856286) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449862215) (lf 16845946950) (lf 7449862215) (lf 7449862215)) (node (lf 7852679251) (lf 140748495257636) (lf 7852679251) (lf 7852679251))) (node (node (lf 117108525670547) (lf 1008901984982138926) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702591025317) (lf 7896161322331974303790) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 138004682096688) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3449251) (lf 1071946878650023972) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 10478020865789331144716) (lf 8264898028930557345808) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564735) (lf 828747552983023628) (lf 1564735) (lf 1564735)) (node (lf 1585337444088922200) (lf 1108016360619688046) (lf 1585337444088922200) (lf 1585337444088922200))) (node (node (lf 92919001391241) (lf 3162479) (lf 92919001391241) (lf 92919001391241)) (node (lf 22542605918217) (lf 7895918118056491204636) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564237449) (lf 936833944576983060) (lf 14564237449) (lf 14564237449)) (node (lf 16040911047) (lf 972855590743572494) (lf 16040911047) (lf 16040911047))) (node (node (lf 783713206245908618) (lf 954870333855924252) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 26941189349415) (lf 918833291304992808) (lf 26941189349415) (lf 26941189349415)) (node (lf 1843409) (lf 17180917787) (lf 1843409) (lf 1843409)) (node (lf 16443547829) (lf 15838576688) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957683957892) (lf 123158390014048) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3422871575) (lf 7896161332227578953792) (lf 3422871575) (lf 3422871575)) (node (lf 1777753) (lf 1130534360702631992) (lf 1777753) (lf 1777753)) (node (lf 3408145) (lf 7674674288259443916838) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074117765) (lf 3539279) (lf 11074117765) (lf 11074117765)) (node (lf 855771350710796430) (lf 112159850332176) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 96718788228421268288241712) (lf 1098963530625744908) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 876647) (lf 101164197019656) (lf 876647) (lf 876647))) (node (node (lf 42333143932939) (lf 3506557) (lf 42333143932939) (lf 42333143932939)) (node (lf 57727649128457) (lf 105563585773596) (lf 57727649128457) (lf 57727649128457)) (node (lf 1053954476615417994) (lf 85222217875478) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943819) (lf 140747421515796) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605750796) (lf 1008895937332641822) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 855780147877691534) (lf 123156577386536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972369477) (lf 1130504672680280102) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248985305) (lf 140750642741316) (lf 17248985305) (lf 17248985305))) (node (node (lf 118208171532423) (lf 954875276826345539) (lf 118208171532423) (lf 118208171532423)) (node (lf 101716973658265) (lf 137999849668635) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101272277) (lf 1130534361507938372) (lf 15101272277) (lf 15101272277)) (node (lf 3408159) (lf 1153035862406725680) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9597689991) (lf 3342681) (lf 9597689991) (lf 9597689991)) (node (lf 10773348923200854310916) (lf 810740302104297496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663171) (lf 137998239137806) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 1152996279987863560) (lf 1925283) (lf 1925283))) (node (node (lf 95117487743109) (lf 864770297789153296) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611234443) (lf 7822194193255813709854) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 1130537656955863062) (lf 114912724033677) (lf 114912724033677)) (node (lf 1067481769849749676) (lf 9445480645749396258838) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013723795) (lf 13087604776) (lf 12013723795) (lf 12013723795)) (node (lf 11215841098488869093392) (lf 112161729380396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134705007206597) (lf 1130537658029604902) (lf 134705007206597) (lf 134705007206597)) (node (lf 208914994790460) (lf 135255768875116) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 48932092846101) (lf 15033720928) (lf 48932092846101) (lf 48932092846101)) (node (lf 352283) (lf 137997836484616) (lf 352283) (lf 352283)) (node (lf 1827027) (lf 1130538759688732742) (lf 1827027) (lf 1827027)) (lf 3375405)))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1335429) (lf 1335429)) (node (lf 972878684850667656) (lf 6420178585559972954128) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362575901) (lf 698136016963354636) (lf 4362575901) (lf 4362575901)) (node (lf 6510338079) (lf 138004547862632) (lf 6510338079) (lf 6510338079))) (node (node (lf 84122371432583) (lf 3211625) (lf 84122371432583) (lf 84122371432583)) (node (lf 96218610196615) (lf 105563317338136) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027736550504384708614) (lf 1130485979774369812) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369543845) (lf 7969669057857863204878) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154370575) (lf 10200834072) (lf 3154370575) (lf 3154370575)) (node (lf 90673421238059478307602444) (lf 6420241649148895789096) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920488879407054862) (lf 14496784472) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16443662515) (lf 114360350015526) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525703317) (lf 13087653934) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322458773) (lf 123156980039726) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 138005219033136) (lf 119311441649815) (lf 119311441649815)) (node (lf 3383707) (lf 828752498369429540) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 4630585349) (lf 4630585349)) (node (lf 103914386137229) (lf 7084324422609508073488) (lf 103914386137229) (lf 103914386137229)) (node (lf 516143) (lf 891797947766325260) (lf 516143) (lf 516143)) (node (lf 141302345490649) (lf 7969624018563054534664) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 6198790635083801870468) (lf 3195253) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128487) (lf 7895963154052764991516) (lf 57727649128487) (lf 57727649128487)) (node (lf 114362498449544) (lf 137998642249748) (lf 114362498449544) (lf 114362498449544)) (node (lf 15503777959) (lf 9445669792535699652622) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 10940022812) (lf 9346855575561) (lf 9346855575561)) (node (lf 61026049777679) (lf 7527136365566029725736) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 90170355744804) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 17180917808) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 1597620) (lf 47830836387863) (lf 47830836387863)) (node (lf 11437512784544570687526) (lf 117660629778496) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 53332287332377) (lf 1153059505665212472) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195157) (lf 9445624769733565399078) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 8191210140077751713934) (lf 6198808653873847435288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115624304824) (lf 1153059502712422412) (lf 106115624304824) (lf 106115624304824)) (node (lf 106994141370981130044981282) (lf 9127657480) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42334217707533) (lf 878285499884830736) (lf 42334217707533) (lf 42334217707533)) (node (lf 92919941079177) (lf 116558702215196) (lf 92919941079177) (lf 92919941079177)) (node (lf 42336231399437) (lf 1130511268676403222) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 10066722838) (lf 7315742797) (lf 7315742797))) (node (node (lf 114908697059469) (lf 13087522846) (lf 114908697059469) (lf 114908697059469)) (node (lf 1071961176664227982) (lf 8264925065921484406828) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 1130512369261789222) (lf 64327135158293) (lf 64327135158293)) (node (lf 140753999134936) (lf 118761215164496) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 963853893275631750) (lf 1008918473160097859) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953526425) (lf 1130480481410842632) (lf 12953526425) (lf 12953526425)) (node (lf 1843417) (lf 936857584546742342) (lf 1843417) (lf 1843417)) (node (lf 3522847) (lf 936849884542795832) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134610055) (lf 3473755) (lf 10134610055) (lf 10134610055)) (node (lf 99517145063557) (lf 8264898033328603856920) (lf 99517145063557) (lf 99517145063557)) (node (lf 11953940565911115702338) (lf 891797947900542990) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1876069) (lf 972852293282758664) (lf 1876069) (lf 1876069))) (node (node (lf 112711552868493) (lf 918841536031588368) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633859947400709554314) (lf 7822203200455068467230) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132676) (lf 16845684774) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040911023) (lf 936831192845123606) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 98967589773356) (lf 1220629) (lf 1220629)) (node (lf 942131) (lf 123156845821996) (lf 942131) (lf 942131)) (node (lf 9003002018649834406036) (lf 138001863180336) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105537) (lf 140753863966836) (lf 2105537) (lf 2105537))) (node (node (lf 10330573028832560988180) (lf 5829855753602429288464) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1548459) (lf 1130511267736879112) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 114359612014672) (lf 1728715) (lf 1728715)) (lf 3522861)))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1335431) (lf 1335431)) (node (lf 253979) (lf 7822131135164449013776) (lf 253979) (lf 253979)) (node (lf 499741) (lf 698140415009931276) (lf 499741) (lf 499741)) (node (lf 15101321431) (lf 135250333057128) (lf 15101321431) (lf 15101321431))) (node (node (lf 10268778631) (lf 3342697) (lf 10268778631) (lf 10268778631)) (node (lf 783718705347707014) (lf 116558433779736) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027382981) (lf 1130494775867523092) (lf 14027382981) (lf 14027382981)) (node (lf 7986815079) (lf 114358739402766) (lf 7986815079) (lf 7986815079))) (node (node (lf 87420906365063) (lf 756694358065217564) (lf 87420906365063) (lf 87420906365063)) (node (lf 130303739076749) (lf 8264916056523206393896) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223377) (lf 15838961772) (lf 6510223377) (lf 6510223377)) (node (lf 2007157) (lf 135251071254566) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626117) (lf 112162266964044) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002839869819446395028) (lf 13691682892) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976533143) (lf 1130512370469748792) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293449) (lf 1071946878650482724) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 2483200005) (lf 2483200005)) (node (lf 990895282651873428) (lf 7527055287578597376016) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575583) (lf 972862741059141644) (lf 12953575583) (lf 12953575583)) (node (lf 141302345474257) (lf 7969633025762309292040) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 31339370061861) (lf 94568469331996) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663051) (lf 1130537656821645332) (lf 1663051) (lf 1663051)) (node (lf 1621353597059760168) (lf 9932505108) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 44531361898505) (lf 774708756708950046) (lf 44531361898505) (lf 44531361898505)) (node (lf 91277957943850287122169870) (lf 7822338313941447966760) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438002440724053245970) (lf 972867689868099620) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781975) (lf 129754720993336) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838725143) (lf 963877535526600768) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 123158993305676) (lf 1515577) (lf 1515577)) (node (lf 1549291054346960920) (lf 1130517868833275972) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3424537) (lf 1153012772662738982) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543577607) (lf 3359063) (lf 1543577607) (lf 1543577607)) (node (lf 417827) (lf 7822122132363240767512) (lf 417827) (lf 417827)) (node (lf 140750441922744) (lf 698140415144149006) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876163) (lf 738665108900970504) (lf 1876163) (lf 1876163))) (node (node (lf 81000834017446539126980612) (lf 878294295977984016) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101166412513444) (lf 7084306415907579953182) (lf 101166412513444) (lf 101166412513444)) (node (lf 59928820162573) (lf 1130517865746268182) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429720636300764741676) (lf 118757322850326) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 936828446616682632) (lf 878297596123529256) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 26941189365777) (lf 954862088592457772) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135043605) (lf 1130522264866586662) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753998905528) (lf 14496366680) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 13745439023113) (lf 1008922871206674499) (lf 13745439023113) (lf 13745439023113)) (node (lf 499763) (lf 1130484879457419272) (lf 499763) (lf 499763)) (node (lf 778315) (lf 108862053875782) (lf 778315) (lf 778315)) (node (lf 3260709) (lf 9445669822222513602628) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355901063) (lf 3375457) (lf 13355901063) (lf 13355901063)) (node (lf 125906229502117) (lf 7895981166252251250712) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 972862741193359374) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 7674521151578461880332) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552966797) (lf 1008895936393117712) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926403964965) (lf 918833290633904158) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854107422429315212) (lf 12348489755) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248936145) (lf 11006246948) (lf 17248936145) (lf 17248936145))) (node (node (lf 46731190542357) (lf 918841537910636588) (lf 46731190542357) (lf 46731190542357)) (node (lf 1089970077883973778) (lf 12081020974) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1761367) (lf 138002668585008) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 7969741127546529169444) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462613) (lf 810731505474273296) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564843) (lf 1130522262853320712) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 1130537660848177232) (lf 1663131) (lf 1663131)) (lf 3506479))))) (node (node (node (node (node (lf 155655) (lf 3326257) (lf 155655) (lf 155655)) (node (lf 119307280490633) (lf 6198808649475800924176) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056371) (lf 1071941932593037320) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 1130533263338471512) (lf 14832804045) (lf 14832804045))) (node (node (lf 22541666164743) (lf 3514795) (lf 22541666164743) (lf 22541666164743)) (node (lf 8412526037914533249156) (lf 7895990173451506008088) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14295801989) (lf 1130533258372415502) (lf 14295801989) (lf 14295801989)) (node (lf 7852564517) (lf 135249326424076) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046286980775231620) (lf 13087408144) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 59926672416781) (lf 8265006123018195828766) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436399631) (lf 16845930564) (lf 5436399631) (lf 5436399631)) (node (lf 17181819088) (lf 11006705700) (lf 17181819088) (lf 17181819088))) (node (node (lf 99516071190675) (lf 13087637548) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916265447589) (lf 7822338317239982850094) (lf 103916265447589) (lf 103916265447589)) (node (lf 47834326425623) (lf 129752774836272) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326211) (lf 891802890870849572) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 1269907) (lf 7527028265980833103888) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 1130494775330652172) (lf 12685058205) (lf 12685058205)) (node (lf 70925010280529) (lf 1130537662727225452) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 92919001325701) (lf 3244397) (lf 92919001325701) (lf 92919001325701)) (node (lf 1384489) (lf 810734804814512156) (lf 1384489) (lf 1384489)) (node (lf 14564253833) (lf 1130511268542185492) (lf 14564253833) (lf 14564253833)) (node (lf 7986798663) (lf 747675606690611214) (lf 7986798663) (lf 7986798663))) (node (node (lf 6420178585566483398790) (lf 98966986522652) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8707709974640019669132) (lf 8264925063722461151272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432081) (lf 16509747227) (lf 14027432081) (lf 14027432081)) (node (lf 16443662517) (lf 13959299120) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822122132367603810436) (lf 123157382692899) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825524759) (lf 7822338327135587500096) (lf 3825524759) (lf 3825524759)) (node (lf 9076770979996205891734) (lf 1062950674377408539) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3244301) (lf 936839987327270950) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3359055) (lf 11074084997) (lf 11074084997)) (node (lf 10551960982613777399830) (lf 7527136352371890192400) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 70922862583857) (lf 1130533258238197772) (lf 70922862583857) (lf 70922862583857)) (node (lf 1153045214564909264) (lf 90169080578056) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 57727112224777) (lf 12080873500) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 738675561106538518) (lf 15772262603) (lf 15772262603)) (node (lf 7315742795) (lf 129752305074196) (lf 7315742795) (lf 7315742795))) (node (node (lf 44533509398537) (lf 864777994370547742) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015105872015) (lf 116559507521576) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 1107975678689460260) (lf 14430134419) (lf 14430134419)) (node (lf 17249001689) (lf 129755526299716) (lf 17249001689) (lf 17249001689))) (node (node (lf 118208171548823) (lf 12886237248) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288703145) (lf 137998641618964) (lf 106115288703145) (lf 106115288703145)) (node (lf 1777879) (lf 1062957274601717828) (lf 1777879) (lf 1777879)) (node (lf 3490077) (lf 972886377069330480) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617434119) (lf 3227993) (lf 2617434119) (lf 2617434119)) (node (lf 1351717) (lf 7895918115857467949080) (lf 1351717) (lf 1351717)) (node (lf 680003) (lf 747682759824424974) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 828737101985349640) (lf 1892515) (lf 1892515))) (node (node (lf 112710479093899) (lf 98966986424336) (lf 112710479093899) (lf 112710479093899)) (node (lf 1400875) (lf 810742501530239006) (lf 1400875) (lf 1400875)) (node (lf 12249124496039062568972) (lf 1071941933532561430) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676909) (lf 738672805482364950) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422724115) (lf 963877533915988008) (lf 3422724115) (lf 3422724115)) (node (lf 26941055115281) (lf 105564659515436) (lf 26941055115281) (lf 26941055115281)) (node (lf 134704738771141) (lf 1071947981182058534) (lf 134704738771141) (lf 134704738771141)) (node (lf 208915800162412) (lf 16509747304) (lf 208915800162412) (lf 208915800162412))) (node (node (lf 48932092846103) (lf 1008923977362178134) (lf 48932092846103) (lf 48932092846103)) (node (lf 516123) (lf 747682759421771784) (lf 516123) (lf 516123)) (node (lf 1810635) (lf 1130534361642156102) (lf 1810635) (lf 1810635)) (node (lf 3309863) (lf 1153030364848783430) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1106053) (lf 1106053)) (node (lf 972861642219094152) (lf 85771570872336) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227824150015983770) (lf 1107970729612066824) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 1130538760896692312) (lf 1826911) (lf 1826911))) (node (node (lf 9740061028098481635332) (lf 3309923) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3154436103) (lf 7822284261949826400280) (lf 3154436103) (lf 3154436103)) (node (lf 1630279) (lf 1107970730014720014) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 7969930265536739541004) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080514063) (lf 918823944382414872) (lf 2080514063) (lf 2080514063)) (node (lf 90673421184014633310388236) (lf 116558836432926) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7449665551) (lf 13959913552) (lf 7449665551) (lf 7449665551)) (node (lf 7852679219) (lf 11140464678) (lf 7852679219) (lf 7852679219))) (node (node (lf 117110136283283) (lf 1008901980485607470) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025301) (lf 116559910174766) (lf 134702591025301) (lf 134702591025301)) (node (lf 103366625961301253300994070) (lf 134150821412912) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3482023) (lf 1098968476816900132) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 1279038238836817932) (lf 92368640737296) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 532543) (lf 1130504670935449612) (lf 532543) (lf 532543)) (node (lf 1585337444088922192) (lf 1130538762373087342) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 10268844169) (lf 3285391) (lf 10268844169) (lf 10268844169)) (node (lf 57727112241189) (lf 86871887822876) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564335753) (lf 1130517865612050452) (lf 14564335753) (lf 14564335753)) (node (lf 16040911015) (lf 78072305287182) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206245908614) (lf 963877533110681628) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 26941189316623) (lf 954862088324022312) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206673) (lf 17181139072) (lf 15101206673) (lf 15101206673)) (node (lf 16443416757) (lf 15972810800) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957885309060) (lf 1474595) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228177943) (lf 8265096213702441074752) (lf 4228177943) (lf 4228177943)) (node (lf 53332287348821) (lf 1098979471933243419) (lf 53332287348821) (lf 53332287348821)) (node (lf 3457297) (lf 828753597881057318) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221601413) (lf 3244369) (lf 13221601413) (lf 13221601413)) (node (lf 999886538786652302) (lf 116557896908816) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806492703664705601592) (lf 1130537656284774412) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942183) (lf 107761266884616) (lf 942183) (lf 942183))) (node (node (lf 24740152582149) (lf 3539325) (lf 24740152582149) (lf 24740152582149)) (node (lf 57728185999369) (lf 7896125283639350624284) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 137998776008726) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 738671705970737172) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605750792) (lf 1008893184392585246) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1071961176664260774) (lf 7084333445201925619756) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972369429) (lf 882796796832153638) (lf 48933972369429) (lf 48933972369429)) (node (lf 17248985273) (lf 118760544075846) (lf 17248985273) (lf 17248985273))) (node (node (lf 711652314142883974) (lf 954875284275494988) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416622761) (lf 138005084799003) (lf 12416622761) (lf 12416622761)) (node (lf 1777877) (lf 1130537660042870852) (lf 1777877) (lf 1777877)) (node (lf 3440927) (lf 118754235842608) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 10134560903) (lf 10134560903)) (node (lf 99517413531813) (lf 7527028270378879615000) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 1130504671069667342) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 7969822176946659196936) (lf 1990851) (lf 1990851))) (node (node (lf 112709673787525) (lf 878307490117713936) (lf 112709673787525) (lf 112709673787525)) (node (lf 15772000427) (lf 7895981169550786134046) (lf 15772000427) (lf 15772000427)) (node (lf 130306155323533) (lf 1130538756467507222) (lf 130306155323533) (lf 130306155323533)) (node (lf 1957999) (lf 972859988790083606) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 783720904101576748) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 7896161321232462676012) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 134704470204565) (lf 1107976778201088038) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105473) (lf 140753327095916) (lf 2105473) (lf 2105473))) (node (node (lf 48932092846089) (lf 15033172035) (lf 48932092846089) (lf 48932092846089)) (node (lf 11584834534455200006170) (lf 828747552714588168) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827019) (lf 1153059506604736582) (lf 1827019) (lf 1827019)) (lf 3391789)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 972878684850651272) (lf 810734804009205776) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 532541) (lf 1130481581190922252) (lf 532541) (lf 532541)) (node (lf 778327) (lf 130852286480488) (lf 778327) (lf 778327))) (node (node (lf 92918464454791) (lf 3228009) (lf 92918464454791) (lf 92918464454791)) (node (lf 127005338443943) (lf 7896125281440327368728) (lf 127005338443943) (lf 127005338443943)) (node (lf 15503909063) (lf 10403086356) (lf 15503909063) (lf 15503909063)) (node (lf 1099008066820014244) (lf 90169483231246) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 81604190059559036492267526) (lf 10201096216) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 95119232770189) (lf 810742502201327656) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 16846094424) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 118758396592166) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516071190661) (lf 105565197197376) (lf 99516071190661) (lf 99516071190661)) (node (lf 6936804533563976614036) (lf 963875885453852736) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415255) (lf 882806692436803640) (lf 135804250415255) (lf 135804250415255)) (node (lf 3178761) (lf 8781478931584518651940) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 1409392645) (lf 1409392645)) (node (lf 121506572181645) (lf 7527046280379342618640) (lf 121506572181645) (lf 121506572181645)) (node (lf 516127) (lf 1130512367516958732) (lf 516127) (lf 516127)) (node (lf 141302345490641) (lf 78074452492296) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1006739467) (lf 3277173) (lf 1006739467) (lf 1006739467)) (node (lf 31338833174537) (lf 92369446043676) (lf 31338833174537) (lf 31338833174537)) (node (lf 118760544960648) (lf 1130533258775068692) (lf 118760544960648) (lf 118760544960648)) (node (lf 1108016365720617126) (lf 9445705821332718682126) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 26939175854093) (lf 10469531676) (lf 26939175854093) (lf 26939175854093)) (node (lf 91276186993368266130636814) (lf 7822284270745919422504) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5839167571) (lf 882795697320525860) (lf 5839167571) (lf 5839167571)) (node (lf 7986896983) (lf 107764488110136) (lf 7986896983) (lf 7986896983))) (node (node (lf 5838675991) (lf 918839882200670272) (lf 5838675991) (lf 5838675991)) (node (lf 11437512784544570687510) (lf 123158187999296) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1549291054346977364) (lf 891820488761327684) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3277077) (lf 936839988938145830) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 303139) (lf 6346382606463792283672) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 698139315632504846) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 134149546344456) (lf 1892581) (lf 1892581))) (node (node (lf 42333143932933) (lf 878287698908119056) (lf 42333143932933) (lf 42333143932933)) (node (lf 101716168335497) (lf 117658213859356) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551710733) (lf 891797948437413910) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742765) (lf 101165136543766) (lf 7315742765) (lf 7315742765))) (node (node (lf 114908697059465) (lf 774711505823563816) (lf 114908697059465) (lf 114908697059465)) (node (lf 8781505959233624260750) (lf 95669054717996) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 936839992360697894) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753999134904) (lf 13959495760) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 963857191877664902) (lf 1008918479804039244) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12416524441) (lf 698136016694919176) (lf 12416524441) (lf 12416524441)) (node (lf 15101272217) (lf 1130517868967493702) (lf 15101272217) (lf 15101272217)) (node (lf 3178789) (lf 9445669815625443835960) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 11208351879) (lf 11208351879)) (node (lf 125906229469349) (lf 92369177608216) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953868503918561476612) (lf 1130512367651176462) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7315726437) (lf 1152996279988322312) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049477) (lf 954842291477438480) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 7895990176750040891422) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 393243) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407344877742) (lf 9445705825730765193238) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 15944596496403) (lf 864785690951942188) (lf 15944596496403) (lf 15944596496403)) (node (lf 12148170899) (lf 918833291707645998) (lf 12148170899) (lf 12148170899)) (node (lf 9002984002601856041108) (lf 108862053597232) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162371) (lf 747687701318516772) (lf 3162371) (lf 3162371))) (node (node (lf 10330573028832560988168) (lf 6198790635077291409424) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1548443) (lf 891797947497889800) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 138002668781648) (lf 2056403) (lf 2056403)) (lf 3359023)))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 1597575) (lf 1597575)) (node (lf 221203) (lf 86871082516496) (lf 221203) (lf 221203)) (node (lf 12953559221) (lf 1130485979237498892) (lf 12953559221) (lf 12953559221)) (node (lf 15101321375) (lf 138005219033192) (lf 15101321375) (lf 15101321375))) (node (node (lf 11342520455) (lf 3457387) (lf 11342520455) (lf 11342520455)) (node (lf 1035923583082487970) (lf 117657945423896) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 14564253893) (lf 85222083657748) (lf 14564253893) (lf 14564253893)) (node (lf 7047274567) (lf 118756785979406) (lf 7047274567) (lf 7047274567))) (node (node (lf 96216999387271) (lf 878294296783290396) (lf 96216999387271) (lf 96216999387271)) (node (lf 846771849111306380) (lf 94569274638376) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750395921) (lf 16846258284) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852679253) (lf 140748629475366) (lf 7852679253) (lf 7852679253))) (node (node (lf 117108525670533) (lf 112162266251331) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857884217955877012) (lf 14228553812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 936849887965347896) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326217) (lf 1153011673151111204) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3440973) (lf 4630683653) (lf 4630683653)) (node (lf 990895282651873420) (lf 7895990169053459496976) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 1130522263121756172) (lf 12819226783) (lf 12819226783)) (node (lf 141302345441489) (lf 639585920856735752) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 13624254603) (lf 3187075) (lf 13624254603) (lf 13624254603)) (node (lf 26940786647049) (lf 810743600907665436) (lf 26940786647049) (lf 26940786647049)) (node (lf 630859) (lf 1130538756333289492) (lf 630859) (lf 630859)) (node (lf 1621353597059760168) (lf 101165002326036) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 44533509398543) (lf 774706001822973982) (lf 44533509398543) (lf 44533509398543)) (node (lf 91277957943850287122137102) (lf 7896125290236420390952) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14430150867) (lf 90170356203556) (lf 14430150867) (lf 14430150867)) (node (lf 135805928259798) (lf 135252279214136) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 5838659591) (lf 1008911880586788928) (lf 5838659591) (lf 5838659591)) (node (lf 4362543145) (lf 117661971955796) (lf 4362543145) (lf 4362543145)) (node (lf 123709622509781) (lf 972885282054144068) (lf 123709622509781) (lf 123709622509781)) (node (lf 3375389) (lf 936849882931986480) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3408215) (lf 2617319431) (lf 2617319431)) (node (lf 1351843) (lf 7895909108658213191704) (lf 1351843) (lf 1351843)) (node (lf 140750441906360) (lf 1130485979371716622) (lf 140750441906360) (lf 140750441906360)) (node (lf 1876131) (lf 7969732104954111623176) (lf 1876131) (lf 1876131))) (node (node (lf 86321394720907) (lf 774708755769425936) (lf 86321394720907) (lf 86321394720907)) (node (lf 92919873962120) (lf 7527028273677414498334) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928551661581) (lf 1130522263792844822) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726093) (lf 10067181590) (lf 15906726093) (lf 15906726093))) (node (node (lf 114358941237388) (lf 98967322124328) (lf 114358941237388) (lf 114358941237388)) (node (lf 35737416622121) (lf 12081004588) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308436063486623812) (lf 91269867831334) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 140753864687800) (lf 130856380121176) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 31337759301653) (lf 1008922877850550356) (lf 31337759301653) (lf 31337759301653)) (node (lf 499755) (lf 1130485978969063432) (lf 499755) (lf 499755)) (node (lf 614427) (lf 138001997692998) (lf 614427) (lf 614427)) (node (lf 3309861) (lf 8781623064364780814404) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13356032135) (lf 3408225) (lf 13356032135) (lf 13356032135)) (node (lf 125906229436549) (lf 94568200896536) (lf 125906229436549) (lf 125906229436549)) (node (lf 14295867589) (lf 1130522263255973902) (lf 14295867589) (lf 14295867589)) (node (lf 7852630117) (lf 9395634188) (lf 7852630117) (lf 7852630117))) (node (node (lf 6346382602072256233604) (lf 1008885487811190800) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403964941) (lf 12080889886) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898083468) (lf 12349300792) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17248919761) (lf 101166076067876) (lf 17248919761) (lf 17248919761))) (node (node (lf 46731190509573) (lf 1008900885470511148) (lf 46731190509573) (lf 46731190509573)) (node (lf 101716973740197) (lf 7822284274044454305838) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426915254343) (lf 118757658394672) (lf 65426915254343) (lf 65426915254343)) (node (lf 3260675) (lf 747687705076613156) (lf 3260675) (lf 3260675))) (node (node (lf 119307280507029) (lf 7084234350616960499728) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564827) (lf 85221278810120) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 1130538760359821392) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178801))))))
set_option maxRecDepth 524288 in
private def p37177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x96415b829321a2023a1d0c27503460e761d083f307391876300861d0c813ce603f905883af1dc45a641d383ae006c0e94eff9e723bfc78382c31e753bfe16382cf1dfd3ce672a8e4d058a391a76bc25f009a0a0275fc4330c2a1df275cceb91d8a3ce40ef8edc9d733b5c75f81e71d713b5e0f681e11dad444e29685d52209444601080e72031443e06a90470db60c4446587f191621fc23fac8250fe9443634f86bea2170ba419e51098d2a0a22883c0bd01fd094e1fb83f10c3e094a152c43f054944163b98646a20720f44638848a203205c44e426984ae00e41848268a1ff05a40d547b58d7e095c18480390f6943f61e990fb8eea117287cc1a1073543de32b86590dee1c1287ac0bd024d43ce05e8102a1e305a405e802aa1d3063487450ef84c21acc15250ed82560bb405e83268c930f4c22e46478c92178c323480d917a2032875c4690d221234304856f1fed43a63048ff6a1cf0c8419482ed020108fe111823ea1cb0f4c22a50e3817a0402870c2290446040286fc5410e35437641988b5918222d286dc0bd025143661c081a4a1af098c176802aa1ab10ec22a48b788c601ac24a48af915e22da869c2610d5e19ca868c12f0f2d433e16b86af00e20a82866c08d0fb31f64865c8c10f31432644b88039176200a863c6bd218b0a4c861c12f1125430645f87fea17f20c445f8796a17b0bac1a64857917a215a38bc6730ec21c5c2ff50bb84ae412c13648c5886211323c5c8c50f1621fc31650b9882a113a85bc46108f142d645f8830a16742cc85a8f1905523c1a85ac2c1056a3bea859cefd1e560abc78750b184ae09a2857c2c913ed1c4e3b08712a15b118433d84788e271c4c2ff50ab8cf61afa854c2eb0182049a853d0a7028a04dc74e50a79cf204fc74150a582d2069a851c4bf09c504260e3862104a9041608280110211428628f814c8efb1df4316509f8c0e11fc27b509d843a10dc0d98246a12b087421c8115049141be2928708a0bf10c484a504788361b6c3b55045882e18443dec62f0efb11443bdc885110e2082128c22504a115b62c882318f1a1f3a0d7c21b0c5a156c11841a98352004c0d7445f84be011c349838d05b20a1a22ec45f07e2117224dc00d0efa1dea23bc6cd0999020e03e8082810b22f43de400b80160004823408388d6167c358849a800f01840a080071e49002633e8268800f050402e8ed5000e050402f805b00b23a6c7878f2f0692419a003c14102863c9c2358141010a020c02f806100b23c3c13086b50946126c7958f290afa127434d8f230012417c23b80071dfa137c2ab8ebd1e5a3cc4028868f072a0a1c822906e8acb15942b685fea1371a6c36044778016000423b50998c0e13ea84bc72f0eb5425620b845090d322fc44947818f0221a42dc509382d20752822c6b508d60504042805b00b23a6c1a4849b1e5e3cac251859f1e66411426f80091e5a3bf416986ff0eb94246234825f00aa00aa847c3850726103a846c54b0b71422e84386be91730bac18f48ad917e22b23c2c785117142266458c890bfd421e8418894a10b107c22b418190f620b2003c559000e00040c0508391821f62432c1690fc301441ca81aa80131a6c33d80090002417c35f80d50f6b227413487898f121f82062c229018911de33d86bf208211ea0c0c5b908ee219446080d30f6a0602823c5b9208e11ea828c8af10d11f2e82887caa10340fc63547938faa18bc3c98888a0eb41d43e5507f8f1e1f42822c69d208941f635982a2a0f70984152507982d2073a83bc429047941d6468887ca0e7067c0c6802a833306240cc802aa0e30bac1a9506f9e4a419c787423d8c1208f2836c6070ae541ae235849aa0d311ac35a849aa09f088c827506784c21ad415250658846116a82ac6e920a9418e29f8578a0c320ac3d3c8bb0f4d417e34d9044a0bb17647f8504d84464132423c8d1108d1ede45787b6914f22ec453505b918220a282cc6b50545415e00580010d021b7423c88a7117620aa42ec8d110b9415629284f890971ec443f478f8f1e212a3f7c8c70fdd414e807887ea0a32344461478d8f1a2182827c60b209b108c11f504b905a21ec3ef5049884240c223bc00b000211dc2dc90479052230443250018c164002822c00b000219ec23c90438d7e410641488c1112940fe1128229025140f6175834ea0773ff44665039818e1b4c81850378792401281ac0f9047d40ce1318265081d40c617583248f2b1e5440483b6a05f4074227502d8f1e1ebc0a647c190361ec646387c08f231e443d8502b84de109418f5029824a094a813c46d08de17fa812c5370b21408e0ba871d0ae940861758425081d407e10d8230a03b403c40d501b884e064c7fb5019847e08ec21381aa9117066c10b412f917e1f8a096c12d003204ba411c79310451de63bc888b0ca91fee45887fa8fef23443fb501782d200aa80ac0fb0649404e1128252a02314fc2ba500f918e2312806c819201723443e547d3910e1f4a804c0c70649401e1e39005883e1152801c4250641400611180fd085208fa7ffc431082a086c1ad845101a220841198ffd8f221f1a7fdc21b01a208cc0a687c1118e1eb27fcc6130c5d08f6111819504793fde111823c9feb086c20a82309fe7087430a8433048d3fc605982169fdf0f04229c42f08a53fb636884090bfd) (ReplayFast.packedGroup 6 0x1cc7c045bd8ae206aa2dbc5b71f12129c7cc45b78b7a3c0c7cc807309423e1c2d68f070b6e3b3a7c3c5091f3a41ac15a86ad1f1916f67bc8f031f0e01cc2de4f99a2363e1a7c4cf891f361b0e15a86c29f0f3e1c3618f98a3670e3c1c48ff6a36301cc05a51af89b242b28d6c677225546ae3d88ff4a3530fd411f50d98cee1ae27d0c82d20893e5e1c785709f23225435c4f8f90261efa7c2c43b08b12266356906a8b7b142483586b10d5a3e841d48f968b6f1a843618f891f0a42ac1d888991f2241443a28f8f0aae1d247c986270b7a06dc2db4ee7a1b2428a767c6c31f123b3c7c246c38d86428a767c6a121562184449812f21463b9c89d8ecea34f416c8d2c8950d813e06284906b0d5a3e028d1c8932219468644d86c08d8704bc3614f9d8a1241ac3568f9ca33f063c0b9519d8cf21afa822c03b2089466e2838f028d0b1a1423d5199a08211d28cbc1b70929465633d8868a3270cbc149519188463fda8a5c43d04993e5689086c09f07452c7804f7f86ee05ca7bccf7f1f2a3de415a8f82a31f15cc8c4c5f509ed213e427882aa2f71f542f046c391261b06361864b0d81458e30f824ea2973c142c08ed2a24713240624d3b9a7234ec2ff511b9f323dec15a8f86a21f410485550d9a18642aa862d0ab0cf600fc44a905b08f5428e032832f0d420a4a822c4db215940d63af87110eb940a633c86c2a033037c0154ffb8c3e404a7f6c60504753dfe7f68f8b05623dfa7f6c2b905963dda79cc6af05411ede33d910c801b1edc00648d180f64622320c05f0c81231e3b890449183088c80c48bf88323fea434c6a110d122ee33b917a88f3118423c48b18d424312450c6a12245227e20d910e91231d8c7f6488f80f6424a443c05b22c5221602f8f3890f711a488d458b88c6162a43cc16b21b1002612b800890ef14648514249843a092243ac60b206909b612b826c84d7095c1354233843608ca116c21b045908be10d822e88eb118423a447d88c211f2123c21d048d091610e8244892b118c24a429384b20a4a412c43f20511f5641287d48f9320943e447b3904a1eca408c8871021210e4438884902f221c4214787902e1e1a403c817100d1e7e40b879e8f0721ec3c1486b90f621aa41bc87b106d1ea643d87a890e722c443940bb916202ea420c8b110811fae45887ea8f5f22c43d747a1918e1e823bfc8c70efd20f6463883c90272344409480991a22022427c8bb109d1e9646087a48a7b22fc29e4777917e1dda364c8a10d9121ce44f86c88cab224432a4871911e19522f0c8790bc121be43985e090a321d42f0481390de1782408c8770bc11e8643885e08a7b214429e43ef90260fba3bfc81107dd02ee3d080ba801b1dfc00647778eee00323c1c78300191e1e3c3800c8c3b088c8a545bf8b7e1872152c2610549442612f9108a19f098486750df8ec2437a134c68304d10426112810888ef11b423b50958c3642520b9c22702e51c6e3b0871a85eb098c17a42a184c20a8214fc261053d133623684cc8473088c11c423b844608ea120c22304810a2612f8288850f097c143428384be0a0a142c25f05090a76130829c891b11a424646d18ec61b421bec26506f90a0612f8280849f08941274255844a0952126c2250499463620e8768a31701ec83e506780fe419a8c4c26103a6048414e5187838200aa194c67b105a431a191c32307ea0ca28c2c07320d520562f083ef102a21da863c03f223121a615a90c690631a7c418886922191f1e3e383ef102b221c40a518385ae460603882a384c21abc151517f90fe18aa8bec07105ae41f28bdc2cb0d7920c62318831092a15f40ea44798076035423c50c5856a096484d83312189448e15a86c0a18f096419890c6905b448c4165179804204aa8bbc6790d71218601f90ab208244622c8c5e110c216428bac49b106545ce13086b3053d44463059110a0fb098483e517190fe21564638854a233118433d9118a2df1f04225511f88c6447a8b6c07d20d145ae03f906888f7118423d5169826a02328b3c07b21dd459601881eb011d447e2c08494917b096488f486190c222f443951638d423ce28b0c0bf0bfd457e03c906aa2bb19ec8adc69b0d7945660a0808ca2af19e48865155a082443244ec89d0f3d4406880879e8b37434404545998b3616628a9c6070ae9229646088a4a2a31a142ae87228f5722fc3d5514f860e1a0426f9148a29b1f8c1b65133804204c2407c8d1101e0fba79cc259056644ca2bdc2611e7115de2bb85e50af5452e304823aa183100c1a647e3a1821f8a8a4c6c50db9451e1c781a8a28b02f4099812aa2871994333802aa2830cac09545998b3217fa414c8c1105216a289fc061225d2236460888d0ca91e1613082a281271e14416409181220004049513d88c200d423d513b83fa424a89cc0c702c544de3d887cca197432c4145135806a16a2899c32f052544c61958130a25f118c353857f092944b644986bc8fd322743f4512b906e448e89186b8a25317bc27a51278cee1afa892c6ab0e7e19a633486f6a24721ec44d5121a16a224a88fc331052516a623086850aae11ea2d3c5a70bda16a288ec53f0b49446e38886910ce544662ac847a913b205c44e86ba8b171a9c2c58494a22f4434030889b011e1e7643d879ca22b010c0a990f2a0b3004c00781ce8c83)) (q (ReplayFast.packedGroup 6 0x8a41139091186200b4023805117a6306486286bd0aba226c626879d0d264d0c0f48c2d05a64cea9a1c229044a02441d68133025230529a0c46b186a143c60a933f8a6240fa99ec1b504891e062bf8781225d4cee1c68282a6730a5414b906aa66f0364119533583360f34109533385be097c01582790ce54cc636f86e50ce549a628c80d9046649a4960532f8d1a1a2c2b8532d8ee240bc3b5532b852e1ada994c7630d9a17fa993c26304c20d32061c609018602f42ff83f9047d475e0d191d68907149424184baa64b072c0e6802a86ab0e541aa532385e20d4a990c46908da13d298fc3670112054298ec61117694c6e31081c7049d218e289878f10c54c6631081c704a14c5e983884b0c594c5628e861326274c1c988c84b0c5d4c3e318814d0f671ecc444530d892e12c2985c0f904814c262fa85ef0b490f7e1248315a0ea18b2187c31507be0c3a983c41901a208ca982c61516114c0e063810b02bd4c0629b85b10ac54bfe93292c8a5fb064c1ce52f588260d6c97a52fb815a058a1aac69305110d461aa83fd06a14be60ca861ca5b7109c96d527da4fa411a97bc35925eb0ba418852f38a6e204a978c1950ae54bbe0e48214a5db181480d52eb81e608ea974c8410fa14b9e3fb8336a5cb031c11c52e385d20d7444f52e1883e4b7e1e48458a5bb01dc14e52db832608e296cc68f05094a2e0ba928aa5af10ec81b507980f641e296ac3cb08b14b4e1ee83b2a5a31a3c14147d38fa61ff2967c28d066d4b363b7845ca59703cc82752c98db61db2963c6930eb54b1605683d705c94b0e0ba8560a58312fc27252bf8f0621c295ec6e70dc219ca95dc71d231949ce3ba9272a57309bc1bb8396a56f10a40788239030a064404a80ad21ae4a6a95ac0ed25694a162eb9284a56b038401552b38bde13ea958c53302c54abe80e876aa55b15d42fa84faa557499c27052858ee64a12954c0f502c54a9e25f84e0a54b066c2ba52a38a8605ca950c2ad1f554a7e08f834ca53b1f2442d529b81e208e4192831f03224a663478286a52f107494ac6d30ed54a4e0c9839aa52309bc1cc528f884249c2946c53f0b454a2e38e839aa51303c411c52878eea4a02942c5330c8d4a0e0ba839aa5030f5422e527f80da04c293ec8cd108618a293dc6e901ea0c9283fd07f0a2949b621f926ca4f30e7c93bc403064149d60d08ff6a4e70f2c22e52718876116a937d26909c549b60908ffaa4d704841a9526990821f12933c81711994996465884109c947ce078823e8f771ec43dd428180a20a028f8c605047d428606a810d06ba092485091c18f5e1f4285fc05f0d52023c85f8494898b1a248f9449b93f604544fa43ef808e0a121d7c2bd23e50eb602d813b01150c060f491f10fb2024217cc16903fe012c8e040bb84ae118c3cc8797210642d4858849506020be41d783ad03760fbc24d84c50175405e03a9016a4c7051c048526182d2424292fc6a9052549768f981412199496e14480fd0351496603b9060a26701d489981d8a4af00cc0a090cd245549563108250800f023c0038090a4a71a848dc5251811a1e7444d910ca49f00c48b290cb22311a162ae8684a49b00d488b524b91361af2924c05f04b200d424d84c50a2a491e3c788509e7301dc79c52458d421afa921c6a1215549062118454a47f19f4019923da3861e623f6c80f0fda0c4291dc03123b548e60268284a46f165483551b78d1246da91ac621202548ce0b08104a46301ec3c2522f80a21a4c1ca82868b3b1674835522d805e4892915c67d23e548a634a8055091911de05f8476a44f46840485225a3420232911c69f0066488633e9212a43f00d404751a18f3a468290ec67d0d36422c8f9521b8cfa456a44ec89d22d300bc02d9168a43305a41c581aaa42f0b4c2bd5215805e1a6c0a19213913a0232908c79d1136426a907c1ef0121483633d847b216e14dc905c4e510822142904c30306d922f635288bca40f0e2c14352058d4a2212901c689216d47f6352802f026a47f2368c4c70da1480603a911aa3a315648e851ff8d4a017c09e91fd866a47ee04691f9a1a20a4a8fbc6b50541410e82190b6a3eb01b40a980bd223547ce01c8303216147c601f826aa3df215c43751ed8d260a1a8f5d0870d8147a68e18894a1930db486486c0a3cf178c2d251e58cae0a128f1c4252061478607a84f8a3bf070c0b951dd905e1e2413551db8ab211ea8ecc0410cfa410c23d51d78e5e15da8eac2c123a1474e35091baa3a31a24858904b08f5473e8458008a39b1a5414351cb8d2a0a128e4cf890b021e063c08834a2eb059405b803722e9471e0378201016945d623191751f11471633e908aa387420c13551c18ad606aa8dfc193237b109c3058ff6a377010433e86bd112a416c84190b72162133c17b9114a37319f435f51b7808209aa773c6a11dcd46d635082bb052513fe02f82bb22c913e627c85e709fd466e88d911f8042075288dc6a900d604bc8a08292a0d31ba4382506186923e86357907a9e730d2479c4f9da21e41127ccc89520b6146c8564f8d8cf63e827c4c069223d3a5e1658a728b6f16dc74b4f878c5a3e063d0887e85e70bcc33945b7a33616da780c56f091916de78085b700e241a27bdc43d08b516de74b919b0b6d3b3e34080b700760c1c06e9061216d16de78185b71ef6) (q (ReplayFast.packedGroup 6 0x248e19882b316291f8e02880470452089c848802d054e248c183892b17e632940a0893d1a9e0cc4352805f06da1f8c149493d854e08a4113909105a6365c6e181e90d3622ec88080069257137c3408925a29e22a40c090b692470a9c02880470452089c8488c3117a63064340884d184a310434d9344909b08a411283310d4a017c14987e520b648ec61e8131182a143c2848c35094630e2351c3f708120c942fe82270bd608a4426892304be099c8488941125600ac27e893d0d460c1c9a8934f18811a8e23585eb0bfa13f4204822307fe31147118dc71bc21a8c1a78d630662262c06c89248d471a8c01d82a705aa300c709814100c24d7249ecd1d07ee102419285eb0bfa08a41138923212213f412f802b1256099c42683ff26a20d3c9aa4923909a0fdc2048325044e0ffc114893d23f6361c4bd896f069e09840158923190a4d046204c8588d2137c68249239b0e088c4918c451a82034c06b935892df361c1138229044a25bc9a593551c46350419883330072358c6428261024e00ac0999358a6ab25bc11482250262089c1148beb04c200ac2349368a69725bc114822518920ccc0988c149b0f361c9a58c44a3f724f442683f708120c942fe822707fe17ac11484fd08d200ac130834f12fa2fac4b78d8723f631126c3c303060e35025f5cbeb06660cbc6b34beb8bfa17cc2f585f918ce0cc4844497d84520894098493d909a0fdc20483250bfa089c1ff85eb045208946c38c291b1634d44be830909fa11a40158261069e35244b78335026231aa426c3f708120c942fe82270bd608a4112884d1b0e30a44958d35061225f427e84690056098449e8d4917d60a9c9b082691aee1f5c354806b025e0a4c1958131022a31aa5f5c2611a92255c1578d8292fb34d41848227045225ec26e84df1af635cc234802b04c235242558beb05be0ab44ab492b9852361c1fb8409064a17f411382230bd608a412f9091128200ac27e8d73054e11ac26f8681007635dc4be892b01a223d485b80b1105e2fac3cf9356a3f7309460a8c23065e0c144b74941844e08a44a04971984a0ad4620484d92e20fdc204832526aa089c114884d060a0c1c611825f212200ac235865d186a0a1415391fb1872141c60a903f266702c425a51fb860e11ac61a8229044e0c146119091186217ac2fe84fd184a10241ff91fb069a305419786db131547ee03586a924962f4c01a900784520894098903f065604cc8fd4979a1a20232426c97107ee102419293550bfa089c2f58229266613f49b2897b26d6213492582a726ce2506142825f0cba00aa426c3f708120c949aa8971266617ac2fe84fd26ca25ec9b5851702161bbc11383ff04520894490936f04be00ac32e894112b20a2430d84bf200e14544bc884d08661f54124536f844e08a49b7802b05be25629b7c2df12ad4db6219844e92f7089c114897b12fa00aa9b5d36b09ba1364618536b9872137c6dd4921a49624829b2c409044e0ffc1148225069a25bc9b4802b127a4d944bd5369844a25f44a09365822a31c426f8c149243089c1118229124200ac4be892312b202c49b488e29243088c490897b26d6255a999c3f708120c949aa85fd044e088c2f5822908d24244015892126ca13ec4bd936312ae4ccc9b5c0b111be4da628d80d318714cce4ab866d0cce19c4113822926654d9e9b382a9057e2f9a9b3cd3305662f929b2c4ab05be255c9b1d36305820ad469953639a7e0aa46af524b82ae40fa4b8c3f708120c949aa8227045231146b189710056097c6a083030552255c9258dc704be31141fb8409064a17f42f5936312f613ec25582dea6c7088c490866d0cce19c4113822901a6237c0589332a6c3128416f524b87ee10241928d6304be35041548c450606255c11189210bfa17ac23884fd12f6034c46f919381620b7a4b8c3f708120c949aa8d63188a1bbc114822508d211ac6e38de100761aa403589711a820c0c34482a92162464c3eb49718cba0a144b88e12a32704bc8c98293226232124b8c2a71ac611ac6f0806b0d5211a46e3803b0812086411183ff0cf6492c0c0883708f642dc822849509aa14dc30b87a110921454085832f069a249406c8970a4971aa4925535b82ae049a9aac5fd044e17ac1148261005611a4235865d09fa4d546228dc71bc200ec9ad8d41050a0a9c16a8c031c2605049afc0610d3e4d7633d9212a6b711a46e3803b04460c0c4be892301a64d6670988e308d63784160800912b21f7c058879d18064d5e030808ca6ab17ac2fe846909fa11ac9a883050d0625f49ab8c31186a01049aa8c40a6af11a401c84df1b860c1423584691b6e1a0c9aac69f26a70b048e753518cba11ac234822326a20c1c4be892309be13740698dbb0a62238a9a8c227044630c461a8c230d020a1415382d305aa30b45e98c41006a018434f86bd112a226c82d879d08f6023c2a581db03d2069c60c534198921c149a0934f9892311433b83f708120c94614822707fe08a4612834f066225bc1828c2304be00ac2358c35269b01ac434496f844e08a44b8896f00554d06113822904c24d04015534b860a308a9a4c261044e08a49a482a7059a2f4c023802b0cba0a129a4c229044e4244618869b04c24d14015846b0cba30d4142850f05aa1af460a8bd3113600d4030879d011a4d1e099903ea68b) (ReplayFast.packedGroup 6 0x47ac915405780ae33e2575c0610929015e5a882cd23422d441668aeb234e0b3401a867b08e2431c23d85a90a9633fc5f38141000e02340ed805700be088c6b591471935015e5f38141011a018400381e503b6089c114826117ae0b4c5ed8ca900ae2c6a5edc223044a2f6a5f3c223183231341c781a903b607f4047805d18392f5e11182250282001c04681db03ca01845eb8bdba0f206a41c78cea97af15ec6544b5195d619ec5e98bef00762d4415382c1056a2f945f38bd7218e16a45ed922f18152f5e83e8c0f0d3a20b25a8cb510d321a6c34e86a1180e303c5f3907d20f64964169832b17ae2f9409b8b69860643225a8c03b0cf6089c11186bf10c222545ed905b210611ec2d484c50a96302c5f2838f00a206b2575c67b044e088c1658b510d7e218444a889b20b6420c3ce8aeb17a62f6c01d84c508f616a45f2854b181601441ca81ac96a30b2c8d286a10d3e0b2c113822920b6420c86386c111361e745758bd317ee2f9c5ed84c504c22f940288b1b88d600aa575c03503de001c9a14abb8d96434a504c2af1a6925ee11382230bd617e40d38f97034924ae11382250b2a0742455c67b0cfa35cc02a8d3491531a7435f489d84f60c7a403c2b703de023a402c2270452450a3cdc79b1aed198633086ec8f6b35dc2828d7a8f3735ec2838c6a8d47201413440b9817233e21d6d0bb216d095e0a284db146d02e605c8d1c811701740ee808a81731a8c1fb8409064a17f42f585f904ae0eb418380b90f36012402284fd0ae602944038b510f6a36ec9b58145146d1ed62528dc30f6a36da403c30709be2da451b8807026e051462b924b1959201e2ac8d148f6b1a0c160869f0f691e6e12b8be081730fdc20483250d4602e412b8be1075a012468285eb0bfa012427e8045060e137c3cd84af195a05140528a368f3712bc3cd8801814628dc0a28d0e8f37011c022879b04462aec58d93631e72200453d817d16b61cbc5b448018142429c51b479b87ee10141cf8b5a875b00b45e98049008e01146188d871846306462082c100121f7c0c091af223230e42578c3c84af308405c86a3005a0fdc204832502820eb43cd806104ae1e9c640897d0692357c15986a9200d1e9e0308677059a494212bc06108c60504183802d016e20044038dc300aa014c69f8cb304ae0afc13487d70fb61f7c3bb87a70f3a036c0bb808a900f050413648018cee0b3434f889c8f3700b43cd8141060e377416688070fca20041b6832b12fa31d48518fa11aa5201e33b85fd044e17cc2f585f90452416c84182691a7642446db87a989be42da3cdc1410bfa17ac24e84fd0f364cfc1838c7109be14c451b479b828209b46e182cd234245a21d6c141060e0204351802d07ee102419285fd0bd613ec3d484dd26d637d402a82cd1e06095c91587d70fb61f7c401879d06da0cac4be815d18f2016c3cd83ac8f5317f42f584fb02820c1c04083f708120c943d448058fbe1e7400347a982c628da3cdc02d044628dc50488e109ba4dac06680530eee05dc656447da16e432c046436f845208941a4813084db137c76740b98f3602e41668d1881731e6c3518805017211c44958b50817320145e9830707ee102419286a307fe09b41a98d21005a17f410c82230bd608a411284fd17e61a048a784df115222ac55d8aeb0f520604403847d0252042c195813301ba0dbc05c8433082a186c12487cd0f621e842a9901e900b1a8c0528229044a10241ff826d02520d4a3cdc40907fe09b41a9832b0d460fdc1928229044a1e6c4bd802d100a300c5e98049008e30c46c38c230d020db48588c45a1062002601c30706da20044529083229e09a45a8cb5100aa01245f24b5197e6011c69b48058bfa17ac6248c07060e012427e8dcb09be2c6c0518a368f3709b419586a3005a1e6c6c388050d0642c43ed880306da10241ff934706a51e6e20483ff04da0d3c1a986a307ee0c9411482250f3625ee09981288f370144195802d12f61e6c5a84bffa0b2334a3cdc229044e4244046879b10060db41838c310d024d246204b518656312418390c91c2d25ee1148227212225ec04887990f36416c401806106da0c1c6188c19186a1a0491d90b7187a128c9b5497b80ba08a41139091044a076c4bd81cf0d8a3074669830709be415a4bdc061197237940f492171b5520160168d871846350c0a0836d10022014452879d229e34dc0298c99000e25be113822503b60774150c1cf198d09b6150826d19e124f630a83de8fc74404046426d84da1f8c15f892b85822ffa3f1c7e3054234846c382690fb6200c4268229044a04c463047e384da1a8c1508d211b0e1f8c5e9492380be22f23f1cc230d0600b415f90b1210622548ad8c4084db30842f585fd0d46012427e83f708120c941508d210d8a361c114822504da1f8c34182690fb6229c401914f0dba4dac426935b18e12136199813706d91f8e0248229044a34dc26f8b5116360ccc051812718c909b6024826d125634da136c049058209b426f8dc284db1a0c362802d0dba22ac3c4826c854334842f585fd0452089c84884fd0d46014402383f708120c943f1892318622f4c60c8681109a3094150869918820b349a2484d85662132491c307124624ae26f8b6c92470c1c5f981411246353c15086b51b6e370c0308677059a485451085311b75)))) (q (q (ReplayFast.packedGroup 6 0x2e4377805704c2262c14583ad1b6e141c5f943ad8452089c0948261075a00ac67c80b91e7230840a285fd0bd6015c4c584f709b6057c47a43ad938633e41d681290bfa17ac02b8261131613dc05c8f391842051420483f7008e0c7c2629045105e1e241508c650a0e34e24e1ccf9075a04a42fe85eb00ae09844c584f718420514204822707ee08a4235802b008e0c7c2629045105e1e241508cf0898b011c1118dc713850eb6094805704c2262c05c8f3919f2308411382291b86136c01d84c508d600ac0238d3f06061a241d644c59902095e2838ddc8173015c09482611316095c15382d50172308c6208c491862010433e91e922b902e667c8057025209844c58257054e0b542628c030172361c6b140b98bfa33e402b81290bd609844c584f704ae0fdc20482d5063e0a9c2628c0301722fdc6d54c0384c2089c1148be588d602ac01544c5987236ec6fc8df51e06131434d867b2115095e687805702520984113822904ae011c015846b1805095e67c80570252365c2fe85eb04c2262c27b80b908120fdc18f8dab008a37848fb832b1832051412b8dc31a6e371c5f28c450541306660c8c309bc317f42f584f717ed371e6e182c11a6d2fde5fb8bef04af029412b4bef97de36da6d5c227045200ac32e866b0dd9365e17b89411b2e302a4a0c0471281365e6cb857b1ac530666118c4118923064160869b218a15642538c3c9b2f123c5fb8d87860614146a14c0b98720c0c7814c039a1e342c2828d2092e333c415e8cfe92b325c461041298252015c4ac84a11a15256667c80571a1e302c1fb8409063e04a42fe85eb09ee300c4ac8c209ac717f42f985eb0bf230d41818d3a99d732041978d5e981f34cc1978c64944f34cc9b190a31a7d262e113822908d2012401541298252343c490c50718c104a609483f70812302c18f8d0f00ae33e42fe85eb1242262c27b8959a6c605141118959138702ac0528a07144e03645104959a6c60514113822912b1262e9b18145044e08a40248959805633c418189590162237a4b8c30319e124866128c2318820aa4354806b045208949298893025e44c4149412987ee302c6878cf9017217cc1ff85eb08d204a46188c25184625c403586a90082141462486f9188242ac44a889320b6420c09790ad00120a4c1ad851908b619144e1412993160fdc2048c0b063e17f42f5846909ee005c687805719f208a411293630252248460783031a6d303e26d80b112c5262e2048c0b0bfa17ac23484f71a1e33e41ff834d181e262c9b18ceb1abe353c6a0c69f1f3933ae354832f18e23204669c2b51f39262e4c584db190b141c6384c0f8a0e3052605cd0f0452089c84885fd0bd613dc02b8cf9184208a4113825f008e00ac8488d05028a136c47a80b112c6301e67982b51a31300e2358d0a92b3089c114895712b200aa5fbcc350a0a31225f9cdcb18e23ce46a74bef8a0a372a5f3c08d21a222f25f2d2091a6d166e02f859b1179015e02b8d1897af00cc0178c2296370afc262435580a20d5247dc57d15d51f8e47d85af11f11f6e02d84a318f9164e097888680af33e45f082cd00ae02e411482250fc62c6c5eb802f0b261f6c5f2869f00c22f4c78185050a0e350c632900702620d246994be5859a17f42f985eb0bf234ec92b921d00be016c6f28d5320c231d25edcdb717a634da3edc2270452424425a459397c202e467c80570fc62f5c11382290b261f6c69e909109751f6e1669257243a017c02d8e091ab60dbc63e4593817233e402b8be10fc62f5c58d87db19e21f8c05c8cf917c2015c5eb8bdb16361f6c23582cd044e08a412f9091005601442c98dcb194a426c01788951136416c3ce80070116076c4958be48b2711ac01782cd0b26225444d905b0f3a2f9c82280070116076c4958cda8b27457485586990d3a164c7164bdb96360b348d08bda97cf089c114825f212200ac0288cad208a32925f2c2270452331c66d9091208a334a5edc02f000e45a404681db00be01744958cc906de31723edc02f059a0c0c91592570fb61f7c02d805d10061e741b680070656076c495897d18b92f5e58d82cd187a2f5c5ed8c2300662f943ce889b059a1b025f2d343011a076c02e8be497b70b345eb846b044e08a412f868f212200ac618802d00a230645ed93430116076c5f2c92b18392f6e3cc879d20b6226c342915d21563134624869d0d421b2c6288c250e22434a5ebc227045230d45eb869f00c24244618803526b92c6e0a3814118711f8e5f08cf916361f8c0a08c208fc702e437d8cf9059a17f42f985eb0bf21f8c5eb8bdb1a7648746f24bdb805e0b340308bd3011a48446a14bd7984630d45e9c06124451f8e05c86fb19f20b34113822921222f4c6188c49186a00d48ae80610fc52f4e114822721220b345eb8dcb1bca1a7c5e94bd78452089c84882cd0d3634145e9c02f2156226c3ce8b51811a01846854b1b80ae128c68a45938b2641aa150c2c12455015e67c82270452015c1508bd317e642445f282c12456420c44a8229044e42445f282c10d810a8667c82cd054230c43608141005e0b3444a889b21061e749158007011a34dc0f7806100be365c6db92171a9d0a8667c82cd044e08a484882a1184619f401991e90d810a8658d8229044e424416691a1005e089c112800703b607941504b1b859a) (ReplayFast.packedGroup 6 0x4a437d8a9b17ae256419580b90252015c02c8117100201dc03a88ef182a31046128a3f0d3e46d4388812f189a224c8ce4c1580ae016409480b9005e02343cb812f00ae200403b80591a3246d46794bd780ae045c00e801f01023474339868d09692a6e35580b9147e00bc9128d5f19c20ec470e4a3f983a30941d88c5092b3200468e86fb010208944ac48ef9bba48b461a4801822e20046ee8c75017230d48b4879d113602e4360480190023474477802f182a143c2838c490df630e2477c05700b204a405c9224910b133c856487b8d522212400cc81188a34722cdc6fb1a39045e0948057010202e468e807f00f2045c16f859b02ba101640084048b37015c03f811700f2016405c8d1d0df6166c6af8d331a92495c612459b80ae01642cd8d8b1c2e350c92b8c488b372f5c02b8059025225e435288bd05260cd4635411780ae01e403f80590172347408b86fb093a166c6c58d4918d647f4614459b8172166c6448c8118ce4654638459b91de1e5c3ce812f1136164c44392051c2d164e6af8d6722ba353a08bc08100ae01fc1ff807908120d34094815d10f601e403e807f00b202e408b8c4119c232046af8ceb1831045e05c805900fe01f403c8117044a2a6c5f58a15093228fc2c98c6718ba322460a81b5005e166a2c9c8ef0a121e5c2c98d66822f31e466d8c391aae23bc01780b7065e045a54dc01d1a3a1b2c347801f0d5a19cc03c807d00fe016405c8a9b18ce317460a86a1005e02343ce889b07621af464786790e22323254dc07f017223bc3cb812f214633ca477d169184121ee02b807900fe01f400e80b91a3a35246358d83185233346bd86a1005e47fc8b48d8b0f321e7436586ad20b6226c82283b11ae6364c43d919d1b1d235e6ab832f18f102e668e82a70172235c477879b00ae01fc15380b911de1e6c02b88d700ee2a6c1668c811bba311628785071c2e1bec6fa4a9b8172235c15388ef0f36015c03b8d7718d6143c2838d8b12e31bec6bd48ef91de360c1638d3491df0b3415f8d3e817302e45f0479b809a1e6a41ac68d08d234f413085fd044e17cc2f585f90452014c603802b1a7601ec34f8cc703ca16047c4883520a2423424684eb0971024e0499150900b07ec05a479b8d1e0c7414240b9900a33cc03880b9054e33e402b879b12e1201605c8cff056233e205cc2a701722a6c47780a9100a1e12504c4ef21c125ee0a980569283088c114805721c21ba407f40b981722504038806f1992333415a8ce0928302e41138225039e330a3cdc31d128102e605c8257801e010c02b40b9988a325c622897b054e02d405c8153141206c415382270be617e4114826120fa00ac23585ab0b6e1e6c1608256992f01c4504d3631b0628246a44c45854e1a3c142831d188925ee4bd8159188b015c54dc07111dd25ee25581b1054e17cc2f585f9016a12bc252805900da01c42d1897b0ae6311464b868f050a0c7468a8dc31966377454d8e029a2b096435082b518d630a46bf8d7722ea327a64bc5f90bd615cc2f981b10b46325c68a8d63153634f41578e029ac737741578d389a2b34dc1578dc2992f32cc1578c98988b17e42f585730be606c42d18d5b1aa6353c64d8a9b8b0215640f08a9a9863080482c91c6984707ac88b4c19805e45a405b8117822e1e5a605c04f09da4382603c2270452098403f802a8f571a2402090cd2161194616781e3012106e62e784b8822f09643d5812f0526045c32881b90eed300e15686a1244125f603c897c909f213c85b4bf38cee0aec35e4be5a6ba36ea55ccde519ce359c1d68e08945b10743b5498ba01a113a4acc1630259255e03f91f69277206c22548f58fe2207a12bcc8104ae37d2477cc0719f1235e46b8d49059a357a46bc2b30576360a400c6f902520fdc1ff8801145a34bc22d87711449200637c85f30bd61912202c225142217f420485f307fe17ac2fc8353144604546358c7921122fac282807f18e90ebe88088ba83070cc48a688bc801b00340c143ad83ca160485f412980ae33e46108137028231840368be080af04a402b80b919f2308409b83ac8253015c05c84ab025202c40558cf90812089c1fb8229075e00ac12f831f12b2237a1d7c0b900ae12ac09480b301620a9c67c840907ee088c46a88d71842101418f83af01b2238a202c3f707fe0b6422a8cff078223ba1d7ccf117e634121d6d24b18c104a605c805719f210241fb812904be098418f936312ae0eb4181924b04c230941ff9327182a0cbc4ad43ad8446247412f8c2301b203444b0852711b504a602b8129008a00b468c80b919f20eb46108d05192e0a843ef8181223212bc68a43ad808e33c2094cd1919f208a4113802b02520ad4402878519e504a605c81290a622372094c0b900ae089449d8223123e14944b1924b01a6043c60a40b9875a37d409480b90d5e1e1402b812904c2262c1d68dbb0cf630e42fe85eb09ee33e4204822707ee08a415382d705aa367c18f8c0b1e060ebc8418895080a00ac23587b71ba910161fb8223080a0114051839710022ae40698a32875b015c0948261131633e4113822918420eb415382d517ca23d46e18d3f17ef136c5f9c03b06061a244e1d0b1209642da47ac5fd0be617ac2fc88f5208a3e74417869f0f120a8469d48f59b6e34dc34f84c5a38a0a821d6c9c30252)) (q (ReplayFast.packedGroup 6 0x51c09e90808603045c0e8804b001e08640c080b906020234048805f00ba076c64d8cc9125607ac6ad4301822e0744026804b009e005410c818101721e7444d83010d86017c60146c38f3a226c3cc905b08d602e468e8d4f0b26326c36586ad0d0a42ac6b5869d0d1635bc3888672860334dc9218d3283a308640c0846b022e02e468e82270452301c0e884cf09e21e2418086c3011a1e643cb905b025e1f5c8568d371a9e097c443802b00f22562361c2270452016402f802b04be34ca180c117043207443c4818108d6301c05c86c306011e2668e8223045204cc0a380ff0f6a412c3eb46c39a3a13c426780b90f321e7482d889b215a494c6a741d1830211ac6038219022e02e41118229020e438417b813303a200243ef879d0603023402f8cf283a343840998d1d0452088c083831d08d6301c05c8d351a66017c350808d0f2e1e74097889b110e46d485581d0843306042358117010202e468e8223045200b401a803300621e246038147037613c408382f7063a34cc36190c903a32564195897c837734dc652868f0f360c74144838b05c5060608b80811a3a06ec0c081d1005a00d401980311002086428b830109e23412180c2230452041c18e8d3719321a3424685690971086604080b91a3a088c1148ab917ce041c18e8f031a6e3264346848d095215bc41a8d45144e430c8ab41d181723474111822903a20c043ec81330202282407f88ef05ee0c7441782191e051f6618081d1017234743ec8061011a1e6482d88ab11df133c8568ab8915702e4030808d0f32420c68e82230452041c17b831d00121bec78147d98172347411182291baa13bc5048155020e31d417b831d00b634e404687d900110c060e880b9028e0c043cc8b508603051c05c8d1d0bfa088c2f985eb0bf208a482d90830602341485684cf020e0bdc18e8009115634ea180c1470a2e020405c8d1d0bfa088c2f985eb0bf208a434684f1091a041c25c856705ee0c740048d3b1a8a018434f86792425074668e80b9001e013c025804d11de0c0426780ef03a2416c8568db7157234dc0a38bd291df0134025800f01720bdc07681d12106002467841d191de089c112879910660234047813b03b6342c34f84950afa40fc0e88c5703ba3172477c229044a018402f805b1aa631d41a4812686030134025804f0172088c112810502660c043cc808d0122018402e81db20b2335a180c0b917b6416c05c867b115632a469c83010d0a431c6cd8de90ea23762455c0b926bd060605c8d1d044608a46bb806103021e2404687990f3a416c841889b0f6a1f5c08388ab22191f5e26784f1215a35ca3dac0b91a3a0bdc18e80091a691e26111822911dd06060308d1d044608a40998181005a00d408084f11ae5060609980b91a3a088c1148181020203fc26784f105ee0c746b990ad1a6a20bc10cc78900110606099869f018e02e410c8223009e01344558d731a6a1ed408282f700121f5c3ef90b50302125485b84bf0c2e146c90647b5809e35cc34f80b91a3a13bc6bd8f99215506ee08b8d1d037604cc51f8d771b1601843da802d15351ed66c58a090f692a6e34f80c70172347410c8223009e01346b98d350a0a35ec277810505ee00243eb87df216a060454d4a3f826634742fe85f30bd617e409d8147147e2fbc8448df91412003c81f4bef8d3e02e468e822317de2ae48708105005a013c02682f71a6e19f48e74bef8d3e018406380b9043200d48ae88951126416c85a8a9b892a1434285920c947f02e468e82231bca37542778a0918160414016804d1b6e0bdc69c915d210e00220ddc1170172089c11281bb04c22a6c51f8de50d362fbc8ae889b0f3a0234048805900ba076c0e78cd697df02e468e8227045236dc234804f0056200402c9220947f02e468e82230452018404687990f3a420c44d8bef182a1edc6e58a3f09e2002417b8106982b1a7c05c804f2156372a5f7c0b91a3a143c282915d17a62f9c027804d17b52f9e55c822304522564080810702aa2f5e18e8f02957313bc2788dba9537098405c8d1d044e088c114802d006a00cc51f88010a1e256403b802b08d22f6c18e810709de14146dd48018bfa088c2f985eb0bf208a469d88011b6d28fe11182291b9620046a14959844608a4638880118c923be01688ee875b055481f41bb822e10241ff834f037635dc6c5850f075a31aa477c035006635cc69a880189e20c7408343ad844a1ed40aa812c837706ec08b83ad1a41161e27884b4875b017c05c8d1d044608a445e886903061f9c33d82f70f3a0234016810709de13c45f78dba8377045c05c8d1d044608a46a98d6717a634cc18e804d020e13bc2828d56822f02e402b812900b2045c400807700ea23bc4ac81bb184a354c6648d67005e1a7c282808d1aae1e5c3ce90b511363e242c984a91ab506ee05c8057100201dc477811712b201d40dd802f185230d460e8a3f18924d341d38679185a1d1462641bb8d42015c03a8059025202e404687970f3a04bc44d91b503760cc46bb8ccd075a1ed46bf84a9215635ca0ddc05700b202e43508129011a1e5c85a879908120ffc03b834f00ea042c0408219044a37946738ab908c6125430b8587037604b40b18517095249246e5495980ae01640948d831882357c70b802f17cd23be68e86cb00ae200403a807700b2) (q (ReplayFast.packedGroup 6 0x18244b745f980fe17e2614c69b21b122a633c88a8984b1a1c13542d785ae30c2610c5192581307630c933c84db04dc1364c19884e4a4a003c02f000d305615c9242981f10949484c0b858248725e9c2c717a5301e01f91da8a7b119c29e4c0388324cda5ffc41d04652fbe020920297d701ac92f4be78d264cea342c03f0d091676356859c97cb07f483c4be188364b225edc42923e52f5e30492748b170ad4851406980d2162a43ac22310e9209611288248d87108c11e46918d1e1b0a0e8c69103a12d462358c06957301548e54a9b80aa442251fc43d263128ae8b79336944f113c3e0933694133fdc11f80bd20e527de0cf8240938710743d8900f203e4a2c8c6497d82fa25ee20e901e92f313d427c822d8bea031c2bc8175045925c62098369089525be0d0872f0ae925664ac86730ec20de4810495d81e24b6a4acc2970dea40f24a0c0f325f124ae0d98ff29243184431648ef987e30f42ff456d8ada091a46bc3bf08a522ae12491c1029d003605b80370019221e30c81b5048d218e07892fa906b16cc3184801897e17823f4c72f25491f6e20183f30fb309bc19047d7884a49dc1cc47b5884a0f3c137927725211eae305823e8f13034c119471181e210a413783cf20560b94201809701460e5c0c590d68de309bc17246c3809a0c7414443e38d162aea1ddc0350cf6445c34f867b221a00d444a889320b642d423d85b115d50ee61dd83e3077117f636286f08bf31ad48358621054a09422cdc6170a6e218c2c74593806619f488b440580be46d21b7c67b105a44d212bd083236d07460298f00830301bc0b481fb03a904a60948181059a0aec75341819d5e0acc75441299c7238ec15a8e3e822f1fa4149405980b22f8408b812900da25ea094c11704ae02e468e809900ae0dbc12b8227045202c4094802b08d6166a094c3ff04c24c9c4ad8cf318c20cbc67c41179a3a095c4a0825703a202e468e85f30bf201cc038809f013a01b403785a30b2604a40c090e1080a13c408b85b68b270ffc204834d044a288c4fb8a11145606d46668cc9065e317208bc229044603fc17b90e1099e02e408b82198d1208620e8c593094e0742202c22304520c7407f4117822e36da10cc0411385074602c8be10bfa02e468e84ad095e1014021821903a237746bb8d531b6e054c7738c74880b02e468e80570252026404f806d0809086605c8d1d08120ffc02181d10162054c04c834d0432248446b8d7a8bfb34742c98071095e015c02181d112f6166e68789211a15164e02c8be086df0564504430180821a248584219844e08a44ad895d00550746111822901fe06ee3748100830304cc5048128822f32146dd408b905e1e7c04840599a32045c0408d1d044608a40c0846b03a201640168035006600c46038ab90376041c24e8bd680b307440c081171a3a086402c808b0b3634742358c07009e1bec6dd408b822e06040e8821900b211ac05c8301180e013c025804d1ae6022c099813b207e31c2180c1170302074410c80590172089c1148301212212747818df91af6355c33e83ac8603353c1b7805f1ae631c409d808d1ae62fac2c940599a3a2ae405c82230452003c02c807f00f2041c87085fd063a04cc24e8d37247e023210cc1d10302045c05c8d1d044608a423883010432003c02c80790bfa13bc37d8a09020e04cc17b831d011a1eac69a8c0f0b2517f66bd86c31aad086618081d11a3a08642cdc6fb1aae017c2fe80b90d42166c80386c398f204ec4bc88868bfb25c468e4219860219ec23881d1030211ac08b80b9043235246bd805f0bfa012c64f924f094635fa2fecd1d09de02e411382230452282401581070266097c17b87ab1a6908661b78beb0432016c2c985eb827602322c9c7970f3a04bc44d91b50b2508666338219075b017c434436f821640fc10c813302aa1a6c6ab805f17c90c060e8818108d6045c03f8c07009617ac0998cf902760c0481f8c5686030dbc099846b180e013403f867b017204ec10c83ad0d36225444d90c521061e742ac8789011e40fc180436f88d6301c026804b00fe0dbc2fe86c31af604ec63c46c3826602e468e822309de128c08282f70d86016c09d924f1afd1b0e63291d118f917f664f813b18ad17ae08b818108d6301c026804b0cf6074405c8d1d0f6a17ac656915d0df632e22f5c0b9030211ac60381170096013433d87b500fe07440408d1d044617ac3cc905b210623bc2fe836f0b363c0c00482f7246517f603f840907fe17f41a990668bfb042c1d645eb88d6301c025804d0cf61ed403f808d0122016c0f5830106de0eb68ae82188603016c3ed8c78843317f42f985eb0bf242241d68df883a3060408b80b904320744007804f0096013418086c30e220dbc045867b0d821ed60078225112a226c841879d011a024402e81db0f124164649478984d625ba045c2251a6e329433e8dcb0d361af444d879d0122022c0ed8bfe8e23003c02786c3009a02e43888d3718e219f402d923d01191c4600786c3009a012c28b846b010202e468e82230f1242b42678161020a0bdc3da87990f3a420c44d800922ba42ac64c869d0d0a1c423dac08d00b631823c4c225105e1e7c046809100b601740ed905918b91c466a18d471a8a1b2c388868b21a51b0e1128133028e04f486d8c6a8603074400783010266) (ReplayFast.packedGroup 6 0xdac7f7881b201e111414f87530e924a545db841715422d341b58fef10361ec46528ad9084e2074042881f0fd61ebc80788190fee02241de89f113da20445ba9047177a149464d835707020e7c1208ab9009a12ec8d884b0870305d40f881b1036606dc5898bc3087e49521abc42707f6100c1bf837906ee0e0434b8241018e039c07c81490056042c1ab4c9b96ea2edc2178b4d172a0ba414687050dde0ce21abcc6106ae1b4414d86728d2f120434b4811877a204464d4ca592fa1e2480f8bc1177a05d464fc47f0aed326e2128aa1169a022464c8b95051a0b44133839f02ea06740f881b1036e2f0c2d3857b093243b405a81111c7132668f180c701fa054428d8bbc90231094201837f06410a7e5db842f053e2042640c5cf178131f61e2845298cb105c22288cf104625c621784509193100c19344858e3e2232223cc1913862b62222c71d0ed10cf65db876f090a204419e8445085e173c5e085c71786176455086d3088e2dd41b488c90eae0ede1e0873506d2105c22588191036207440487b1010a25f456c8427036e07d463283b69193105c62b88cf10460f0422544478da6105c37086e7088e1d5c39a87f98ff22e541b183c10896206440e8809010a06dc0fb83b701120dcc6078b4c8ff327c44f680590ff21e4660783fb12b1111e21285370da6105c38e8c571186232446688cf1012215c7fe88230ac625f40ba8ad904820c741cb8373078206dc22583b306d60a2c16e8b4c888b1dbc3c88447088a3f023cac0d506211e4620b86d30ebe315c4678823119a3ff446587f10f5e232442b88c320161cbc5e087270e5a1c743ae879116ea25c43ec930715b2109c3ca8b9525ea031c120819307822a823cac9f113da3184383479193e227b421286e10dd219cc5de86b10e7a1e245e18ad90a6e32042b1855f172a05d42388363048212c425b80c70a2e02040a8433d976e10bc3b7848510221e443af85c71786176455085cf17822edc19e8735082e1ff45ba8369036e0f042258c7d10320fa43ca4c978cae1cfa647c8170fe531f620b844b10361ec43f7897d15b2109c63e87651b4e0c343bf826706e60e6263ec8551b5e4c043bf8c6582ea0dcc1cd47fd98fa1fe65a6836b192d1e465db8811067a1d0c3968727176e3194794433d8eae1d7438e872f0e5a1c9c2ec85c717822a845e18c75172a10c420b8c75172a319464b8b4d18fa2dd417487d90e021bbc088833d0ff21ff43fd87b110aa1e4440f897d2602112c56c817503d2109c6478240992f02241e2844b103a0214644c1b703ed31f61378709095e0b9263ac9f113da31c6630870290232edc20b89f113da0ef41e783d1169a2a841b58089085e314440d881f103a403c3d7808503ee06dc5e185c710221b4c62b87550e761cf463a4c578e3a1db2614c6d313e227b437086e70eda1c743aa873b0e7a19ca408c5c7176e105c2178c51103e1ebc40c88090fee0f3c5a6836b07a20ef440887550e6a1cec39e8c5690232edc20b842f18a2206c3d883d115421cbc8d98bc112fa2b62242c76f176e10bc14fc5ad176e105c24283d10ebe1c7463e8c71172a0a7c369876d1196233446787f11ffa208c22586cf16ea0ba41889307018e2b640c9842704811b3e1e885bb98f20efc5a6429f98e22e541e88c7d0b5a1d7c3978bc10e4e1cb438e875d03b6105c4f889ed19122dd42128c7910222d342be873d0b7619cc14f886b077e0a3444d844b1f5e3ec461488191f661fdc3674c8999121c043ecc5170a4a1f62644c2e90dde044419e87f90f623222408cbc30a6e0f4463e8c79169a0efc225882119261c042928bbd097e185c67e881099271aac39f4c8f818e0522638c3d118fa16b43af87270e5a1c743ae81db082e27c44f68c610e061b4c3b688c311962334467900b0f5e1fc47fe88230896323c5e185bb0e7a21b43398c710f3e1b8404083bf000e2dd45a6830f04ce0b92647cc81191b2dd4644d30720362b62642c4271fed32064f689f118c21b8417586730d660d441a78617021610fc1248b1298fb0dac1b48b4d16ea31e605986f08fb32ef406a86db097e4bfa242c5ad176e105c4f889ed15421f643af8755077a0f3c6288735169a206440f881d06d6022480587f710121ebc042848517861cec39e8c5718eb4cc45de8c710dce31aa638c9f113da4cc45de86730dc231ae5ba80d50a36054262bcb4d18ae2e5414683b507d23176088833698af27c44f68c570ce631745ba8a2b884a28aa62ecb4d154241bc3848bbd0a2e319a515c27d05d60c82242cb4d0b5a221c0db85b116260edc1dc81f1178208941b9828d02ea15d45ca85770bee10fc23f8487090a40845de828516ea28ac1cf842715b11f6655085ad176e105c4f889ed0e3a1cbc3968727178216c45e18c5d1032206c3fb87b1201e25f43b68ad90da6109c8d9875d0e7a19cc6328c57172a1c0c367c6ef0d9e044419f833d051a0ba45a687d916e9319e06a931e98cb27c44f683630e062e54630c6f30dea19ca62ec9f113da31443ae873d0ce60f04225897106c62dd45ca86e118af1bcc3814c51877a0f3c225836b1699313621c90a098930afc92e4c458096496a620c95d256d2fce3508bf28187088c0614c3d882e4cb261cc41924d1201e02f88068d4700e43514c358582495a618c04123a930b6008911092df))))) (q (q (q (ReplayFast.packedGroup 6 0x1dac06386d323c5385e2f192b29c271d8c177840e9c131bbc3824e03838a461a68cc0fd1a3137e66c1901e9beb40b43e84de983824a8a6f2d00d048d378613782dc9bbb031c84c4dd9887209226eac22706ee40826d5c41d1b56407a6e5c72d0eb5353e0928d4e9b8f09ec0cb839c9b87411c93388109b7706749854db79d564b747d14daf84ce0e5a223c10d0872111a6d5d03b2319369e29286e90e01367e66492da9b3714948344d9784f6438a6c9c70b0125332680980bd19910c9e21286e704fa0c9a6c7c43120be0ba497388189b17062c0ce802a9b0f186c84e4d838f8211426bfd00d08a135ee23f84f89aef109c87c4d73a01a0922408c6db102135be2ae90c49ad7417c40c8d67a01642526b1c0c717fd357e14683bf1f45356e2408ca49aaf100c1fa840905e5354e20183f50731353e091802a9a93061c0154d4786f21c6a049c0930d0935161cc839b1a8701441424d3f8bb21d6a69ec377005534ee39687569a733d6c75285071ea534de2e7875e888b181c23f84450ae134d61468ea69a670d74174841b0db603543ca87f3102e1ff268ec41b260e40ec3b54d198c16090268ac19b18e9342e0c5802a99ff0d3c67e835285eb131c26482f485e740cc179840e99fb01dc3c24cf3847e3fdc02590f2876b0da41da4cf1a14e39fc79381391d3533ae0a18e7e99cf0de42074ce188d211ac25848c991920e7a635c42518d5336e13e832299af262c84e4ccd85da33261289013198f01d40954cc3a01a112a65cc04f0919329625d91850961327e038829c993711fc27a4c99821e186c1244c8184f60c8a63ac47f0ba215da635c32118bb0dfc20748b391661c8a628c1a1048130a6212860b01fa09041c5832294130d8c82f489f8c122822408c0d50ffb146c96047958db61e523fcc5cf193d1f66217902e8f23208c22746cfa31a05d438e85768b77174497844478c3209221dbc43304910e063d8878886af403c3b5429f885203f41924151974a0a7c1db8151176e105c3c8829f076e05445db841706ae0e045ba83b5177a182c56c93070f62206c4b843b5882e411c44f88cf07ca208c2284381976e0e041ab8417085e1ed42288b4d1032206c22388090bb21d6c39a83bf076905465db84171972206c40f881d0f62403c3d787eb010a1dac3b486d30e3a0d5c2dd8bbd208e1e245ba8ad902a20f3c1e887530e9220422ddc60b0c0e2b645e0897d07a22a821dbc29f176e1dbc0a885bb0d9e2dd43ec875f0eae16b42e785d90b8e2f045508bc3085e0eda3ecc6cf16ea1b4c20b871d0e5a315c3ec88cd1ffa4c1c56c860b0dda1b2c38346cf8da6105c37086e7085e1b3c3af87570b5a17642e3873515421fe45e146cf8da6105c4f889ed0e4e315c95e88cf10461ff422583c10d9e2a823fec36b06c62d345ca826f193516ee14f876f176e05442dd87fd18a21d7c2e78c2898a32b645ba93070f62206c3df87f704362edc1ab84170e3a1cb439387d918ea1c045ca86ef08620ba4225833907470e8c40747fd853e1dbc5db8151082e10bc628875f0ffa17645504c51976e0a7c3b781510b761cbc614d06f0c1916ee3058bbd0b762dd436d80d518521d7c2ec8aa107823cf2614c4170e5a1c9c62b8c7511962e543f892f48b770d5c20b842f0b76112c40c881b103e20243f58c2915421ff4396872718ea2e54807860b177a109c62b8c5118ba2d343edc26f0fb60e5a62ec42701120a34168826718ba0e5a3fec75f0b5a171c3fe8bc298a3182c0e882371d02137c79b4c298bb231e40c9875f0eba2d3439687270e6a31d45ca828d077206c410845bb878216ec55043898faa20020a8cbb7082e0ef41e783d1169a2a841b58089085e314440d881f103a1ec480787af010a05443698c571902105c304860b17822ef4635838903ee06dc5e185c718510e262d685b118522f0a0a8cbb7082e10bc628881d010a207c3f587af1036403c3d8881910121fdc1e78b4d06d60f4455083bd02a20e24640cad9194a25f46404389976e10bc5a6808906d6182c5de8c6b084e02242f18c99172a0a34168826718ba0e7c0ba823703e20c9c0d881b307fa0e2262ec5e306e60fec1d981b103660e261288b1282a30f4455083cf169a0224397872d0e4e0e341c4875118ae2f0463a897d172a2b64146860b177a1b6c5ba8151064e0b9c62e41518c16031c07b815121d6145c26c84bb0e02433c7894cb9877a32ce217844e97af109c5eb4cad837a18641234c65884a09bc3ed839e888b17d427a433d833615da14fcbb7082e0cf414f84450f231b4c632876b119e208c6548b4d12e21b4c4f889ed06c60da402c8b9516ea1b84373879099530dac46b4c6593e227b43938c6506d60d8c1b48b4d172a2dd413792bd19370a5c16e4445853e2edc20b89f113da0d5c1c084450f6a2dd464d85d9016610bc228881b0f62403c983904715b22ef42138c190326149424183770482084c25c80e700fa00aa64dcbb7053e0d5c55083c11e4132362e781a1193d1a5e13b82e4888b2edc14f8b4d088a111e5db835715420f147904445969a0e041ab85d90eb61cd421788d7077e206440d88090f6232341dac9f113da1094223837307f6100c1bc83b505160a345ca8a2b18c20d3a1c0cc6506af0dac1b18369169a2e545ba826f05d6400a14fcbb7082e0f3c1e88b4d1542) (ReplayFast.packedGroup 6 0x285650a8ae506c6284a50ac35b06d228529d1c61508664e86317907504912b7656e8ae906ce28629cfc02f02821e9a9cec98b04914e6e21c893ca7333ea41d38eee944b0d641ae8a24944717940b943df8c2a10cc1ef4a21944228c41b28a22962b0da41b1836b16291636308858ca23f006488f52ff8db6106c97f4a2186b60d7c510539786c20d6451a53958c122f6a99dc01b001e06b2392c72526754e4e60187c124914e460568160a71f10cc589538d86b24e3294cc32500a24a629c6c2e906713b5e55c92d11dae13e29b4c41d0f62403c5ff876b018e4da29c5ced7050208e29c4c609047d4e1e3478288a67f4cfc598500d879e403273bc0f7032208e2008c0111ced4e1699e9146a707011c05a532987ae085280ec60b03224ca2462d01d11894e060e4806d042934662148d1893ef182421480f713ed4dfe08688aaa6fb188488e41f183e2091a994c0f9047522469948890a6f7105c3b553778e764dda9bcc73b0e7a4af29bbc73d26611c5e3588716a6bb195c9ae4f7b88463dea14fc6e9053d4dd62578706a6e7195c34787eca6e30a1c191536f87ae0b8a093c023003a049a9b5c021003604aa9b4c6d306454d9e9a2881aa6cb1c642a3837ca6c71dbc94745498a921c6a75aceb51f9a04ec7394c578da6315a7cbc4151f2d4d3e80f918d02ea4d3a9afc25f04c20b729aec6590ded4d6e25f851b0a294d6621090e4a6af10f4210845aa6ab06d40fa53518ede19229a7c71d20214d2e37786d30e05342e68587c287cb02040a5433f8e3a1d5a19dc33f07ca0cea6bdc5251af54d2694a85f5213d4d1e40d8cb2a68b10743d8900f268932b621b8caca68b2ffc81c876aa6871ec480f51cd80aa47329a0c06d02554cfe1df8b98a67b004c00d80b4a6771cac3395337864a0c848f6c04d23d94cb6011801502014c9e23784690ae14c2e02890a4a5e3013402583969d5717bc8094e8b827a392a733ce8b1cce3aaa973c41306214b86852928aa5930e6c0288398a0db122c0d1906ca56f10fc95b52c18c0e13f42fa8578a57f176425d52b7a3660494037824ca5671d3492a52ada516011c1cb52838e5e4a0a91cc19324724b6a844d08915260f0c59c52a58bda0952951c2f101ce448a950c5c10a7e4a5623f906c84ff09fc1ce529384c609841a75291884e31440d09238a5170e5c91f8284a4ef0a5c1a852758bb212e2934c53f0b82499e303847f0ae1497e28b8704a4bb0a8c03d834ca4b710dc64c52578c0e4042673c76119cd4956025804d07390a8e1a982a30699391e72a8e49055e391a73bc00f025505460a88e76a4a34614021801901fd05461e581509b77182c2138dbaa49f1b4c837524b8a8e17fa924c41308a148f63e78d0b810a07d243acbd7084e088c30591bf10ea30b46858c8482a304cc91e815093a7274c4eb802aa4771cbc304923aa47348fc91c8396a47b1dd491e523f872e1a4c1cd523d88ba39da2b6c6190b6215b291dc1a12021205e1cc868f1a8907c63e7808503e11fce60c83fb25c11fb616e82e500e241ea17ac2f5081d177e18887ed0fe6177c148c81709c90a3e148828f257d48ce174830aa023170c808522b80da02d2911c62104a9488680e8450a43b40748c65215887a404a908c60709e948363e1808503e5401621e9004a41310f481b4fab858a3eaa902c3a5101d3c462fb85e90ae50ade15b8e4d1e220aec79d4f8b836207d27bbc7c1089d3cf621b8f3c8f771eec0fc4e5d9cba3e2c9508e6a9cbb397415d82c71eed480e20a91ff82fa407a8fec06d00e20d328fdc403070a0c828e0c3950481399e09a8e669cc710941bf91c09cbb39741578e62a3ef1234914804f063d4336212827b219944c6212827b226147ce00b8029034d116621e8458a3d7034c11751db8bde039406251d5883a1e228e2d1c50f9d47462a2873b0e4e351a2b6c5370ad939de09981509cc339dc1608e60a39f48c467e824ca397172c2d34e1d883a38728e2c08503ed4536063914ca3830c6420741bb83760c7a8dbc25100ea404a8dac425033a03dc11c51b3816a46140228238a36317b412851879e1e3a6c19a8f2ea30b010c05a5181a1ea2fc41658c00a1eb2fb46b882cf1b0942a685490f5064945d63d88bfea2d3416403780b4856f45a415c82b71ca945a678c82cf1c910e0e1c1840ea2a3172c85f514f82ea084a8a6cffd17fd451e03781d4a2871ebc0a7513180860c7a88cc43d08a944461a991810699442603887849d1b3a3473481351d5943e617282dd00e243ba7d0c0711f4143b6022839ca1d7156c3b450d188e21582867c3cf05163782810c43f204128ae3738a2aa19b03dc18f50258b624092628c60918a1430e26e876aa17f45cc833829d00f6169a85dc4170da61dac46790a79046428e21790a18782113a846c607255942261e083bf14e9421e1bb8169072d420620b876885a30a341685079872e0fec66450618b96071c108505795720e72828c72f03360e72825c0c7207f09bc191502d8bb21d7a806c72d04ee0e72803c72f0f693ece37483229f63043c6fa4f979b061e2279ed13719313cde20a87889e2701b403a820e9e0309d41724ecf839212642d34eaf90323aa68058c9889df13bc3814e818866326271fc5d9042538ee3d883691c73206c2284e2d84ca34f2711d03b17fd387680787b117fe)) (q (ReplayFast.packedGroup 6 0x168c1d487171c3d168e34787048527020c9634067a86242d409782d9054e1d8c67d86c1112a416c2de94410d420a4c03387610be217dc6688cdf075233bca1d8cd90b4601ac39f88bd0d5633a2a1dc7630bf610342f885e904be11ac358871728561a3c3498cd519ca33b4a1484a519b90a4e1498cd128760ea4677543b894e33640358beb116e22f4195857d224a33a2149c6a10ec6019e03383a707620a4c45e8dad1b660caca1645bd854e0b54360889520b650ec34c86a10b7a5082a1dd43119f61d84a1d9441286e510c358859f0e7d510e85a82a7025e22f4149832b0ec2510c39f86ab1a45510e3b1857d092a510aa1bc2d9286d510616a8cf48b7b0b5423580470ec61d842f485f704be50ac3398d510d2609dc6b68685193a06040fd81690b2a16f2a1dd43b01065102a21d42d1bcd510616a8d0d00d633d2a1fcd9d00d63532a1ecd5900d6375aa1dc2d505b250e6a1b8cf4a58f0b64253846b0ec61d8412f86ad258e19caa1bcd01075234aaa1ac6ad0ded50ce0fd90fea8630a9c449942f8d82346aa16c6ab0ded50ae3b1876104be11a434a8672a85319fc2ab84d908e9509e19586f6a05340a46a692431b3140a623587630ec2097c81486730d321ab4855909b1b995096712915d1b9140a6347869328461a848148d6ca84722ec8ce8e26a8431a7c3508d54a83f04bc2c58d690a1e3552631ccf519f6162c631541d9aba36042c58c7e909f19ec33c8dce8a431364340884f0a41506e15a806b022d42c618290b0a833019415a832f022d505e8958f88a82b1dd41e58f84a827108c11c51898c0e46242bc41178d42045a77dce47058e0aec77d541182fa342c8ff540f886618543de540d821e14749d1540b903620843d8900f108650260d7918ca80f05f44bd884b27f9501601a868108f5500e16a9184a3db0e348f6540194423cd28acc02f056645629ffc05f0566023245bc6a9116d249626f803b12494ff62d78920a7f73ff47fa53f98c0215c29c4c42327114fde2fa85e70ae14fd61468f1ea7e7181c2b8422f845e4fc6425862aa7df45c431553ed836610dc18a48c9884a09bc4644ee78c52414c8c64de992f644dc12347f38ef618c21e4c3c90fe537861e78de08b7718242dd4593858e164a646c72f191930b615a8ee6984b088c6164459884611622cec1891bd1152601e8c2486f70dec2a4440980fa16721fbc40900b21b4c1fb8324817701ac05d483180d620c28ecc6a123b1466e03a919aa53710a494d53eb884e362c716839ea7d32ec42da8a94a7c310549f04fd988d609847ec53e7883208ca9f2c61515c50d5e20b8356a0a30f4482853e38032003c08353e19eee08ca9efd1371fe9477e0c391dea7bb18543088b10a7b715a490853d98c2a287a81dd03b208d4f5e2198886a7ab1ec45ff80c7084a0c9420189c2a7a70d7c82f500993862ffc2019008a17310cc85c4dd9821a376286fd1d515793f26220840e9d67006400780fe9d1b3a2c3174e7b8d6a19ca71ec6150f7e1ec4805887f049204fc3174e379d663f2271ace8d1c6a38f40a08e7a997313c465c4c5d98ba437c71b81471d3928ee51d8eb3028e38f27ddc4170f7939be7378fcf1cd20b3c7e04eb394763aca73ac4150f7939967dd8e75056a399271ac137027638d29e8c419203d4f3e1ae8b66a79b0d941b58a38a797064c10b4adb84be2b6a6cbc4250642365c19253c98ba212e29e3ce5d070e36145f691818576352a87ad18121e94f1692a90e28183030420753c3a0ce0b8a628c42718a1467e2a1919ea783392c79582bb1e1d1ca61bc8728944f10645135181a3020b241668da4a77f362c7fb4f9b884a09ec6e391fb072d2b7620a823295b7098c1904a1195ba28441b58f9a94232b6c50853bd8d1e1bb29ddc6d300b1477e2a391de9fb31ad49984a13a08e284a737ce6f05920b2c73a4e6f9cde0b347ec539f9bb630fc5fe8e07273e38127ddc2b3059a3eea5d6cacd1756034c5254a9195aa16d45304a8f95222a3c2d98bac952316d42d78a90a77328e4520835b149547ee21291fa93eb27d42da8a1c99d739c467553b78e9e0e7a9dac5d907a2085a9d9c4271c5a0e6c1cc825f1b154ec630584f4a75f105c9b653ada2ce16829d5c1b106294ea6217877c85b7097c16d53a78da61c12978d2f1020d03be077802aa33f0ddc8cf53a58cbe19b437653978d1e0fba8efc37723bd198632b8660a65f10cc2285279957215e286fcc5d027604fc7284f9b94260d9456e47298e52437a7bed32f0dd93c6e42a855e9cf302c40b04d498096352216dc26105b5363e1ad8d8e9c67109493c4cb98d1a32e209ace791c6604d47414e9b837a0c5209ac1351ca138ce09c813d1c653a2e83a82469cf33a7473c81431c6d302e7af8e851eba302c7944c5d9d363a2c79343158c2a0c541234387870e317272fcf1b1cbe0abc1638e649cbf397c15d8f7c9e373e6c73a82ad1f75286650a8a189ce339c474181411ca139c60a281471c6534f620183f5073d33ae7938ceb1c952b6e1b48ada969f28f41ad8a36944b0d745c04a2194422892590d00b21392c668198d3d081d0cce199832f1e352c5630a862e947704ec09f8e7094332ba4579835d1431289651d9397144a2c6251dcb4f16420d9c51d4a21962a2882910c07500da084a572c417244242023d5c0f30f55) (q (ReplayFast.packedGroup 6 0x467401a8f9d112a30dc82d90ad099e13046f149a78ec61d842358e7a90730a6414887630ec2097c6ef8e1508d61ad44d3464b8b2e0a6414882d30ec61d8412f86992856192c41c8ddf1c2a11ac4d3c68f0ce520e6153829105a60a642cb86992856019c12f864b1072145c3b187610d3a269c0a38be30d1e19cc23584b497c736a47b68e270d82225444d905b0f3a44d43288e070ad633924d3c2990ec617ec20685f10bd2097c6bc8d951b1211ac34787168c970a9c32588399b3237146ba8db90d3a051c6e886c111361e743288cd50b3e3402325c6990c9600d426c90b7105e416c3cf88950d8236946c28ddf028e01fc04881ef03c6381491b8ce28b2f019c5f1429980ce0a645f1456b8b2e340217cc6d50006223214ccd1b054e1b042b5829105f250ac3598299052e1d8c3b0869508d2434c1538cfb0d3e224c85a8aeb0afa226c3ce89a7107244fc69549a78a0a348a41cc06118b200c44d388390122076c0ea8169286e12a46574839826604ec41c8d17095207fc65749a7934e01a470784a91bfd3166047808d03b607a40f18133027620e44d3ccdf0952337241cd11f03aa04ac0b48c588ad70a4417c942b0d661d8c3b0869508d2434c16982a71b5a36cc3608893216a44fc2828da30952368217cc06105220b4c15389a705f235c46cc8db10ad609d413787b70fff00d444a889b20b61e74856808d099e04cc0a0813b185e43cc63742f9934e1a7c15382f9006a0eec7cc8bcf0ffe07a441c4f998cf600d4153856b072a445c1dd80350d3e07a45e388398f6e2254449905b216a13fc8568aeb0a6e158c25f861723dd15ae34987610e66152c3db904109fd0be64d38dcf05f2076c0f781e903c637046538cd50ad6219217cc9a71b9e35d434f8061054e20e417c8aea907320e441b879f1136023c00388bb006230cc6e48ca717970e5434842f98afa269c6e7829100c20a9c5e58cd51a02374489f8dc11f3230cc360889b0f3a023c0188ca7072a0be27ccd1a1000d34063b086b30e7d2f2e2c080691b821d0c6e849a79a0e0a9c14882d322021a7c0308463006a0eec27f90ad0aa2455c449889b216a1e74575921f011a3e64680829105a633ec0f1814102762f2c25f86170cf21c7443788130f421e3441d887d10924094272862b26b61cd438586c50eae1de43b98151134d440633c91549143014490c429199ea019c5f18291025e50c227fc67b2279130618e86ec8523346c92682a719f60a4427f84c1114113fe01a8ce88523346c27f910109820a4469244c180be0a9c9268d1b09fe33ec44d879d22b2224c85a88bd0b1610141958dcd18e630cc05e84c10762335403a86c91b7222dc88d857d026644ec0468031194d1b263b19434898337343b1942d1ba10a4668d84ff2202225482d884f0d420964230913d090a0a9c68d84ff19f6440444d879d006a4ffc0a3889520b6017c8569159080a0cb445e86d509820a443645101909e0a9c9224ce98cf61d841c686930e66152c23d9041248913fe67d805f1a361a8492682a7117a451427f8dfb028e33a41c6838b1c5632ec33c803121271af488093fe99d3017c45e858b19161a5423487630bf610342f885e904be480471787171bce46848ac809118961a447128bf3112642d445b81b719d201d4849520180be22f42c58c8b28561cd41d886b719d201e48498c4b23424562849c05f0d2202f4712909117e605a444d8cbb0f3a00c404644ff9a360a9c3608d1b054e493402f858b228a50ac3559201080a0cac8d090930762456444990b5116e13fc2be83cf1a364934a22939f182e4984a0e544599be498460f539f80ce0a9c2f8840100ea44cc89d939f02663324675539f811a00c49638cb124c31a44a22509380be45646488dff18a6051c04680910062076c65f838b0d223db45f98893216a22dc2be81b719de01d48495201a8561aac356858b18ee37b46eb83b1028e33648d0807500be45640468c37006202f49308caaa28b0a9c02f88bd1a36162ca15840506561a848a2889311361e748ac942f0d5a1aac9008c771bda30dc1d88155017a331c66c5201a8560a9c68d86a10b16017c45e91451126226c3ce9159285e1aac35690b5249a019c37d84ff0952162c707939f18fe0ec40aa80bd2402337a27fc8b70afa1a847c484ff227e33bc65f8c9100ea44eaa17d0b51916312c254849d02aa02f47058de722363e2403a8ce8a28b0a9ca1750f19ac2017c6c28e19117a1f9c3ce91591886013441b86a504be11a4254849d1c0a377c2878f891906338c8a28075005e00c462190f11969511e3b1840b08020d3464186f70a0e1ab46ef51459ac2017c6c2840b08020d3c70c88bd0a1e1f9c641879d00ea45640469145188551163a98708a8870bdca15805f1b0a1ab470c849d1bee051c0c1544183b643faa1fc21f04422f3412c8782a87705a40ff81d4a86f07bc0f48cb0a58f00bc0188c1aa49b019c17144958d42017c449889b216a1e7424a81b7243d4496350919c97d7381482d91348fff19ec92645bd9a9a36b4a1f88bc8b471cf42d0429386da1ffc401812f112e2fac35d86791ad9019e03385a30526377a2d1c067054e50c409782d51ac2361485a806b17d622dc45e832b286e15f48928e1885270b5416c806708d636946b083a719c61d8c2fd840d0be217a412f8293094a) (ReplayFast.packedGroup 6 0x303465e8585215633b444990b51f112cbe10f85ad0bee17a42b8800b00ce2d1a419c39b165d002e10f85ad091e002c25b46a7871a3c443994591980a0b346c4400b80ce002c917845f1a3616443538ca3059632822c8c00b08be164468d46a7843e346c34f83288017002c68d458580de011c03383f90bd207ec9c190a502b208fa005c21f0b5a17dc2f48571008e019c20584010d3e213c0058dcf0d4e3e246768585179235b415a8d908b0b002c2c246a79066416c6038cbd08fa16162c28db088fb019c3ff838b040a1a3c23e82808017213c34f821f282e002c3538bcf979e35341658d4a979f0ae415a8d708d4f1a9c66582b5199d1a9e02380670a62471a33acd51056a35d2005c21f109e1a7c03380710cea002c35385570ab6374465383ab2212366432b87fe8d4f011c0338bcf2391002e10f884f0cea01c40238067081610043538bc919de33542ab800b179f076c29880b4801715fc0058780979301c48e381570546327a353c21f0b5a213c3ad86758d3e087c033917d231619d47c48cd10596333a33ac69f2255164661d8d9885f3079c8e4421f9a2e12bc17c90f50baa19d417c86a70e3a1d5c68d8679043e019c1fc8401179216444148db49793175433a84af05f2019c1fc84011052304a5e3c1d71675164634f86bf112642d444a905b1136019c1fc84010b22374c414c1d708ae2cea2c8c0610f3a118c3258591006a2f242b5943e8ceb12bc3538d1b0cf20be410f874717a237446d9867518221edc3a1c8951126226c82d90b50f3a164233ac6751b651a9e10f86a71c0a386c3a18e1e8d4f0be410f86a7105234922c8c69f006a44f43258aeb216e14dc30b84bf0b2120a610f882890cb018401881e9011d20a63a18d2a8d4f019c1fc84011b46383c70687411c22360422b82cb08922cea33ac2cb19f516161658d9085f3087c695874b091e381434f8dc11c0a19ec03385e90bee14c425b845f0ae23834102886519610816023838b040a4cf40d5421f891e087c17c8e05105212da17cc21f0d4e118c0338751095e30fc2c28c01181a19ec35c88951126416c85a868500d22f745ef87ff041222842a582f88b0b087c61f86a700ce16143ff82090cea346c35c88951126416c85a913d00d2152c4508cc48b0b087c61f87510a5a161470d8d9319691ee6009800f03a9161601a80610ea20ef4353851700ce19ec35c88951126226c82d90b50f3a42dc0348aeb097e16242c28c7b243e02345e78685178e204c3dc81f4979f2f3c409887d0c5605445984c7b859a31ec3428d9098f70b346504c3f8ea237142578bf51b9e14c403387531ba61d946e4879b186635d40a082cd145d2196416868485f319ec03386570d1e48c417c8c0d1c4e35b489e904117e50be633d870b0d72225482d84ff08f611d417c8c0490731d947104473a25601a210fcd171a3620e410f84af21e908862968b4c843f1a9c85588930a2e118c03389690a4a14b42e385cf16822d345a58b4708e612fc3098585092618ac43e8813043e08843bb48398e6a37046cc88391b8a366461d806710ca1d5c9178ca698770b2c6ba4865895e17645fa81e914ed20e66e28dc10d4e118c03386ff0dfa37246ba8dcd0cee22ec165889510721d346e748398d8a1c2c4b4888c9053011c6e0867b0d4e17a42fb845f0ae2383435c88951126416c85a868500d232c466f838b28651ffe02892068ca338ac9178cba8b2f374c70891351c6111f620583f908f9130603385fb0bd213dc3cd84f488fb056419242998a0a322a148c25f0d2a269c6b0806715723614159944284f3269c6a5408b8af63542033cd0109820a6423e859705220a9c12f89a70d1e1a4c13982790116019a325c05d03c6487a045cd1b026600d42fd85e90116050409d864b09ea30ec8798c7a8c97128c69280350d82225482d90ad226a133c61f90f318fd022e6c88d7d09461b046c088291129019e12f8291134e09dc13c869309820a6423e859705a60a9c2f485f700ce36146b88d7d0ca2128c2b8864a80cf097c14889a704ee09e4139869300fe1ad426082990b2e0b4c03382a70116346c3288cd100ba1ffc36046518d82226c3ce86511989022e0458e7a8acf4104342408b8bd217dc25185710c9600d46d28e1b1c0a159c04585a88c9700d43258db11b46469c2d4464ba44e159e0ed90ff286d1306683829985320a4412f883888fb165c14c829105a60a9c12f847d0d26269c6ce8ddf1af2051c2b38db909821b022b3c25f052211f434989a70532159c6f18ddf0b2e0a9c3b1864b099e136c376831d186d192e33d8035234e42da2b3c29104be11f434989a70a2e019c25a859705220a6412f847d0d26269c6bc81471bbe0b4c6ce82a728561a6445d84c191361e74328809119b2076c0f781e91bb632ac2b3886488fb165c14882d300ce0a9c12f864b0982340435a89a7285619d47cc847d0d7a225444d905b0f3a31646cc8d7519aa051c328447d9b0a37146718147006a136402e847c9f3301fc35a92370a2e12ea73dd2370975340614c8d0c98b300d48d744c185320a4412f84c110731a544d38d0c898320e4325859705220b4c15384c10d1e09e413b8da91b9236247139423028e225444d905b0f3a13fc34286510122152c65b944119c9130641c864b0b2e0a6414882a70ec6097c4d38deb1b72)))) (q (q (ReplayFast.packedGroup 6 0x11f42578570800b002c033820b1b72378c3478d791bbe00145fc8047050e036c1658d9d08be0e2c6f580691955036e033879b186e377c6bc86fb1bce00145fc939705ee1a3c023828707f210048ae88971006213463b806d02ae1bfc05a8def0a5a4b7c5e3400580ce1e6c61b8ddf1af20b340a0800522ba1bec6f3402da1964ffa002c67b00ce1e6c61b803b112a226c82d87a50f3a00b423d8007011a0bdc2a581db000a017406d8cd9045605f49858caa8417019c3b1876104be11ac1058dc51c2a1e6c3478c43134e19cc6c2803b1ac21a643568e190662164433ac4a518011646159814100be47e49ff420b88d6019c3b187610bd217dc12f820b0d5a19cc34786931b92389c25184a51c0e15c42ab8591168d194688785a88417097c1058651134e1a3c25285908ca333ec2c2c2b519e9082e10585848c9f192c672402d80ce4b64049802d1109161612f8dc91b9a35d434789a71aa222c402f84a517e9082e23580670ec617ec20685f10bd2097c1058585284a45743cd868f1896269c38b803b1ad240a47178ce9115238aa2c2c67b22b63632105c46b00ce1d8c2fd840d0be217a412f820b1b121e6c3478c2b134e1c5c01d8d4b0dfe128c3aa8ce90eb9082e44a905b00ce082c712879b189600ec2518e0b218e16a4328420b841611ce033857a8417102c200834f00ce33d41988b28840b1d4435340938ec64ef2034c67b0d0a024c82d864f1f21002e00582050b0a01a46fb820b1bfa19d42394737859635f233ac0670d1e35f416682cb056a2fec6d08d5922fa1ffc6ff8d93195d11ce005870500d2002c10285851bee19ec34f80671afa0b3416582b517f636846ac917d0d5e37fc918847319b9082e6be82cd05962fec22f8da080d31614033820b09b2136c0348bd11c2901a633a85850416136c033884f00d21e6c45d40698cea161410584db00d1082e33a80670e6e082c3cd8c430a0e213c60b420b8e6e19d4102800b091e019c5978d851886141c6418f391ac20acc1588c0104163692597c6750e6e01a6102884f0a0e1a7c0338c87104e31b435782cd05962f64637917d2462324462f91ad00d1213e102800b091e019c79c884f165e352c16682cb17d2082c6a64b2f840a002c247806705760ad415c8bed1ae2082e036815304164e0a427cc2b056a309a39bc585109e1cdc6c2484f909e161433a82050016019c3848507091e1cdc6418f391ac212c415887531b49213e2c285070cea019c34787371b0a213c6418f391ac1213e2c282050016130403385e90bee0acc1588c011b4a117c3ff8e1b0af232d42ae8bb8904f320c63682b518d119d62c280670a0a19d4712879b1896386439bc69f1f1919d6369800b0e0916162c28dc48417082c2584585801636f410280670a0a141c6e68c731e7219d2102c2051a0d087e85a846304b222dc39b87790daa2d02102c21f040a00fc0ba800b0982019c2f485f70b0a1a4c2bc88270d3e213c6b78dfc909f46bc82087b6904f37dc70d84d90aba2cf22c2c21f0d021b4c102803f0016161434f86bd218a22542ac855d20b61c248d78df30e9a37f22c2c21f0d021b4c102803f0016130424780670ec6102c3b083f91bee13644b190b7096a209c4158047114e0a1417b91491c32434c192944723ea358210fc2050016019c1fc8401043e37dc34f90c50ab215746f98dfd0ea21d3459745679c0e1e6c477421f843e081400584c10b9e16142b3884f1c2a304e0338bd18f36310a427c06709b62cf42ae8e1a8acf08142c28d410f6e159c5e4458580ce0fe420087510e9a16146a08bd1109e38a25e8c06707f210043cd884f18a9161603383f90802213c710420580ce161491785f70bd208142e785709793019c713879b189d0816102800b1a211ea601d87a8965f3804427c4570d7f17545e342058b0a081442742098a0a3892103c5051895081626c84db040a019c028800b091e12c425a820704121afc85281a7267a2cbc6178c1f074e141445d8c271e72312a597c0670f36054c2838c868d7f136c26c806700a21afc05a806d11761e6c68f48bb8a0e305a35fc067245e01442f486bf0cba2f6c142420980a2019c2f48281035206ac5ed933c840b019c005848f0ffe0e2c3478281188e12c425a8209040a03c40d4484f801613040338b408d7f0fe42f480992766037c11f421f8016087a2c2c00b0982123c0338caf109e1afc2c28b3d117632c4259855708be32f245dc067165a1d4c2ea83cb178e330235fc00b195e17a42fb854b0af23c443a88cb50d7e328a427c06709b2136c419ccb70f36306a35fc69f0d7e3e7460d46bf8cf6019c3cd8cb7194213648cc88ba8b0b002c2608caf0d7e1614658806710661d3465a8d4118361e6c38448338016123c03383f9080e0e6c143804709691afe03383f9080e1a3c91f8cb709b22cb22c2c00b0b5a087e24784b08017019c10f85ad0016346c34f8585245e3c4468390ab10c2224c85a8f89192a1afc65f918b193a22dc11085af168d1afe2d6848f0be217dc39a857f0b422d2a2c2cd1b0d3e002c10f85ad091e17a42fb8571109e2cbc6e786bf112604bc85a8f8919aa20cc2ad8ca70b0a12da419c5ad0bee17a42b8806707f2101c25b80470b0a20cc20584011792471c0ab8c62965f346c005821f077616b42fb85e90ae21a7c59785570ab2) (q (ReplayFast.packedGroup 6 0x1d4ca1c4093837248a2045c517274d00b62828e1880171ab43824005800a145c045808102ae002c35a807f20d6171c25d400b8016055c0458005005a19dc0498d751aa2017c140886906561b246e64093800a002c045802d18b2416c44a8bf319e900b66e28d851ac200d434084d9028e00b485b400b811600140498dc91c2a00d433d800b1aca3624102c2bb0d42051c849400b8126097c3b0876302ae11ac0058e250d5a19cc3498e270116372401a8e15000a019c79c82051b12321c0a3805b011a1e643ce905b113644d44548e071eda1d2c5f1400b8016024e105815708d6022c00285170982019c3b0825f0f361a3c04992bd134e1ab423984db1886312c6158c270cf60eb2239c25f02ae1a3c4d3808b1b8a11cc6ba8d5100be22c2105c157000a145c26080670816100412f820b1b9211cc34786ef134e35d4102834f1aa20cc4591420b82ae11ac04580050a2e13043b0825f006a082c70a868f01264af460989a71b0a1a643568d611c3209e619885908417022c01a808102ae001428b84bb0cf642b4417905b0f3e2254102820b22b611f2105c67b040a082c9228d64841708140ab808b04be269c3498e2711523db43a5856b0c9e36a2102c20502ae022c12f8d851b120aec3478278840b055c235808b000a145c260876104be0b341598e151ac2024c35a92bc8117055c002806704be022c102820b180a2fd43cd868f08fa2f544d38bed0d36334c5f4420b841611cc68f847d88d6001403387630ec2097c3cd868f134e19cc34c86ad189636346698d6888e711ac3b1876104be37246e6868f0d5a19ca105c0050a2e1304033825f041637243cd868f012630cc4d38d7505ee354415a814506624322105c69b000a019c33d84a70d72225482d904508e6431c1058bc9245e20ca239c0670bf617c42f485f70acd082e34d80050cf61ae444a905b208a01cc023846b0a2e1304033825f0b520004105879b0d1e269c6159195184d082e1fc85e9188e082c2848c86840b022c23580050a2e1304033876308161d8420085e90bee097c70a8dc518021e6c3478c43134e19cc6c284db1ac21ab40a28e19069e0cc451e8b23094e125c05782b11c0a2e245418da50b6208142b88b868117022c68d8d0700ce15ec00284d90cee1b4c23585170982019c3b187610bd217dc12f87050d5a19cc34984731a9635b42538d5d0ae250a42ab80db10562cf432688a70e121dd436e8365174d11ce3508473056a364406d84a71b01036e06d942888e71a8435686770ec61af444a905b235e0004a1381168117022c0028067180230245fa867708e6436444a905b235e00042bd8be917da0ad408b832b0d9111ce60086a10d3a2fa4608807f20f9082e0a980bd21c602d401581851fed036e82d889521b1022e369800b8dde497c002c00b1a22022c00286751bbd0016045800b1bbe022c0028dc5006a344403380db0af636946c28e191ac21a941988641094607bc70240db9a22022c06d8d85000a38646e2820508e6386c6b0805f117a1f942518bea81b7361415984731ac100160458d11000a11ac3b1876104be1ab433986930dfa20e470d408b9a22001400587630cee022c06d8db91b9a12943568bf50dee0cac14084731aa1036e0458d110416036a1b7c06f1009036e00580db1a1a019c3b1876104be11ac2528c090d5a19cc87a869306dd036e033820501b612945f684730b0a0dbe2518c0d0bd217dc2b88bfd0aae2d1a06dc0050cee002c5fc80db20b6225435c869d284245f46f6420b81163444002800b0416379c1b782051bd61d9437e8dee86df002c0408d9d059e12dc6f3806707f2100437e84570d7e37ba105c08b1a22001433b80670416081423e8e2b0af635a4350836f0946382a140c2bb050111f63b186ad0dee0cac239847d059a460223eccf50503017c08b420b9a22128c040808b1a22019c87a82810d421a7423e905b0d82226c3ce820b1b463574707864b2316337a23ec08121ea4692140c08121ea0014140905b112a449a140c08121ea11ac002867700ce1d8c3b083f90802097c35e889b0f3a082c70586ad0ce61a4c37e852d1052165a105c035226a431c105880705023492045c08b19f50a06033825f0d2648bc23e420b80ce36646d18db1218e48bc651420580ce1d84349922f0409022e6888157094a34440ab869b000a19dc033820b17ea0b3435e8893025e022c1988404841734440ab869b000a19dc033892504160a045ea91ed181a20b403384d30b520004434857b17d1134e2518bfc850319dc492869b0da6019c166915d112a416c14091ed1a4a0dbc2518d168503019c20583f9064a2f9c627868518360e2c140420b9a22001433b892502ae019c87a915d112604bc269820b17aa14e4195833112ae309a29cc067080a15ec61344d3a1ea457444a905b1a22055c34d800500ce17a42fb9405218a2f749178b47094615c2105d0f522ba225482d8d1102ae019c10584a317fa431c2ab8bdd245e3032110c32b0662255c5f4420ba2ba226c3ce8893115a225482d84611a22055c34d80050d8a1bbc33b800b00ce00d485684d3041628bc09d89690bfa1de4110832b0662184c289853912ae2f34923447d934e3272105c40b080204cc0aa93ff011a0d4c02d895718d1055e0058d0c81b7002c6dc85e90bee117c6f586851956) (ReplayFast.packedGroup 6 0x19c0498005239a2ae4377872f20d248a2049c1830016082c6d0800528561a646fe80930e6e4672049c00b03060014a15808b1be637f433c80931bf6225445a87230e1637fc35886b31bae35649a68d7c8417022c00581831be6019c00291cd28561a5455c85e90bee0e343ff8dfd0aea32bc914855b1bee19e483480938d5a1abc3558dd7287a024c6ff418380ce00148e681830e5e082a0c1c067000a022c0c186950ffe17a42fb85750415060e002818304171494914418381160014a15854b095612740c18bf11b4a368c6d88d9d0cf201840498db30d561acc6d68d4d116235c20c1c0052856060c35986ab095643d410590f11801082e00284ab21ea50ac0c186b30d56127403391cd07f2101c1cd819b04161b04449812f043e35546f389231af1087e67d800528561a64449806111361e74097808b00ce507c10f8d6922b250ba10fc8bd1aba07bc53b420b97f22fb46048be900d622c20c1c00500ce473484b808b8116002c688408b89520012016c57d0266466a005c005011612b401680052856060c10586b3179e060c016800b00ce00148e6820b0e5e1d7c2fb85e90fd250ac35986ab0d62145c55c86c1112604bc67d85bd20d21dd43b990890a322cd41e08a6e8417060c00582810009081e20e902f1459060e005808b000a1a5403385e90bee117c105400b80ce001455c869508d21d8c3b092290016055e8698d9a8017001491480671572366c0029229011612b400580671572055c3748e0682af001434a808b095a50ac35592290016019c55c81570306081c91787ff0eb5055e002808b094212b4a1586ab245200b4005869900ce2ae420583f902ae117c110875d043e49ec3b98a290a3a2d120c1c005011648a400580671572156c0c1845f0dd236a46b283a91ed908866b88d4b0752365210fc2b505963532103c6e9196d055e0ab81838dd2389a0abc6790d721ba44498de31aca3db485a806b225d024e385912f21ba1c8a016c08b001600140338695157217a42fb84ad1c2a00b422f87ff0aea1ba4914402d8116001429c8ddf28561a5423487630ec236940498d6121a600b20a1c72f0735024e1d485051c3e1aac70c408b800a022c1038183040e019c002869501261ffc8e6838d0116002ca15869915720bdc23487630ec2055c6f18deb19561e6c33c8031186e050c6bc82cd040a1aec6aa889721a6200c6f3836d109a0cac96e8c7682af097c0028695134e33d40028067239a081c12f8695134e055c0a185f108d217a43b185fb081a1c5c005805f05264892103c067000a022c0058ab905ee50ac34a825f180a2fe43cd89a70d5a2f545f68c0117d230240a282b504424322049c08b000a1a5423487630bf610342f885e904be024c5fc8bf1134e1c5c5f483a91821024e04580052856024c35a8d0c8127022c002809303070a446ef40938286022c005800528561a6403390f501261e6c0c18c371af236746aa802f0b220ea41988ded0d56379a0c1c143000a50ac34c806715720bdc34a84690ec617ec20685f10bd2097c38b86ad075a087c0c18d711b5a09e46a641838306352c36088971136200c3ce83710782001a0c1c05f075236540c18e2e8127019c0028ab905ee50ac6f18d891aca1ab402f81831c49022e24785170972024c0a18061000a022c3b184690ec21a54869800b00ce081c87a802d0a0a38943cd922d1895082665c8704840f145c3b1800508d21d8434a808b21a61d4c38340938ec6001423487610d2a134c045c0050116123c005851700ce2ae470a86e90125022e0458473000a002c03391cd00c2055c8d08143011a00bc103879b0411050e0058067028e050c6c4879b1855022e00580052856019c8e686ab011601840ab82991aca352c3cd8147043e489214cc067000a47340ab942b0d56002c1498cfb028e46849ff4293800a1a540338031043e1e6c7b68cb707521ffc6d4421f800a1a54033802f258e1ffc1d6408b800a50ac35586ef08c6002c34c8067239a2ae417b8695180a2f145f68be918221e6c12c82b517aa0ea40a28bf1071a1ffc6068bdd0e1622a433c8293112a224c19688b5111a42d439188b70aaa1624280887310a1002e28b800528561b4c04584c100162fe4033800515721b4c20583f9064a11a434a942b011613046008677053202f45f68699091e159c5f4847d056a506c35586bd0656304444983b1043e2f7c07a8cc68acf022c26080050d2a11a43b1876109a7434c239429997da30043b1876117b250645f486b521a60a645fc44c180ce001455c86d308160fe4192942b0a72134c35784c10ace31dc6ef8d791aaa19dca0c456789a6019c0028ab90da6102c1fc8325098250ac35586af0d32141c6348c911906209c03586770d7a224c09790b5095a44bca0e44d380ce001455c86d308160fe419284d3053213060338005239a015423484070bee097c26044d38a72134c6f3453989420012269c6d300ce001455c840b07f20c9400284a100ce473402a8469080e17dc12f850918ee13060368153017a436c05a90911c0635240b942998a0e0a6223ecbf908e71414604428180ce425c8e6408b8da6022c14043ad984e314c1d48c2e8503145c002942b0016020428b84b884171ffc2ba41578102102c206840121ea0b349e3408b800a50ac04586ab0d5e1b4c2e7922920de))) (q (ReplayFast.packedGroup 6 0x19a385d00b19591b3e84a86c9a0ea18aa35fc1b728211aee59087be8d4f425425f81150a3241fa352c43926fd1a4e30485c30ae11a160e785a6867b1cbc2e9833c8d0703c48184675a53a158a327c0f309ed19360798c5082af055c7624457883e0f2c88c43898c36087429b838927ad050e22b83fb0285192e30580f30481190e30592ea8aff14c42bf446f8bb211ba320c0af042d18fe20b90a28c7b184c28c927c8c7310f496a4633879e09bc1ce446f88de4a1c4e545978ede4a022a9c6db187111be31a89b508de1dc42a9859688df18e4002863508d211bc499892f0c2218cc40d8821201e210c840862d0e3a16bc19e892c8c6711bc0028633123e105c1df8cb288df0f4431c8029003e064c10881d90c720f44237896f0c7e18f438e8c190c82020400b92fd0cba18cc142895d032634641fd842725b63fdc06385e32026042c32586130c85192e20b888311121ebc4118cb3077e258c46e851f0295190e234862d0c5e055c3f1851f139d19060c993b48c7f18d431d85968c7b18e420b9081119a233c421882319660efc319896727fa259231cc417000a197400b863d127218cc4b683bf1966206c410900f1086420438e89b507a2064c97e9061050a255468c895d0c2a276c31c89068c7b001431a8933135a165c1e8863b815e4f2a31cc51f0c5d08be0be822e80af007c00b90e100ad18de4ed9047130d18d63b9852d0c8d180e21e92348c030ff418f45cd887642f22dec6832161161618283008b0710fc98c45678bc63fda2acc4211f09154e23584690bb202bc25b453d8c2a10dc746452f887e404a291c5051ee1148681d8c0289bf1c3426ac53d116511ce12d825d0efd103620f9414880f4aac51640058a4210342c18567000a277c239859709aa101c4ef822b08d600a400b8469096602bc48981a702fa3b4226ac5670b060014290822b080e135476185d923e513564ef817d0bb2244a203c583000a16f205cc5531025001629080050ab2343c68886031eb50016002846b08d214bc25840058a46159c20685210456005c0128101000a02e423985cc81733d5431e8f64800b005c11580250a46040420685210c0211cc2c289db081a086c23480d309be036426a88eb145a238c46188cd084a3ff44bd897d02ea154c46a88130c660f4430788dd0172409c2038005072d180600b822b004a148c08085670a4217364e788f901a614b4741458588da11bc4778e8f0c6e3a422b3c5850b9a159a2c2c5830b2e173c23584690a6212c22c1c5211ff2160c4ed846910fe1ec48078bff145a031c369852509f1160e206858310fe1ec48078bff09be28b22c1c5211ff114e62ee862e881b160c290840d083a00a400f801708d2009430085390b0a21fc7fc853113a6240425f878901a649ba29cc6010a72160c290840d083a277c4e786130c5e21fc29887b10f1223e2319c46b08d202cc25b46018a4a160a29cc5830a4a152c3198521081a08ac10d84690c1a1804309862f10fa21fc3d8900f12f62ffc8c68a2d0aaa156c40984d70a7237046df90268c67160c290821b08da11a42f1860f0c0218bc43e887f0f62403c4bd8bff231a28b406386d309fa18cc2aa855b1026135c29c846b08d23f847ed850b0dfa3f7a319c46d08d2183c29085e30c0218bc43f900f145a1b4c3d88bff018e13f42c28583139e034c29888f88c03160c290840d0b7b14c42cb45858b9e16122bfc46b08d24cca206c57f081a11a431b863d1a0e341481345838a4215fe2348f428a47148c2de4521883a160c290857f0b5a171c2ea85d90b9e279c48989df0a6e1802301c63b0c6a409a300d1ff02fa17de3e188570ac115fe2c185ad0afe16242fb457f8b0616b42bf85f790fe17f22bfc51708d21ec45ff80c7201e28b436984f90b0614e43004575883e116a29cc97d0bb22442290c5830afe145c29085750a7217dc43f900f145a11a43d88bff018e1b4c27c86018b9e273a2fbc5ad0bf915d62c185170b9a16f44e7453993be275c30385388a4315fc2c185ad0a2e1074115865d08d600a400b84690a9615d443f85f70bb217f40d389d70b2e244c09991ff02fa1f244678a2d0da647842908041096a02c41428eba8bfb184c31645f78baa160a2dec6030a71165e48081511359162620e87b1201e430c5ff45858f62403c367897a8b07145c670457f89b6136423e45758f62403c4bd855d2319159e234846f0c02159c2b9856b8e3a05d46d5456788d211bc9fc45598c7e34bc31f86330c7234c4813453988da11a499084f709a71b4c260c0c708fb388c51644738aae15646d5440d88d23d321d6c5f524210ea633d874286531a7419442c582b2461214cd0b5232d0a4e100914685233c1479482bf1ca50a06211927084f3187c32142219e52394c09d8e9e843f1a043d4420b9dba3b6c3138ee48307060c76c85831ea1060e2c0857f1dc5055e0ab8ec10aae3b220abc55b0ab23d22049c5071d45022e1608067058a3efa033cfd5057a3f2a005c25f0ec21d8c033800508d22ae434a942b0016060c1058da10116152c9148d7d1bee055c23487630bf610342f885e91ab2024c38b83a91bfd024e6ac943d075222c46ff86ab1bf5022e0c1800b1bee060c005820b1b42022c6f980052856019c049922f195e07b410f8dfb0d5a1abc3558dd7287a1e046ff421f8306) (q (ReplayFast.packedGroup 6 0x483a4cad013130f0fc411f496d873a2ae496047138d961bb22f5c05b0bd5159638985650e6525a62ea8754801b25ec0068bfe92cf14dc308858e92cb1854745862a92c705548794005800a405a4acc005277d255600293b2927300149f54933800a38b2497c005163124b60028d48925300146c54725800a1c92492c0051c05248e0029376923f00149bc4875800a21d248cc0051a9d0bce00282f2922700146ab489f800a227a488c00512b124360028aba87c700141f14711800a1c42483c005257924060028c6091f3001463848ef800a4c920ccc005033123ae002933091c7001483948dd800a4ad246ac005188122f600290d68ce70014339402b800a00aa161c67d058600cc8f492449177051c91345bf808a01bc0b481d50b7e06aa19ac69d10c1019619a8065022d22ce34f91b88d03051c5e943058d0201041829352916301048e148ad8a3a3fe2453c433082a08cc3d88e3d1c71223620183f5072d22161608b6881df001407180ee90e700140759018906720cc4398b450b662d0a439c5b50b622d22419ca7114ea16bc539482d951e2ebc5d985b1152515765b885b514fd11be7a3855d1ed50ace9e0846f1caa0acc78c446f859a0ad472442b186d2492200bc857107d00162378017000a444c43989f0800b0ac40028939110a16b4446882d10662212446c71d123222343d287a98f52233a446c885000a005c48689290b6616d44de89bb2476266a442c01713962464426c7e30bf91fce31f851f0fe520ce48c85b513c920168d5887e8cdf048421f90708ccb10fc935465d882e3afa327c6210a5d11ae2828f58803f042c00f43338112053a012c43b2079007e1999186802f4a1c3ba864912da005c32e90fb07960a1c00f846b016a19943ba802520f6193c72e466b81e20c7a2e6c5310e0d0096947802488d714c433742bd883247fa012c66b057a197437680250b990af6292866e85573de415582bd05820aa47d742ab88d60aac7d547bb8eea1d72337c0250eea1c1a31bc681124918d63ba8f7a8b9b1dd4381457f9ac6057a236c00b063d11ae7d182af1f8511a62eb8634804b0094158d11313e1015e3ba8280805302b49b740258562015c208805710e611b44ed851908da015c235857f12721b4c3b789db056200a400f8469004a03644c3935712aa185420e92811232073c84e81b3086e1f346f48ef31dea403c034876c8aff1dbc335865d002e108c83286ed07fa1174078831f07a60f2c143402580ae1dbc2368017004a24e42bf810726ae255430a8bff25021efc59089188aff0ac4741446b80ae11b44ed82b1002e0094483851f10e611ac11580d3020215fa235c4430ede11ac23488050c2a4a0448c909d201621f431585ad096115fe23682b113b6241c28f846b0052007c23484b10bb2171c48c81d513d606dc73e44118ede1c2202bc411139618dc2bf8907000a24e4211846d13b6147c02b8469056211ac25885ad096a1be4377866b0cca007c37b843b0c2612fc6e18629130e21f4818882f05d6211c20783210a2a19bca01810b0b9915fe23482b108d618dc25885ad0822272c37c846d13b619ac332865d0dee10ec28c861324fa261c426883288230ac423689db0c6e1be444286ef08d611a425884b50b5a2234318887d10fe222442387b1104615fc483836306d60da44ca896d130e02cc17589190c2612fc28a940d0216255421f834d078232cc16a8411064115fe2bf896d06be0d944ca8987114e031c3dd48a78cba005c8f19370911b11b428c89da910b3c9c28f89070afe11ac234896d096212d42d680af12320f142298821108617f231bc46d13b6146431b47bb81e22b7449c46379eb60ac6309846d110a272c4da86fd0df61eec28b888d10fe222480788230c6e10bc4e58665003e105c3b487bd089e1c741de87d704de25b43c282cb05623ef2446c5170c5d22164da841f0dfa19ac33292710ded20164e589391ef625523ddc7bb10e508be2da822e8f7719ac33286f70f76107c4da47bba82a26d2327c90706c22652236c52508da1dbc327865d08d6005c2348805110a33842ec84b50b5a173c48c80810e121ba41428f03127225b44f2841d00ce0ef43dd488588da4d44439480588da21cc3b7866b0cca0a0437b446d8c9e133c335866508d611b423488330c1614949d884f70df23f747f18fcd1fd61a7c33d88051e061e6c1539043006a39cc16a86f71f720caca0d4219860a0862402c67b00820b04821464f88da11a428b864f27622014419452f824214ba427c76f20dd20163b7906f0c9f201428b884f0c9e24e2439c7711395213e28e8906900b1be442780050c4e145c2358469100a10744e5843d19c217642e784b51232279404087bb136a0ef4842484f8a2e0014313895508d611a467085c70bb2173c25a89eb1232279404081b512fa05f4906464f88da11a4327466f805219bc81b837c909b10a4078823902c60c8c92082d90ffd20e620c8307046520ce0028938905f002c20583f90641193e305864e905b1824993482b882a503a341c4290d0520a621788c6904f3e0431548078a021e823ddd1ff02fa1eea402c77100091f9642088828fc722243d4c8230c7d1e963b890808f13154440947818ef6113a3bcc6130e87146431747378a6202bc0b047178b6a18ac42591fe8117178c2bc40678116) (ReplayFast.packedGroup 6 0x8c21e812704ca1be400f891c84cb3c7c1978ea4837706ec210928707960e620ddc26304be108418f80c715b61b4c23e8926804b260c131825f004a2b6c80184290fb1009600a8983138e1b4c131825f004a19ac49a847d018e0c7c21287d8804b1b4c45881bb11ca105c1b5876b004a256a0ddc36306be236c20b876b004b4d7c46783bd0f21008e36980592066098467a8d3106621be43e34015802a271c4c18261004a23c4484882e802b260c131825f08561a1c1328015126a10a456d831f0da6031c07e937b1196210401188d30ffa243a011c6d3077a0f149af88db0ffa258200ac687002a098c12f802304560b6c21281bb20050996132822b0d0e0054131825f00460d3c1f8866c869f0994115868706560984131834f0c3a444c20a826304be1ba41919003018e26a411987b11216240a30ec25f265a0c8c37c86fb1ed23c347448f5b028a2212132c6670cbe0984131867104ca24d4111842915b618741a782f312131be4698461d926a10a456d86d3087e187420b891a8c3b1874484468784c6097c33589350d0e105412f8c0d26d2206c4a8844e8d0f097c131866b08862f341de8425073110ae4c1842b0d0d246e48d936c8d0f1a1c1eb896a92370d5c40d442b86d6240c131825f0cd6246c20a842a9237097c131866b181a250c48d911312a24da44a6881b0b89250e12f82630cd6097c1df893526da4da440d466b885219aa48ecea106623a62485c87f115920ae30987bc8273105421986151056114409c8d7291e310ec5f148e7882a37e246fc35d022222fa458c431132122be5fc810d1be922a62d783148fb30b6c4cb45c5883a1dc41df844e85b70b6c889893513521dc420a8443085e22bc1de8bcd077e257c4548ae508a2276c6fc871d103620840ba87b1201e210c5ff85c50fb22692457c42f0ee2105460d8cb3040e4f8438e881b0da6031c3d88ff502ea22bc4ce847f258122be20a825f0a422f544b947d98c2218bc8618c75133917169a785e30c0e17144ce894309ba2c522e2c1c70b8a084c2bb84a125190b6e3ec893517ea268416d8bd112163fd43d887dd903618fa16dc415085e1f747fa8df90f62206c16d844e8fbb10bc20a87dd089e184ca0547dd8fba250c217841504c20ef41df895f11521144410884315ca4ff42ad89a50b96071c9cc48a997a62f6447347dd882a10cc30a940b089e114416dc3bd17a6239c16d83bf12bd1f663b88bf48f8f098c1328d211a46103a343d35f12d5152621983c1180911be5fd845088572f745f5891c8763097c8594303882e1f643b442fd8da64dea0d2c6d315b5009e5ee8015004600743d4935f01fe0f3c17e81a5004e25cc1b488e685fb097c7868f35179e3a22013c0271e6106963a7935e804f00744d88027002a069475e8bd10a9625cc67c825f1dfa33dc67d8c09054e1a1c2a4890b124e1f74457872321761c3c2158f2d178a40cc17e8bff085a1f1a00ec01d079e4d7a00ec2a704c20074013825f1812444c181846f0c121ea49af88df1e6a3c3c7988efd0e921a1c7998f2b115222544588f2307624d8476a88311e49237e9af83bd12fe237c47e842f187a1b4c36d8c0111e125fe1b4897f17f632ca3d4c26104be464a30ec7a926f511be889935f0c3a1d4c237890b12e626a44d083690b6a3ca230ecf3512e60da4237c46f11cd0c0e9af865f0ce21ccc2a5801504be008c3a7861d184e040c1814c278a960a9c23f826104be3c3478f8f6923b23d3230ec26104be0b7c30e815901e64e94384461d8cbe19c4399854b04be0c0e30e856f1e1a3a247b48f351e9a0c0c6184c1f8c2a427260dd21d089d305e20a8f77240526364bf835b1319304e30a844f27c2206441080c72016210c124862f0216304628b815c981b0984131843f17d930262098972980b06cc30d898a98032fc42e7847f27ed2ff62da862c97f7208442188ac97a3242c5e889a0936349cc4d84bf98c2a37625fad11313512fc62928c9a97db04841a64beb84be09848594be98a56058a5f3c3d326bd2f8e131826508422b6c9dd840e8cdb06ec56d446f92e619b432f8015004e19c439981ab1342190c4ce848d0dda1b6c2378ec697bf3bec7238f19055a3c1a5eec3d726bd19d61eb867497b30f5c16dc0ad05b52f569b4934697a70dac9af895e92a310cc4a846bf8b621afa5e8c17d124d2f3e1818972979b242c1e0899687330054013826504be0e641cb872f034d2f261b48e7e978b2f1478483031e592f1618483071df92e9e06a80d315792e261a9890d06992e1e28c8a1a96d30d4c9498918969300640078100968b342c4bd498b9316091a59ac2d522112cbe218835b27252c6621983631afe376255dcd670f7d2a4e64c851d1f612a3e28f940e950706d42d9831494eb10fc090824c94e31dc451ec6db13b527c625f851b0f5e21043c7814b09c6144c0408471091e12da4f5d07511591ece3d9814e93cf404c8db889e8b4b151c0e585a493cb008400d895493bf16cc49049db882e4abc22849d7882a034471d93e68ac716bc29b862b22e2158a4e9c3d10421273e3d8900f269d272e8058ff2937b187c7fd800504a126ee91e8246936b1ec4807897b20461da233ac0ad042d15b60be8674863706d42b6431986320c6c20749ad8152027401549a78d3e19ec35c404b817a012c002499b859e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x154743802f02821e9c0468f6d0f3a226c8ce8f7303a21ba41aa40559ea21a7c04080551dc6078c0ff8f63097213b417c854b245107fe166869f001212a44788f591eda0ebc9314055859a00240298169009600ac751813b03c23d8c2b481ff00aa48a20f0cf510d3e020400485ad03de12e404884ed0f3a0744060c89b233a3dca003c2cd0d3e00240f08f6303de426c449889b216a1e747c4850f000e3b8c0608ea283d30b4c3ff41e1895211aa035c06b1e6503060258e8680d712747ac806b093e3d8c35a82cd11760984004805303de079479f8ee302d22f9401582a520f62464991406b80d6023e1668f3280d712747ac849f1ec61ad4004806b1e7e3ccc45d81e51dc62f9420482a524b2404a035c49d1eb2127c7b181ef11763cca02dc0391e15015661290a480631a543ff40099e663d9c02d8ea300123c2c018806b1ea201542be84ab1eb203040478f1d1e72148a047c2b5011d077622f8f3e81830a9c16a8f1d011f3e5445b4055806212b40358f5100620024785869500aa016c7518f67011e48a406082a705b20b5479f8f1d074e1b0477181dd112503067b38f511ec61a7c76580c11dc6060c7c481e1106e226c8bb8f7308be3cfc1088e9681830a1c1428f6700da34a469581e9238e109412f875b0e4e0e146cd86e9120242a4095824b018107a67b180af03d23cfc1658529106507a6057845f11a23c7415a87c71065023e7b3803109563d640358f511ec61a7c02d8ea300123c2c34a80550a96023c16c845f050a3dcc17b86790d7222544498897116a42d440187231f121c3c3868ee3238e080409988d11e3a0ad469390c906e20cac2188417193e3c7419685030a022052047c54b1ece3d8c34f8f3f05960be43608ee31126023c0eec0b105aa02cc8cd8f1c811f425c143406b894200c67658e59006201ac0478f51093a396478e805f1ece0b340ee408f9cb201ac78e805f1ece0b347658031011e07767ac81472449023e7b382cd011e3b2c0188f670952308c7b1408f9ece016c75180091e163b2c018806b1e3a023c7b886770df63db2047c6a100be015419888690b2219dc7438f6d09e20c744b1406b9ece0b347658031011e3db433b81dd1ee21a6c0358f510f4e018435e814711363d643ce84a922ca3d8a035cf6703ba3dc434d808f1eda19dc16680091e163b2c24e86bd1eb2226c3ce806a83bb023c7b68f67059a0024785805b1d463b2c79c82d31e7e07a405d82cd0d3e0ebc432408f80123c2c02d8ea31ece3b2c0ee8f711e720b4c79f81e90df60b3404741dd9ece0b348d08f67059a00247858ecb00d63d6424e84a91ea23d8c030916480d70b340a3850501223d440f492171e7d002602d8ea31ece3b2c01e80330cfa0b0478e806b1cb20c147b6868d03ba225484182a100123a1c17b804f09e2258c3898f5910c23dc20eec0331e3a3d9c16081dc860b00cc78e8f67058200f42de9083112a07768dc869b24b23dc2035cf67058201ac8418895094222cc7a8406b85820a8400485bd1d0e0bdc7b684f12229016e0ee806b1e163d9c1608ecb007a016c2f58c35060a1e643ce8e871eda420c44d868d09e2002417b871324363dc2182cf6700d63c2c1608ecb007a16f43ef879d0bd50a66007907a80d73b2c035803103b901ae03581dd9cb212847a8850709563d62035cf671d9604ec03a81e903ba3cfc771806b1e3a162c3f3879d27fd01ae169921700f61e147a886af00d501d6166807501773d4424e808f91763d6203ac13b0f4e143c283807480d7143c7b840399e6600ce0198e5900723d4403584a11e9501ae047806b1eb1023e0478ea3006639641548bf71ece474c743408f985a3d9a035c0331cb200e42528f5080673d9c0358f4b0d1200cc02f86a1060a21a410280759eda3dc437d8f5880d700cc01c8f511ece19f424e82051eb100e60358f670cfa023c72c8033040a00e403a8f58811f3d9c354890f1eb213147b380759d0e19f4354806b0552349c4898e590066246c097887b080a3a8c1958155017a04ac03a8ee3053202ec047491b8cfa44b2489c67d0552468c488c12f23ea162c751490f8d520aa42838ea31ece19f488684c5112647d474348618d3609840a3850524261af47a8805d11363b8c3ce804b01223b2c0f5916d0b2a3d8a3dbc69f0f6e21844498ecb216a0dbc7c48ee2921307ac0f28ecb00963b8a294c5292209240e127824d0bc6261a478c5691971131616084c487ef089c46e83f691cb473427c406780ce3c0a46fc17527f6233246dc4150ef9055e97e922902ad234e397902c83cf1054469936d03ce07b49ef8ff291a7105440c881b20161ec47f981e1203d22c680790809143257494d48858a3a237a3f4c60717e11f1e3b989688f2b16bc4b3431980160c6231cc41f0c711e4611290208f03017c8ac46878c2a31321b7c04506dd169631085a48ce3004c4f2434f83fa2282147c3fd069d02ee15480ba84b30964147466d94562442333c60712f1197e0cb8f9a8c3b109c4ac442b8016398a205c41b0f2900e601c8c488733174c3f4438780160e1a1a7c40b12250cbe0ca8d1885b710cc158429f85d60a7a132c35d115d06ee8288ab90679049e3c0862c804b359c43e401f81ea3eca00ac983002a00942108adb04c6097c18f81bb01e249cc00f40238a3e14f200fc98904c2) (ReplayFast.packedGroup 6 0x416c85684ff112642d4130867b1a4e3db429886fb1ee21a6c0178f5109463d8c89a8c071ee63b2c345803102823a1c86d804b0bf100c6004889520b6001c7a58f670cf6301c76580390002396401a889b0f3a17ac751908300063c7413080911336242479f8e8703d22c6c785402f806a0184575808d0a1a142c29b8141241500b6046805d20d61654771400980721b047b34003800e3d2c01c8f670cf649140008e59000e3d2c01a8f670cf608147ac80031ea2128c7b180331e16097c02f80391126226c097879d0b16487c3c08ea312123a1a001c0011cb2017c7b386a1000e3d2c01a80391a4e123c1dd84b70006224c44d8495075204bc85a879d1dc63cfc2c58aeb011a080c0168ea280073d9c01c802e800300e47b380071e963ccc0018f1d00663c2c0008f59094a3d440049157182a07747b9400980023d642528f511ece000c78e86a11e6600e40038f4b112600fc488803b1d0d00060008f6d1e66000c78e80331e16011c12f8f670d4200e40038f4b1f3a00c46168e871ea23a8c0a980bd0d220c740399115220e13cc30e40019ece000c78e86a11e6600e40038f4b0cf61af4a0c889511263a8c82d806d043e3a1c8fa8153017a3d442528f59235e00048a0811680073ccc01c8f67000e3d2c03880030d321a7c7a884a51eb200247b684d904323c2c16a878480133d9c001869f1ea212947ac84a71ec61a6c7b88039000e3d2c36586c1112a416c84190451d0e0024785804117de0c042d484cf05ee3dcc34586ec80130b543cd4003800600e40038f4b1ece19ec35e9043099e00fc7ac84d91f3a3db47438009094e3d442838ea32376445418e8f0a8013001c7a580391ece000c33d86bd007e3d6444a905b21063d8c3288f73001209ac785403f800e3d2c7b3867b112a416c23d854b112642d401c84af094a3d8c7a88651180e3e247b98ecb1dc607ec12b81690fc23c2a001c0391ece001c7a5803b00823a1c78582d50f363db400184d91eb212bc25281591ec61edc7a840038072001c7a58f670cf600ec74380411e160b543cd8f6d0d7a225482d803f1d9648bc7b9800308c211d42ab84851ec61b1425384af1ee23d447ac8f39012500e602980391cb1014e0478f6680733d9c02a80391eda014c78e807100b63dc41538f671a521a3c02393971e660a1c3c282cb0d6a3cfc7a8842b0a1e327c1a38ea280a7014c7b3405b9e663d9c16682b50596396478e91831e7d00e61538f67000e3d2c79982cd056a0b041658e591e3a3c2c79f80391d0e09b431b8ea31e723dc201cc45f1ee601c47b380071e96460c7b8869b00b63d4425284a700723d6202dcf670d36001c7a585051eb212bc1628f6303b608042ab91c91dc5015678582c11e65014e15a8f328073036c7b140319ece1a840038f4b0cf644344498f9d12223a1a017c00724863d2a004c0071e9642dc60384d909b63b2c7b68bcb1d0d001e7b3802f1ea200c47858007106e226c33e869f0d71001e01c80311e16001c72c84ab1eb212b47b1802f1ea21a7c0048f890a0e3b8c751836f02a6015201cc0311e16001c72c84ab1eb212b47b1802f1ea21a7c0048053112642d47c485071dc63a8c01c8f1d04c2012c02acf33098a3a1a029c2a700623c2c33e802f221a3d42018c0071cb200240188f730ade07441aa8395245e400405981a8806300bc7a8869f000e39642568f6300623b8c7c48837113645da018c0071cb212ac7ac802f1ea201bc0188f1d05aa1e1435785228063001c72c800902d207ec0298f730cf201bc0178f5110620a9c15c80311e7d014e2b787e0805f001c2508e58800f3d9c00480071e3a01ac7a8869f005e07447b9805309523d8c02a8f0b058e164c8ab81ef03ca224c79f8ee3216a01ec47d913a80ab0024017805309523d8c0038f1d00d63d4434f869500aa07a4914807b1e7e152c17c8ee280a700bc0038f1d00d602040048f590972014c2b492291e1500be0038f1d00d63d440178f5900a63c2c02a80770125014e0038f1d00d63d443408f32805f002425484ed09d63d8c7438f6d005e3c2c16386a303b6079403a8ee2805f13a427684a9090211fc0038f1d01020024029805503d2006c03d82151182069a003c0090d420aec003802f0f321e5c84190b500b611fc03f84a9093a13b42758f631ea23a1c7b68f8904d23b8c1a78f0a80ff016c23f802f0f2e04bc202832b000e0204004805300fe3c2c1c58a9b1e664004954858b035a4cec8bc8ea280ff00bc3ce889b0576494a02dc02f0f3a226c15d800903a244947b9402f805e016a03ac16900a611fc27684e911824292017c0070576002434a838b1e661e04743802f08fe13b46228f5903b6498a017c25f0012001c1c586911eda19dc79994191d46012c7718bf3112642d415d86a1245215a47b189091f1202ea003cf331e7e0b3c0408009000e3a1c0178f1d05c61a8416187811e161e7491780c0805f00bc0358f5100c230d4785805500ee01ec7518ee303c601d2003c0090276001c035c07f00d504ee0408f3f1e3a0b8c1618f0b04be48bc7b98679074e5064771804b1d45001e7a88f3f059e001c02a807700f63a8c771813b03c607840ff8f62800f3d4479f8261000e3dc4167808105ca3ce4751813b0a0e07847ac84a91ec5015679982cd00d63d44030869f04c2002434a81e91e7e)) (q (ReplayFast.packedGroup 6 0x64c4cf817508c2119c23184650c220fdc4dc8771060a3e1a1fbc61108c2119c2b0885510fe1024314851f11d107f60c9834703fa267a1a3c19311d107f60c99113135641342f1846708ca184428f81fd12a60ac610e882683fb10f412881fd248108c610c821f04621b0c83b823d25f20fcc1f880eb01be0ac4063911308c2119c232845f13aa253c4c0821d0c321b6c409883b09cd0ac62ce83a902060932118c21f043208c41fb8185032205d4230846708ca278c2b0885310b22174420847b018e03c41588949068e24fa158c0f101be031c88983a90206452c22f82b108d6275223dc193222626ac0c981850322118c3ca81b1128a10161d4890287ef444c20289d5129e11ec07580df08d60fdc4e0447ba2264b6c4d5446ba226118423280c701d6037c0788103130229d436d898f09ce323c97a4405880a1844233846308be4b6c11c842908d6217c2c781b1005e2512235d00f133e26644ba8771208d117e06380f113b22614229c46108ca1b6c27388411196411c204c77113911016a0980eb01be254c1fbc103004d0f9e28c862a8463186411842b188c211944bb8347136d086610f91130c16086496580f32036190c80e8185063226ac1588944863308fc1f883a9049a26540e2831902050ea608e811900550ac630883711331086610f83a90c220ac410c83e686e31dc41b84219843a119423387a110fe18ac28b821887cf0ac419786c3075218441fb83a7128e24fc20b83e6874f06541d343f7832a23641d3c23d203a0e9a158c2b1237e23a2158c2b1237e268a1f3c46708ca1dc41b48f8707ce1df2158c3a90c22182c80091bf05620eee2308467133246440ba85610a3a4fba158c46708ca1dc41968f87111225d41f38823056108c6233846304610ec6754887c875f0da42198eaf24910ea688991bf13550e9e97c83f301ce1674081802b07e2174c789824c870b10fc05d824c843f087c48b437188ce119410e8f86843f06dc10f4355882e119c232812707ce3e1a1a7c027129509ce3b78f7a843f09cc308846108c60c1410f43478db6139a196c7710c5909ce1399113126227748898bd713550c662f7820085a70474169416b884610f40b5431791fe444c0a889aa860b344c684849f1a05009e21e802723210be642a92c284e709cc88989ef12a60be43b78771139218e44d942f9a22627bc308846708c6248443e885d05f1005e230846708ca005a180c1b10216166a17cc1b70b1d07763b981dc802f138c00b856085bf3e3c4bd42d988c211949559046843f119c231821e85a704640308642846306f465682310b1d0abe3b982ae859705f42fb9202840b11fc102871d088a4fdc36984c1213d087e10f885f0b1d0b16465884109cd0b0e38e876b0da61112157c61f0c0a1912139c619043a119c23285b10f4209ca152c21d08ce11942f087d5048d09ce42f8272854302bc1074279815e084a035c4c900d509ce2338463036a163a136c621251909ae13982e484d3414c3d2426398a206842139291062e0e5a130c435051a0d8419b425f84de43e212bd1d10e5e02343da421f88ca119c3d0421988fe174430381950b76463c2a180e7034a12ea102c6071b5646340ba88cd229a463a101c525097508060b491a9018907fe3b88daa83d3360c11940358ee200d20f1c6e920910786214823e83bb175c13c41ad8582422c0d641d182a646120d6c2c104d5005600a83f68097005402541a5802a26b20ccc015137905ae00a89e682d3005443940ef802a03ba002c0150009052600a861c8283005449c413b802a24b2097c0151251045e00a87248207005449240db802a248a060c015123d02f600a88748177005448c4093802a227a047c0150cd9023600a890680ff00544804077802a23e203ac01511dd01ae00a819880cb00544754061802a238a02fc01511b9017600a867280570054015405b86320a1202ac6d31c1101060cd85d100731fa42fa9294805f08e411d83f1004f178c128401d8a66058200ac261076200543d4896a802b01044b58055003a00545f38623005e0984131825f004e4d7c214831f077a0b7c56d80c71dfa3c3c79a8f2b19f6114c04086d30df219f401c881f1e5e10b43d7806502920172020c96b17ce271a00acbe7138e2f9c311802f0029007602d896b00aa2f9c00e9113137e017c017804111f9017e131825f0cd6303402f401d92d601548898be7137e2f74217802f04c6097c00e842906421b4c4ed405f931a26fa02ecc3d11f9016e4b5805526be0f5c5f39113005e0f3c1de899712a200744d48c3d0852069202ac9b100a9005600a82f7004d01564b5935f079e1f62029c0b102c501061b48014807f3f9c1578fb48077109c3d54039844610a4819402f805e27b201ac615163100ce3b889da805f1dc44e3402d8e0e1b2c384400984f624ca003c2e3008e0b72001c16500c61dda000cf3300063c7401c80011cb2001c7a580350012226c3ce85eb1d4601dc0178f59096a12ec0a386b5005900be0018f1d0072000472c80071e9600d4004889b0f3a17ac75180771ece225482d90ad099e420c1308d291a5600bc10f85851d0e3c2c05e815521b60134095843f1232438c08183410852103c0b6816b0063159c128402f8a2e000c78e8039000239640038f4b006a002444d879d0bd63a8c03b8f67112a) (q (ReplayFast.packedGroup 6 0x159e00b87828acb4ba4408455f887e0894374842505d628ac8f18ce7105e03ec03f8dd516d1156e2128c6504de068c8734557886e06cc0be8de88a73444c242453389621ac4652452988e2157a242ca51090a128a1abd3a706ad148e23f85cf0405140e2e78444890b2a7c24287710a06294228dc42f0f7912162428bb48a1f1b6c06a88cb119a2104421853909c914161758429087e08945158ce7219a01fc1a98b69024a048c2828dd48a1b02ec951450b81fa3eca282c5e90291140e3f188ac89ff128c52844f3a68a242a242c48508ae2e8a275c7750ae912165288485094513a61e08cd689cf1854271cb2110f9136e309851d0ee213163f1862e890b131424284a914a21366a068b10898b12145da42c385861da2260c1750e5e1fe20a2c77102732fec5044035882e00d209bc8a7027204dc0a293a2895f0da451244a98ee22ed2251c1511741127e3ba928e892b4d1443f4485a4e62e8a23dc1b312c911ae4f58bf888cf043421c808906c222aa232d2dd053a01ec8a54463851a0efc1af8fa288c3097c3ae41438796050a0eec60503b9117e137936882db05b403d81d488b301fc1a944558dd21c22229c6e920dd10262d682048803411c829874287ef0d6c6b542d98eea1eec38490350e0e1aac04642358f7e230c41c8a2c83fb063494a401785b2005c0fe821b08ce1194309823510263e1c43e85ad0e860fdc4ec423583fa184c4f182d9002e07f410d846708ca08d44098f871186156c8c643f98f7e21f44618bff218618ba1fbc017083a0b640fe821b08ce119440982350f7e21f4461817517fe18bc8c6876b018e145c38e86d321190f2613792c487771dd49ab43ab815a057213cc5d104f10dc6397926885bf21fc3a142d985b20b7c1e589b285bf4b3416cc9c90ee207f2152c3d111a509b639e873b00b908d600b821b08ce119416f4017a226005c4f7419f8a4e4d22049c235033e0d1c025809300f209b211bc62100ea09520abc72f1a29005e00b893681f3039c07c802a818711fc29393f709ed009e11e83f12631005e00b80270186245c2da89e281872f5c4d94027804e030c5eb89e281870eac4f190770d864be406389c90ee208dc36d8974804f005c2a5802706e216b406189c9147e0f544a982110c2a06c421b82a48187064c4d94027802e1dc420b854b0756133c2d680270ed21c742ad89b303260f440ab40278756230c46588410186261401392db1365009e2308465018e03c401384e2818716bc4f4877108860eac233846508a60b641da80c70c4a241496d8813005e030a1d5c9d9237e26ca1b8c9e90b5e278a1aac53102c50c6632180f30c1640740c28318869f064c8ef92db02d2072404a820e818708744a2402f805e4c6c0c88185075102fe3108bd70a7e182411180c320223fdc2b9823b0e560fc41fc84870aca094405f80748187188429f818d033e0d1c06180750056126413643478c4214fc3048223049e404c4ca80750802458216cc6db05b10c062149288805f071c98c931b005e0fec1f8811d1fee288c0b442b18fc618b2118c52b02b908663ba9064804f147c4824017802e24dc4f4823113b2444c4f78027120a147c230846708ca086406384e3107e20f442b887f0602272421182b113c615842af81750e3a26cc1e5839b07f61152180c7710c6108660138905222627bc10c81750472504c21489c9130a1dc41da4219a22627bc01389050a3e118423384650432138441f884110ae232c2b089e30562272417cc77126f5086688989ef08c2119c36986db130a10a40f090310c12264c4f1856110a6216c805882317f2254c31a89c90ee22822013d11313de11842338465043227240138953043a1854428886f1082215c17c904d282618240ba856113c50be62308465018e03c427386db1309009e88989ef08c2119c310843d0c0605ac12891b70216278c0e581690a32009ca0982f91091086688989ef0432254c4d98317122e0f04889830113dd0c5e0e385cb0326274a182d04706b62312118c231126d0c063b8861306a90ac636189170562254c310816a8563444c4f7846708ca087430a85e10faa4272118c9b3056227243ba82308563109c8df891705621eac48242c58a8e072c0c58f7e8563444c4f7877117f6444c4f787710c7d08c688989ef08ce119496583cb081a241422c899312a6087430a917b17f1087e927876c843318541b8402788c611943098512802f24dc10f82190462005c01382b10c220b1447688f30ee2146423084650c5249f443f830111c10b16308846108ca0b144db851f081218a493e887f12ee0c0641e842925ca138a162c61108ce118c3b8832d06aa21f442e858d0756163a158d113062d08de2308465058a4dea013c02703fb444c4f74027802e504c36181fd120a08dc28e861108ce119401382b11291009e8c885e308c61194013843d0602404a11bc6112826031c230846708c6119428f84e3107620fc41e885d1026215c43f8795043a157c31481b10e3a1dbc01383c9128907f630880c708c2119c231846511ee273428f84e310762174409858f043a06c41a7401788c2119c2328175032a064c182834703fa031c11b80170c220eec4e6851f09c620ec41e881310fe0874314827312950eee00b861108860eea00bd11313ba275428d8016860b064c88989ab032a) (ReplayFast.packedGroup 6 0x4dc21287c70b4e1f5c82c806f214a073c3db83cf257101f609b845f0afa188403e873d0d123d94375872f04ae3dd485f8f1f1ed21a848bb8893216a22dc7a9859f0932093c3d98011016a396a344c07d08be04dc3a4825f217e1f54336c6210f6e0734336407d88be04dc03e8f650eaa1cbc375407d8c4204dc22f86890a7e01f42d0849720ce095c3db82b3145d1a262d28621026e109404987c70b4e07343eb87b7079e09bc05581a720f21a223ebc4b9096e1bfc9148323009e439a3e3c13708be12648338de10f6e1f1a3eac2b7145d1f1e3758f171eba1ecc72947b7884a02d48c29383008a1a223d9c2bb145d1ea61e8875d038e4c2436286e923be1e742928ecf09f604ac33b479d884a09ec07d81970d1102ce059879c825703a409547a78da610943ed479d8d6212e203ec53f0b4201f488e47998dd24fcc8f184ed0e091e0e322848723ad13ce24b85a288bf117c3c184f3026d117e3c188ad10fe1ec479b88891046105409b8425085e1144227836306d60ef422f86e90b351e4e38e87b488bf117c5914783826e024c3cc87830f26109437482eb064209bc456940d11122a8c4118ca88f2722b4a06879315491e0e3cc81370126157c3c1479981265034557813723a2024c456887f201e1e0c175843f145601fc1a982fd1b2d1e0e456888910461e0a3c9c889104628223c1ca091585144e30984bf0a32144a379c115274504de5228137173502e610d861301a612fc8f580b910ed12f6934856b254104de04984bd0de604dc57f46f3a81a2a9a25ec793115a21fc3d88ff502ea3cdc2e380930f06071c25e853f252a2e7225ec8ad10fe222441186130f622b740638ff51e6e403c10d85c7141242049bd86d3173a2e7c5be85550f4212f4292905509f612046cd86c50de609b23c1c8ad10fe1ec47fa81751112208c80784150b8e2824840871d0f2e49a42bb8783090e19123cbcb9f23fe2a323c9c093158d12262e1937d0b861cf424447338c42093c80981cb039a0fc41fe90150ced198e33186570e7a1ccc3aa47879f9a3ac409e8e6c8f072ddc79b8abe8f032c245d58b850ef7147c0d54777882e113a113c227249519de33b80e900550f361e68c788edb0d7c6b5473b822a0f7a028c3250646014445e467d8c2a4e8219acf551e863b0c19a8f568cd319a433e86f68cd3198c33446cb84de400a049c093148a17dc04986cb24762912392c63f0ef61d0a365c0930dd61b2a389c51914011bae50285b5149d1b8e50f93ed14091b2e0498a4b109a2812362c5e523cd0c9e28c93a284fb09f46a983268d7b1bac371805c8cef19dc01546b989920182354d1cd096d1a8e1b5836117091a7e1cf8745072d1a6e0888b848d2b1ecc318468d8e9a1d4c1cd468b863e0e0e00583828d130c7c20193b711191a061e08a8c8cfb0df470944898a7e045c136848927e519de45e91228b27179c06241c38392070a27fc0e509fd024e0498593281a18548008a951756147c32ac4e30c5d164e049940d0bee2e6a049c6550b26024c8008a69161a147c33b8b0f17ae2bfa33bc5b50fc618c232ac59301262c222f4c5b51ec9024e32a8093200217a48da8b9f173a2a342da87f28bd34004322842f0cee105c42685b5171e17a45dc467b8782049a33bca890c2614741b18fba8ce716d40934655812618848008a9517622eac2da851f17360b1428291b50caa1942336c06d049d19462e386511ec919561fe91b7117919462e38f551eba1bfc8018f2904de2cec85f82b51e2d1916310843f202609440e580ba8b93172476745e986c6147c41545938bee2bfc2fb93190b2610b42f4841716660dac2374637851a0eca312c53f0c0e0e6230ec02b0b963b3c3a485f88387070c0154619895615c2259c4990965180e28c8a4c8bef46d42fb45f98b9200ac0d292ee8bef064c8ef92db01ca00ac0e481e18b96274a049c4290c12170c0f080931fed17ae3b88a4a8bd30c5c5cd45938b96071c1eb80b3042906ae30a879317f1006e00d800f0355164654f85398b6a2efa0b6c16d069901ae1b48a92807335ec3f480391d6601aa0f4c41503d113fe07b802a83fb150c0fe44d9852a026c9b744af8da61f5a00bd1130b26005a251c83d1021005e52884a314a212bc00b877109b112be00b8a5117662c1425485ba802f005c29c8a5109fe12bc2c885e906d22dca2f4cbb316c62b2c25493148b2316441b584a3095217a45d184f3884a13ca2f4cab5115a21fc80787a526f61c7436987b5158916465d98acb095222b443f87b123aa1642257c4af0bd22d4c1b18b628bd32ed41b1836b15822e445928771115a21fc9b4826f16f113fe00b853914a213fc2f48369176612a46e185918b222ea22f4c53909fe2dcc2ebc43f05d610a42f08031070a02ec08191db202500c60e08185006113fe00b8a51176a0d8c5c94017a22613fc00b8a51085e175a2f0c4291ced175e3b8841708dd161621083d521a9159e2b385848b7b182c827901d2322039c0c28103070916ee456907524b51646254931d0a3a16ec5b193130b2116ee2af8b968b5318bc82990468b3b1744102459b8f6240222cad1750f99164e94385388b232b2c8df8b96859f18bc7db8fad11060b3c8a140178a724a1c5da4003802e000a006c0170019096600b82588b17005c3c34585802e21c22b7c0170ca9)))) (q (q (ReplayFast.packedGroup 6 0x40aa0c6d06721de169a094c0190eea4a3c00c877508a6171c9408635084215f4096818d24760f2c275805108c20b643dd83fd085a47dc85f851701820c9409480c7094a080c15d82cf171e2be42da8615076218aa101ca77151229a41b088ae831b00643ba845d003218d4096877508a6171c94083d3217e0b5c30489f705be06e40c684b70d5211c428b82b9040602247234203a7ca2b8c5948bf9021a1f343e8883d0f1e2d0425f935b269613820c6c9f70c1214fc2e38499092e12742b88573022e063410141b98372125c09a42df8a7e171c8e380b500e6169c06087450c321c2216bc5c7217e04b42be8663025204d428b84a509562a3415d8b7d059f0d841678fc71f8a3ea47e788b72242269a167c361059e34d209ac707005a1bda094c1350a2e0ae415d808902520b3c7328e68859f16d40888b8e85772d1c2da8b2904d22b8a15cca770252044454441358e1204d465c84ba84d318543648bf884070bbc01584cb039f00ac27f80c4817315149b28e1300b9006605c85eb003102e600c80b9026f1ba442740b9826e080c05c82b900f902e609b82031612043c10e8bab097e073c21293050a3e48ec1348bb10b96064c05c87cd201620f43d0887d0c56153c2a683cd04fa2cec85f8b85025a0a3474942b99e7a2c2213ec4bf10ee40e42704269a4764c145848a95176216d4271862a8407073c10181371756147c5d68acd00fa184c25f821b0f7e1f143d888130f5e210443f88770ffa18ac23886d30b5a15345d8872f067a475c2ad8a950c8a2cec34d825e840704dc00c81cf247614142fb851d0ede188c5d88bab152a1a6c30985b50c5621f444188470f5e4d6c377825f04062f1a12fc6a30665080e1e786f126ea11820e7cb9b026f1dc400c4093810a3e2a00cc1cf012600641b8813680fb2b345d68bfe803301f409b91d1003228ac03f8da723a228ac03f82eb084a47dc38185c71e9a03047b28f690eaa00043ae8329071e3b3205cd25b1611006600c8a4b00fa006405c85c7026e01f400c8bb104d20f4412f87a908c245cc59d8525040509a62f48a9484bf006452580938032024c5668bab115a08a642591d4834f045433e40e997622b344be8a94817304b40748ea480fb01f409b8a2b017214fc8e8872f0b8601fc3cc8137017201f400c84250126069c9828229141a291c12bd34505bd08a6982851d0c5e125456641a78b861e0a05cc019149604dc03e80b91456474403f8d9a817301f41758137145610948fb80930032474403f851d0b8e069c8f186cb1b2e2d241a98351087e1e142bd93050e7a169c31781b110fa21fc3d8883d0a7a2aa458180b91601069e37f930d011901f600c8a4b026e01f40d385cb07a2006429283cd167642fc101c51d170a1a6c3518613051a0b3a0d3c0191496024c03e85cb0032069a03ec07d039f0064525407d826e01f41b8801900fa024c2e181a797562eb434d8613115a27c4441407d8032292c00c8137034e1ba42e385250a3a01f2080cbfd109625f203ecf570202188403e866d217e2cec72882bb1e29069e28e801927d21e0409b80190c4219441fe8ccc8257045449e4101825a3a74074c10f02222bca00cc0e90032117c09b832b23a228ac03f8f3505ee171c7b4870321920304160875d0eaa0e3478640e9803204dc515809308be474403f80e90dd2157c8f193d9018e41a428b862f10fe1ec456e8a0e81d3171c22f80e927b204dc8e8801914560bac212810107a2069c06086ff011a425c09541a7826e0f4400c8a2b23a201fc175809323c61b2c6cb8b4906a21e1439e87050eb6145c38e82690c5d04060748019026e28ac8e8807f05d6024c08080c10dfe02340d39097092e169c25c82d70d6d069e212812ba3ee4c32080ca2b23a201fc175842523c61b2c1908d97169209ec1a881010f0a15ec010873d0d0903a60498137003228ac8e8807f05d61094310843f0c8a404c81e827b2262365c18f86ff011a013c35a84b480fb40fc36583fd199100662e3807d0dd2006483740518e5a1d7a00cc13700fa04ac02891df0f3a04b433b80190c39014637483d123be10940e3931b03c24e040cb802b01d20142095c07d026e0dc4095845f025a1bac74f849b27da287a095c13700fa1ba483786e923a2109429281a70cda080c25c84810932125c02e82ef064a04ac39941a7879e37843788fa11b3501f603e845f026e0f440e78f41079a3da485f81a71e3d073e09b807d07a2477c049845f084a0f3421781cf0e8203046e385f905da28bc1928a0f018e0efc9f041cf80fa04dc1e690bf07a247448ef809308be34fc7678dcb212e28bc15b80a9034a123445e81cf092e4c3437e86b6839f08a4212808d00ba1d8c6cb91fb26363f220d3c2b9145d01f622f813705ee01f40d38d2d039e152c3978f7527b2097c39e80c104ae10bc7b791730cfe3c7c7b4875f0d4245dc1de8895114a22d439184170ca61c3422786dd10322084409884309a218ba12fc72f0ea9073e0d38f6508be1baa0d3c07d0126117c09b8425039e1cf43a087490882069c12b9173145e0adc3db8b49093201bc13e928d04da178c2f982ef0d1640420d3c1cf0e9204dc22f84250126097c3e387d70f6e4cf4007806f034e3ae450241cf88be04dc0e78689145e42fc15987b7093201bc2d34689879e425a0e7c09300fa) (ReplayFast.packedGroup 6 0x2d5a008c423087a188490a816b002243cc35143318ab628c20d5c66d00320cc435085ad0eea00843548f7b0356370c57846a98ca24b8c24dd0df0c26044424d46a388ae094487f82388d4300842ad8a3886630064336877500420cc408286510b8e3a42198c5c7066112ae8238a388663108c01086a1087a188490a825119e60cc42f284aa8d430084318887f201e21f480590950d23411c57843319eaa3d9478b8f290dfa0cc2345c84b0e851a162da8b0e8cfb411c5ab466d803214c433646778d221c12336c7751eb519a620f83cb096d198e3738cda84ff1cc40d1827e8cb33ca478b833186623d7a32ad095155d194e5788c03155d19465d38a0f01b228e22e2ca89212a29a2268d3ed15f1077e0ef8804809b013426841cf917a073a2dfc77508a9030e30380c28ac71dc4572405b8d1e016a1c8c6110ac50e0e1c883828b4b0f5c82e44538eea114a131c40304c51686010801683a301b40e84509883a273a257c4331315121e0fd85be86eb1074a054339905e31aa12cc42f0b89089e21f8b6882f70b3445d40d7886210cc57c40c18826049a00cc5a10ee2035c00c80c11716168430990950f9a402c807881910fa17a42f98bfd17722e745b68b4126f61cbc1e7826f095d030606b8a988033035c58680c10c060062060c0d70b4200643b88a99018215145ce40c1882e2b445c5861302022ee45ce83c10e5e171c10d86510a2e113c60d93e1187a206440d867f018e1b4c3fb87b11fea05d40bd81770aee121c0608b6d05d20d6c06586d7101e0dd412c40c18b8e10940608227064a12642d288bc84b309646c785090671180e28e86028ca310c45c5461d882a049a27fc3c109fd168600c85191755030629f8621251a16840e581cd0182017c113461984b20ce4284833681af146400cc0d70ee22e1406b8771003117761e787568a2b184c315401981ae006454a930516122eac36785b5212a04545d884bf0f9a1f443c785150dde1ec43b785dd24762e6a2eec5cd00f913166018b6681af00642ee80d715122be430a84c481af177400c93051502195457940cd97fe28b406b80cd0daa1b642b345dd8c3a177430c461d8c3a006498280250c5d187600c8b088c33006454a86f314d117763f18ff88b4710c430e41a78872069a2b8cb8b076a2d5a26fc5a9208e1b6c2ee926481732d9c56685211755006605c87710172137c5c58a990c2600643178889104617a45b640198c260064317887f1112208c2f98b41173a1514137936915a1137e05c84df0c3215c42fc86508ae310c42d185708ca3156c53c461d86b629c230cc0b909be006421785a38a8a184c3a186811112208c3bb44df89be168c56186130e8621fc3d88c0316ad168e2fc85a289bf137c54485f98c261c9226fc5f90c2612fc3a1887d10fe222480788230be6137c55b8ac726f64204369879289bf403c3d8857d04363fd4901817726f6420440986d909bd17fe21284b68bf310c4309874314c221fc20b87b1201e1ef47fa8add26f642041af8175018e1b4c38e8a7711922a322fbc3bd096d17ce1af8c7c8ae3184c3a18889104617a451c83630ae117a6218835b2491168e53f8b2f14c113fe20a8cb281732eac2f48613017213fc2f58b851a662d9a27fc4ff0b5228d205cc5a3017117a605c80190b4715145cd40b981722eac56684d58aa62d9a05cca9517560064310857d0b4616b42da8bb109aa1dbc05c44d5897e184c3a1887d10fe1ec48078acd043628b48c6897b10261b64386817709a902e629880b88b4700642be85a30b862b342a586130c5621fc41e87b1097e17a43b78b9b0e5e25ec0ba857708e24a9c369859a8bd3184c10d862b10fe403c3d8897b1dce28b47c381770e1a19fc26a45a38c2618ac43f87b101d1166e2988708860b105c18243478c1218841a380eb1329151631082c50a8a03ac06f83a900ea093a2a2c621058a164c2028075075215122c9c427033a08e2272c7ad0f5e20f444184e50bba18aa2b9d3cf170915c67f78a7e8ab7184c2d44545a0260ff42c9899489ff2e145b392e3175513ce3a487530b4d138620b812689a3290408a8a1e899b21fc25bd00f096d008600c927300422912265c26f0de2132c16e807112aa039410144cb808a2234898447b8b6a11ea163c2c71f2512de94b859a894b125c25244aba0ce4eb2252c73d0d6d127616682bf1f3d04f6756813d1cd1126e4f887c488bf129435681348763440c43b438d886e259209fceb50f0e051c09f8e408643178c89442df856e255c25c42d7880605cc45e428795324fb45864227864a1c14177942c82534964171408d894e4f0a010c01905be4a3c2e3801905be008422e404d821e044457c402185be006421083cb07a60f5485f808d0042116c1fe804d0e7a125c3aa85a70d6e4cdc8b486fb0371013608b8703064a0c8437b804d0cb20a1a010c53f08420894310843d004213cc08b838c80430084009936b046d02e629f870706661ab42d1408d85be006422983d507a60f2c21081290c46198c16b860d044a188421e808d105e1c0c1c686f70d9a089a046c6e10dce030404680b90eaa1d8438a85ff081e0bb4266438d8cd21c0a08bc6e1022d0cce384802d022f030408b8754865317942f185a285bf1dd400c42cf8392084a15dc7cd20160ae63d8900f10fa5022101c26f1aa6)) (q (ReplayFast.packedGroup 6 0x1dd40bb812114ea1924938825787ea49720bbc26927ba10343bc887f09c6126a066cce700fd021e0088087019a2b343ba935700332b5c2d98018819b095c56b40878022131410d83bb0c22277c2d9887d10fe220440487b1201e021422f8b85138a08645cd81b7083a2ffc4bd876b26d21094137817709ae12dc59d8813077a0a3429d81f70772021c39c80cc88bf1dd431c935708bd0eee5da83bb08dd134629c84d4898b13144ef85b310fe1344807806b0d222c243348afe898b4f742628b1089bf138c31644d5a7da2c42262d09d20160fe2237c52116e5095e5618aaf00d710e4541401180d6004454c4235903208d4924401180221dc412b401184ae10bc03582570782004420b844f1042210c4568a4c8023004403582570c9e105c2378b0d09471854274446f88662c321f0c43309d1095e12b806b1755079e217846e83bf105430a843303ce18b409381df062909f604483c303ed095e008806b081a2e720d3c5350f7d02e653d8a012626296a035c01100d602e4310852f0c0502fe2728c66817302e405f8245017e095c05c806b0ede3dec010866c817f01ac05c827d04ae17ac0108609076a184c31585b50b5a069c3b880bf17610ed6251887e834f03540828bc9034d09f603580b9002209f43b78f7b081a154c56341a78aa62b3205cc0b904ae069c2ad8257004229fc05cc5f90a32095c03580b90c6a0ed431a802116cd0ed652580d509bd02e612b80210172156c13ec06b04ae1dd412186c884af01ac310852f002107be1e08a268297429c4444117898a07ba029c53100a501ae0358a69022e01ac0a582458ee22a520a5c0110ede10ec8328a6126c629fc06c8c030f8a210453f86db1841045e03581170296008454a8a05076a29fa0a5c11700d6004454a85190c2a18bc2d4887f111229fc807882326f64ebc36983bd0d0629849ea8a8c822f01ac008843b0eea419430a8a610a42095c53f406b80d609f427386cc80d7045c27384d504fa1ad406a80210d9e052c219806a8297035428f861507c2043c3d687cd10fe09140a581e50c551b3e35d93070f8a210440846bb8ee22b3235ac0210c131dc45b345cd8dea49da273c11704fa1dbc00884d500420a043b7843b0aea041422e83d30ca239fc5af83671665135613e81170bd6004413e81170ede10ec35a427d822e0b6426a827d1ff1135616c8117004221fc199d00f0d2109f628f8b86822f139c13e84d5022e1b343b880110c2a0f9c3b785ad0b6a2ec4304853f0a62173435d86f506651aee298859b005a3df2349c5310aa31bd438344e784fa045c27386cc8a6b402c60f43e1897e185410e900f107a2d9c36d8be10f424a9c38e853508e215443498bb084fb09f43bc429b85360d4213ec7e304fa045c35d427d822e0b6426a8011260a21fc807904715d210a407890310da61dac3b383e115f648ec581851910fe20f443e84bf0f1209f208fc11b023e00aa329c0b105c516668238b6688ef11dc2cc44d58ca6045c26a46cd8ee22c2226ac771159a13543b8801117361dbc8e88a2b0d5301fc2e646538d520b643bc887f0f62194a354c011022e0b643bc887f0fc61aa235dd3050e851aa65548e1d15f51a9620b84e8898b2b349a28425173508662628acc822f004421d8219022d19ae211938921d205a22b2c51912c9126e3d88c0315cd0fe620e83f884af108412b411780221034563840d15fe103430a81170d76117e6018b5e822f185420e8775081a108427185190c5616b484e87cd0f6220f43cb827d08e214c42cd930d022d0b6630a84e30e8509a6210934503df21fc3bc404382be05840218106826b10d4146938c803318f455e401183de2e2c0f78019026a00841348ac3002207bc5448135148200845ab86150aca4272134c1ef00420b62008c01115f104d60f781350ede00641348ac320ca0ff4939833102d509a613482d98aa62d5a134c5310b8e2df41e582d883df19ac010801909362a64301845f149a00845b6835d0486185413282690d4a119c06381ef01022d0409683d31ccd126e00c81350ede19ac354849b0d9234cc0108019141e004450f46c980422bc431c8b5e8937006409a866b0d521dbc24d8885143e10f435ac5751489126e3358021045619445ff87b110fe180c24d855d0a29126e3358021147208ac32885c309351aa633580210d5229fc3438a048d5319ac01086030d521ad421c81b312ca16d4364923b149e1a1c2ae46c980422d7c3438a448d6b2af43438a0e8d5308ac3288abb17fd19ae33580190d4f49cc5ce46a3a0ca0ff49398330828725f44bd8b9d177205d40a1466d94fe154c530466b8cd6006409a876f0cda05aa350cf7b15fd19b6939866c8cfb25f44bd9283161d19b63b7935715fd19ae09a81b98ede06e428743318c920cc2330c51927e1143e30a86a68663108c078866b2532504a0d3c51f0e2505ae2988330826b05ac5c581a7026a00840b5801908bf2c340088a4d16da221456841a7826a180c0d34329a71642ca09ac16b171604d400c816b0eea3cd43248359168104d60b58135171506e637785cc826b00640b5877515322db43099357161a0a1c84e81a70b5a16d43e685171772403c2e6859b037204d4369845f065228b45ed8ad082d714640b543318b36198409a41ab82224c3a0b5c66d004206ac198867d0a1e) (q (ReplayFast.packedGroup 6 0x3dec0088019177616cc143403d807a1dc401e80190022045e20b814b177500f601e8019022e115c5d5413585e200aa01ec019161a045c01e876f00224f7400c8bab083e42743e687b102862b4208bc019173900f601e8019173a2c340358bab081a2e2a01ec0111776006600c8771007902fe3308c0280af1bbc09a404d825e090201ec0190022013405f803d00ae4c7430484a90b6609cc00880bf007a07dc08b81210a5e29d4096c5e3035a321208bc0bf007a015c5c280110032013405f803d00ae07dc25486090db62f5c5d8931d097e146409685e3022e031c97f871d0339045e2138593022e08e20cec519097e06dc29b876f0c463084905883b07d6202442e81eb204a2f1c39a85dc825b146425f86db08362f5c5d88537084e321411f819d0316031c0b483a924160fac0964273876a17aa0fbc0bf007a015c5cd416b8ede05aa0d6c18101d104b636d8623086a0ba42ef8359178e025c074c53102c1015e1398018807b013405f803d0022006409684a8807b49cc008801900ae4f740e985b308461dbc832864908ba10b49c583bd01d206d476a8edd13763b4c3a58751007a000476f8ee10d3a19e40d640e98ede1a8202bc1d30ede192402b8b1116962e4c5b981b306b23b5205fc04d0032004407480bf263a07da05fc43d00220e0400b86110b66194416c841f081a439405f42d98b66184416c8a0f157a0ed628f83b50c5502fe1dc8bff141e2af455b86db0a3e02fa1dcc7c50f621fc443f862b0a3e28e45208a2f08361b6c97b4381887a00643b7864908b60fd4043816a81d3013407441f78c122b342548c030b661982074c01101d20f9c5788553155d03a65b9855315ad013602680190ede00443118381263a12a42d980e9173614141c685eb0a3e18ac440808504d22f1c1e78de10de211847d0937481d3004400c804d070212a42d9931d01d201f42f587b10a3e45fa074cb9b01d206dc2d98519159a188c315887f11021ec4042897b17fe05d40638633178e0f0c0fb808106a903a656685b30e3a1cbc5d880e90a6e15b21c6c42901e20f6a1c0c76f26ad0b6616c851f14890b662d986110c5621fc20e83811489013600880190ede188c16c838d009a04b61f386cc809b10a400c876f24e200643b780110d46074c9ee8603009a04b42d9862b10fa21fc805909d036e12fc74a8c5b0f42173c29b8b0e871b2ed4351848485b34f743b782d90b660ee422f838d0d99117e2068aff07cf16cc1c6c1b50a320e321dcc5b307721b345c281b5087215921dcc5b307ce108443e887f20161ec484e8aaf15fe13ac1e583fb0cf90b669ee8bb515ae2c4421b81b31bd205f45d18bbf07960ac63978d3683df168c57741eb886a0b62012c615004a1d0a060c1152735024e59485e9163d006600c8093002207aa049c0c10032004404982b114a22dcc1e0841303de10bc22788191042402c421892b162214bc3078742824f16cc09341f588262d7a049c3b9085e024c00b861103e9024e04982b18c2216cc15843dba36a2f6c11c83bb8bc6045e0c583a9022d024e0788c5108522efc26883c10b6a46d411c863f02ea062c40e809308090ee621783c1174618442d984e086632bc42f48af885a3184c20041ef8b462e4a060c019002203040f5c1330a3e005c3f188348183006400881eb03de2b5c55e86110b660f0421780c083df10540f7814b8296277a0f7c42f03de2dca0f5c33103d618442d9862d10fa2224805880910464f5c16883b9141e2abc56182eb087e04841e0842f036e0d34659828b25a50ee620a842f0cf50b4630885b30c5a2224411887d101210c42f982d107ba105455b83c1036e433c1d942d18c5a22244118431214107ae198842515ae10bc20a83c119664f8440d80c7201e1dac0f586d320622e4a0f5c3c1082a32cc40d87b11fea05d44108843103e1fac80783030b121dac38e86310da607ac3da8e331696099c1af82d086630f045d186110b6610bc0938415158d0ca621282eb08da1e4213ec40307ea0e6a0fac5b302ef105c33d4019802200640bb80170b664c74525851f0c562204042887f201e1ec403e927d16ce2e6c0db826916760f3c37884cb01021c740f9876702ea1e9a0bbc019002207d400b85b30c2209f428f862b110202140bb8423066210f4872826906510cc6008801702ee09f428f85b30c2218ac43f900f0b664fb43484329a4fa2c7a13ec01103ea005c2d9827c85b30f0c31b427d8c6a1b8a134c1b704f907d60bb81050ca21dd4744417783ea16842d9851f0c2218ac4408085084205dc21e877509d6439422e8b33077a022464441778b421844939817715fd07d60088a51148a16cc22b86e283cb16cc9aa41778b66137a08bc24f0302056a043c12124ba29d200cc0110032021c02b931d022e16cc316887f201e05dc29785e317b616620bbc0570b32015c34186d30ed60f6c5418b08822f015c98e82d9160a14bc2f1851917b616a45b1408780320044043931d176a16cc316887f201e166498e85b30c5a2204042842901e208e40ba8b9b036e1c440fa83c31675021e00887751ef6074c77281b70eea3dec26a877524e641941fe8331084619242da81e51cb6327c04c83290cd62d0a00cc011010e045c5668011093e006208bc177263a045c1348b630d16300a134c9df10fe1ec410c41778876) (ReplayFast.packedGroup 6 0x7dc10181ed1511080e0fb861302ea10bc20a844f040616d42858b8e847b10bc20a81e99112208c0f442038a160dd454241f7885e10547fa87b1103607a622783c11511032e209835b246501d63b880cb008201d40a98417027610c40f48ad10c2614643de835f07922ada0f4c1f7084a0f4425b881b10fe417c1af81e904061de45a041e987a207a42d6892107922d2a0fbc42509964c64076827b0c0107a607080ed0206084410a80950859054e07a84250dd20b5a03ac0cb086201040a98075007a0b645304075a002298403a812715ad01d61e08c3d0da6474407a842524f6198c17782ed04da01740fb86ad00e9054e0658431008208ac11e8011007a2a6454f861103d20d7c53b83cf04de0ed410186f107fa354c44680ed02a6093439790a483d310540f489db09ba1ef211ec0cb086208f402040758c42109419284d107fa01d211ec0f5084a1ba4295927b207e13e470b84d108060ff417782ed08e207dc37b86ab0d5a1c2403a82cb047a093c54e8a77153e16bc1df8534849f0b0c12742cb875205748a38254858716d408085db0595093e0938bbe847b1cbc2a1818f0d1a454a03ac23700ea16ac2a383a883ef14ac83441af8a564e420bbc5cf0585032e3b880ca82cf0f4419e90510ba6222c0568ab882af172c0b340cb8082032c0ab813ba0364b6c07580df0275055e02080cb0862105c0ab81770c262af45b687790a3221fc44487bd0f62208c1af8ff5012605d42d241778bd2208442181770ef22b420bbc35b0862239c0ba861307a21df42d6864082af0104065843102ee184c55e852b02ae0cb446d887f06be1ec458f84c515b9055e2d6816716e616bc0ab8b7082cf132c0cb816682ef0104065841708620d6c3098ae507a21df43de871d0b5a145c05792751a7e020c10a41678996071c050820e8197010406584270f5600f453f803d03ee2a62065c041082e032c0b38abd0a5610c41ad8ae513b6184c3be871d0da616b42228a9082cf00f452d81f714ad032e20b80cb007a29fc5978a988197032c53f852b0196184c218810116e210240bb40cb88620d6c17485e911ce20640b385e908620d6c473881b0f622b74065803710321fdc174821b15ca276c309880f0cfe1c3c36b86190f79059e10d8167101d051641c937a82731c7429440f796e24c1c56a404181ee04e45be8771148201041e880e50b4200ce2178ac300660dac1e68b288067105c3088f970efa1ef45728033171616b42d785170e3a1b4c2228b8e80831dc45208145002e18442b88b57237e2b0c98b8d1d0b5e1b4c0208b8e828b0c5c2178b5713ae2b0a07bc1450b4203dc522877106c618442188417118e2b94019877d0a2e147c38e86d30b5a16bc5cf8445173903de07b8139028a0f4407284250b42110c2f58a0f035e293c26693fc835f105c2d08611086241442e9826f145e09641af881b0f7a162428b8205149903de0a281af0b4103960c992db190a03dc07285e30206093c9a0820c835f10c41b1851d118d05160a28a45028a1dc409c81af062e109c00b823d082e10c422193b90c221df42d78a4e835f110c9dc8a390b4629342188ae50e3a105c22888211086206c3d88a0f11ce184c0ba81af0ff2293a285c72f24ad13ae137850a89b7147428a41278c2210bc20b87710782049a09cc13915121dc431f8821108622b4520413989d6136c3b881391409136e31187710c7e208442189df090a206c1e0803d085e136c4568a0f182e293c303850889b7188c3b8863f1042210c4ef8485085e0f0491d84db0dd614d630984e089d71a0420b8771196620844218771115a2912274c52b08a9139e29580f50dd2239400f410782c2056c295810689cb14ac079815e89c714ac07992fa89bf14c495f445b8a6249d2043c43d0eea116c1fa808689af14ac76b44d585f61dfa141c28326ba4b4438143478da63772169c2d3068d0fce1f981728027004c00781d889a7029404c802a89a303b464042b59dda3be47788ef7056a20ca16bc323064a09ec1fe82ed0206094412685ed023a10b416b44cba636477c1d4413b820617942f18251049e0fec08e83a9027605ca262c0c725f5128e08d9322893f0d941ad8b268937149c73c4491972a0a345a64231816208c2237c6792835112e3e9910a885316c4a0844058fde24ea08fc2eb023e228211dc2eb08dd073e07883a9080a07140e7411f8852178407882390896061408f4191832208ea237ca75087e04840e081c5010e017c225446d8ba61902230c0af0bb24f2a22fc5d307a202bc445444b815a056a216c187032e00aa205c1b1229d09763e58cac84b7096c12e880e87db12fc36d836901aa2044905884507da1fd420544238c2e4bca1ffc3bf14d90fae9b393ae876b0ed426986ca87cf1b9c38443b988620d7c1dc43db883a26d21dcc3bf08950ed681f82030da60ef4103420384de40ac101856b11190e362138c85031605a411f4381a2262a8216cc54507190a1e20a8f2d1e4e114426e881b0f622b7200ac015001e0bac1ff801516a24a7a0b2c16501aa034c52b416593e603644fc400d82ca0032139c3bd275d07de1ad8431147906b629b88070f2906762e78edc829710bc20b84a28287184c196408981120d8434a41178922124c2b3403d803200f43b886a7175500f600c8011022e00645d5803d0eea))))) (q (q (q (ReplayFast.packedGroup 6 0x80e0f681f7970a503452041ed805e2be20e7c689035f00a40569167266906ae2d78e9a82ef172c1a7406384920036031800d203d055e2168216829f053c5be414d818e05320a7d273029e054e3b88b84829f2a2401781530c2a055c0a7803c82a7054c01e8af3154a05dc2d985b515ee12f457a4177885e0f04309861c82a700f40a98615029e055e21986a4829f10dc9f68a830b6a053a0a9caf3024e18fc57b8821108648ec3098bfd15e9053e5c0837116fd053623f8d7b18ae462207ec19b08d901d64259306805f01d4017845716f900be03a802f170901d603a80fd029a1dbc9ab864905062ccc23290b2829b03f403a877521fa11949fa8b3282231c641be40fd80ea00bc5cd400785ba001c9c3408992664a2a03eca07280e28a203ac02f00ea01f4904808881cb4964382408982ae4c74044821b176a03943b780fd08be2eac5d88519097e14dc2d78f810c5103f60ab83d10a5602bc93a916b00520adc59d40e582ae2ed4044821b263a0a945d885370b5e03945b381531756146425f882681cb2ed41528bb10a6e086c98e80e50a2e14ac5d580d9097e1b6c90540e587a202bc2ec9275042a020c3ae40cf80521c241f18706811304ec566407d88ae00bc03a8089019e1684072876f054a2ec42d78a4b04561a6c26d887d10fe1fdc3d88bff00fa031c374903f16760d84146833b0dde369a072c42514960f4426688ac819f0224525888516cd022622b808881873c6c42f4089959a064c64285e3084e0f440728d9f07f6169491c4075805e01d40448457152a00f401d8acc811301d401780890ede18e40178a95007a00bc03a80890bd62b3406180170b66182c213869b0a3a136c44187af04be2cec27580cf191a2ec2067c5370a3a1a6c2d984db11061ebc12f887f10aa1fbc304857305d2106c0a680c7019e09040ba83910ac21d94390847923ba0c32061c60b084e17ac3b78021247618242b98bb105d210d434d85b50a3a136c43e88830fee1ebc1308337029a053c59d828b018e02041e782e10b8e47043af408988ae2a5401e84570c46292c56680c3090a168491d8b670ae62ec4174841b086a16d4309869b0c5a1474044887d16761fdc1e783370a4a171c7e98df10745030e52585b301861ba407e869b207e14740448b3a8187277c43f900f10aa16cc305842716ce15cc20d876b0da6030c0638c51048214945d8817509f214dc86840c38a3a06aa03ac02f00ea030c3b78639152a1dbc31c803d09d2182420e876f0c7214ac10d86230222059c5d891ff0f7e1f243fb88cf02ee12a42e380570e3a087a02bc76f0ebe1d541e780db178e015c380417790ba108c28081b70f29059e39783710b9e11fc29987548223184c08884a906e21c5c5d841118c2616cc315887f0f6225f480f84c11761030e03a802f0186044208ec6070fd211fc1168d7a81ef17ec17a40c3807a115c3098101176214ac204852b083a184c316887f201e05da03ac02f00ea030c03a80f708ae17aa07bc0f70223115c54a40f78222147444280750ede184c31180f70c5616cc2d0848506e2157207bc87f11061ec43d7863916ce097c5ff86e920962cea03ac075007a047401e88ad04522a6203ac07501ed047622b89fe81ef184c3118a051496040421e841f149e181c1e590e5145e03dc4ef8371090903de43e887f101214244e1801706e606dc0f540758c26221428e8111115a21f443f88830fee1ec480787af01ee04742d086e908ae16cc12f8b3b200e01d208ecb67083a04045ff897b0ed61da421e841f07962dc406381750da61c74872896c81ef089453f8a950dd210f49ea83c7067229dc173826081871dbc01e8639152901d6490887f0f6208ac4be807501ee2ec41e385fe80eb24844408085280e293c1348b46808316cc2d78a9c805f00bc03a8b7c805f1dc4061816700ea010408e802f0c262b1c5ce8ba3031a14645af927d060a16b42d783bd173e0654320402f805e2b1a0c6c30117b617840c285e7039d0476020807502ce030c08e818d06be2ccc056802922d6116a0c6c613086239d428c8b9c823b010403a81c72636047421885cb031a06bc1af8029166506be47381750541030e3b8804102ce0c6403a8ac700ea01040b381e90a56030c1ad835f162e02b496281af26de4bec92c86768187184c20a843111b611442b185ad10360dd438e87b104662e7c06380c283d314ac07a92fb09cd059e03a81730ee2059c03a8041086207a45638a8d1746400430885b3082e2d7c1ad877c83d310c45638a8d05a6105c3098b9f0d0219ca0b3c07502ce05ce01e8a8c82cf1dc403a816702e610545468ba313be21fc3d8900f04664dec06386d31af5059e03a816702e7184c5468101173d059e303853f151a170c1ed87dc828b1ec4807814480eb01d4020816702e607a409d8ac30ee2117c1e88b9317162e3c29093fd16ae17fc43f41e9807a2a220b9c1570021059e03a804103d207b40ab83d1082a054c29581670ee207dc2fe887f0f6208cc7fa80c702ea4bec0af816302320474050802b1266040c945817307e246c20fbcb930b5e2e3a0f4c04100ea07a40f6c03b158507a603a804103da14ac3b88415085e080c0f481f70b6616d45c64203885e1dc420a840903d307a42fe416fa33e063c0b7915283ef2a142d78a8683db1dc403a823d0bfa) (ReplayFast.packedGroup 6 0xa3637a829a85071474389427b9e4e0b047ab426f94aa29bc6018a6a84db24cc9704269852e0b8a132c7b925c205b6201816c84c310fc11287070e120d14673806484bf0494091843f044a0b94171834104ea24ba127ceb71fca141c7f44247809213da11ec2f1224508b629f906c844710fc1628dbb01764a8c11b421f8cb6325a0f7ca99081229820f2c8ad1405049e93c839c81ef17b40d1848b0af1018e93981270ee200640a780f7024e07940f7861100c62f5c105c425082e32b40de8a610f9a17dc2574063829e006407b812703ca07bc5eb891514fe018c53041ef808210c474d41e581ee00bc5344127952a03de00c814f005e049c3b880f6835b221c3e780850f9a21540f240f7824e07bc07b85b3036a15f421c876f12ca145c0e985cf041503de0f78439036a00f4093876f0b66259428b821f08aa16cc21c81b512ca221c3e887fb0f9a1ec40d68ac916c22ffc98380c71492045407b8053166d06b644387cf0f1a1f340da821d0c2206b210fc1ef087200f48de8175024e2ec444387cf010a1f3442a876f03cb0c6c39a81e526020ef419f41ef8d9a049e093806b161107b66568a64839307b401e852114f906e6823841b0db60722067c0db0e01015e03284f8803349cc0a7802f00ae033c00b81b9043e00643b88024803300641e881ef155a1dc42d18aef084a0f2425b822315c107be4ae81ee80330064533421f805e053c02b80cf0372005c58589d103da076c1e8821f159e1dc40318b6b084a0f2425b8b3f0447206c9e940638ee2105430a84310bd208d440d837520161ec40318ff2843f07b44ae8b6b0ee20fda0f6c03d152d06e658281b91751072646188cb101e1fc41b98daf062506e600b81b90049066e1e88461002d033e02b814f005e07243b881c9019e087c008822303da00841e4819b045310c41278aaf082a11441af8ae283db004411181ed0336093c198422382ee00840f6ca1920be0ccc40d41c9819e00442e5930503921b3410e822302ee066c5668bb103da0f248a8850f097e425437787cd0f621e8432c854f12f5088e01085eb0d0e18220e4c0cf004a2c22067cbab0ee22eac58680110446066c0e4823d079208645688615019d066e1e8872f033602bc29882791a7e167c9e442238c2a105c58c80210445072630a801102ee072420b8b1904472d3c6b542198eda2cf20f6d095226e08620e4c95d0b4106be30e83bd035d015e0a781ed00ae2ed43b881c884072b4c2da8a5e8393005c5da852b0392193439d85ad040a2b5a0e4c1c90c2a425456b809d177d07262958623084e36ec8df864b01e6062c39d85ad03921ba493d903f117a30a4419809905bd072630a90951ad6402c1ad887d16de2ff453e40cfa12a027620e82ba80af07b40a7802f013a1dc402b876f23a210e43118229159a045484a8609083a1f343e888850f621fec2f5901f0a5605d42858bb123fe2a541e885cb01ee2f1c067875e825304a438340f785d20d64967405784061dc491d860b084e18245d880570c4e16d454a8177032607242f54057a12a402c43e87d10ff61f34807860905d2182c21382230872185410e862309b618ac2f5851701e6106c3bf85c706e6106c22080f700ae315c27d41c98482031c132409d848e02748e881ed029e08b48ef8625039208f620b8615212a35ac3e6900b06b61ec4807887d157a50245b8422d813a053c0f6802f045a0dc411e4247840636ec305923b084e02740f6814f0e7616b411e91df07a205dc0c9824101ce03e40e18213013628846b5423d8e7635ac1ad855c8407091c2d0409d829e07b404e91d1047a477c3128bb104be072621285a10dd249ec07a84d10cc622f429582ef039209b4101425f8c2a42545b38acd0f9a402c20d82b8847b2a541b8843902562ec204ec14f1b76182c213809d24762ec454a85b5018108a627485a083db00bc366802f16220dc4017814f161208f40f682610452477c1e8824f04d20cc2127cb0f1032402c30983750ca908a6295802f0452053c017824f0bd22064805825e84d31094374927b01ea198c32f88bd05de09b42e44261961208f40f6852b0c2618b44448823066208a6212927b01ea08a20f6c02103d9097e34285c4849f298c2da8aec847b00ec11e424781e6109c32586e924f6198c19182ef1852171c1ca826d0eb508f66dd860b084e2c240108a1520be2084421823d013b477c1e885cb0326090407380f903860274109423d8bfa22b44fa422d884a168493d80f50a5608a6176815f24fe058a10fc115064d04ae2da812a83db287c5578fff15e105e646188cd20163ff4123840b12f5054e38583f8829f008c5be4117815e2fa2011c14f250e008a049c5af0a6e05e438f81170b16163439c856e806710dc0de89648047053c0a98093170a07b401183d1079200cc21284b710360964594403392ba0f4410f4023804616840198a40804716840c98d19037a29040118b8a8407172c98486c5239613ec24b86bc835f1094266832c8127053c0f6809320a2174c19e8ab90d1206bc0fb41ab8ba6066c1e88ff0812707b40a78b850406024c5c78b93086606aa049c5cb069e2e3c0498b56843f02bc22d906700520adc55840938866105c30a821d15860dd485c8521046a09642288b8b2016024c2958ff3049202b41d2810b02ba203c06382fb08f9)) (q (ReplayFast.packedGroup 6 0x1b8404740ab8002004400b8611007a019e141803f94fe00f42d48a988013002499e8063000200f4008828300ce0a4c01f82eb22620e12033c0670012018c21f82d3025247f2004c0010022018c2068017007a10fc1128009050600fc1758339070e29dc36980ab05221d4c0e640a585d608f201fc01100c6103400b803d14ee01f453f4009800200f401f828300ce018c05281250246109428293c51172002419440a5807a018c1418011081a005c308809994fe029403ec6110c5e22244118a9506ca235a033c0010022018c20680170c2201f201fc001007a0a0c00080990022018c00b8611007a10fc01f812906a60d3437c916b096a48a40339003014a29aa04cc0010022018c00b843f0a2e02640948353069a1bf4031843f0eae462c126412980020044031840d002e184401e82eb0c5e22244118a7f152a104c052836512e1029601e85a914dd02663088063081a01f601e871d0c5e21fc80787a5152901a621f87b9049900fe09f8e731f9a42bc7eb400180c60004090803f079e028c0e5800f879e028c29582310162038c34b82e3001e0a5499c802b09720aec38487050e8e0dec03f403f8252000401d852b00c604842af843f014a02640e5806902ca444409a807d007e0d44382916b096213c40af403f80c6059403e83f50806188c37a88990686356c147828506f616dc1cf8749214a0ad41278833007e16042c8407d8ea61d2c1bd810480d3018c0008129007614ac090855f087e01a40318001025202940e58099007614ac090855f081a10fc311871d0e5a1c9c142807f0cca128c38283f5111a1b4c136817504aa183c0bd807d105a16bc2d981ff14b905ee311807d105a07fc101406980d244420b2c72d0e4e1d3c0a3c07f0e0d04a60318001016b0484295816080d3100c1fa8d530582205c55c8164801f14ac3968727020a01fc3a683510e0a3f6425c400180c6003c034809f017a0002055c623105a16bc2d9937b20a6079203ec78b0ecd0126338850d12a90006007806300d202ac04f8525079e0a9c2678645002e184400081050aa234b47b48f5b0e4e40d483586c11eea16b42568f53112a19e43168f4d20b621fc23a8537100d0006031800f00d202ac32280170a4a0f3c2af804900fa441c000829726722cd41a4870500ca1c9c1ce888f1f0601046054001801e018c03480ab013e149403e81231266157c88380490c8a005c1e782a706560b7413b80010eb614cc25080411e523d747a78f1708de3d82000c00b00c610fc11287270e820e4c1ca807f00020bcc34c86b709420cd40208f5d1d0a3e747a2407d8c8a0f3c2af843f0b9a0934809911f0bc617bc07f84fb0df201941a983510e4e2cd46a940498156027c292855f094e12b43a3874d0092441c05d84f906f61be49958064809319141e7843f049a0b0c0244069879e10fc11282e30d2e09a41728295001609d4034842704be4a8c49989550e4e0bca034c52505c20f3c171933909720b9413a829504d21a5c03481291a7101a62af87470e9a012405d834906f601943824049887e0934809911f0542075407f83f506f62e2470b400f801e018c2af8049020a47440348220809301f46dd8063084e003c2af852520de154413092d9039a012203ec00f00c6396c79a8525020a3da47ad91d1059a05ec0a3807d002d015e082906f0e4e0de440b4049945e149409f400f80c6003c11180171b7601243a9874f0e9202d402b85250082018c2af813d897212ec2bd8ab91cbd015e03182230c4620cc02b8a2e816b10fc9c280b52456149412a828d00e20d442f68d5b1a8e01fa02bc0631b76182c213855f00ae039c292813d024a0ae40a086e500160994382413d947604f471b4057884e090471a818b01750126031800f0abe01a402b82b70af61494024405780c6003c0348dbb0abe022402b8a2e80d3109c95b40578a4a3172024ceff157212d2007c0630abe0124110801700d2018c21f82b3001e015c3a991cf0cae0a14020829080af0acc11b8eff23ca33f2007c2b30af610fc112800f0f721e1412682510cae1acc1a085f10002060c02b8753070e0a42034c0630abe01240348221887e4cf492893850a4a09441c285e30bde091a034c0630092188c4198a2f0abe01a4162875304423ca488385251ce10b160318a2f0abe08dc883852519d501a60348753090501a62928483256633aa02bceff1572350c84782cb00ae01a4721405785920b3479d404980c610fc31090130c8a47441628753058e07440248525261a015a162c0630c42209421f82510c8a474417682c506de011c02485250b8e1cb4446930d00fe33fa176c06305c31914163c5c70905099621f8225024604941a2892e847b10fc92e824c846f10fc809824d0c4249741fa8264839b073424e8e60839b3f441638e6c8397048421f9223039a072c11b80ef0479028e0518f00825f087c6a2840306f2324c1a94089884e048c092812f01110b5e20183f525910b4e16280b480d3395472b80691c9d0b2e7988f231b263af202ed1d1094a0172162d38321d90b0e1e7900d0d2e011485242c1a5924b8215dc5270162161c11842b9824604944aa8141079e0a12150c16d28760e6a0b2c32104a9033621f822505d628ac21280cd0cdd0416292855100ca41ba05cc10501720594741429b92f6296a09ac1350545) (q (ReplayFast.packedGroup 6 0xf401fc06700c50026002803d00020024534803f14fe0974823400980222a7a002c0630012103412280690012133c0028bd70a4a07ba002c069000a01060208590800b01a42d6806300ea36ec305842723a2149411f8005093212c425c8481197201bc04f807100fe169c142805d0e021d043a48d530da101d603a861500d2018c2068009086e2a745488a95281a0dd404e82590dd6092453b810b093501d6004800114d101a6031840d001209140048063081a0004534821d0c2a10dc316831510fe403c54a8a7f082e1974270937b074a1352004c06300b61dbc00485b500d214940b34069881a01963b88bb08013016c032877100c600042068bd7237a05d43b786cd00122ec42548437035900268e887710c2a10343b78623176210dc0d98c1f001226ec3e78517077a0f0c0428bc703e60204383870905c61a5c486406580c6103402d806500d20dc400084a9036a074c0ce406980c6016c032840d0c121dc420686bb1762069c15e40658002018c20686cd00b7016c032806917ae052c2da8001161d01a6032805b082e01a430a83e080d316d42d98001161e0dc4556842f078218fc1818c3d10361c7436987b10239019602d85b500ae01945eb8bb080cb000402b805b0b6616d40328acd0b6a16b40d9853d0a2e08145d8406596060dc4582405ba7da015c000884d1611013e5578a1f260e2bc201fc03d1531003e178811b0992038c062400b8a4e427a004c43708f500163058c25029100060318001000a10342af8008800b00040318005001604842068245007a04fc0078001000a018c005840d048a00f401f805b14e900fe000876f000a018c005840d048a00f409f852b02421cbc21f803f00d204d4146804f04aa01d4032870680eb1cbc32d83791a8a0fd4888852280cb1cbc649806501ee1d62027c16d024e4972005c001009e00f40054067881a0912027c001000a018c20685eb048a18241b886130a3a005c2d9804917ae1aea024c0750c5500160008063081a002403180050242193c007806300020014090843f0092444405a40498ede00ec295864f009e29d43dc90a5009234f2027c72d0e4e051a002c0010ede0014027400b80160912002c063000a049405e8001000a042c02b82450c1217ac309851d0d76107445f871706d22ec202bc40d00c5013e31c8008801700043b78063087e15d2002c0010ede018c21f8575000a002601e8244800b00043b78063087e15d43118009079e00142138dbb254618242f58bc706ce002c0248141051a4adc7258efd239e0ab47874049850a1a3c837400b8c16109c3968727071e059403f84ef04810026000876f00c600142138dbb0012012402b8295013e0b8a004c76f0e4e0412002c0010ede018c21f8575049a404c2f586210f72447c07f852519e100060318001000a019c0668011044a1094175872f087e0024091812500160e1c18f804f13ee0502027d0e303461ee402782510bda022a005c1250246002c4fb89548017109417593c5113a002a004c009079e0292004c0110e5e0022033c0630abe0012005c42505d610fc11280090246049405d892f233e002c843400985d610fc126823d02da303a002c009079e00040028063081a10fc044812117ae02ac308812f00fa145c1788bd70242010a004c005007a018c00481210c26019a004c0050002002400880990b9e14c405882e322d612e204cc005000200245eb80ab0c22018c206872f087e04bc20183f5073605d4094400980c610fc1268063081a000400280890022005c308803d0e5e10fc0b680b91aee05ec1a9875f05061bf400440898022005c308803d05060262034c6070a86063c0b781cb0af1001603180010e5e10fc00283cf00d2048409f852b0306016c8cf8135051a068423f808883431d4c3a587090e52019202dc225087e1cbc1e78121027e060c295805b17ae497488f8d3d0302041a044c60727e64fdc04484f480d300141e7800100c61cbc21f8069034248ac29141a18c0e122c0d190630af21ee48d8406980c610fc126806300021cbc00283cf00d2471c29140698c0e122c0d1906300d102e639783f50736060405c400580c6000439780050742068405d818f0ff10686031843f049a018c000872f000a0dc421f90130bda05ec0b79153228e02e644782e2800b018c000872f087e001409080b904aa17b4933817b8b9e000207bc5ef06424f6c82b40b980c60004002843f0e5e048409f852b02da49741fa88170a0502262a08064800b181c397843f000a06846dd826301120e7492e8ab902f50016303872f087e0734002919f04a203dc1c240058c0e10fc3dc911f017203fc20183f51aa64a2c40b8ab9000a3aac27e41cd8b8608b432241cb957215a41ce41c9a68621fa02dc60706fe0e2c02d8ab9075a15e20c1c6070916068c3dc817ba54a15e2093c3f5024d00fe303848b034609fc16b803f0af215045c4413f8b8608b40e541279a8a087c69d40b9847a02ec2a1818f024d00fe24581a324aa4b02004c03d017100060318009019a0004309803f007a146454c403f807a00fa097c2a3222201f49f18c1080fb00f4317887f0f6229fc03e826e825300f4008861300c610fc097875b0b5a18b443f87b114fe09bc14d851900f902ae01e80110392297a047cb3502b90026031843f044a002405582eb0d96) (ReplayFast.packedGroup 6 0x22c02e8001003218442be80230026013c31693fd0c5e16b428b8b0f037625bc2a0868901661cfa027c889104617a45844013800a00bc006808b00ba00640118001009e16bc0098b03143a3ffc555404f8c2218b443f87b1009d01760068005005e2bc2006c0710116000400683d1000a006401180750b5a16bc02e863b013501761748193084e10e410e83d10e5e41446288267018e01740dc80a0813716bc5278447201620642f4809a81432ec468a8baa813f073c0dd400d800a008c00c8071011600040ed8013013216bc04d8ad5082e026c2f487c10019026621c8e9a80e3001400c80230002004c21c857d00e1022e943800080eb0014060802280bb17a447a80ca801b10cc30a82351396402c10e824904b60032002c001000a004e0d581ba800b0014000805d084e064c04583d100ea190c0bb8af127ba026431685ad279608440568012813321fc8079047161901d6002808b0132027c03a80170c2202849fe862f0a3a2872050c8891046019c50f40758002001402e808b07a2026404f85cb00ea22b450f4075885e110c43f8889201e208c03392491426284403a8a1a813f00140458af0813300140458001012b4a1c584408b800201740c9842701164b5c96d80df01d60f440bb80990866027c056809512664ab204fc217041a16b49d540998136066c000408b8142026400b809f0115028600092870132026c00b409f886632b40de900b062a20642d78067149d026e21b81bd11522ec204cc00100ba026c04c809f0b960f448ef8193084e028204fc09f0116185452686030b51027e02e808b013600040c982db1032402c7f981b103c1026600081930b96474430a900d00fe02643e6900b201e21f4317851705fa1c1204cc00107a210cc30a8193084e3fcc04c8248813700048ef808b0c2a01740c9842707a24a1c2dd85cb0802291c305824101f2039c0d282ce8133042c0d880990425022e04d8017011610cc038c1bd00e20c52045c001250e022a04dc00100ba064c8ef83d1250e022c2e584270136027c050cdbb0c164a2c12083fb0806039c07c81c323fa084a04fc41714722db458f93cd151d026e02e91d10002172c0c99287011610cc30a900d00fe026c08593a30492145c1ab87cc8137000402e8193201a0f4421385cd01320a3c109845903620fec7f98c190f9a1c744584099a01a1734147807f08b20d441fd8b35072d022e2dd8a3480eb477c0c984271b76182c12080e701f2070c04d821280e32dc42d78b7280bb00140388af100e22af40388b7100ba00040ed8071011601d42198615013a16bc03e824910fe042c317851700022dcc8ef80af24ea1d0c0ae849901de2db202ec05d00e228e2045c00125ae2d9a03ec41d0f62403c875901e80eb10cc20e8615043a18b41ef831510fe1ec48078473203e08cc00687690ed605fc05b867f0aaa000c3d088a3098612fc36e4071800a01c4557807500fa050c20c887f11121ec4807882327ce1dac183897080fb000496b8071000a2c22038c0750002087430a862d10fa21fc805900f00fa106c3b592d700e22b3203ec07500024b5c1e884190c2a18b443f87b1201e1dac41c8ebf27ce0bfc43e900b043a10dc6568315101e2ed41d285cb1f8101c62198ebf09c201c47f94075800a01d4557807500ba001458785210b5a16bc50f800107a24b5c057853124ea022c9ee8b0506ea096403e8ae0811700040578531097649d41e892d723be12640458613160248a41ba825905ca2b7a03ac07515aa01d402e85af141e00042d68ad70a6202bc25d84b907a2477c24c808b24520b942bd82ab156d01d602e807480fb1364134906a80eb185410e807d013210cc11a900b1fe6092411a84190002076c4f0800d0f621f2440d88cf249201d42274099881a2ec2044c0af1a7e05e495d407d8a4200041e884190c2a08742d685af013a0dd40448099086608d47f99249089e01f40578178813310345da80af08b610348ef84991756022e00784830055022630a8375013a103400083d1083208745258433046a3fcc924844f036201f446f821080fb106403aca2d00e30bec902405d8b760172034d40d1599017602e8005262a2aba033c369085e492202ec00515e1004e009928b07f60ddc00981d92516488403d90c0808f29d40e281c1024210fc05080ad02690106091812502ad001621f800107a20104023805d0422070400280a7020602ec178805ba01a0d3422c82d50e4e0e72002c00100820174023843f26320f4402d800480bb061c0cb805c80b7000402080a900b6061c02ec1fb0709016e00083d10082011c39683ef01521c9c03f8211111a07041134041800210fc1e882250082011c10b8215032e040c178838305c9011e2ec80008083000421f83d10bb2085c10a8187032e071405d8134800b0e740238285043e1d6a000c0630012019c01f8009000a109403182eb0002015c93d801127ba016c5eb86830da62a5420b876b119a210c020862c80b700fc002806300020bac212927b00224f7402b800914d210dc54a820b00b60ed452f405b884a082c52f8a73077e0faa01fc05b001200fa02dc001000a1684004805b17ae2a749fe887d201632b4534405b8012001403180010b421094206805b14d21844105405b83da29649a287cc801300f4002813700b600f2002c009000a)))) (q (q (ReplayFast.packedGroup 6 0x2eac1fc8519097e211c20380550a21008e01180270a4e01e2011c01501c2029a00ac02700460304013802305d600a405784df01ce009c01180af014e176401c843301660ef430a804f0c5e00a428b845b002a137c91486230456183404481790d62020c9bd805f0da64cec4178705064611dc835404f90fa21fc80587b11fe63fd40d8817500bd008e01480a7004e008c027851700f302bc07a86e908b605743828079113215f400c81e8809f00e430a862f10fa21fc444900b0f62208c7f98ff5217206c40ba83bd00bd008e2198039082a009c027851701de02bc2ec809f012202a405b8019004616bc28c8218816f009c071814e812309ac17284bb04e21232027c6150c5e21f4805804e80bf02bc71f402981da00a405380e50a2e03bc195857d0ba6152c2198039082a02dc0ed8133015e116c04f85b910ce21b443588030f3e226c04882a700bd02461b680910d8239aa076c0290afa009c00c81e9014e174c05780e50a2e03bc22d80a9278603b40724029804e00a406080a7048600a401380f501ca145c07785d30866185401c80f7015a057408582490f9a1ec47fa81752266084a07bc5170052009c30380f50dd2139c84c85f5073100a605380e50a2e03bc057845b22d600a415b80ec81df10cc01c84150c2a0ef49ce930327c103b628c8b4081cb185401c862f10fa21fc444900b0f62208c7f98ff5217206c40ba83bd04f1032e2a68876814f009c053823b0072184c06080cb160212fc28c80af09be116c2988471091e101c36987050dde1444424883d227221da060c6e901ea14ac060802901ca0eaa073c425145647da065c0a70c26032c28c8039004e08ec57e842507924d1456f881b04b1032e01c8027047618bc065887e814f039c01380a707a20f24011803901fa2c24115822881d3042c39b40e795fe029c01340e389ce0094596409f813e102c18a40e1970a00945d540c595fe031430880188197387457f40c596122bfc06b81ae8073009c01c88d501e20d5202fc57b056d00e60138039015e137c39b85d90a62116c0b1807901ea03b4070805f026207041078189091a32e487b4039804e02bc26f87370a62116c238810b02c6031c07a80c5079200e2062c48f018a2acc2bd82b2818b0ec428940c18dd2007c05e80f523c502f627384d681771dd435140b9829e2dea05bc2f7004d00260ed8008816b05c4088403d83b600f2059c415182502a615382de814f08ec01740a58a3e4c448ea40a18a4a1672025d2fb00964e42013d287004d027e30a81c90c59019e211887c804f019c002802716b101f696280af0a62027a033c02700ce01f400280a880fb009c00280af0a6249d495f8a9b258a2c5c2bd8bde80cf02cc013c2d1004e00145ce4027804e22b4052402780fa019c013800510fa402c57d925b148501f603e88ad00fa0284013887d20163a04053407d8142019c03e40a181420ebc052c067000a2912050c067014a0da420981e680cf019c079811680cf00140338b9a813f176409e4071815a4ca2033c0a10216016c033861508660924805823500ce5034038807d800a28ca033c0b300e2016c013800500ce206c3d89307142d019e0138071000a019c50b407180b60284085800500e2185421993a304921f34805881900fa027c28c8b5a813f10cc20a814508a101f630a810b086609243e687b11fea05d41ef8add018e02d4002809f00fa2d7205ac433082a185408582492016206422881450f9902ce01380a6807300a497d83490071029601380a481570da428d40a1804e1cdc05080ab01664c545b340b3800a290a055ca0d00d22aa2050c0270e6e001405080a70153503451940a7800a2b9a050c0a10e6e0014a068a448143028498a80270e6e02960028a1681432af405083af0e6e001450540a1804e2aba04fc5d1033d01d64ab8e5e80e3009c0028afe809f42540a740398cee4b12013c0a900e201d401c8017009e009c0529315013d01d6027803900e201d400b405d80ba2b1a03ac1c7044a181c29f862109121b7c2638890807300145af8075007200146e18b9c807301d401c804f25f2031c0388a39149a12ac46586db1082028203ac04f074e00e601c8075014e14740388519146d01d603a80a9800a2d7a03ad28700e900e6052851d01521844317887f201e013c0388a2d0da600e2054cabd014f4a1c052851d00eb0294308931300ea2b32052c00500e2291201cc5d10071027e55e8dc315a1026e3278ba280eb0da4414404f805e01c403a804f0062293c5b88dc3177100c680e8031038214340814031887e0e141288185006217b41f9407580e201d404d809f147e160c5d58a4b16ce4b8c5c2409f80ea01c404f801681433084526409f8b5e00145af863d1739026e038809b002e160c017409b80ea01c429b86110c0600145228b5f07da2e7203ac071009e182c03a8a3f2636071c98c85830b964dac1f8823f01f24e0403c83d709e6500203ac00500ea00bc2de8b9a80eb005c2d78613000a07d45228b5f06d24ea2038c04f005e14bc53a81210bc617bc0e281c102d208040c8802a809f016c027805d800a291498a8b5e80b70014563404f805e048402380e8802709f402d400d87a21182002c013011601740068001000a00640178023009e16b404f85af161d013e308804f0c59004e002802f001a) (q (ReplayFast.packedGroup 6 0x2bfa008c011001a001c01385a1002e2c3c02086c3161a2c2428f80d706c6231a00bc007004e1684008800d27fa22244118a090129004650f800d829e01440a7800d002200640038049141e009425e8016802300340088035000e009c30a8ac3004202942298b8a806b0144008c00d0032001c507801101422932008c007004e1684507861502a5003600c800d002200c600385ba8023004404189fa8023001c36181f6801b0064006801700e60042006c019000e0034013807300910096003806b14090036018802500321b0c031800c804b400401a8007004a293201ac0070ef600d45d54021800e50345c2401980ae008430a8007148a293c5078019013a32b2010c02100af053c028c00708d50086028802100c62912028c011002e001c5278a410b5e0262024c007007a2a64544877b14090106003832f004d003600689fc807f184c2d785370126124c0df858e8043001c80080268017002c264803e8023001c0088021004d00fe95085c108fe07f426984b300c100ce00392cb005100c600389eb19590036003806b142d001e003803100ea01e4006803f07a200cc366802f087e08942f5876f008210942d082eb145614140428ce70d7601fc06980510e05010600386130ede01e4006803f00620a94032807500661b3401786090bb2019c02f86ba8063001c03c800d007e0f4401986cd005e10fc2f5855f0062182435d8613260e034428e87c500921ebc2d68085002e042408583e5008101463698086806700cc28e807c806701f430a8007001a01e401f805100ea00cc00b85a10b96182406a810f00ee496a028c07d00ae001c03c800d007e0f443b78033002e47442e5805100fe1494067875c8067001c03c800d007e0f440198085800e01e43b785af0562019202bc00d000e01e401f86150ede053c00c8bf9201621f4152805700c901f6003800d0bd501de4f887d080af16bc315400781161dbc0478597151a00f40038aff044a00bc21e8635158e1474309805716be15640f19359010a031c1178b9e80af165c546803d000e2bfc0178613011e147431a8ac7001a1dbc98380d108321f143d887af10fe136c38b931f0b662e7c5998077002d001e2cb8a8d007a001c2298b5e800f090c0478597151a1dbc003814f00fa1f343d8930705022b1a003c2f70c2a165c546808f0ede0d741748bf90872043402b87d10dde1fec19b828b000e2ccc233851d011d001e1e980070e05023e0068a44811300fc4fe408798421f9426d4067801a17ac28e843f00624c6403a8017097e16bc6898066810b108421d82eb03c61ba430385bf01f613b44179337081e02d443c857880ef170c1e9875f0eba40d439580db00ed020e01e80738a4a148c23f85cf03fa12c403980f9213e1ae49a440758ee22eaa02bcbf9021a10e4225400d80ae43f402b800d250e0044000876f09d201d45af407d983e2bfa03ac057001a4a1c008852b000202f4599876f08ba0ef49658ac7151a01f403a93d080fb003402b928700224b2c0008a8d158e05d40be92a1173d01d63e18085000201f40d485c300ea020c313827a810707e4040829080eb000403a407d9d763b0c75e82bf0c4e07e203acf030c4e3c1475d85c30351003602b9287001a00045d1405f8832036411987c510821f2410d805e80af01e4000800d095201e48e880570ede172c1e880510d51017e05f80cb1001015e006801900f1003602f928700ae017c943876f001a13a40b9400d8a62017c87e800d00fa00f402f807500aa020c1e18b32810716cc3088aff036a10742ab8b45183e2e7c0ba87cd0f62403c0a68232801b0034563407d80be4a1c5464075805e017c943800d0afa1dbc0e9808300fa02f45468aff166606d42d98075036a307c3e687cf0f6220340a781eb07ba2b1c8ff85cf173d01f61e987090e0e001c357807c810700f454c8a6114d232b43e687b1180629fa03ec7ed000e4dcc14c828880bf017c00080798ee22e6a02fc7710ede2e6c1e888d317360f4402f852b0ede019429b85af015e176481692750eba4afc38e848f0e6a11c4061858c80bf003435d86230ede2eac5cd83d1054a01942d7805f180618241e48bc7015e1764737405f8f6221fc3e188570c221dbc2d785370c56145c057902d02724afa006c771001a01e402f92cb00c62e6a03cc05f001a00f412280bb02d501d67778ee905520afc7758c9f1c8900369438623001a250427191bf2002019405e8bc70b5e01f2006d28700be188c0068531015e176495f927500ea41dc0ca8a9b20ce16945ef8bc680eb4a1c3118065245216bc9628075178d019e30885af00ce18aa02fc76f050215f402f8245015e14c493a869322be1cda02fc7710ede0a0402dc0091735007e027801f001200a402f92cb00b62e6a02fc04f003e16cc308862d10fe403c3d8887d20160024014852b0afa016c5cd8ac715fe1dd4080841d17fe46345168c1d09d22e7c063871d0da6042c5af866702ba0c2402f405b8b661844316887d201600249eb8afe803f00a4017804f0b661844316887f0f620484295857f005200bc01c801f00b5017e54d85b680ab43f4043404f802a008a00fc121087e14ac33782eb01ea007c37a808f069900e609084e48053005401e802380022a3200ad287004e008c06080af002a029c30a80390a62137c22d8471091e) (ReplayFast.packedGroup 6 0x5603a8bc7004e01441af8022801b015c35f804e800300040ee8001001a001c09d80048003444c00a807d00360004017401580f6018c00a863507b201ac7904015802a444c0034015808a03c40008015007a094a00ac04501e2005404080eb0002037c00e803d22c500763028ff70332092c00e40018026000200ac04500c600d40788013007e00060008014807f18d4302803f00b500d60318635000e00d402dc06b01090116889805b00c618d40098045003601fc00a80010115011630f860523e23fb44ca83f10232066402292b0807f07440ac825322c6121c7fb403d82aa0aba01ac03500de0dbc8c28fec806b187c8b1825100da0fc48d9402f8c6a01ca00ac635007e00d4009802f06b2005409d807280370b6401e82d90026063418093950c6a006c1ec801500ee02e2047cde512e1022e1ec8f20808f011c01440898a5a0014296853100f901ae1e0806b07862caa03dd1130015016e03e800480ab1f3480585ff103209ca023c0331806006201cc3bf0071008e02083c50045010e1e88004804b10cc6f44021879e1a5a000c00100b60d7c01c401380aa048439b8021019a193c0908a75223e1ee4009843f024229d43278021025a404a009c1070302004a010d26d0009004e090843f00420f3c2e6900d004a1c9c009402194ea193c9368531087e0484010816d04ae0334090843f202605842f192ad00de0e34090843f24ba0fd401087b902da447c0669013020e17b40c0853102be010c03d876f008e006203dc59b020a1e6c393869f0e35011e09080210f72447c06681070a62057c0638181087e49741fa82e702da01ec02e8009085e00c41b2844d10361fbc188830b0da6099c9db859a804300841e88046809b109c02640878c0e10743d8900f07b608cc51685f5068d02161ec8e4c810706dc1e0842880ff00f41e280148017002c002407380fa0b6403d806300e60f04004407b882e106c01f407380fa00ec014807d0a8a012c213800900e608e42c983bb047d01ce16c80190db6031c06f80eb00e6202c3f7900f061e4b9c97a8be104ce0b9c013871d028210fc53a807b17d901ce0638063036e10bc16c80190db6101497392f505ce0fa401383b3087e01ca03ec00b000d011e09d823b008e048411e816102b6100c1fa82f10a564bc203cc3e7028d01de195835f053a357a03ac0090862009a039c28b17d901c620b854880d70ffc54540698866239a033c4270c950006000849e80cb0004248406380020e02030c001267d017e000938e80bb0004844405b80022d5202bc001175d01460008bc0809f00045d9404b80022f0a024c001160d01060008aa0807f00045b2403d80022cc201cc001163900d60008b388067000456c403180022d32017c001170500a60008bbc804f00045ca402580fe0a3c1a94023882a45bc901400d8266003200fc5d90a62007a010d2850009007e33a804b00e100660008b74802f186c1db401580022e62008c00116250036000800d25da0544000800d25da294a006c4690009002e0008150801300045db40078002294a002cba50003002400880170016001c002855f05d6000400a843f044a10946738a2b00fe0d4c6cb86d3001a1844301862f10fe403c17c80110002003430880070012005c00580050abe005496b8acd149602945d540178022000400380150016001417592d7084a005c00c86e9268a1b2c3e6881b003e287c0108b08803f00440008cad0019006600b800700220014000800b002a00343088425268a21fc301862e802f00440008007002a002c96b8009141e01a455740118016004400c8055002e00440038029003e00545468aff1746185408084bd173d0066008800b0032001c00f809a8033001c0088017002a001c5cd8a8d03be2bfa008c0110012001c02e4011802e008c00c80111519008e00c8009000e29145638b9b151a22b4444882309fd00660058007004e161400b8007004e29145cd88ad10fa21fc3d88add1fea3cdc063803701922e7437480191af62e7a00cc007201e28b48c6867f10ba26bc10d800d08461b1c01f401780122b1a008c5a10b66002c00385a10842125449040098022020c0088009002e16d45cf4017802200f400b800b00720044004801915fe10cc00c80110012076c0038aff0d0218542704019802e00cc02d8010802f004401e800b053e00240038a4516be184c28e8017173607d405540178c6a005c008800915fe00440048007173e16d49f640178106004601180190016001c01385d700224004586401180320034308800b000e009c2eb82eb0022147c317887f1112403c411801716120be43698aff0d9600866548ae2803300c40084017800e16140134011800e013c044800b000e009c00685d7143e40040de86030a79002e017800a801b001c01380150b41002e0058007001a005400b400b829e001c006801500c600a400f800b0022006425e8ba28017001c006801500c600845638007003e0054031802900162e8a010c00d000e00540318011003310e4003812b173d004600380151519002e0798527001500360a7800d002e001c01385a10c2200440068a1f155e02945868019161e00842298b088043184400380a5161a035c1b1856311ce1c740ba8c748033001c01385a1001a4ff42d7887f018a2bfc1ea85fe80230034008801780c6))) (q (ReplayFast.packedGroup 5 0x3c82007c0010016001c004800d001e002c003800d003e1f3480780110002000c004800d002a002c0038061002600cc08f91bf0035004e805823500aa00e2008c0010016001c0048417001a005422788192016003e07480168007000c000c0010021000e0058007001200340018027022a007c0eb806506be0efc0218db68007186c10e800b000e02240048417001a0054007801d05ee004c0198069011e4cbc40c881b2016096c3d8801715ba042c08980c7006e000c1d587a30062010c06e83bf0b123efa00ec00b000e0224006801d008602b464f803105560fbc9cb90f6803b003c044801d004200bc01884bb15723972010c5d9001900760058007003e0032009c0f111aa058a007c00d0012002c0038089004e0d6c1af80190062218c019909500aa0012006c00901120034208803a801b00ec000800f0066002c0038089006a1dbc22480110056010430d81b3004a1f342ab81750f6201440028bff0e5e031c0b18081003a16b43fc800b000e02240198bff018e058c3698059008e18cc3af800d0062008c859400f811200d400a8001005200ec3b7844900220064020861b03660d941ad8031004e00b400786ed000a40340108175010207c2007c00b000e0014007860b01e6019c02683cf0316025c00940298da600d437480290016001c013835f00621c44002402980c6002c00380f1011200ac3e6900f26f61dbc03c8029000a000400891d118a2012c1c48050806b002401a83c1008100ee0008009002201c40204035882e0054661802b800200446c380408047000400580070e0e1c24215831d08820d2c0af401b8032411c01440158002006a009c2e30146008a006cc9f0aa24422000c0010b9e0052000c00b000e001493980150bb200ac000800d006500060448013007600041e780a30162023434b848d096900ae00580070112004c1de805d0162014c329808d02c2496410484b4801b00542ec85c7000a49cc20e8041001a0144041804a802b00140158457002900ae0218034802b002401a803d007e00ac0058007178e0004019841d000a004c00a80270e5e0d7c1dc881b0f6225ec5ff8175018e15dc02292dd1e1d011600580070112004c0ae8c9f1f4e3a9c28384a11f4900fe0058007006a00f40008033083a004c03a83bd01120024227820710361b4c013803100c60d7c60b8051010e0a1c014403d879e001201ac00b000e02240098035007a419c05884b8807b00d40058653000d00d600580070026022401780310016001c0029005002600242318026805f419c64f84b88057002c003801300c9008e14a802a803b186c0d991c52139006e21b805f0091) (q (ReplayFast.packedGroup 1 0x6004800b000e003400080030112003c08f8033015e002c003816102c6042c0638595002d003e004800f0016001c006801f03ae0efc00c83650086) (ReplayFast.packedGroup 0 0x3011200143238000800b175400040038ee6000600092730009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37177 : (runProg 6 (evenMask 217) (s37177,get4 s37177 0) p37177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [12] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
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
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 53] [12] 0 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h26 h27 h39 h46 h62 h63 h80 h88 h91 h100 h103 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s37177 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z599,Z4742,Z599,Z599⟩,⟨(R u93 Z1492 93),(R Z6008 u116 116),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),Z6628,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z141,Z3760,Z141,Z141⟩,⟨Z930,Z4968,Z930,Z930⟩,⟨(R u100 Z1750 100),(R Z6146 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2528 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z295,Z4032,Z295,Z295⟩,⟨Z1106,Z5259,Z1106,Z1106⟩,⟨(R u39 Z1978 39),(R (R Z6308 u16 16) u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 (R Z2887 u116 116) 120),(R (R Z7402 u16 16) u80 80),(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z481,Z4351,Z481,Z481⟩,⟨Z1336,Z5536,Z1336,Z1336⟩,⟨Z2198,(R Z6468 u88 88),Z2198,Z2198⟩,⟨Z3324,Z7497,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4784,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1528 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2421 109),(R Z6672 u116 116),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z178,Z3808,Z178,Z178⟩,⟨Z985,(R (R Z5050 u63 63) u127 127),Z985,Z985⟩,⟨(R u100 Z1848 100),(R Z6188 u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2579 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z334,Z4130,Z334,Z334⟩,⟨(R Z1143 u88 88),Z5329,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2056 u36 36) u56 56),(R (R Z6334 u16 16) u80 80),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R u62 Z2963 62),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z504,(R Z4442 u26 26),Z504,Z504⟩,⟨Z1359,(R Z5638 u26 26),Z1359,Z1359⟩,⟨Z2236,Z6504,Z2236,Z2236⟩,⟨Z3366,Z7562,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z722,(R (R Z4825 u63 63) u127 127),Z722,Z722⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z6078 u116 116),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2483 u80 80),Z6747,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1002,Z5109,Z1002,Z1002⟩,⟨(R u45 Z1879 45),Z6232,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R Z7192 u16 16) u80 80),(R (R (R Z2653 u36 36) u56 56) u60 60),(R (R (R Z2653 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z365,Z4196,Z365,Z365⟩,⟨Z1186,(R (R Z5389 u63 63) u127 127),Z1186,Z1186⟩,⟨(R u109 Z2115 109),Z6382,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3079 124),(R (R Z7443 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z539,Z4535,Z539,Z539⟩,⟨(R u27 Z1419 27),(R (R Z5846 u63 63) u127 127),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u100 Z2270 100),Z6544,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3452,(R Z7636 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4920 u63 63) u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6110 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z6805,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z276,Z3991,Z276,Z276⟩,⟨(R Z1039 u116 116),Z5202,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1945 u46 46),(R Z6270 u116 116),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2764 120),(R (R Z7304 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4278,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1207,Z5457,Z1207,Z1207⟩,⟨(R Z2158 u46 46),(R Z6428 u116 116),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7471 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z569,(R (R Z4669 u63 63) u127 127),Z569,Z569⟩,⟨(R u29 Z1471 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6582,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3496,Z7753,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3572,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z607,Z4753,Z607,Z607⟩,⟨(R u93 Z1496 93),Z6016,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2362 109),Z6638,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z158,Z3764,Z158,Z158⟩,⟨Z934,(R (R Z4978 u63 63) u127 127),Z934,Z934⟩,⟨Z1755,Z6154,Z1755,Z1755⟩,⟨(R u49 Z2532 49),(R (R Z6945 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z299,Z4054,Z299,Z299⟩,⟨Z1114,(R (R Z5267 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u39 Z1987 39),(R (R Z6313 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),(R (R Z7406 u16 16) u80 80),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨Z489,(R Z4370 u26 26),Z489,Z489⟩,⟨Z1346,Z5553,Z1346,Z1346⟩,⟨Z2206,(R Z6476 u88 88),Z2206,Z2206⟩,⟨Z3328,(R Z7505 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4792,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1534 93),(R Z6054 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2456 u46 46),Z6688,(R Z2456 u46 46),(R Z2456 u46 46)⟩⟩,⟨⟨(R u100 Z182 100),Z3816,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z990,Z5062,Z990,Z990⟩,⟨(R u100 Z1855 100),Z6198,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2591 49),(R Z7101 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z348 u103 103),Z4148,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R Z1147 u88 88),(R (R Z5339 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 Z2070 120),(R (R Z6342 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2982,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z508,(R Z4450 u26 26),Z508,Z508⟩,⟨(R u27 Z1369 27),Z5719,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2240,Z6516,Z2240,Z2240⟩,⟨Z3378,(R Z7571 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3682,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z748 u16 16),Z4852,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1624,Z6086,Z1624,Z1624⟩,⟨(R Z2487 u80 80),(R (R Z6780 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z249,Z3876,Z249,Z249⟩,⟨Z1006,Z5141,Z1006,Z1006⟩,⟨(R u109 Z1906 109),Z6242,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2705 u61 61),(R (R Z7199 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨(R Z374 u16 16),Z4219,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1193,Z5403,Z1193,Z1193⟩,⟨(R u109 Z2128 109),(R Z6402 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3085 124),(R (R Z7450 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z547,(R (R Z4551 u63 63) u127 127),Z547,Z547⟩,⟨Z1451,Z5890,Z1451,Z1451⟩,⟨(R u100 Z2277 100),Z6552,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3458,(R Z7660 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3729,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z906,(R (R Z4936 u63 63) u127 127),Z906,Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6120,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6822 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z283,(R Z3999 u26 26),Z283,Z283⟩,⟨(R u29 Z1044 29),Z5211,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1961,Z6280,Z1961,Z1961⟩,⟨(R u120 Z2776 120),Z7313,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4309 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1215,Z5474,Z1215,Z1215⟩,⟨Z2177,Z6436,Z2177,Z2177⟩,⟨(R u62 (R (R Z3181 u46 46) u61 61) 62),(R (R (R Z7478 u16 16) u80 80) u116 116),(R u62 (R (R Z3181 u46 46) u61 61) 62),(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩⟩,⟨⟨Z579,(R (R Z4691 u63 63) u127 127),Z579,Z579⟩,⟨(R u29 Z1477 29),Z5980,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z6590,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3506,Z7802,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z614 u80 80),Z4768,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1500,Z6024,Z1500,Z1500⟩,⟨(R u45 Z2383 45),Z6652,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z166 u36 36),Z3774,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u27 Z954 27),Z5006,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u39 Z1782 39),Z6164,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2556 113),Z7021,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u39 Z310 39),Z4088,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1119,(R (R Z5302 u63 63) u127 127),Z1119,Z1119⟩,⟨(R u39 Z1998 39),(R (R Z6320 u16 16) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2921 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z496,(R (R Z4418 u63 63) u127 127),Z496,Z496⟩,⟨Z1350,Z5572,Z1350,Z1350⟩,⟨Z2212,(R Z6484 u88 88),Z2212,Z2212⟩,⟨Z3337,(R Z7510 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z694 u16 16) u46 46),Z4799,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1555 29),Z6062,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2461 u16 16) u46 46),Z6708,(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩⟩,⟨⟨(R u100 Z186 100),Z3830,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z994,Z5074,Z994,Z994⟩,⟨(R (R u100 Z1865 100) u116 116),Z6208,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u113 Z2615 113),(R Z7117 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4171,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1155,(R Z5347 u26 26),Z1155,Z1155⟩,⟨(R u120 (R u100 Z2075 100) 120),(R (R Z6348 u16 16) u80 80),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,⟨Z2992,(R (R (R Z7431 u16 16) u80 80) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z512,(R (R (R Z4466 u26 26) u63 63) u127 127),Z512,Z512⟩,⟨(R u27 Z1380 27),(R (R Z5737 u63 63) u127 127),(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨Z2246,Z6524,Z2246,Z2246⟩,⟨Z3397,Z7583,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3697,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z773 u80 80),(R (R Z4893 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1630 u16 16),Z6094,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2497 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z261,Z3881,Z261,Z261⟩,⟨Z1010,(R (R Z5164 u63 63) u127 127),Z1010,Z1010⟩,⟨Z1927,Z6252,Z1927,Z1927⟩,⟨Z2731,Z7265,Z2731,Z2731⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4250 u63 63) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1197 u88 88),Z5422,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2144,Z6412,Z2144,Z2144⟩,⟨(R u124 Z3094 124),(R (R Z7459 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z560,Z4597,Z560,Z560⟩,⟨(R u124 Z1455 124),Z5946,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u100 Z2283 100),Z6564,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3464,(R (R Z7677 u88 88) u116 116),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z921,Z4945,Z921,Z921⟩,⟨Z1712,Z6130,Z1712,Z1712⟩,⟨(R u113 Z2519 113),Z6856,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z287,Z4014,Z287,Z287⟩,⟨(R u93 Z1082 93),(R (R Z5221 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1969,(R (R Z6294 u16 16) u80 80),Z1969,Z1969⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z7342 u88 88),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4316,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1227 u56 56),(R (R Z5493 u63 63) u127 127),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2183,(R Z6452 u88 88),Z2183,Z2183⟩,⟨(R u62 Z3280 62),(R (R Z7484 u16 16) u80 80),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4708 u63 63) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1484 93),Z5988,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z6601,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z618,Z4773,Z618,Z618⟩,⟨(R u29 Z1508 29),Z6034,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),(R Z6660 u116 116),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u100 Z174 100),Z3797,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z972,(R (R Z5028 u63 63) u127 127),Z972,Z972⟩,⟨(R u100 Z1800 100),Z6178,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2575,(R (R Z7069 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z328,(R (R Z4120 u63 63) u127 127),Z328,Z328⟩,⟨Z1128,Z5316,Z1128,Z1128⟩,⟨(R u39 Z2032 39),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2939 113),(R (R (R Z7417 u16 16) u80 80) u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z500,(R Z4427 u26 26),Z500,Z500⟩,⟨Z1355,(R Z5603 u26 26),Z1355,Z1355⟩,⟨Z2229,Z6496,Z2229,Z2229⟩,⟨Z3352,(R Z7533 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z718 u80 80),(R (R Z4812 u63 63) u127 127),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1567 29),Z6070,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2472,Z6735,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z201 1),Z3848,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z998,(R Z5089 u26 26),Z998,Z998⟩,⟨(R (R u100 Z1869 100) u116 116),Z6218,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R Z7173 u16 16) u80 80),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z357,(R (R Z4188 u63 63) u127 127),Z357,Z357⟩,⟨Z1170,Z5368,Z1170,Z1170⟩,⟨(R u45 Z2089 45),Z6366,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u27 Z3019 27),(R (R Z7437 u16 16) u80 80),(R u27 Z3019 27),(R u27 Z3019 27)⟩⟩,⟨⟨(R u27 Z524 27),Z4527,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1384 27),(R (R Z5801 u63 63) u127 127),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R (R Z2266 u36 36) u60 60),Z6536,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z3432,Z7611,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3712,Z88,Z88⟩,⟨(R u49 (R u1 Z846 1) 49),Z4910,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1655 u80 80),Z6104,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2507 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z267,Z3983,Z267,Z267⟩,⟨Z1029,(R (R Z5186 u63 63) u127 127),Z1029,Z1029⟩,⟨Z1936,Z6260,Z1936,Z1936⟩,⟨(R u62 Z2751 62),(R (R Z7298 u16 16) u80 80),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z392,Z4256,Z392,Z392⟩,⟨Z1202,(R Z5432 u26 26),Z1202,Z1202⟩,⟨Z2151,Z6420,Z2151,Z2151⟩,⟨(R u124 Z3101 124),(R (R Z7466 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z564 u91 91),(R (R Z4619 u63 63) u127 127),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R Z1460 u91 91),Z5960,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u124 (R u100 Z2288 100) 124),Z6574,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,⟨Z3489,(R Z7712 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z925,Z4952,Z925,Z925⟩,⟨(R Z1735 u36 36),Z6138,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2524 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z291,Z4024,Z291,Z291⟩,⟨Z1096,(R (R Z5234 u63 63) u127 127),Z1096,Z1096⟩,⟨Z1973,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1973,Z1973⟩,⟨(R u120 Z2868 120),(R Z7387 u116 116),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z466,Z4328,Z466,Z466⟩,⟨(R u93 Z1287 93),(R Z5515 u26 26),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2187,(R Z6460 u88 88),Z2187,Z2187⟩,⟨Z3318,Z7490,Z3318,Z3318⟩⟩,⟨⟨(R Z591 u16 16),Z4736,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1488 93),Z5996,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z6614,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z601,Z4744,Z601,Z601⟩,⟨(R u93 Z1493 93),Z6010,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R Z6630 u116 116),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z146,Z3761,Z146,Z146⟩,⟨Z931,Z4970,Z931,Z931⟩,⟨(R u100 Z1751 100),(R Z6148 u116 116),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2529 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z296,(R (R Z4046 u63 63) u127 127),Z296,Z296⟩,⟨Z1107,Z5261,Z1107,Z1107⟩,⟨(R u39 Z1982 39),(R (R Z6309 u16 16) u80 80),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R (R Z7403 u16 16) u80 80),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4366 u63 63) u127 127),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1341,Z5537,Z1341,Z1341⟩,⟨Z2199,(R (R Z6470 u88 88) u116 116),Z2199,Z2199⟩,⟨Z3325,(R Z7501 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4785,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1529 93),Z6046,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2435,Z6674,Z2435,Z2435⟩⟩,⟨⟨Z179,Z3810,Z179,Z179⟩,⟨(R Z986 u91 91),Z5057,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u100 Z1849 100),Z6192,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2587 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z340,Z4132,Z340,Z340⟩,⟨(R Z1144 u88 88),Z5331,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u100 Z2067 100),(R (R Z6336 u16 16) u80 80),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z2970 u26 26) u60 60),(R (R (R Z7424 u16 16) u80 80) u88 88),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨Z505,(R Z4443 u26 26),Z505,Z505⟩,⟨(R u27 Z1362 27),(R (R (R Z5642 u26 26) u63 63) u127 127),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2237,Z6508,Z2237,Z2237⟩,⟨Z3372,(R Z7567 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z724,(R Z4827 u26 26),Z724,Z724⟩,⟨Z1606,(R Z6080 u116 116),Z1606,Z1606⟩,⟨(R Z2484 u80 80),(R (R Z6749 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1003,(R (R Z5114 u63 63) u127 127),Z1003,Z1003⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z6234 u16 16) u80 80),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R Z7194 u16 16) u80 80),(R (R (R Z2654 u36 36) u56 56) u60 60),(R (R (R Z2654 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z366,(R Z4202 u26 26),Z366,Z366⟩,⟨Z1187,Z5397,Z1187,Z1187⟩,⟨(R u109 Z2116 109),Z6386,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3081 124),(R (R Z7445 u16 16) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z542,Z4536,Z542,Z542⟩,⟨(R u27 Z1421 27),(R (R Z5856 u63 63) u127 127),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u124 Z2271 124),(R Z6546 u116 116),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3454,(R (R Z7637 u88 88) u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3721,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4922,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6112 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),(R Z6806 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z277,Z3992,Z277,Z277⟩,⟨(R (R Z1040 u88 88) u116 116),(R (R Z5207 u63 63) u127 127),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R Z1946 u46 46),(R Z6272 u116 116),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2770,(R (R Z7305 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4280,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1209,Z5458,Z1209,Z1209⟩,⟨(R Z2159 u46 46),Z6430,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7472 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z573,(R (R Z4671 u63 63) u127 127),Z573,Z573⟩,⟨(R u29 Z1473 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z6584,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3498,Z7775,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3574,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z611,(R Z4755 u26 26),Z611,Z611⟩,⟨(R u93 Z1497 93),Z6018,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2364 109),Z6640,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z162,Z3765,Z162,Z162⟩,⟨Z936,(R Z4980 u26 26),Z936,Z936⟩,⟨Z1756,Z6156,Z1756,Z1756⟩,⟨(R u113 Z2553 113),(R Z6971 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,(R Z4070 u26 26),Z300,Z300⟩,⟨Z1116,Z5279,Z1116,Z1116⟩,⟨(R u39 Z1989 39),(R (R Z6314 u16 16) u80 80),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u49 Z2895 49),(R (R Z7409 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z491,Z4388,Z491,Z491⟩,⟨Z1347,(R (R Z5558 u63 63) u127 127),Z1347,Z1347⟩,⟨Z2209,(R Z6478 u88 88),Z2209,Z2209⟩,⟨Z3331,(R (R Z7506 u88 88) u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z671,Z4793,Z671,Z671⟩,⟨(R Z1552 u126 126),(R Z6056 u88 88),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6692,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨(R u100 Z183 100),Z3817,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z991,Z5066,Z991,Z991⟩,⟨(R u100 Z1857 100),Z6200,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u113 Z2612 113),(R Z7107 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4156,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1148,(R Z5341 u26 26),Z1148,Z1148⟩,⟨(R u120 Z2072 120),(R (R Z6344 u16 16) u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 Z2986 124),(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z509,(R Z4451 u26 26),Z509,Z509⟩,⟨(R u27 Z1370 27),(R (R Z5724 u63 63) u127 127),(R u27 Z1370 27),(R u27 Z1370 27)⟩,⟨Z2241,Z6518,Z2241,Z2241⟩,⟨Z3382,(R (R Z7572 u88 88) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3684,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z767,(R (R Z4858 u63 63) u127 127),Z767,Z767⟩,⟨(R Z1627 u16 16),Z6088,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2490 49),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z255,Z3877,Z255,Z255⟩,⟨Z1007,Z5142,Z1007,Z1007⟩,⟨(R u109 Z1917 109),Z6244,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2708 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4227,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1194,(R (R Z5407 u63 63) u127 127),Z1194,Z1194⟩,⟨Z2136,(R Z6404 u88 88),Z2136,Z2136⟩,⟨(R u124 Z3088 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z551,(R (R Z4552 u63 63) u127 127),Z551,Z551⟩,⟨(R u124 Z1452 124),(R (R Z5894 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2278 124),Z6554,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3460,(R (R Z7661 u88 88) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3730,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z907 u26 26),Z4937,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6122 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),(R (R Z6823 u88 88) u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z284,(R Z4000 u26 26),Z284,Z284⟩,⟨(R u93 Z1070 93),Z5213,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1962,Z6282,Z1962,Z1962⟩,⟨Z2779,Z7325,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4310 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1218,Z5475,Z1218,Z1218⟩,⟨Z2178,Z6438,Z2178,Z2178⟩,⟨(R u62 (R (R Z3182 u46 46) u61 61) 62),(R (R Z7480 u16 16) u80 80),(R u62 (R (R Z3182 u46 46) u61 61) 62),(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩⟩,⟨⟨Z580,(R (R Z4692 u63 63) u127 127),Z580,Z580⟩,⟨(R u29 Z1478 29),(R Z5982 u88 88),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2317 109),Z6592,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3512,(R Z7807 u116 116),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z615,Z4769,Z615,Z615⟩,⟨(R u29 Z1502 29),Z6028,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6654 u116 116),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R Z167 u36 36),Z3793,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z959,Z5007,Z959,Z959⟩,⟨(R u39 Z1783 39),Z6170,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2557 113),Z7040,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u39 Z315 39),Z4104,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1120,(R (R Z5306 u63 63) u127 127),Z1120,Z1120⟩,⟨(R u39 Z1999 39),(R (R Z6321 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2927 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z497,(R (R Z4419 u63 63) u127 127),Z497,Z497⟩,⟨Z1351,(R (R Z5576 u63 63) u127 127),Z1351,Z1351⟩,⟨Z2223,(R Z6486 u88 88),Z2223,Z2223⟩,⟨Z3339,(R Z7511 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z695 u16 16) u46 46),(R Z4800 u26 26),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1556 29),Z6064,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2466,(R (R Z6716 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R u100 Z187 100),Z3842,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z995,Z5079,Z995,Z995⟩,⟨(R u100 Z1866 100),(R Z6210 u116 116),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2616 113),Z7145,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z4172,Z353,Z353⟩,⟨Z1158,(R (R (R Z5351 u26 26) u63 63) u127 127),Z1158,Z1158⟩,⟨(R u120 Z2076 120),Z6350,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z2997 u126 126),(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u27 Z518 27),(R (R (R Z4467 u26 26) u63 63) u127 127),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1381 27),Z5738,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨Z2249,Z6528,Z2249,Z2249⟩,⟨Z3399,Z7584,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z774 u80 80),(R (R Z4897 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1631 u16 16),Z6096,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2499 49),(R (R Z6786 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z262,Z3974,Z262,Z262⟩,⟨Z1017,Z5172,Z1017,Z1017⟩,⟨Z1930,Z6254,Z1930,Z1930⟩,⟨Z2734,(R (R Z7293 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z380,(R (R Z4251 u63 63) u127 127),Z380,Z380⟩,⟨(R Z1198 u88 88),Z5425,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2145,Z6414,Z2145,Z2145⟩,⟨(R u124 Z3097 124),(R (R Z7460 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z561 u91 91),Z4602,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u124 Z1457 124),Z5954,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u124 Z2284 124),Z6568,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3465,Z7705,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z922,Z4946,Z922,Z922⟩,⟨Z1730,Z6132,Z1730,Z1730⟩,⟨(R u113 Z2521 113),Z6862,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z288,Z4015,Z288,Z288⟩,⟨(R u93 Z1083 93),Z5224,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1970,(R (R Z6298 u16 16) u80 80),Z1970,Z1970⟩,⟨(R u120 Z2817 120),Z7354,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z455,(R Z4318 u26 26),Z455,Z455⟩,⟨Z1254,(R (R Z5498 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2184,(R Z6454 u88 88),Z2184,Z2184⟩,⟨(R u124 (R u120 Z3307 120) 124),(R (R Z7486 u16 16) u80 80),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4733,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1485 93),Z5990,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z6604,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4775,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6036,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6664 u116 116),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z175,Z3799,Z175,Z175⟩,⟨Z981,Z5036,Z981,Z981⟩,⟨(R Z1817 u103 103),Z6182,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2576 49),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z329,Z4122,Z329,Z329⟩,⟨Z1139,Z5318,Z1139,Z1139⟩,⟨(R u39 Z2034 39),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2942,(R (R Z7419 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z501,(R Z4428 u26 26),Z501,Z501⟩,⟨Z1356,(R (R (R Z5607 u26 26) u63 63) u127 127),Z1356,Z1356⟩,⟨Z2232,Z6498,Z2232,Z2232⟩,⟨Z3353,(R Z7546 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3671,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z719 u80 80),Z4815,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1581 93),Z6072,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2473,(R Z6736 u88 88),Z2473,Z2473⟩⟩,⟨⟨Z218,Z3854,Z218,Z218⟩,⟨Z999,Z5093,Z999,Z999⟩,⟨(R (R u100 Z1870 100) u116 116),Z6220,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R Z7188 u16 16) u80 80),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z359,Z4192,Z359,Z359⟩,⟨Z1171,(R (R Z5372 u63 63) u127 127),Z1171,Z1171⟩,⟨(R u45 Z2095 45),Z6368,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3028 124),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u27 Z528 27),Z4528,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1385 27),(R (R Z5806 u63 63) u127 127),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R (R Z2267 u36 36) u60 60),Z6538,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨Z3433,(R Z7612 u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3715,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4912,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6105,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),(R (R Z6792 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z268,Z3986,Z268,Z268⟩,⟨(R Z1036 u88 88),Z5193,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1937,Z6262,Z1937,Z1937⟩,⟨(R u62 Z2754 62),(R (R Z7299 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4258,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1203,(R Z5434 u26 26),Z1203,Z1203⟩,⟨Z2152,Z6422,Z2152,Z2152⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R Z7467 u16 16) u80 80),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨Z565,(R (R Z4620 u63 63) u127 127),Z565,Z565⟩,⟨(R u29 Z1468 29),Z5962,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2302 45),Z6576,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3491,Z7734,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z926,Z4957,Z926,Z926⟩,⟨(R Z1736 u36 36),Z6140,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2525 49),Z6894,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z292,Z4028,Z292,Z292⟩,⟨Z1099,(R Z5236 u26 26),Z1099,Z1099⟩,⟨Z1974,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1974,Z1974⟩,⟨(R u120 Z2869 120),(R (R Z7398 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z470,Z4334,Z470,Z470⟩,⟨(R u93 Z1299 93),(R Z5516 u26 26),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2188,(R Z6462 u88 88),Z2188,Z2188⟩,⟨Z3319,Z7492,Z3319,Z3319⟩⟩,⟨⟨Z593,Z4737,Z593,Z593⟩,⟨(R u93 Z1489 93),Z6000,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z6616,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3550,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z605,(R (R Z4750 u63 63) u127 127),Z605,Z605⟩,⟨(R u93 Z1494 93),Z6012,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2359 109),(R Z6632 u116 116),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z147,Z3762,Z147,Z147⟩,⟨Z932,Z4972,Z932,Z932⟩,⟨(R u100 Z1752 100),Z6150,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2530 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z297,(R (R Z4047 u63 63) u127 127),Z297,Z297⟩,⟨Z1108,Z5262,Z1108,Z1108⟩,⟨(R u39 Z1983 39),(R (R Z6310 u16 16) u80 80),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),(R (R Z7404 u16 16) u80 80),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨Z486,(R (R Z4367 u63 63) u127 127),Z486,Z486⟩,⟨Z1342,(R (R Z5541 u63 63) u127 127),Z1342,Z1342⟩,⟨Z2203,(R (R Z6472 u88 88) u116 116),Z2203,Z2203⟩,⟨Z3326,(R Z7502 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4788,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),Z6050,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2440,Z6676,Z2440,Z2440⟩⟩,⟨⟨(R u100 Z180 100),Z3811,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z988 u91 91),Z5059,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u100 Z1851 100),Z6194,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2588 49),(R (R Z7081 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z343,Z4136,Z343,Z343⟩,⟨(R Z1145 u88 88),Z5334,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u120 (R u100 Z2068 100) 120),(R (R Z6340 u16 16) u80 80),(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u124 Z2975 124),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z506,(R Z4446 u26 26),Z506,Z506⟩,⟨(R u27 Z1363 27),(R (R (R Z5646 u26 26) u63 63) u127 127),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2238,(R Z6512 u116 116),Z2238,Z2238⟩,⟨Z3373,(R Z7569 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3679,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z746 u16 16),(R (R (R Z4837 u26 26) u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1613,Z6082,Z1613,Z1613⟩,⟨(R Z2485 u80 80),Z6772,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z244,Z3874,Z244,Z244⟩,⟨Z1004,(R Z5121 u26 26),Z1004,Z1004⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6236 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u49 Z2682 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z369,(R Z4203 u26 26),Z369,Z369⟩,⟨Z1190,Z5398,Z1190,Z1190⟩,⟨(R u109 Z2121 109),Z6390,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3082 124),(R (R Z7446 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z543,(R (R Z4549 u63 63) u127 127),Z543,Z543⟩,⟨Z1430,Z5874,Z1430,Z1430⟩,⟨Z2272,(R Z6548 u116 116),Z2272,Z2272⟩,⟨Z3455,(R Z7645 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3726,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4926,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6114,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),Z6811,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z281,Z3994,Z281,Z281⟩,⟨(R (R Z1041 u88 88) u116 116),Z5208,(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R Z1948 u46 46),Z6276,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2772 120),(R (R Z7306 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4288,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1212,Z5459,Z1212,Z1212⟩,⟨Z2170,Z6432,Z2170,Z2170⟩,⟨(R u62 Z3169 62),(R (R Z7473 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z574,(R (R Z4672 u63 63) u127 127),Z574,Z574⟩,⟨(R u29 Z1474 29),Z5974,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),Z6586,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3500,Z7781,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z612 u80 80),Z4757,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1498 93),Z6020,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2381 u126 126),Z6644,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R Z164 u36 36),Z3767,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u27 Z941 27),(R (R (R Z4990 u26 26) u63 63) u127 127),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1763,Z6158,Z1763,Z1763⟩,⟨(R u113 Z2554 113),(R Z6975 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z308,Z4080,Z308,Z308⟩,⟨Z1117,(R (R Z5284 u63 63) u127 127),Z1117,Z1117⟩,⟨(R u39 Z1994 39),(R (R Z6316 u16 16) u80 80),(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R u49 Z2901 49),(R (R Z7410 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z492,Z4402,Z492,Z492⟩,⟨Z1348,Z5566,Z1348,Z1348⟩,⟨Z2210,(R Z6480 u88 88),Z2210,Z2210⟩,⟨Z3333,(R Z7508 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨(R Z692 u16 16),Z4794,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1553,Z6058,Z1553,Z1553⟩,⟨(R (R Z2458 u16 16) u46 46),Z6694,(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩⟩,⟨⟨Z184,Z3818,Z184,Z184⟩,⟨Z992,Z5067,Z992,Z992⟩,⟨(R u100 Z1859 100),Z6202,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u113 Z2613 113),(R Z7111 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z350 u103 103),Z4164,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1149,(R Z5343 u26 26),Z1149,Z1149⟩,⟨(R u120 (R u100 Z2073 100) 120),(R (R Z6345 u16 16) u80 80),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u124 Z2987 124),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z510,(R Z4452 u26 26),Z510,Z510⟩,⟨(R u27 Z1374 27),Z5732,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2242,Z6520,Z2242,Z2242⟩,⟨Z3393,Z7580,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3688,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z771 u80 80),(R (R Z4875 u63 63) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1628,Z6090,Z1628,Z1628⟩,⟨(R u49 Z2495 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z256,Z3878,Z256,Z256⟩,⟨Z1008,(R (R Z5147 u63 63) u127 127),Z1008,Z1008⟩,⟨(R Z1920 u103 103),(R Z6246 u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2719 113),(R (R Z7201 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4234,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1195 u88 88),(R (R Z5411 u63 63) u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2138,Z6408,Z2138,Z2138⟩,⟨(R u124 Z3090 124),(R (R Z7452 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z556,Z4595,Z556,Z556⟩,⟨Z1453,Z5902,Z1453,Z1453⟩,⟨(R u100 Z2279 100),Z6556,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3462,(R Z7666 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3732,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z908 u26 26),(R Z4939 u26 26),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6124 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),(R Z6828 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z285,Z4007,Z285,Z285⟩,⟨(R u93 Z1076 93),Z5215,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1963,Z6284,Z1963,Z1963⟩,⟨(R Z2785 u126 126),Z7331,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4312 u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1224 u56 56),(R (R Z5480 u63 63) u127 127),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2179,Z6440,Z2179,Z2179⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R Z7481 u16 16) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z581,(R (R Z4706 u63 63) u127 127),Z581,Z581⟩,⟨(R u29 Z1480 29),(R Z5984 u88 88),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2318 109),Z6596,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z616 u80 80),Z4770,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1503 29),Z6030,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2386 45),(R Z6656 u116 116),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z172,Z3794,Z172,Z172⟩,⟨Z968,(R (R Z5011 u63 63) u127 127),Z968,Z968⟩,⟨(R Z1789 u36 36),Z6172,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2558 113),Z7061,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4117 u63 63) u127 127),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1121,Z5313,Z1121,Z1121⟩,⟨(R u39 Z2001 39),(R (R Z6322 u16 16) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u113 Z2928 113),(R (R Z7415 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z498,(R (R Z4420 u63 63) u127 127),Z498,Z498⟩,⟨Z1353,(R (R Z5580 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2224,(R Z6488 u88 88),Z2224,Z2224⟩,⟨Z3341,(R Z7516 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z714,Z4802,Z714,Z714⟩,⟨(R u29 (R u27 Z1564 27) 29),Z6066,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨Z2467,Z6724,Z2467,Z2467⟩⟩,⟨⟨Z188,Z3843,Z188,Z188⟩,⟨Z996,Z5082,Z996,Z996⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z6212 u116 116),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u113 Z2617 113),Z7151,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,(R (R Z4186 u63 63) u127 127),Z354,Z354⟩,⟨Z1167,Z5364,Z1167,Z1167⟩,⟨Z2083,(R Z6354 u88 88),Z2083,Z2083⟩,⟨Z2999,(R (R (R Z7433 u16 16) u80 80) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z519,(R (R (R Z4468 u26 26) u63 63) u127 127),Z519,Z519⟩,⟨(R u27 Z1382 27),(R (R Z5742 u63 63) u127 127),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨Z2255,Z6532,Z2255,Z2255⟩,⟨Z3413,Z7604,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z776,Z4905,Z776,Z776⟩,⟨(R (R Z1653 u80 80) u88 88),Z6100,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2505 49),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z263,Z3976,Z263,Z263⟩,⟨Z1018,(R (R Z5177 u63 63) u127 127),Z1018,Z1018⟩,⟨Z1931,Z6256,Z1931,Z1931⟩,⟨(R u62 Z2742 62),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z383,(R (R Z4252 u63 63) u127 127),Z383,Z383⟩,⟨(R Z1199 u88 88),Z5426,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2146,Z6416,Z2146,Z2146⟩,⟨(R u124 (R Z3099 u116 116) 124),(R (R Z7461 u16 16) u80 80),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R Z562 u91 91),Z4603,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u124 Z1458 124),Z5956,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6570,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨Z3467,(R Z7706 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3738,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z923,Z4947,Z923,Z923⟩,⟨(R Z1733 u36 36),Z6134,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2522,(R Z6863 u116 116),Z2522,Z2522⟩⟩,⟨⟨Z289,Z4016,Z289,Z289⟩,⟨Z1091,Z5228,Z1091,Z1091⟩,⟨Z1971,(R (R Z6300 u16 16) u80 80),Z1971,Z1971⟩,⟨(R u120 Z2820 120),(R Z7371 u116 116),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z459,(R Z4319 u26 26),Z459,Z459⟩,⟨(R u29 (R u27 Z1267 27) 29),(R (R Z5502 u63 63) u127 127),(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨Z2185,(R Z6456 u88 88),Z2185,Z2185⟩,⟨(R u124 (R u120 Z3308 120) 124),(R (R Z7487 u16 16) u80 80),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4734,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1486 93),Z5992,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),(R Z6606 u116 116),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4777,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6038,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2409 109),(R Z6666 u116 116),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u100 Z176 100),Z3800,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z983 u91 91),(R (R Z5041 u63 63) u127 127),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u100 Z1845 100),Z6184,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2577 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z331,Z4126,Z331,Z331⟩,⟨Z1140,Z5322,Z1140,Z1140⟩,⟨(R u39 Z2039 39),(R (R Z6330 u16 16) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2946,(R (R Z7421 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z502,(R Z4434 u26 26),Z502,Z502⟩,⟨Z1357,(R (R (R Z5624 u26 26) u63 63) u127 127),Z1357,Z1357⟩,⟨Z2233,Z6500,Z2233,Z2233⟩,⟨Z3357,(R Z7553 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z720 u80 80),Z4817,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1582 93),Z6074,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2475,Z6741,Z2475,Z2475⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1000,(R (R Z5101 u63 63) u127 127),Z1000,Z1000⟩,⟨Z1871,Z6224,Z1871,Z1871⟩,⟨(R (R Z2651 u36 36) u56 56),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩⟩,⟨⟨Z360,Z4194,Z360,Z360⟩,⟨Z1172,Z5383,Z1172,Z1172⟩,⟨Z2107,Z6374,Z2107,Z2107⟩,⟨(R u124 Z3033 124),(R (R Z7439 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u27 Z531 27),Z4532,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1413,(R (R Z5810 u63 63) u127 127),Z1413,Z1413⟩,⟨(R (R Z2268 u36 36) u60 60),Z6540,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨Z3434,(R Z7622 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4914,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6106,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2509 113),(R Z6794 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z270,Z3988,Z270,Z270⟩,⟨(R (R Z1037 u88 88) u116 116),Z5197,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1940,Z6264,Z1940,Z1940⟩,⟨(R Z2757 u56 56),(R (R Z7300 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z402 u88 88),Z4260,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1204,(R Z5436 u26 26),Z1204,Z1204⟩,⟨Z2156,Z6424,Z2156,Z2156⟩,⟨(R u124 (R Z3103 u116 116) 124),(R (R (R Z7468 u16 16) u80 80) u116 116),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨Z567,Z4655,Z567,Z567⟩,⟨(R u29 Z1469 29),Z5964,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2303 45),(R Z6578 u116 116),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3493,Z7747,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z927,Z4960,Z927,Z927⟩,⟨Z1737,Z6142,Z1737,Z1737⟩,⟨(R u49 Z2526 49),Z6924,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z293,Z4030,Z293,Z293⟩,⟨Z1102,(R Z5238 u26 26),Z1102,Z1102⟩,⟨Z1975,(R (R Z6305 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u120 Z2874 120),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z472,Z4336,Z472,Z472⟩,⟨(R Z1304 u91 91),(R (R (R Z5520 u26 26) u63 63) u127 127),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2189,(R Z6464 u88 88),Z2189,Z2189⟩,⟨Z3320,Z7494,Z3320,Z3320⟩⟩,⟨⟨Z594,(R Z4738 u26 26),Z594,Z594⟩,⟨(R u93 Z1490 93),Z6004,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),Z6620,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3551,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z606,Z4752,Z606,Z606⟩,⟨(R u93 Z1495 93),Z6014,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),Z6636,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z149,Z3763,Z149,Z149⟩,⟨Z933,Z4973,Z933,Z933⟩,⟨(R u100 Z1753 100),Z6152,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2531 49),(R (R Z6944 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z298,(R (R Z4048 u63 63) u127 127),Z298,Z298⟩,⟨Z1111,Z5263,Z1111,Z1111⟩,⟨(R u39 Z1984 39),(R (R Z6312 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),(R (R (R Z7405 u16 16) u80 80) u116 116),(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨Z488,(R (R Z4368 u63 63) u127 127),Z488,Z488⟩,⟨Z1344,Z5552,Z1344,Z1344⟩,⟨Z2204,(R Z6474 u88 88),Z2204,Z2204⟩,⟨Z3327,(R Z7503 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4790,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),Z6052,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2452,Z6680,Z2452,Z2452⟩⟩,⟨⟨Z181,Z3813,Z181,Z181⟩,⟨Z989,(R Z5060 u26 26),Z989,Z989⟩,⟨(R u100 Z1853 100),Z6196,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2589 49),(R Z7095 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z347,(R Z4138 u26 26),Z347,Z347⟩,⟨Z1146,Z5335,Z1146,Z1146⟩,⟨(R u100 Z2069 100),(R (R Z6341 u16 16) u80 80),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u124 Z2976 124),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z507,(R Z4449 u26 26),Z507,Z507⟩,⟨(R u27 Z1368 27),Z5718,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2239,Z6513,Z2239,Z2239⟩,⟨Z3375,(R Z7570 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3680,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z747 u16 16),Z4850,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1615,Z6084,Z1615,Z1615⟩,⟨(R Z2486 u80 80),(R (R Z6779 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1005,(R (R (R Z5126 u26 26) u63 63) u127 127),Z1005,Z1005⟩,⟨(R u109 Z1905 109),Z6238,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2687 49),(R (R Z7197 u16 16) u80 80),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z372,Z4211,Z372,Z372⟩,⟨Z1191,(R (R Z5402 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u109 Z2122 109),Z6394,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3084 124),(R (R Z7448 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z545,(R (R Z4550 u63 63) u127 127),Z545,Z545⟩,⟨Z1450,Z5886,Z1450,Z1450⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6550,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z3456,(R Z7653 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3727,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z883,Z4931,Z883,Z883⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6118,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6818 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z282,(R Z3998 u26 26),Z282,Z282⟩,⟨Z1042,(R Z5209 u26 26),Z1042,Z1042⟩,⟨(R Z1949 u46 46),Z6278,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2773 120),(R Z7308 u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4292,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1213,(R (R Z5463 u63 63) u127 127),Z1213,Z1213⟩,⟨Z2176,Z6434,Z2176,Z2176⟩,⟨(R u62 (R (R Z3179 u46 46) u61 61) 62),(R (R (R Z7477 u16 16) u80 80) u116 116),(R u62 (R (R Z3179 u46 46) u61 61) 62),(R u62 (R (R Z3179 u46 46) u61 61) 62)⟩⟩,⟨⟨Z575,Z4676,Z575,Z575⟩,⟨(R u29 Z1475 29),Z5978,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2315 109),Z6588,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3505,(R Z7786 u116 116),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z613 u80 80),(R (R Z4767 u63 63) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1499 93),Z6022,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,Z6648,Z2382,Z2382⟩⟩,⟨⟨(R Z165 u36 36),Z3773,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u27 Z953 27),Z5005,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1765,Z6162,Z1765,Z1765⟩,⟨(R u113 Z2555 113),Z7009,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u39 Z309 39),Z4086,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1118,(R (R Z5297 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u39 Z1996 39),(R (R Z6318 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u49 Z2902 49),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z495,Z4403,Z495,Z495⟩,⟨Z1349,(R (R Z5571 u63 63) u127 127),Z1349,Z1349⟩,⟨Z2211,(R Z6482 u88 88),Z2211,Z2211⟩,⟨Z3335,(R Z7509 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z693 u16 16) u46 46),(R (R Z4798 u63 63) u127 127),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u29 (R u27 Z1554 27) 29),Z6060,(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R (R Z2459 u16 16) u46 46),Z6696,(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩⟩,⟨⟨(R u100 Z185 100),Z3823,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z993,(R (R Z5072 u63 63) u127 127),Z993,Z993⟩,⟨(R u100 Z1862 100),Z6204,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2614 113),(R (R Z7112 u88 88) u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4168,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1154,(R Z5345 u26 26),Z1154,Z1154⟩,⟨(R u100 Z2074 100),(R (R Z6346 u16 16) u80 80),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u124 Z2988 124),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z511,(R (R (R Z4465 u26 26) u63 63) u127 127),Z511,Z511⟩,⟨(R u27 Z1377 27),Z5733,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2243,Z6521,Z2243,Z2243⟩,⟨Z3395,(R Z7582 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3691,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z772 u80 80),(R (R Z4888 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1629 u16 16),Z6092,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2496 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z259,Z3879,Z259,Z259⟩,⟨Z1009,Z5159,Z1009,Z1009⟩,⟨Z1924,(R Z6248 u88 88),Z1924,Z1924⟩,⟨(R u113 Z2720 113),(R Z7203 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z378 u16 16),Z4235,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1196 u88 88),Z5420,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2140,Z6410,Z2140,Z2140⟩,⟨(R u124 Z3091 124),(R (R Z7454 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R Z559 u91 91),Z4596,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u124 Z1454 124),Z5942,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6560,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨Z3463,(R (R Z7667 u88 88) u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z920,Z4943,Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6128,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),Z6832,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z286,Z4008,Z286,Z286⟩,⟨(R u93 Z1077 93),Z5216,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1966,Z6288,Z1966,Z1966⟩,⟨Z2787,(R Z7336 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z447 65),Z4314,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1225 u56 56),Z5488,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2182,Z6442,Z2182,Z2182⟩,⟨Z3264,(R (R Z7482 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨Z585,(R (R Z4707 u63 63) u127 127),Z585,Z585⟩,⟨(R (R u29 Z1483 29) u61 61),Z5986,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2319 109),Z6600,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z617 u80 80),(R Z4771 u26 26),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6032,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6658 u116 116),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z173,Z3795,Z173,Z173⟩,⟨Z969,Z5023,Z969,Z969⟩,⟨(R u100 Z1799 100),(R (R Z6174 u16 16) u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2574 u116 116),(R (R Z7068 u16 16) u80 80),(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z321,(R (R Z4119 u63 63) u127 127),Z321,Z321⟩,⟨Z1127,(R Z5314 u26 26),Z1127,Z1127⟩,⟨Z2030,(R (R Z6324 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u113 Z2933 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z499,(R Z4426 u26 26),Z499,Z499⟩,⟨Z1354,(R Z5602 u26 26),Z1354,Z1354⟩,⟨Z2225,Z6494,Z2225,Z2225⟩,⟨Z3351,Z7518,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z715,Z4804,Z715,Z715⟩,⟨(R u29 (R u27 Z1565 27) 29),Z6068,(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨Z2469,(R (R Z6733 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R u1 Z195 1),Z3847,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z997,(R (R Z5087 u63 63) u127 127),Z997,Z997⟩,⟨(R (R u100 Z1868 100) u116 116),Z6216,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2626 u116 116),Z7157,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z356,(R (R Z4187 u63 63) u127 127),Z356,Z356⟩,⟨Z1169,Z5366,Z1169,Z1169⟩,⟨(R u45 Z2084 45),Z6362,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u27 Z3015 27),(R (R Z7434 u16 16) u80 80),(R u27 Z3015 27),(R u27 Z3015 27)⟩⟩,⟨⟨(R u27 Z522 27),Z4519,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1383 27),(R (R Z5746 u63 63) u127 127),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R (R Z2263 u36 36) u60 60),Z6534,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨Z3417,(R Z7606 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z87,Z3710,Z87,Z87⟩,⟨(R u49 (R u1 Z840 1) 49),Z4906,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1654 u88 88),Z6102,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2506 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z265,Z3980,Z265,Z265⟩,⟨Z1023,(R (R Z5182 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1934,Z6258,Z1934,Z1934⟩,⟨(R u62 Z2743 62),(R (R Z7296 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z386,Z4254,Z386,Z386⟩,⟨Z1200,(R (R Z5430 u63 63) u127 127),Z1200,Z1200⟩,⟨Z2150,Z6418,Z2150,Z2150⟩,⟨(R u124 (R Z3100 u116 116) 124),(R (R (R Z7462 u16 16) u80 80) u116 116),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R Z563 u91 91),Z4604,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u124 Z1459 124),Z5958,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u124 Z2287 124),Z6572,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3488,Z7711,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z924,(R (R Z4951 u63 63) u127 127),Z924,Z924⟩,⟨(R Z1734 u36 36),Z6136,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2523 49),(R Z6873 u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z290,Z4023,Z290,Z290⟩,⟨Z1095,Z5229,Z1095,Z1095⟩,⟨Z1972,(R (R (R Z6301 u16 16) u80 80) u88 88),Z1972,Z1972⟩,⟨(R (R Z2839 u103 103) u127 127),Z7382,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z460,Z4327,Z460,Z460⟩,⟨(R u93 Z1286 93),(R Z5512 u26 26),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2186,(R Z6458 u88 88),Z2186,Z2186⟩,⟨Z3317,(R Z7489 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z590 u16 16),Z4735,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1487 93),Z5994,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),(R Z6608 u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4783 u63 63) u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1527 93),Z6040,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2412 109),(R Z6668 u116 116),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u100 Z177 100),Z3806,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z984 u91 91),(R (R Z5046 u63 63) u127 127),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u100 Z1846 100),(R Z6186 u88 88),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u49 Z2578 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z332,Z4128,Z332,Z332⟩,⟨(R Z1142 u88 88),(R (R Z5326 u63 63) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2045,(R (R Z6332 u16 16) u80 80),Z2045,Z2045⟩,⟨(R u62 Z2952 62),(R (R Z7422 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z503,(R Z4435 u26 26),Z503,Z503⟩,⟨Z1358,(R (R (R Z5637 u26 26) u63 63) u127 127),Z1358,Z1358⟩,⟨Z2235,Z6502,Z2235,Z2235⟩,⟨Z3359,(R Z7556 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3674,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z721 u80 80),Z4820,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),Z6076,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2478,(R Z6742 u116 116),Z2478,Z2478⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1001,(R Z5102 u26 26),Z1001,Z1001⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6228,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2652 u36 36) u60 60),(R (R Z7191 u16 16) u80 80),(R (R Z2652 u36 36) u60 60),(R (R Z2652 u36 36) u60 60)⟩⟩,⟨⟨Z363,Z4195,Z363,Z363⟩,⟨Z1173,Z5384,Z1173,Z1173⟩,⟨(R u109 Z2110 109),(R Z6378 u116 116),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z3051 u91 91) u127 127),(R (R Z7442 u16 16) u80 80),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨(R u27 Z532 27),Z4534,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u27 Z1418 27),(R (R Z5842 u63 63) u127 127),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨Z2269,Z6542,Z2269,Z2269⟩,⟨Z3451,(R Z7635 u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4915,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6108,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2510 113),Z6799,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z275,Z3990,Z275,Z275⟩,⟨(R (R Z1038 u88 88) u116 116),Z5199,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1943,Z6268,Z1943,Z1943⟩,⟨(R u120 Z2763 120),(R (R (R Z7301 u16 16) u80 80) u116 116),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4262 u26 26),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1206,(R (R (R Z5442 u26 26) u63 63) u127 127),Z1206,Z1206⟩,⟨(R Z2157 u46 46),(R Z6426 u116 116),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 (R Z3104 u116 116) 124),(R (R Z7470 u16 16) u80 80),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨Z568,Z4656,Z568,Z568⟩,⟨(R u29 Z1470 29),Z5968,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2310 45),(R Z6580 u116 116),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3495,Z7750,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z929,(R (R Z4965 u63 63) u127 127),Z929,Z929⟩,⟨(R u100 Z1749 100),Z6144,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2527 49),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z294,Z4031,Z294,Z294⟩,⟨Z1105,(R (R (R Z5246 u26 26) u63 63) u127 127),Z1105,Z1105⟩,⟨Z1976,(R (R Z6306 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u120 Z2880 120),(R (R Z7400 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z477,Z4350,Z477,Z477⟩,⟨Z1335,Z5535,Z1335,Z1335⟩,⟨Z2197,(R Z6466 u88 88),Z2197,Z2197⟩,⟨Z3323,(R Z7495 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z595,Z4740,Z595,Z595⟩,⟨(R u93 Z1491 93),(R Z6006 u116 116),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),Z6624,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3545⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37177 ok37177)
