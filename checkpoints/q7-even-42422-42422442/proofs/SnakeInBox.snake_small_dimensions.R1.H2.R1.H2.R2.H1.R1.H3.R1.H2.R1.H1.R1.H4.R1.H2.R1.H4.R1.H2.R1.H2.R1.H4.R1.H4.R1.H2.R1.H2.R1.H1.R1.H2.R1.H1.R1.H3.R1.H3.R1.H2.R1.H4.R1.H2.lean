import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s30977 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 9003056057440805912656) (lf 57349)) (node (lf 1044936279962468516) (lf 7896017195049270280216) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128106595147973) (lf 8265060175009817395246) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478797) (lf 1130534362313244752) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13490266265) (lf 1135014319085289502) (lf 13490266265) (lf 13490266265)) (node (lf 16308953267) (lf 8264916051025648255006) (lf 16308953267) (lf 16308953267)) (node (lf 14027432137) (lf 963870381587464246) (lf 14027432137) (lf 14027432137)) (node (lf 7986896979) (lf 8781532962685419290638) (lf 7986896979) (lf 7986896979))) (node (node (lf 10268876933) (lf 900827140072210486) (lf 10268876933) (lf 10268876933)) (node (lf 3825655833) (lf 1080959579355742254) (lf 3825655833) (lf 3825655833)) (node (lf 1827019) (lf 9298239989218691383372) (lf 1827019) (lf 1827019)) (node (lf 210014103650366) (lf 936857579513495584) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 122056462221454) (lf 138546787287107) (lf 122056462221454) (lf 122056462221454)) (node (lf 12953575599) (lf 7379517379178834346028) (lf 12953575599) (lf 12953575599)) (node (lf 7047258181) (lf 140754333909014) (lf 7047258181) (lf 7047258181)) (node (lf 3391797) (lf 1153030367398641702) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1204363) (lf 3473791) (lf 9076897092324469669996) (lf 1204363)) (node (lf 7315234829) (lf 864774696976515096) (lf 7315234829) (lf 7315234829)) (node (lf 1053954476615417994) (lf 9298239972726016966702) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298240007368016167116) (lf 140754334629998) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1155205) (lf 13087604820) (lf 1155205) (lf 1155205)) (node (lf 103916265447589) (lf 819741999237611550) (lf 103916265447589) (lf 103916265447589)) (node (lf 7852433477) (lf 7896125303430559924288) (lf 7852433477) (lf 7852433477)) (node (lf 138554908754100) (lf 891795194289324054) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 100615582834835) (lf 107215269298240) (lf 100615582834835) (lf 100615582834835)) (node (lf 864792845495992472) (lf 918839888374759488) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353229) (lf 9298167937122211463254) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 1099008059235991584) (lf 3260675) (lf 3260675))) (node (node (lf 1400995) (lf 7526983234382605828120) (lf 1400995) (lf 1400995)) (node (lf 140750441922744) (lf 918828887621337132) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547813) (lf 1130504672546062372) (lf 16443547813) (lf 16443547813)) (node (lf 3227973) (lf 8707755016679445807160) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 900803493190197272) (lf 13221601413) (lf 13221601413)) (node (lf 61026049810471) (lf 8855355973274968883224) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306155323589) (lf 9298059832039456702516) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957436268774) (lf 1153011673955860492) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 9961593105863866925062) (lf 94563235029036) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 65424767508519) (lf 8265060166213724373022) (lf 65424767508519) (lf 65424767508519)) (node (lf 1108003719927611542) (lf 918844280784126024) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 135805928128694) (lf 9076861016248450646038) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 7896026202252887867526) (lf 963880277192015939) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056371) (lf 963882481718313036) (lf 2056371) (lf 2056371)) (node (lf 14967038111) (lf 1130494775464869902) (lf 14967038111) (lf 14967038111)) (node (lf 3211543) (lf 1153022670682914852) (lf 3211543) (lf 3211543))) (node (node (lf 8412526040113757855906) (lf 1008898685709058072) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926090784102505085681668) (lf 9298167914032467279916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257863) (lf 1130534359494672422) (lf 15638257863) (lf 15638257863)) (node (lf 3211601) (lf 1153056756886061112) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11208351879) (lf 819744752982736926) (lf 11208351879) (lf 11208351879)) (node (lf 7583834159) (lf 9298239960631389061144) (lf 7583834159) (lf 7583834159)) (node (lf 1712209) (lf 7379562420672666271798) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 9076861010750892507148) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1543675923) (lf 1080959579020197934) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 864785697729937452) (lf 100617327796375) (lf 100617327796375)) (node (lf 5704851481) (lf 8855446071655795523656) (lf 5704851481) (lf 5704851481)) (node (lf 2056435) (lf 1071947978161569824) (lf 2056435) (lf 2056435))) (node (node (lf 253979) (lf 1080976073842098252) (lf 253979) (lf 253979)) (node (lf 16980091061) (lf 6641611587432091074604) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 1130531059751780372) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 9003074047650059616292) (lf 3162407) (lf 3162407))) (node (node (lf 127005338427527) (lf 6715398552731947221016) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023060679) (lf 8855256906177794457646) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388457) (lf 1130531062973005892) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309923) (lf 9076861041537218084932) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 286731) (lf 3219847) (lf 1153051260938453072) (lf 286731)) (node (lf 11611234443) (lf 7084369463003828371480) (lf 11611234443) (lf 11611234443)) (node (lf 15638012103) (lf 963865983540903982) (lf 15638012103) (lf 15638012103)) (node (lf 62129722466349) (lf 1130533264412213352) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9597722763) (lf 107214062026798) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 7527055295275178770462) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353737) (lf 8855401025763917086774) (lf 132506252353737) (lf 132506252353737)) (node (lf 9224480056519836713138) (lf 8707754993589701623822) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810731505810817156) (lf 1008906383028650038) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543129) (lf 900818892795478068) (lf 4362543129) (lf 4362543129)) (node (lf 2056395) (lf 1080981565829988430) (lf 2056395) (lf 2056395)) (node (lf 141304224555201) (lf 1107994367903711264) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 35736342749209) (lf 1135024762163740739) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819226783) (lf 7379562415175108132908) (lf 12819226783) (lf 12819226783)) (node (lf 7315693605) (lf 138001863180320) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 1153051258119880742) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 734173610880778264) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 9298023787849274884120) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 8264961099116549947444) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298226494919463764140) (lf 9002650696090946486284) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1679501) (lf 131952670957680) (lf 1679501) (lf 1679501)) (node (lf 103915996881045) (lf 864777995511398430) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726246480931749908) (lf 1008911876090347584) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 7674584207470803320854) (lf 2023543) (lf 2023543))) (node (node (lf 118208171548823) (lf 1008911876090257472) (lf 118208171548823) (lf 118208171548823)) (node (lf 499739) (lf 1008911880922333248) (lf 499739) (lf 499739)) (node (lf 6510338135) (lf 137998104789004) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 140753461166112) (lf 3449251) (lf 3449251))) (node (node (lf 55528894341157) (lf 8264852997332330070040) (lf 55528894341157) (lf 55528894341157)) (node (lf 614467) (lf 963864884029276204) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1130531060825522212) (lf 7449944167) (lf 7449944167)) (node (lf 3211591) (lf 8781587028970692018232) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 83568521404440) (lf 1105927) (lf 1105927)) (node (lf 131403384971431) (lf 1008889885857792024) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132676) (lf 9298077846437966217268) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957436235950) (lf 9002839847275296391180) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10671480967) (lf 1080958479508570156) (lf 10671480967) (lf 10671480967)) (node (lf 65424633159703) (lf 963857187447930910) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839167561) (lf 109956800561224) (lf 5839167561) (lf 5839167561)) (node (lf 7986913385) (lf 1153056754604359702) (lf 7986913385) (lf 7986913385))) (node (node (lf 31338296188951) (lf 1080973872671359048) (lf 31338296188951) (lf 31338296188951)) (node (lf 4362575925) (lf 123156577386574) (lf 4362575925) (lf 4362575925)) (node (lf 141302345490641) (lf 1130517865209397262) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408159) (lf 1153029267752779812) (lf 3408159) (lf 3408159))) (node (node (lf 1368103) (lf 6641602569237720039448) (lf 1368103) (lf 1368103)) (node (lf 1026932878649893058) (lf 7527082325669036064814) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040911015) (lf 1130511270958104632) (lf 16040911015) (lf 16040911015)) (node (lf 3424599) (lf 8781541999571487998020) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13356032135) (lf 918823944785068062) (lf 13356032135) (lf 13356032135)) (node (lf 167133283991596) (lf 900812295054622750) (lf 167133283991596) (lf 167133283991596)) (node (lf 53331750412361) (lf 900819986267308086) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419363561) (lf 936826793187606542) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161191059) (lf 900818886352986164) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 963864889532268588) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794649) (lf 1008918473160114252) (lf 794649) (lf 794649)) (node (lf 1711436585663037500) (lf 1071957873766367264) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12617678988) (lf 13086916686) (lf 12617678988) (lf 12617678988)) (node (lf 1564735) (lf 7895990184446622285868) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 1130538756333289492) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 1153056755543883812) (lf 3309863) (lf 3309863))) (node (node (lf 8486322021408760414342) (lf 783709903281045528) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 864786791604420654) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1080992019110461608) (lf 1130538759554515012) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3342697) (lf 8560226107782356140102) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 1153051262549065832) (lf 1138821)) (node (lf 8633859947400709554314) (lf 819738700702728216) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638077641) (lf 963865983540953134) (lf 15638077641) (lf 15638077641)) (node (lf 139104396091627) (lf 140754334580840) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155085) (lf 107215269986368) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 7379508364282998194206) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080987069898653896) (lf 7527172407557188288576) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 8389566549) (lf 1153052356020912142) (lf 8389566549) (lf 8389566549))) (node (node (lf 30238650343447) (lf 900825489529700416) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115288719529) (lf 1008905283852566580) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321741) (lf 1135039055815114830) (lf 6510321741) (lf 6510321741)) (node (lf 141304157438144) (lf 1071971067906097184) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 1297089471455674392) (lf 1135039055815114819) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 4362543137) (lf 8855301941074556616748) (lf 4362543137) (lf 4362543137)) (node (lf 15906709733) (lf 138004547862560) (lf 15906709733) (lf 15906709733)) (node (lf 3522875) (lf 1153056755678101542) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 774708756306296856) (lf 4630683653) (lf 4630683653)) (node (lf 1062944631225090188) (lf 7896107267041817853976) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100344827939109294114947140) (lf 864790090139303988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584210991) (lf 1062926485121400844) (lf 7584210991) (lf 7584210991))) (node (node (lf 13758734477) (lf 783720904101576748) (lf 13758734477) (lf 13758734477)) (node (lf 9002857885867424759972) (lf 900806792127774750) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7986667543) (lf 1080969471202066496) (lf 7986667543) (lf 7986667543)) (node (lf 974903) (lf 8707691947592964833302) (lf 974903) (lf 974903))) (node (node (lf 118208171532435) (lf 1135012667535679552) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564861) (lf 109962437705800) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 1130512367516958732) (lf 6376054863) (lf 6376054863)) (node (lf 3195149) (lf 7231871364596804927524) (lf 3195149) (lf 3195149))) (node (node (lf 10773348927598900822020) (lf 783718704340123672) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663171) (lf 963864884029325356) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 1130538757407031332) (lf 7986864231) (lf 7986864231)) (node (lf 3342663) (lf 9076843020541638803512) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617434119) (lf 1008889885857701912) (lf 2617434119) (lf 2617434119)) (node (lf 855780147877691534) (lf 1008889885857841176) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898083468) (lf 963869282075836468) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211053) (lf 9002893890470824935436) (lf 7584211053) (lf 7584211053))) (node (node (lf 96217938911367) (lf 810743601377476654) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104703966975552176150) (lf 8265105202209998159902) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 794711) (lf 1135017065582280776) (lf 794711) (lf 794711)) (node (lf 7986815033) (lf 936838887815544864) (lf 7986815033) (lf 7986815033))) (node (node (lf 2214797333) (lf 1135017070347386952) (lf 2214797333) (lf 2214797333)) (node (lf 8389107765) (lf 131952670539860) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942032) (lf 1130538755930636302) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178785) (lf 1153030367264423972) (lf 3178785) (lf 3178785))) (node (node (lf 10847144912192639614982) (lf 7527046284777389129752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1026932878448541828) (lf 8855247898978539700270) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266164902) (lf 1130533261190987832) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490139) (lf 8707800059272789360708) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13490135175) (lf 86867056287774) (lf 13490135175) (lf 13490135175)) (node (lf 1466419) (lf 1008898686111711262) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 8855337975369133785142) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057856721) (lf 1153011674090078222) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 98966985932852) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 810743601713020974) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761883) (lf 1008918473160163404) (lf 761883) (lf 761883)) (node (lf 141304224719085) (lf 891820483057057824) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 120958896734348) (lf 138546787237955) (lf 120958896734348) (lf 120958896734348)) (node (lf 532543) (lf 7084360466799689891884) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 1130511268676403222) (lf 1925315) (lf 1925315)) (node (lf 3457327) (lf 7305793449980110340134) (lf 3457327) (lf 3457327))) (node (node (lf 128104447402149) (lf 8855220865286147522584) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 900815588220796974) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992018976014504) (lf 1130533262130511942) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3162479) (lf 9076734941847163109446) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1153055660595642472) (lf 1138823)) (node (lf 7315234859) (lf 9297978751853001097240) (lf 7315234859) (lf 7315234859)) (node (lf 5167996939) (lf 8265105211006091182126) (lf 5167996939) (lf 5167996939)) (node (lf 139104396091597) (lf 1130538762238869612) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11610988683) (lf 112161461657676) (lf 11610988683) (lf 11610988683)) (node (lf 101716973740197) (lf 8855247890182446678046) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 8265042170506912530496) (lf 16309215443) (lf 16309215443)) (node (lf 139104664576181) (lf 8560181044298291658772) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47832447049751) (lf 918839882200670272) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288703129) (lf 900819992307105846) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369933) (lf 1080987063388209236) (lf 8389369933) (lf 8389369933)) (node (lf 3162371) (lf 1062977062656868384) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 6641539518842936737816) (lf 352291) (lf 352291)) (node (lf 106115624304824) (lf 7896107278036934131756) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 135247849324571) (lf 16443613413) (lf 16443613413)) (node (lf 3522881) (lf 9002893914660080746552) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1351813) (lf 810737553325326360) (lf 1351813) (lf 1351813)) (node (lf 3154468879) (lf 918817892102406168) (lf 3154468879) (lf 3154468879)) (node (lf 100344827939107644646129676) (lf 900818887158333492) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449731119) (lf 7231862344203410636812) (lf 7449731119) (lf 7449731119))) (node (node (lf 25840603750407) (lf 864785690951942188) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857885867424645268) (lf 8855337962174994251806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 9298122889031309770816) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805995245751) (lf 8560226081394077073430) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782210711) (lf 109956397858883) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564851) (lf 1080973873006903368) (lf 1564851) (lf 1564851)) (node (lf 6375989279) (lf 1130537656284774412) (lf 6375989279) (lf 6375989279)) (node (lf 3260687) (lf 7674674287159932289060) (lf 3260687) (lf 3260687))) (node (node (lf 125906229469349) (lf 918826693161484312) (lf 125906229469349) (lf 125906229469349)) (node (lf 42336097181701) (lf 8265105209906579554348) (lf 42336097181701) (lf 42336097181701)) (node (lf 7986798631) (lf 1130512369261789222) (lf 7986798631) (lf 7986798631)) (node (lf 3490125) (lf 1153051259327840312) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1237127) (lf 92369916772382) (lf 1237127) (lf 1237127)) (node (lf 1071961176664227982) (lf 8855401009271242670104) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028197523471) (lf 8855401024664405458996) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722695761) (lf 1153030365653811212) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1712271) (lf 900827139535339566) (lf 1712271) (lf 1712271)) (node (lf 105015777091751) (lf 9298239963929923944478) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510256201) (lf 1135017065582329928) (lf 6510256201) (lf 6510256201)) (node (lf 958521) (lf 1107975676205760544) (lf 958521) (lf 958521))) (node (node (lf 101715094462613) (lf 963882476215304259) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581245) (lf 1135024765116842070) (lf 1581245) (lf 1581245)) (node (lf 827459) (lf 1130504671472320532) (lf 827459) (lf 827459)) (node (lf 3195173) (lf 9002947946860493013028) (lf 3195173) (lf 3195173))) (node (node (lf 127005338443943) (lf 8264916047727113371672) (lf 127005338443943) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 819750794927980590) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960349040712) (lf 1130538758749208632) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3514795) (lf 8707908145663846449220) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11342651525) (lf 1008893184392585246) (lf 11342651525) (lf 11342651525)) (node (lf 12282405043) (lf 7379472335485979164702) (lf 12282405043) (lf 12282405043)) (node (lf 12396716473473078771784) (lf 8265060179407863906358) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1153054011731837136) (lf 7231952417295469838350) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10182981059645284720644) (lf 1080962877555081268) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 31339772813337) (lf 95668786544686) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810643) (lf 8855401037858544992332) (lf 1810643) (lf 1810643)) (node (lf 9335178535360133824700) (lf 1071964470836232224) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 86441664369572614550798350) (lf 123151745450051) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228243487) (lf 7896017206044386557996) (lf 4228243487) (lf 4228243487)) (node (lf 8929278100447367282850) (lf 1130533258909286422) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309873) (lf 1153029267886997542) (lf 3309873) (lf 3309873))) (node (node (lf 12416524453) (lf 7379508360984463310872) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 8855337970971087274030) (lf 5436416069) (lf 5436416069)) (node (lf 15906726091) (lf 140754334302278) (lf 15906726091) (lf 15906726091)) (node (lf 3375473) (lf 9003074066341757288518) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 8781713142954398154832) (lf 90117)) (node (lf 1400875) (lf 8264952076524132401176) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 8855355985369596788782) (lf 13490512069) (lf 13490512069)) (node (lf 59930564993069) (lf 1130537660848177232) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 900812294652477572) (lf 94569275613228) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 16308920467) (lf 8855211861385427648542) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353741) (lf 1008906378532257846) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577896691) (lf 9002893891570336563214) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147957909) (lf 100066497511478) (lf 12147957909) (lf 12147957909)) (node (lf 35737953542169) (lf 1135002774884286510) (lf 35737953542169) (lf 35737953542169)) (node (lf 2056415) (lf 117653516222542) (lf 2056415) (lf 2056415)) (node (lf 1720439936224313406) (lf 1044943972181000224) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 122058542669974) (lf 1008923970718318659) (lf 122058542669974) (lf 122058542669974)) (node (lf 12953575583) (lf 7896026213243641315372) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 137999715434528) (lf 7047258149) (lf 7047258149)) (node (lf 3424565) (lf 8707800042780114944038) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3506559) (lf 1153055660864077932) (lf 1335443)) (node (lf 59926403915789) (lf 7896071238244798824472) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679437) (lf 7084369478396991160372) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167084) (lf 1130538762775740532) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11610988677) (lf 117659019796566) (lf 11610988677) (lf 11610988677)) (node (lf 101716973625493) (lf 7896026205547059920926) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704818709) (lf 8265060184905422045248) (lf 5704818709) (lf 5704818709)) (node (lf 134706416615604) (lf 936831191234117654) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 118207768879251) (lf 963875879145463872) (lf 118207768879251) (lf 118207768879251)) (node (lf 833265998702641304) (lf 105564391194688) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1810637) (lf 9298239994716249522262) (lf 1810637) (lf 1810637)) (node (lf 3293443) (lf 1108015258624950304) (lf 3293443) (lf 3293443))) (node (node (lf 1466531) (lf 711652309242986520) (lf 1466531) (lf 1466531)) (node (lf 140750441906360) (lf 7896125292435443646508) (lf 140750441906360) (lf 140750441906360)) (node (lf 15369543845) (lf 1130511269615927332) (lf 15369543845) (lf 15369543845)) (node (lf 3293509) (lf 1153030368606601272) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11074183301) (lf 900827138058944536) (lf 11074183301) (lf 11074183301)) (node (lf 61026049777679) (lf 9298077831044803428376) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 918833285667848244) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080995317913796782) (lf 9002758782482003574796) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9961593105864873598982) (lf 107213927071788) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 65424767508503) (lf 8855355976573503766558) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553853078) (lf 8265060189303468556360) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1112522164304265398) (lf 1153051257046138902) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 7896026205551489900678) (lf 963880284506996808) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056363) (lf 1008918477992099916) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 1130504671069667342) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 7305793448880598712356) (lf 3227927) (lf 3227927))) (node (node (lf 8412490009117514285188) (lf 1080956279747117080) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 9298239971626505338924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 1130537658029604902) (lf 15638257831) (lf 15638257831)) (node (lf 3244369) (lf 7674737355146901635140) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355835527) (lf 864780749256523806) (lf 13355835527) (lf 13355835527)) (node (lf 7583834157) (lf 774711505488019486) (lf 7583834157) (lf 7583834157)) (node (lf 44535523156041) (lf 7896071254737473241142) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192107241) (lf 9076473702282449567758) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3422740499) (lf 1135002774548742190) (lf 3422740499) (lf 3422740499)) (node (lf 135801968418983) (lf 900814494748966956) (lf 135801968418983) (lf 135801968418983)) (node (lf 696345) (lf 9298167929425630068808) (lf 696345) (lf 696345)) (node (lf 2056427) (lf 1107976775717404704) (lf 2056427) (lf 2056427))) (node (node (lf 221195) (lf 1135019267223158860) (lf 221195) (lf 221195)) (node (lf 1548461) (lf 6715398563727063498796) (lf 1548461) (lf 1548461)) (node (lf 1876163) (lf 1130533258775068692) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 9076861023945032040484) (lf 3211559) (lf 3211559))) (node (node (lf 6715398561535624495238) (lf 7084333434206809341976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 963880284776317062) (lf 7379562416274619760686) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 128108474212521) (lf 1130533261996294212) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178857) (lf 1153051260133146692) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 286739) (lf 3375485) (lf 1153052360450097232) (lf 286739)) (node (lf 15772000427) (lf 7379517368183718068248) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035269) (lf 1008901980485697582) (lf 128107132035269) (lf 128107132035269)) (node (lf 68726792233005) (lf 1130534363923857512) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476770955) (lf 98967322124340) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 783713202218582046) (lf 31339638464533) (lf 31339638464533)) (node (lf 15101206729) (lf 9298122883533751631926) (lf 15101206729) (lf 15101206729)) (node (lf 2007157) (lf 8560226076996030562318) (lf 2007157) (lf 2007157))) (node (node (lf 1237015) (lf 1008906378532118582) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 918833291304992820) (lf 106115288719541) (lf 106115288719541)) (node (lf 1126021967398977738) (lf 1135024762163740750) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 141303419248833) (lf 140750776483872) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 53328528793625) (lf 1135024766928781398) (lf 53328528793625) (lf 53328528793625)) (node (lf 864796144030826654) (lf 7527136367765052981292) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7852564549) (lf 138001997414432) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 1153052357631524902) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 878288798956634136) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 7527172385566955733016) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 8855256909476329340980) (lf 59928820162573) (lf 59928820162573)) (node (lf 9298240007367613317292) (lf 1152999579327774732) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13758734477) (lf 131954482937968) (lf 13758734477) (lf 13758734477)) (node (lf 134702859460757) (lf 7896071241543333707806) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 1080969471202017344) (lf 1761367) (lf 1761367)) (node (lf 974963) (lf 9076545764274534137878) (lf 974963) (lf 974963))) (node (node (lf 100615582834823) (lf 1080969474624847936) (lf 100615582834823) (lf 100615582834823)) (node (lf 516147) (lf 1080969474960392256) (lf 516147) (lf 516147)) (node (lf 6510338127) (lf 1130493675819008012) (lf 6510338127) (lf 6510338127)) (node (lf 3482023) (lf 1108019656671526944) (lf 3482023) (lf 3482023))) (node (node (lf 10773132750418740527108) (lf 8855148807692109463576) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 680003) (lf 1008900880974069804) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 1130533259848810532) (lf 7986815079) (lf 7986815079)) (node (lf 3227975) (lf 9002947957855609290808) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1543626759) (lf 107212584943640) (lf 1543626759) (lf 1543626759)) (node (lf 105015105872015) (lf 1080947480969461784) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 98961684283444) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407344877742) (lf 1153022669072302092) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11745222791) (lf 1080958476085649452) (lf 11745222791) (lf 11745222791)) (node (lf 93694038668630720082395158) (lf 1008893184392724510) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 712789) (lf 963880277192065096) (lf 712789) (lf 712789)) (node (lf 974965) (lf 828752495148040224) (lf 974965) (lf 974965))) (node (node (lf 2214797335) (lf 1080973869248479299) (lf 2214797335) (lf 2214797335)) (node (lf 4362575917) (lf 131952670539854) (lf 4362575917) (lf 4362575917)) (node (lf 141302345474257) (lf 1130531059349127182) (lf 141302345474257) (lf 141302345474257)) (node (lf 3440927) (lf 7674737337554715590692) (lf 3440927) (lf 3440927))) (node (node (lf 10846928735012479320070) (lf 6715389545532692463640) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 918844288368394372) (lf 810743596075876398) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577781959) (lf 1130512370469748792) (lf 16577781959) (lf 16577781959)) (node (lf 3359067) (lf 9002902928456405270596) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1253511) (lf 918821190502998046) (lf 1253511) (lf 1253511)) (node (lf 1369155863667130412) (lf 92369580572702) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 62127843434569) (lf 900819986669961270) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192074449) (lf 1071934784021987342) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 900827139937992756) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925158) (lf 1008900885806055468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 598041) (lf 1080976068271784012) (lf 598041) (lf 598041)) (node (lf 1711436585662906428) (lf 1098979471933243424) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 14765162636) (lf 117653516173379) (lf 14765162636) (lf 14765162636)) (node (lf 4362592311) (lf 8264925065921484406828) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 137998775877654) (lf 1892547) (lf 1892547)) (node (lf 3326247) (lf 7231952430489609371686) (lf 3326247) (lf 3326247))) (node (node (lf 8486322024707295297670) (lf 783709903683698712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 7896071250339426730030) (lf 1646665) (lf 1646665)) (node (lf 8855486620552901755048) (lf 140754334285892) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195245) (lf 8707800060372300988486) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 9076870068527682142312) (lf 1204357)) (node (lf 1417261) (lf 7896026202248525037592) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747652) (lf 1008901980485746734) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507057873069) (lf 1071986461069115419) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1206988890263601156) (lf 109962438402120) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 93091568025198314593337380) (lf 810734799580200990) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 900825483825446976) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 1107966880112705556) (lf 8389566517) (lf 8389566517))) (node (node (lf 47830836387863) (lf 900825483422752832) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115288719513) (lf 1080962877890625588) (lf 106115288719513) (lf 106115288719513)) (node (lf 8389402717) (lf 1008923970718318676) (lf 8389402717) (lf 8389402717)) (node (lf 1157563658807279808) (lf 1098992666072973344) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1297089473536073752) (lf 756691609017630744) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 11806208975238779568160) (lf 7527172396562072010796) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443580645) (lf 130849265942555) (lf 16443580645) (lf 16443580645)) (node (lf 3350935) (lf 7305793459875714990136) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 878296495538143256) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763674252) (lf 8265042148516679974936) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100344237589254090412032012) (lf 7896071253637961613364) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856700463) (lf 1098955282677235724) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1171471) (lf 810742501865848876) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 900806792530427934) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 47834326425623) (lf 1135012667535818816) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 9076626829067826954262) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 918844286085726280) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548467) (lf 109962437754952) (lf 1548467) (lf 1548467)) (node (lf 778327) (lf 1130531059214909452) (lf 778327) (lf 778327)) (node (lf 3244301) (lf 7674593222366639472676) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414894044026257412) (lf 810740302104395800) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 1008900880974118956) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 140754334023716) (lf 7449927751) (lf 7449927751)) (node (lf 3375437) (lf 8781713129760258621496) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4764917767) (lf 1008913529116033048) (lf 4764917767) (lf 4764917767)) (node (lf 1071961176664260774) (lf 1080947480969510936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028331806791) (lf 1008905279020630068) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129856913489) (lf 8560181039900245147660) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 783713206178758790) (lf 819750800632234030) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93696104730989123407757334) (lf 8855401012569777553438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510272537) (lf 963880277192114248) (lf 6510272537) (lf 6510272537)) (node (lf 974905) (lf 1062939679260966944) (lf 974905) (lf 974905))) (node (node (lf 3825410069) (lf 112155421147203) (lf 3825410069) (lf 3825410069)) (node (lf 8389107757) (lf 138549740404820) (lf 8389107757) (lf 8389107757)) (node (lf 140752589668560) (lf 140754333843470) (lf 140752589668560) (lf 140752589668560)) (node (lf 3211553) (lf 8560226089090658467876) (lf 3211553) (lf 3211553))) (node (node (lf 88859811120685952352403462) (lf 774702704026288152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 7084369475098456277038) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1130534360702631992) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 8781587035567761784900) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1253509) (lf 963857187447791646) (lf 1253509) (lf 1253509)) (node (lf 3691421747) (lf 1080956280149770270) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 9298059833138968330294) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347153) (lf 7231871352502177021966) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 46732801155093) (lf 98961684193332) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 819750800967778350) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778267) (lf 1080976068271833164) (lf 778267) (lf 778267)) (node (lf 9445872513900345131228) (lf 936856480001851424) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1302559) (lf 138551552344142) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 7379508371979579588652) (lf 4228309039) (lf 4228309039)) (node (lf 1925283) (lf 1130512368188047382) (lf 1925283) (lf 1925283)) (node (lf 3178801) (lf 7674728331454972461094) (lf 3178801) (lf 3178801))) (node (node (lf 12416524455) (lf 9297942723055982067736) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 900815588623450158) (lf 5436416071) (lf 5436416071)) (node (lf 1925227) (lf 1130534361642156102) (lf 1925227) (lf 1925227)) (node (lf 3244399) (lf 1153035867104346182) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1153056760107286632) (lf 1204359)) (node (lf 59926403964965) (lf 7379562404179991855128) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772262603) (lf 8855401021365870575662) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091565) (lf 140754334613612) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13758472331) (lf 112163273637964) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025331) (lf 9297969747952281223198) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430134419) (lf 8855337980866691924032) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 8781587009179482718228) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 84023517438318590189256710) (lf 105558351306816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101716973658265) (lf 963870387090407478) (lf 101716973658265) (lf 101716973658265)) (node (lf 15101305037) (lf 1135030259721961556) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 1108013059601661984) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 6715326495137909162008) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 8265042159511796252716) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 138005219033120) (lf 15906676933) (lf 15906676933)) (node (lf 3547567) (lf 1153029269094957112) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1613957) (lf 819744752580083736) (lf 1613957) (lf 1613957)) (node (lf 3154436111) (lf 918817892505059352) (lf 3154436111) (lf 3154436111)) (node (lf 100344827939109294114897932) (lf 7896107282434980642868) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 110620845065368920025317422) (lf 7305649320498383061004) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 43432789794823) (lf 900814494413422636) (lf 43432789794823) (lf 43432789794823)) (node (lf 1499191) (lf 9298059819944828796958) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 8855446067257749012544) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135805189939383) (lf 8781587010278994346006) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 6715326495144419672198) (lf 109964249645128) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1564843) (lf 1135017068535447624) (lf 1564843) (lf 1564843)) (node (lf 778271) (lf 140754333827084) (lf 778271) (lf 778271)) (node (lf 3195157) (lf 8707691955289546227748) (lf 3195157) (lf 3195157))) (node (node (lf 125906229502117) (lf 92369177919512) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 8855401020266358947884) (lf 55531042086981) (lf 55531042086981)) (node (lf 6912794663) (lf 1130517866820010022) (lf 6912794663) (lf 6912794663)) (node (lf 3408207) (lf 1153052358839484472) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1368199) (lf 774708756708950046) (lf 1368199) (lf 1368199)) (node (lf 8781505959233624260750) (lf 9298122867041077215256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 8855446060660679245876) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194665) (lf 8707800028486463782924) (lf 7584194665) (lf 7584194665))) (node (node (lf 1712269) (lf 95662746656814) (lf 1712269) (lf 1712269)) (node (lf 101717107859607) (lf 783720904437121068) (lf 101717107859607) (lf 101717107859607)) (node (lf 794709) (lf 8265105225299742343240) (lf 794709) (lf 794709)) (node (lf 860217) (lf 140748494503968) (lf 860217) (lf 860217))) (node (node (lf 12416393367) (lf 1008918473160097859) (lf 12416393367) (lf 12416393367)) (node (lf 16980123837) (lf 1080987067146436704) (lf 16980123837) (lf 16980123837)) (node (lf 106994141370981130044981282) (lf 1130511268542185492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227941) (lf 9076734923155465437220) (lf 3227941) (lf 3227941))) (node (node (lf 100616656707719) (lf 8855211858086892765208) (lf 100616656707719) (lf 100616656707719)) (node (lf 98531217785703672605851654) (lf 819750795330633774) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404873) (lf 140754334187576) (lf 132506789404873) (lf 132506789404873)) (node (lf 3539297) (lf 8781695121958818873412) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1384601) (lf 1080950779504255006) (lf 1384601) (lf 1384601)) (node (lf 12148170899) (lf 7527046288075924013086) (lf 12148170899) (lf 12148170899)) (node (lf 12396716473473078755400) (lf 8855355989767643299894) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1153054011731804368) (lf 1153022669206519822) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10268876947) (lf 1135006073083625524) (lf 10268876947) (lf 10268876947)) (node (lf 3825655861) (lf 95668786593838) (lf 3825655861) (lf 3825655861)) (node (lf 1810635) (lf 9298122895628379537484) (lf 1810635) (lf 1810635)) (node (lf 210014640652382) (lf 1098986069003108384) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 86441664369572064459407374) (lf 123158389325908) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516143) (lf 8264952087519248678956) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 1130534358420930582) (lf 1876069) (lf 1876069)) (node (lf 3326257) (lf 7674737338654227218470) (lf 3326257) (lf 3326257))) (node (node (lf 128105521160357) (lf 7527082313574408159256) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874309) (lf 9298059828740921819182) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726059) (lf 1130531063778312272) (lf 15906726059) (lf 15906726059)) (node (lf 3457393) (lf 9076861042636729712710) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 9003074071839315427408) (lf 90119)) (node (lf 3154485291) (lf 8855247886883911794712) (lf 3154485291) (lf 3154485291)) (node (lf 128107132035271) (lf 9298077843139431333934) (lf 128107132035271) (lf 128107132035271)) (node (lf 68727060930637) (lf 1130538760359821392) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1138699) (lf 107213927809068) (lf 1138699) (lf 1138699)) (node (lf 8929043885775664726162) (lf 9297933719155262193694) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101206733) (lf 1080963973643927606) (lf 15101206733) (lf 15101206733)) (node (lf 16443662515) (lf 7674737325460087685134) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 100066497560630) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543157) (lf 819754099502661684) (lf 4362543157) (lf 4362543157)) (node (lf 1728715) (lf 123151745450062) (lf 1728715) (lf 1728715)) (node (lf 141304224686305) (lf 1062958370958917664) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 122058542669966) (lf 1008923977362178134) (lf 122058542669966) (lf 122058542669966)) (node (lf 12819292335) (lf 8264961094718503436332) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 137999849668640) (lf 7852630117) (lf 7852630117)) (node (lf 3359031) (lf 8781587019075087368230) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 9076897093423981297774) (lf 7158066364012550996100)) (node (lf 90673421238057828838834188) (lf 8265006119719660945432) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 42336231399437) (lf 819754093865517108) (lf 42336231399437) (lf 42336231399437)) (node (lf 8855504637150434525356) (lf 140754334679156) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 13758472325) (lf 123156577386531) (lf 13758472325) (lf 13758472325)) (node (lf 134702591025317) (lf 8264961087021922041886) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433429) (lf 105558754050112) (lf 7852433429) (lf 7852433429)) (node (lf 1135041812513980596) (lf 1107967979624333334) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 87421443301511) (lf 963877535526600768) (lf 87421443301511) (lf 87421443301511)) (node (lf 864792845495894168) (lf 105564391243840) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2072797) (lf 9298240000213807661152) (lf 2072797) (lf 2072797)) (node (lf 3326211) (lf 140753326932000) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 711652309645639704) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 8265060173910305767468) (lf 565315) (lf 565315)) (node (lf 9003074085041038983332) (lf 1130512369127571492) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3342661) (lf 8560226100085774745656) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 918823944382414872) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943849737030778894) (lf 83568521494552) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306155323533) (lf 8265060178308352278580) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080995317913796782) (lf 1153012773467504652) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10671480971) (lf 94568939421740) (lf 10671480971) (lf 10671480971)) (node (lf 30239992635415) (lf 9298077834343338311710) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 8855355999663247949896) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805122822326) (lf 9076870023447705403414) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 1253401) (lf 1008916274136809539) (lf 1253401) (lf 1253401)) (node (lf 1126004373065187498) (lf 1080976072030158924) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510223393) (lf 1130511268139532302) (lf 6510223393) (lf 6510223393)) (node (lf 3277079) (lf 7674728330355460833316) (lf 3277079) (lf 3277079))) (node (node (lf 8412526037914533249156) (lf 1134999475275661336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 7084360467899201519662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 1130538757541249062) (lf 16577847527) (lf 16577847527)) (node (lf 3195219) (lf 8560181070686570725444) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11208417415) (lf 900806791725080606) (lf 11208417415) (lf 11208417415)) (node (lf 167130062766124) (lf 783718704742776862) (lf 167130062766124) (lf 167130062766124)) (node (lf 53331750412365) (lf 8265006136212335362102) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419363565) (lf 747675606019473422) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10134659219) (lf 819754099167117364) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 918828893258481708) (lf 135802505322663) (lf 135802505322663)) (node (lf 794697) (lf 9298239987019668127816) (lf 794697) (lf 794697)) (node (lf 2072701) (lf 882806686598234144) (lf 2072701) (lf 2072701))) (node (node (lf 12684796045) (lf 1135019264605519939) (lf 12684796045) (lf 12684796045)) (node (lf 16980091053) (lf 7379481350381815316524) (lf 16980091053) (lf 16980091053)) (node (lf 1876131) (lf 1130534358286712852) (lf 1876131) (lf 1876131)) (node (lf 3227943) (lf 9076897052742051069988) (lf 3227943) (lf 3227943))) (node (node (lf 8486322024707362447522) (lf 7379481339386699038744) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035937878814244998) (lf 7527136368864564609070) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132506789159081) (lf 1130534361507938372) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211625) (lf 1153055658179723332) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 9003074085033454960744) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 7527091320773662916632) (lf 11745452171) (lf 11745452171)) (node (lf 14027399365) (lf 1080959575597367342) (lf 14027399365) (lf 14027399365)) (node (lf 110016824881924623630630956) (lf 1130537662458789992) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13624254603) (lf 100066833752118) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864357) (lf 8264925058224903012382) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948553) (lf 8855446061760190873654) (lf 16174948553) (lf 16174948553)) (node (lf 8389566579) (lf 8781587005880947834894) (lf 8389566579) (lf 8389566579))) (node (node (lf 17044108140563) (lf 1080963977066709046) (lf 17044108140563) (lf 17044108140563)) (node (lf 101717107974313) (lf 98967321477172) (lf 101717107974313) (lf 101717107974313)) (node (lf 1810525) (lf 1080987063388209230) (lf 1810525) (lf 1810525)) (node (lf 141304157569248) (lf 1044949469739221024) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 53330676293663) (lf 1135030259721961539) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 7896071249239915102252) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 138002668584992) (lf 7852564517) (lf 7852564517)) (node (lf 3391803) (lf 9076897053841562697766) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 92369916723224) (lf 4630618117) (lf 4630618117)) (node (lf 846771849111306380) (lf 900803493592891416) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 51132458639373) (lf 9297978767246163886132) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 738667307118886924) (lf 1957999) (lf 1957999))) (node (node (lf 11610988677) (lf 138549740724348) (lf 11610988677) (lf 11610988677)) (node (lf 134702322458773) (lf 8265006123018195828766) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986667591) (lf 963875879145603136) (lf 7986667591) (lf 7986667591)) (node (lf 974951) (lf 7231952421693516349462) (lf 974951) (lf 974951))) (node (node (lf 118209782161559) (lf 1080969471201927232) (lf 118209782161559) (lf 118209782161559)) (node (lf 417835) (lf 1135012670488936512) (lf 417835) (lf 417835)) (node (lf 794719) (lf 1130504670935449612) (lf 794719) (lf 794719)) (node (lf 3547567) (lf 140753863868448) (lf 3547567) (lf 3547567))) (node (node (lf 10773348927599370608674) (lf 9297870665461944008728) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1614019) (lf 1080958476085739564) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1130534359360454692) (lf 7047274567) (lf 7047274567)) (node (lf 3260743) (lf 1153035866164822072) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2617368583) (lf 963877532842246168) (lf 2617368583) (lf 2617368583)) (node (lf 131404458746023) (lf 1134990677303214104) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707800064226900869260) (lf 1008905279020580916) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1974385) (lf 7305793435686459179020) (lf 1974385) (lf 1974385))) (node (node (lf 11745353871) (lf 1135001675037114412) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407855654) (lf 1080950779504394270) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5839167513) (lf 1008916274136858696) (lf 5839167513) (lf 5839167513)) (node (lf 7986913337) (lf 882795691481792544) (lf 7986913337) (lf 7986913337))) (node (node (lf 3825410071) (lf 1080973874818842696) (lf 3825410071) (lf 3825410071)) (node (lf 8389140541) (lf 117659019165780) (lf 8389140541) (lf 8389140541)) (node (lf 123709958095056) (lf 1130533258372415502) (lf 123709958095056) (lf 123709958095056)) (node (lf 3473695) (lf 8560181053094384680996) (lf 3473695) (lf 3473695))) (node (node (lf 10847144912193109418018) (lf 7084324427007554584600) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412634141899923931268) (lf 7896017207143898185774) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 1130517868027969592) (lf 16577781927) (lf 16577781927)) (node (lf 3391835) (lf 1153030369411907652) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1384583) (lf 86866653634590) (lf 1384583) (lf 1384583)) (node (lf 167133284139054) (lf 92369580621854) (lf 167133284139054) (lf 167133284139054)) (node (lf 62128917192783) (lf 7896107283534492270646) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419363537) (lf 1107963581577822222) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161207443) (lf 918833290969448500) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925142) (lf 1080958479844114476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778333) (lf 1135019264605536332) (lf 778333) (lf 778333)) (node (lf 1711436585126035516) (lf 1107986671322202144) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 14765490324) (lf 117660831105102) (lf 14765490324) (lf 14765490324)) (node (lf 4362592303) (lf 8855220876281263800364) (lf 4362592303) (lf 4362592303)) (node (lf 1892515) (lf 1130494776001740822) (lf 1892515) (lf 1892515)) (node (lf 3391789) (lf 7674674288259443916838) (lf 3391789) (lf 3391789))) (node (node (lf 101716168335525) (lf 7895990173451506008088) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120453701) (lf 8265006131814288850990) (lf 44535120453701) (lf 44535120453701)) (node (lf 1049465172316979368) (lf 1130517868967493702) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3244397) (lf 8781587036667273412678) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1153052362060709992) (lf 1335429)) (node (lf 3020251173) (lf 8264961083723387158552) (lf 3020251173) (lf 3020251173)) (node (lf 1663051) (lf 1080959575597416494) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 1130534364192292972) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887797121270128132100) (lf 109964250382408) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 93091568025198314593337364) (lf 810734799982854174) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5839167571) (lf 900825484228100160) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 140747420729364) (lf 7852433461) (lf 7852433461))) (node (node (lf 47832447000599) (lf 900827140743299136) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107875993) (lf 1135006073419169844) (lf 101717107875993) (lf 101717107875993)) (node (lf 6241820749) (lf 1080981565829988436) (lf 6241820749) (lf 6241820749)) (node (lf 141303352131776) (lf 1107999865461932064) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 303139) (lf 6346391613663047041048) (lf 303139) (lf 303139)) (node (lf 141300197744825) (lf 900814488709169196) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241477) (lf 138004682096672) (lf 15638241477) (lf 15638241477)) (node (lf 3375425) (lf 7674728341350577111096) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1155205) (lf 783715955561054232) (lf 1155205) (lf 1155205)) (node (lf 1062952877763625100) (lf 8855337958876459368472) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344827885064449117683724) (lf 8265006135112823734324) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449960527) (lf 1107962482066194444) (lf 7449960527) (lf 7449960527))) (node (node (lf 25840603750411) (lf 819749701120606252) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002839869819446395028) (lf 7896107270340352737310) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 8265105220901695832128) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896951) (lf 7674737329858134196246) (lf 7986896951) (lf 7986896951))) (node (node (lf 100615985488007) (lf 918844280247222339) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548459) (lf 963880282695057480) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 1130533258238197772) (lf 6376054815) (lf 6376054815)) (node (lf 3293453) (lf 1153012775078117412) (lf 3293453) (lf 3293453))) (node (node (lf 99517413531813) (lf 864783497632940056) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 1080958476085788716) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 1130504672680280102) (lf 7449927719) (lf 7449927719)) (node (lf 3391821) (lf 9003074058645175894072) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4765048839) (lf 1080947480969109528) (lf 4765048839) (lf 4765048839)) (node (lf 1071952929991475342) (lf 1134990677303263256) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523106831) (lf 1080962874132299828) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211049) (lf 8707754992490189996044) (lf 7584211049) (lf 7584211049))) (node (node (lf 1171597) (lf 864786796906020910) (lf 1171597) (lf 1171597)) (node (lf 101717107957927) (lf 8855446048566051340318) (lf 101717107957927) (lf 101717107957927)) (node (lf 712777) (lf 1008916274136907848) (lf 712777) (lf 712777)) (node (lf 958569) (lf 1071946878649925664) (lf 958569) (lf 958569))) (node (node (lf 3825475609) (lf 112163272900684) (lf 3825475609) (lf 3825475609)) (node (lf 12953559221) (lf 1008923975550238806) (lf 12953559221) (lf 12953559221)) (node (lf 140752589652176) (lf 1130493676355878932) (lf 140752589652176) (lf 140752589652176)) (node (lf 3277089) (lf 8707800041680603316260) (lf 3277089) (lf 3277089))) (node (node (lf 100617059377319) (lf 774702704428941336) (lf 100617059377319) (lf 100617059377319)) (node (lf 47834058006599) (lf 7379517380278345973806) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584161895) (lf 1130537659237564472) (lf 7584161895) (lf 7584161895)) (node (lf 3375457) (lf 9002947964452679057476) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1384581) (lf 963877533244899358) (lf 1384581) (lf 1384581)) (node (lf 3557187603) (lf 1134999475678314526) (lf 3557187603) (lf 3557187603)) (node (lf 101553901350691461298487368) (lf 918834384776822838) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 141303419314385) (lf 7674593210272011567118) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10182981044251920580612) (lf 1008905283517022260) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1515577) (lf 864786797241565230) (lf 1515577) (lf 1515577)) (node (lf 12765570287955020955674) (lf 1135019264605585484) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 9445872513900345000124) (lf 1044942872669356064) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 18144022421519) (lf 117653516222531) (lf 18144022421519) (lf 18144022421519)) (node (lf 4228309023) (lf 7527082324569524437036) (lf 4228309023) (lf 4228309023)) (node (lf 1990851) (lf 1130517865746268182) (lf 1990851) (lf 1990851)) (node (lf 3211569) (lf 8707745999584586399782) (lf 3211569) (lf 3211569))) (node (node (lf 128105521160359) (lf 6715425574329711493144) (lf 128105521160359) (lf 128105521160359)) (node (lf 57729796874311) (lf 7896107279136445759534) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976939) (lf 1130537660177088582) (lf 7449976939) (lf 7449976939)) (node (lf 3285391) (lf 8707908146763358076998) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 9076870070726705397868) (lf 1335431)) (node (lf 3020201997) (lf 7527136356769936703512) (lf 3020201997) (lf 3020201997)) (node (lf 13758980235) (lf 8855446057362144362542) (lf 13758980235) (lf 13758980235)) (node (lf 132507057627309) (lf 1130537662861443182) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11610988683) (lf 13087604814) (lf 11610988683) (lf 11610988683)) (node (lf 99517816152213) (lf 7379517371482252951582) (lf 99517816152213) (lf 99517816152213)) (node (lf 5704933445) (lf 9298059838636526469184) (lf 5704933445) (lf 5704933445)) (node (lf 138554908754148) (lf 9003074038853966594068) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 84023517546404981246148614) (lf 105564055699520) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288604825) (lf 1008906383364194358) (lf 106115288604825) (lf 106115288604825)) (node (lf 16980386013) (lf 1135039055815114836) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 140753058463776) (lf 3195139) (lf 3195139))) (node (node (lf 1351843) (lf 7084261376612771282968) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 8855337969871575646252) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676901) (lf 17181925408) (lf 15906676901) (lf 15906676901)) (node (lf 3178821) (lf 7674737348549831868472) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 864780748853870616) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 7896125281440327368728) (lf 7449468967) (lf 7449468967)) (node (lf 130305886871693) (lf 8265042163909842763828) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192090799) (lf 7674584201973245181964) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 43433863667727) (lf 900814488306475052) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772796951) (lf 918821190637289502) (lf 31339772796951) (lf 31339772796951)) (node (lf 999917328870719638) (lf 9298167925027583557696) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135805928259798) (lf 8781713111068560949270) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 7895918115861830975622) (lf 109956800512067) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056383) (lf 112161460961356) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 1130485979371716622) (lf 15101321431) (lf 15101321431)) (node (lf 3277077) (lf 9002839860469435924516) (lf 3277077) (lf 3277077))) (node (node (lf 125905692565637) (lf 92369177968664) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412128261) (lf 9298122878036193493036) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040927463) (lf 1130531060959739942) (lf 16040927463) (lf 16040927463)) (node (lf 3457359) (lf 9076897063737167347768) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1630343) (lf 783715955963707422) (lf 1630343) (lf 1630343)) (node (lf 4362461229) (lf 8855446045267516456984) (lf 4362461229) (lf 4362461229)) (node (lf 100949364644900102929465358) (lf 9298167918430513791028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194641) (lf 8781587004781436207116) (lf 7584194641) (lf 7584194641))) (node (node (lf 13959807116) (lf 1008901984982138926) (lf 13959807116) (lf 13959807116)) (node (lf 135802102669479) (lf 810742502201393196) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510256153) (lf 8855401035659521736776) (lf 6510256153) (lf 6510256153)) (node (lf 1693418338862825528) (lf 882796790993436704) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 12416393365) (lf 1080976071694614604) (lf 12416393365) (lf 12416393365)) (node (lf 12685058221) (lf 1135030262674980960) (lf 12685058221) (lf 12685058221)) (node (lf 1892581) (lf 1130512368053829652) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 1153035864822644772) (lf 3309861) (lf 3309861))) (node (node (lf 100617059360903) (lf 9297933715856727310360) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 7896026214343152943150) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789404841) (lf 1130512371275055172) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162467) (lf 1153049061109858372) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1646745) (lf 1134996726899245086) (lf 1646745) (lf 1646745)) (node (lf 16308936883) (lf 774706002963824670) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556937) (lf 963870381587415094) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153054011597586640) (lf 7305793436785970806798) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 99516071190675) (lf 864791194952532022) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558553) (lf 963865989043896366) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056413) (lf 8855446073854818779212) (lf 2056413) (lf 2056413)) (node (lf 210014640652350) (lf 1107993268392067104) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 105014031999119) (lf 131948912214083) (lf 105014031999119) (lf 105014031999119)) (node (lf 516127) (lf 8855247897879028072492) (lf 516127) (lf 516127)) (node (lf 7315726437) (lf 1130537656955863062) (lf 7315726437) (lf 7315726437)) (node (lf 3195187) (lf 8560181054193896308774) (lf 3195187) (lf 3195187))) (node (node (lf 15637749925) (lf 810731501045317656) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 918829987132964910) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 1130533262801600592) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 1153051260267364422) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 155659) (lf 3187075) (lf 9076861048134287851600) (lf 155659)) (node (lf 11745468587) (lf 9297969744653746339864) (lf 11745468587) (lf 11745468587)) (node (lf 14027399367) (lf 95663149400110) (lf 14027399367) (lf 14027399367)) (node (lf 68727060930605) (lf 140754334384208) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1006739467) (lf 95668787241006) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 7379481342685233922078) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 8265105215404137693238) (lf 16174948557) (lf 16174948557)) (node (lf 16577880275) (lf 8560181040999756775438) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925125) (lf 1008906378532012067) (lf 12147925125) (lf 12147925125)) (node (lf 3825639449) (lf 864790095776448564) (lf 3825639449) (lf 3825639449)) (node (lf 2056403) (lf 131948912214094) (lf 2056403) (lf 2056403)) (node (lf 141304224686273) (lf 1071965570347876384) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 999903581552427150) (lf 1080981565829988419) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12819292319) (lf 8855256905078282829868) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 138001057775648) (lf 7315693637) (lf 7315693637)) (node (lf 3408183) (lf 9076861025044543668262) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1089541) (lf 13087604771) (lf 1153056760912593012) (lf 1089541)) (node (lf 130303739125925) (lf 8855301930079440338968) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 7896026217641687826484) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368015970476) (lf 140754334695542) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1417357) (lf 123156577935456) (lf 1417357) (lf 1417357)) (node (lf 134702591025301) (lf 7379562407478526738462) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327135043605) (lf 963875879145553984) (lf 64327135043605) (lf 64327135043605)) (node (lf 138554908639412) (lf 6789140491931134230550) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 100615985504407) (lf 1008911880586788928) (lf 100615985504407) (lf 100615985504407)) (node (lf 864792845361676440) (lf 963875884648546368) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1826911) (lf 1130484879725854732) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 1108016358136594464) (lf 3350935) (lf 3350935))) (node (node (lf 29140078338053) (lf 7895918115857467949080) (lf 29140078338053) (lf 29140078338053)) (node (lf 581699) (lf 8855355984270085161004) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1130517866685792292) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 8707800052675719594040) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221798021) (lf 918817891968114712) (lf 13221798021) (lf 13221798021)) (node (lf 96218744414351) (lf 963853888912998424) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 8855355988668131672116) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436268718) (lf 8707691942095406694412) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 11745222795) (lf 1008900885470511148) (lf 11745222795) (lf 11745222795)) (node (lf 65424633258007) (lf 1008893184392675358) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510272597) (lf 9298077857433082495048) (lf 6510272597) (lf 6510272597)) (node (lf 1112522164304265398) (lf 9076897045045469675542) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1677910037) (lf 1008916280780783688) (lf 1677910037) (lf 1677910037)) (node (lf 1548349) (lf 1135019267558703180) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600452128) (lf 1130512367651176462) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359007) (lf 8707745998485074772004) (lf 3359007) (lf 3359007))) (node (node (lf 8412526040113556504708) (lf 6420241640352802766872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 7379508373079091216430) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 140754334040102) (lf 16040911047) (lf 16040911047)) (node (lf 3375445) (lf 8707755023276515573828) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13355901063) (lf 900827138461597726) (lf 13355901063) (lf 13355901063)) (node (lf 1369155863667130412) (lf 819747501761806366) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 62127843434573) (lf 7527172402059630149686) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192107217) (lf 882783596853854222) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013707411) (lf 864790095440904244) (lf 12013707411) (lf 12013707411)) (node (lf 135801968320663) (lf 94569274916908) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510157849) (lf 112155823816780) (lf 6510157849) (lf 6510157849)) (node (lf 1711436585663037532) (lf 1062950674377408544) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 14832279693) (lf 5637783619) (lf 14832279693) (lf 14832279693)) (node (lf 2072765) (lf 783720898799976492) (lf 2072765) (lf 2072765)) (node (lf 1925351) (lf 1130537656821645332) (lf 1925351) (lf 1925351)) (node (lf 3260711) (lf 1153055656032239652) (lf 3260711) (lf 3260711))) (node (node (lf 8486285992611741450374) (lf 7527055291976643887128) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 864786791201767470) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461640) (lf 1130537660042870852) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3228009) (lf 1153056757691367492) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 9076861061328427384936) (lf 1106053)) (node (lf 15772016811) (lf 819738700300075032) (lf 15772016811) (lf 15772016811)) (node (lf 15638012101) (lf 1135002771931119662) (lf 15638012101) (lf 15638012101)) (node (lf 110016382146554406048989228) (lf 1130538761970434152) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 909820592747806859) (lf 105564391891008) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 64325255864341) (lf 8855220868584682405918) (lf 64325255864341) (lf 64325255864341)) (node (lf 16175079633) (lf 9298239977124063477814) (lf 16175079633) (lf 16175079633)) (node (lf 64329148440629) (lf 9076861011850404134926) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 17044108140551) (lf 1135007172595253302) (lf 17044108140551) (lf 17044108140551)) (node (lf 101717107974297) (lf 963869287578779700) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510321749) (lf 1135030259721961550) (lf 6510321749) (lf 6510321749)) (node (lf 141304157569216) (lf 1062963868517138464) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 53330676293657) (lf 1135039058432458864) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362575905) (lf 8265006130714777223212) (lf 4362575905) (lf 4362575905)) (node (lf 6778560549) (lf 138004279394336) (lf 6778560549) (lf 6778560549)) (node (lf 3506491) (lf 1153055656166457382) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483200005) (lf 107213659242520) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763674276) (lf 900803493995544600) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 59928551661581) (lf 7379562419573154644020) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211023) (lf 936825693675978764) (lf 7584211023) (lf 7584211023))) (node (node (lf 13758472325) (lf 138551552704636) (lf 13758472325) (lf 13758472325)) (node (lf 6936804533563976614036) (lf 7527172388865490616350) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5839052823) (lf 1008911876090396736) (lf 5839052823) (lf 5839052823)) (node (lf 974935) (lf 7674674279463350894614) (lf 974935) (lf 974935))) (node (node (lf 100615985488019) (lf 1135012670153392192) (lf 100615985488019) (lf 100615985488019)) (node (lf 11584834534455200006170) (lf 918844286421270600) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338079) (lf 1130511268005314572) (lf 6510338079) (lf 6510338079)) (node (lf 3178765) (lf 140753998102560) (lf 3178765) (lf 3178765))) (node (node (lf 10773348923200854310916) (lf 774711505085366296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630403) (lf 1135001672419491884) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1130537657895387172) (lf 7047274535) (lf 7047274535)) (node (lf 3293511) (lf 9003056044246666379320) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764852231) (lf 1008895936929988632) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 963853888913047576) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 1080962874132250676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856946257) (lf 8707745985290935238668) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 96217938911371) (lf 1135001672419401772) (lf 96217938911371) (lf 96217938911371)) (node (lf 93696104730989123407855638) (lf 1134993975838146590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510272585) (lf 1080973869248528456) (lf 6510272585) (lf 6510272585)) (node (lf 974953) (lf 891802890870751264) (lf 974953) (lf 974953))) (node (node (lf 31338296188949) (lf 1135017065582231619) (lf 31338296188949) (lf 31338296188949)) (node (lf 4094074925) (lf 123156577386580) (lf 4094074925) (lf 4094074925)) (node (lf 140752589668572) (lf 1130534357884059662) (lf 140752589668572) (lf 140752589668572)) (node (lf 3490079) (lf 8707755005684329529380) (lf 3490079) (lf 3490079))) (node (node (lf 10847144907794593103878) (lf 7379472332187444281368) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026930679425286276) (lf 8264952088618760306734) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 1130531062167699512) (lf 15503777959) (lf 15503777959)) (node (lf 3473755) (lf 8560226106682844512324) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646727) (lf 89620801552414) (lf 1646727) (lf 1646727)) (node (lf 167133284139052) (lf 963862689837924382) (lf 167133284139052) (lf 167133284139052)) (node (lf 53331750395977) (lf 8265042165009354391606) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419347177) (lf 7674584203072756809742) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 945853788350218387) (lf 98966985883700) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 9076626847213796245654) (lf 1135001675372658732) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 963882476215369804) (lf 761931) (lf 761931)) (node (lf 14020088509751603462204) (lf 140749836845088) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 14765490316) (lf 123151745400899) (lf 14765490316) (lf 14765490316)) (node (lf 4362592287) (lf 9297942734051098345516) (lf 4362592287) (lf 4362592287)) (node (lf 1990891) (lf 1130504671606538262) (lf 1990891) (lf 1990891)) (node (lf 3457325) (lf 1153022670817132582) (lf 3457325) (lf 3457325))) (node (node (lf 11342766245) (lf 8264925054926368129048) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 7527172397661583638574) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110232232) (lf 1130531063107223622) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3309933) (lf 9002947965552190685254) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 9076897090125446414440) (lf 1597573)) (node (lf 3020251149) (lf 8855256894083166552088) (lf 3020251149) (lf 3020251149)) (node (lf 5302231115) (lf 1135002771931168814) (lf 5302231115) (lf 5302231115)) (node (lf 132507057823917) (lf 1130537662727225452) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1155211) (lf 112161460944931) (lf 1155211) (lf 1155211)) (node (lf 93091568025198314593222676) (lf 8264952079822667284510) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102158438002440724053245970) (lf 7896107289032050409536) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329169461) (lf 7674584206371291693076) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650327047) (lf 918839888039215168) (lf 30238650327047) (lf 30238650327047)) (node (lf 106115288703145) (lf 864791195288076342) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389369941) (lf 1135024762163740756) (lf 8389369941) (lf 8389369941)) (node (lf 1157563658807279808) (lf 140751447654432) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 319523) (lf 6420178589958019465240) (lf 319523) (lf 319523)) (node (lf 141300197728441) (lf 900814489111822380) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241445) (lf 138005084799008) (lf 15638241445) (lf 15638241445)) (node (lf 3408193) (lf 8560172056890246201400) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1220741) (lf 878297595049787416) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 9298059816646293913624) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 8855301945472603127860) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927759) (lf 6789140486433576091660) (lf 7449927759) (lf 7449927759))) (node (node (lf 43432789794827) (lf 864785697394393132) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002857884217955877012) (lf 8265042151815214858270) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 8855401031261475225664) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986667575) (lf 8560181045397803286550) (lf 7986667575) (lf 7986667575))) (node (node (lf 118208171532423) (lf 918844288233209928) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056381) (lf 1008916278968844360) (lf 2056381) (lf 2056381)) (node (lf 778319) (lf 1130534357749841932) (lf 778319) (lf 778319)) (node (lf 3244303) (lf 7305739405685070168100) (lf 3244303) (lf 3244303))) (node (node (lf 95119098552453) (lf 900812294651969560) (lf 95119098552453) (lf 95119098552453)) (node (lf 46734412161093) (lf 1135001672419541036) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 1130511269750145062) (lf 7986798663) (lf 7986798663)) (node (lf 3457357) (lf 9076861034940148318264) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1171591) (lf 1134996726496591896) (lf 1171591) (lf 1171591)) (node (lf 1071961176664260750) (lf 8265105198911463276568) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028331806735) (lf 8265105214304626065460) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584211025) (lf 9002902897670079692812) (lf 7584211025) (lf 7584211025))) (node (node (lf 14026924173) (lf 900815593925050414) (lf 14026924173) (lf 14026924173)) (node (lf 135802102669491) (lf 9298167906335885885470) (lf 135802102669491) (lf 135802102669491)) (node (lf 712729) (lf 1080973869248577608) (lf 712729) (lf 712729)) (node (lf 7852597305) (lf 1098968476816801824) (lf 7852597305) (lf 7852597305))) (node (node (lf 10268893333) (lf 112155823800387) (lf 10268893333) (lf 10268893333)) (node (lf 12953559213) (lf 1080981569588297814) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 1130494775867523092) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 8781587017975575740452) (lf 3178789) (lf 3178789))) (node (node (lf 96218610196615) (lf 7895981166252251250712) (lf 96218610196615) (lf 96218610196615)) (node (lf 56630151028807) (lf 7527091332868290822190) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584161865) (lf 1107986671322202139) (lf 7584161865) (lf 7584161865)) (node (lf 3408225) (lf 1153035866970128452) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1646725) (lf 1008895937332641822) (lf 1646725) (lf 1646725)) (node (lf 92487031301390908245950482) (lf 6641602572536254922782) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12396716465226540220488) (lf 7896125297933001785398) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1085498367919587536) (lf 1153012773601722382) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 83418980840614172431630340) (lf 1008905279020490804) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953558581) (lf 900815594260594734) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 8265105227498765598796) (lf 1827037) (lf 1827037)) (node (lf 9445872513899808129212) (lf 1062957271447273504) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86441664369572614550798358) (lf 117660831105108) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 516151) (lf 810742496564248620) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 1130531059885998102) (lf 1990819) (lf 1990819)) (node (lf 3244337) (lf 9002893904764476096550) (lf 3244337) (lf 3244337))) (node (node (lf 15637749927) (lf 7084360455804573614104) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 8265042160611307880494) (lf 7047028807) (lf 7047028807)) (node (lf 16040960235) (lf 1130538759688732742) (lf 16040960235) (lf 16040960235)) (node (lf 3309935) (lf 1153049061244076102) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1153052362329145452) (lf 1597575)) (node (lf 7315234853) (lf 864774696573861912) (lf 7315234853) (lf 7315234853)) (node (lf 15772246155) (lf 9298167915131978907694) (lf 15772246155) (lf 15772246155)) (node (lf 139104127393965) (lf 1130538762373087342) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13758472331) (lf 11275624532) (lf 13758472331) (lf 13758472331)) (node (lf 134702322573461) (lf 819741998834958366) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135158341) (lf 918839882737614912) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041812513980596) (lf 9076861015148939018260) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 87421443301523) (lf 105558753960000) (lf 87421443301523) (lf 87421443301523)) (node (lf 864792845495992488) (lf 900825489865244736) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1843421) (lf 8855446079352376918102) (lf 1843421) (lf 1843421)) (node (lf 3219847) (lf 1071986461069115424) (lf 3219847) (lf 3219847))) (node (node (lf 1368227) (lf 7379409281792660979736) (lf 1368227) (lf 1368227)) (node (lf 140750441922748) (lf 9298059827641410191404) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443547845) (lf 1130494776941264932) (lf 16443547845) (lf 16443547845)) (node (lf 3195205) (lf 8560181064089500958776) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074117765) (lf 878307490654584856) (lf 11074117765) (lf 11074117765)) (node (lf 7449468943) (lf 8265060162915189489688) (lf 7449468943) (lf 7449468943)) (node (lf 121510062301381) (lf 8855337974269622157364) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192058031) (lf 9002749775282748817420) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9961448981879698046982) (lf 918828892922937388) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339772698647) (lf 918821191039942686) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951382) (lf 918844280381472840) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805928259766) (lf 9003074039953478221846) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 7896026205551489900690) (lf 109964249694280) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1466539) (lf 112161461010508) (lf 1466539) (lf 1466539)) (node (lf 15101321375) (lf 1130493675953225742) (lf 15101321375) (lf 15101321375)) (node (lf 3162391) (lf 9076626836764408348708) (lf 3162391) (lf 3162391))) (node (node (lf 6641602578041397330052) (lf 963862689435271192) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943860034904130) (lf 8855446056262632734764) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577798375) (lf 1130533259983028262) (lf 16577798375) (lf 16577798375)) (node (lf 3178833) (lf 1153055657374416952) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10134610055) (lf 810737553727979550) (lf 10134610055) (lf 10134610055)) (node (lf 7583686701) (lf 9298167903037351002136) (lf 7583686701) (lf 7583686701)) (node (lf 100949364644899552838074382) (lf 9298239976024551850036) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584161873) (lf 9003074034455920082956) (lf 7584161873) (lf 7584161873))) (node (node (lf 1204243) (lf 1008901980485607470) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 819749701456150572) (lf 135802102669463) (lf 135802102669463)) (node (lf 696393) (lf 9298122893429356281928) (lf 696393) (lf 696393)) (node (lf 2072827) (lf 936839987327189024) (lf 2072827) (lf 2072827))) (node (node (lf 101165338640532) (lf 1080976068271767619) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548469) (lf 1135039058768003184) (lf 1548469) (lf 1548469)) (node (lf 1925349) (lf 1130517865612050452) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 8707908128071660404772) (lf 3326245) (lf 3326245))) (node (node (lf 127005875364007) (lf 6641611576436974796824) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768159698950) (lf 8264961095818015064110) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608430249) (lf 1130517868833275972) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195235) (lf 9003074065242245660740) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1646761) (lf 1134993975838007326) (lf 1646761) (lf 1646761)) (node (lf 12282388627) (lf 7895981169550786134046) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 1008906378532208694) (lf 132505178579145) (lf 132505178579145)) (node (lf 7986913395) (lf 8707745986390446866446) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147925139) (lf 900819985864613942) (lf 12147925139) (lf 12147925139)) (node (lf 4362543159) (lf 1008901985317683246) (lf 4362543159) (lf 4362543159)) (node (lf 1827027) (lf 9298167931624653324364) (lf 1827027) (lf 1827027)) (node (lf 210014640521278) (lf 140750642249760) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 104464276177038) (lf 138549404860500) (lf 104464276177038) (lf 104464276177038)) (node (lf 12953575607) (lf 9297969755648862617644) (lf 12953575607) (lf 12953575607)) (node (lf 7852597349) (lf 1130538756467507222) (lf 7852597349) (lf 7852597349)) (node (lf 3375413) (lf 8707755006783841157158) (lf 3375413) (lf 3375413))) (node (node (lf 15637881001) (lf 810731501447970840) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 7896125293534955274286) (lf 7047094345) (lf 7047094345)) (node (lf 68727060930667) (lf 1071971067906097179) (lf 68727060930667) (lf 68727060930667)) (node (lf 3506545) (lf 1153052359779008582) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p30977 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x458e8b187aea33f111c1e6519d8b760e9c15d82df22fe3aa48cdc76b095e1e4c3d883dc85cb1b4c79c42e385c60b941a25199a17e3d5a8cbc8090fbe156a8cac19f03d1464e2ca85eca3230a9c351511b8b72446a8c7c6d31eb546362fb8624a3170b740f450d1895612bc754815921a1462633185bd0c89454e8a98620a30f1a0c378869ca30b16541e75183841e0d128c0c4ab0d7945c62ad866922e145fe0cb85bb03a145f62e190dca2f70e44768516ba2d60f728bcc23d22ef3d5c3348f5ca2eb08ec0e746c3874e065c2dd81d107ba0aec25586c2a2e71ebc8b181cea2e317d47ab516f874e16dc25683dca2db0aec7ad916b89561b028b4d09f0f51459e3c987b0a2cb0a9c08451638fa61da28b0c14502ba3a5c25780e10235457e2e286c722bb15bc325515ba1e21f8a8acc2df1eb5455e11e81cea2ab188c8a9c56f0d3943ee1d2858b09420f12261c3af080643ea260c4c109fe130a858c0692161453e25183c4a09b0eb482651458592453a08dc3a707ba046c8a287ac85e316dc25a83dc85df0bbc19c82f0a2a3164c2f6514f832e451a8a6c1970476073c05f914b8eca45264008736a28f16bc02881d0a28b1fd43a242b980c60f9215ac2b906660ad28a1c53d0a994276034909ca28304a42a084be8d4f102c2ca85e682870d341a4834b16fd04fe0a1801b027d1a860ce803f037d18ae35385610d41189e315855f0c4d44fe38285508edf1ff43b7513d82d60394829513b8e1e154a89cc5a3038d44de19891358a7e0612899c51d0e1d44c628f911ea25f0e14174500181ca04f27d5c55d0abe190a3ddc7b5101e1eea7d2cfab20021b647d241af832a00ac11181ae9f571b6c36a8faaa25b039408446c58dbe1c42360c6c10ad21b12076c0ed0a1507ae0cf85cd03d544ae28f854c8aab0cec11745538aaa13dc2a9479b904a1e46197879b0f2144a6167881f0f1320143c451278aba190a892c3ad0b460f42891c6bf0d7a0b9c25e512185be12f288fc53f0a9944760d082090049446e16081d0a2330e041cc5117803a15e288ac5bb07b70e9c1ed51138daa1b6c7de51118b8e1902887c3a700aa0f72886c2790689442e0cf85c90af144260f985c900b6079a3bbc8010eed441e2ec81cf220b19243f15103900e1dca880d0f10f7d43fe6ea828b1acd43f63488d66a1f700ec1e746878af21b84343850aa1f316f42f4480386020c2463047298e52200a87bc34d0dd143d628986e6a1e70e941e150f1900e1e9a877cc9b1572062451a50e9832a06ba820c3510dd10a6e33285990de2188c310870f0e1a0d5c28d90e90a9a08a4281864720fe410483a869f05360d12876c3a50b020fec1e150eb8e661d6a874c70f06ae191c83f904120ea081c34f82a50459439e20b8511086541461c390508def05841ba811102ed13be0b08379017a05e221dc3530c161bb221ac43509de10ea290c5210ded0e8e0ce80390b420a940fc81c487430e8c19883a0a1cb01141e5471f801a1c7c38e43e980ce0fa2871c5470e02438681a87d487d30ebc25c85cb07d1437e2ca83c8a1bb067c16d81f503d1436e2c181aea1b3164c2f450d78b961a0c16f86c2a1ab0a041a250d384f20baa868c0e50281433e20090c4a19b081c11647f1900e1fc26a7cd4f0a15432e2d18047079943263e987a28eb320243ac50c78d061b0a202c405218b170485e50c381ce0d12860c0e50ebf010c15681088e4f1c9c3af43e3875e0f8a85ec3af07c942c61d790bc8e8f42c43a350498c5a095a3a6c72b0e991ef682487bca17f17dc32050bd8b9e0f9285dc19f03d542e6075813aa16f039409d50b588fa1532859c51f1cb942c640d87d4a15f081c12b50ad875e0fa2855d0990a8d42a61ac839ea14f1e84399c8010e6542961ad839e8e7b1fd439e47ed90021fb2851c6830d39428636f86f6a13f20243cf509d8b9e07a284dc7ed10021e82395c72b0f791db6407876ca13320343eb47c98e521f2284bc523212b0d640b750938f461f4c3ae502d8a4640b2847c525211d42463cf88090fc9423e1b3816ea11b0dc41bd8be2a1171a4c1a886eaa1130d641cc50878e521e241675085840e094a841c5bf0bcd42062ae86be8be3138c66b45ef8bde15742f8507f8ad215bc320507d8aba157c320507b8a6e410a40cc5c50d7d1fe640c881b0ff11fee39587faa0f31bfc83bd03510151bee29b862f0df541d61ab8398a0e70c741cc5071863240c212dc2f3067e096a837c1a103460d12836c3050a6e0dc43179069a0d20e4a835c207046541a68178700a0cf41741c95065836a0d7411640ed81da060a3c0c80f0f01418e1d883b30a1541861398294a0bf09e4103835d068941764068796a0b70c2418289f8a0b3267c548905786be4156081816ca0a705bc0b5835f021141460938182a09f164c2f3504d8b3e0f3a3ccc7570c93201c3b046478c8e159c324472d8e5a1e62825c6310d621bf23eec62f0a6e1ac437d471b8e361f742ad50498ffa20823b8c7fd0ee1411e31890458a761c02821c62f0e0141061c0870ea07f0394012480d901e203281ec7952077206c3a350398a720584317837d0e0205e481bc8230e9f1f643a7503590362062819c31720630d541cc502f9032206c3ca502d816239761b1816e9cb7396c3288e5ca05711b42958546a0530584297836f02ed) (ReplayFast.packedGroup 6 0x65c8ab47eb85b642723efc5af0e391eb62c085a90caa17623d3c5cd23151e8e003864d0cb619548cc8f5487cb173435e41d38cb61762003cf5303a617041d7800707d60f9239dc15d0e751d9e1d7806709720f9a3a2c5c10e6f0ebc1f2c05d07c9074e0e9800f003e3d2c00383eb1ea60fbc8c28f44855720243f541d39e96001c1f58f5305560fbc39b8f451e6607fc01d9193032e01542dd80830b7a16fc0a2815b02ba3d5c7ad8ea91d2e12b407082c9023a1d143fa8767047a074a3cfc8010fe51e2e1108587085e46823bdc76104d10aae7a58f391ea60aac00383eb1ea60fbc7a285950bce1cdc79985bb00aa3ce476883910c9a45e43bcc19722051cee01b80828e6f001c7a983ef234a3d12005c81b0f160cba003c00b00ba002c7a5805b1e66015c737823b0b7601647548ed10296001a38ec19722e90f0e25783c28d8716cc22c83da87870e9c1e1467f870605fa1e1c5bb07860b9615f917e85bf1a0c35f400b9ea6002c0bec3af0b8210241f2411b833e427207cc157010503d602a91a280173d2c7a9817d03fe002c07c8ea922fa3ccc08d840f1e8a16ec02a8145074e01dc76881511d2e039407a83dd0f5220243cf82df1c7a00b487d91651eb10b7e02a80d51cde08ec17283250cfe04ea08dc0f91d5205148be8f3303fe020c01a8037002616ec02a83a702360f743d787d30ed20b6415d8323064a0d540b442d980aa45fa08dc4ab02820b7c3578f5a81f3052c76840f5895612b48ac814080173d4c7a5817d0016103c7a281ff00fa03e407a917d1e6616ec02a8e3d005a0e9c08d8323064a0d540b482a721a23d641ee916921f5046e02a82df05ca3d6c11e916f1eae1ea4404879f21f63d647ae85930cd243e207acf531e9605f4005840f1e8a03e471e802d00ee01f40ff83a71d52014c257811b0b760f743d487ad10121fd43cf873b0e8a43ec7ac80f51d2e0a9c19182bb023a037c08440f5805a038425180f482373d2c75484af1ea607fc799819f0b8607a416e84c1137d03e67a5817d001601f42078f4503fe03547688e6f009e0b6479985bb0476001c754811b05ca0c8c192828701f23a5c07290b70cff05042f9c5410b6f0e0c0c240f9809e0e9c01884a321f63d642db83dd0f52202439d80f88b6f12ac2568f5b0b7e431a172c5bb032e0aec16f81d31eb61dac8b3916e823716ec0cb8e6f009e0e9c3d1879d0fa6201c3b487a703a60f748b7916c800f013c1d384af02ea0f7408d87ab000e200439b80be85b339bc7688f4b033e170c86e81e91d520b7416c84af02ea13040bf89a6801707fc0058ea902b617ca005c1ff00163ccc2dd805505ca38f42db85f3810600ec01b8f451d2e128c51745b7874e05740398e97095e038401483dd0f52202439d80f5094a128c7ac8f450b260f3e1d683ce85cb00d406a80831da239bc0ba9160801717bc1d3819f0b8643740f485ed22a23aa415d82dd0af616447ac80531eb63d5433f85b7096a0bc43d487ad10121fd43ef8745023a002c8b88f5c82fb3ce4172817c8787458c1ee42e582aa3b42135c387226905f679c8f4b04d615ec0be82e5081e3d142c383c31ea9177e06091490f550f0e3698f5d1eb619bc2ef42e5a35a3ce20bec07f23363aa40fb8f33235605f2135cf391e961dec1358ea907863d2c8d6840f1e8a38f41d3807d05c9177e2df85e885cb20bc41686d90da63d747ac8f5b0b261a0c2df82e50bd215e43d1864d0cde17cc3e98f550fde0884217860e878738f479c83a703ee3ccc02a817d0bbe103c2f18f450db21b4c7ac8f5d1eb61a0c17287a30f3a1f4c40387690f4e1b0a172c02d078610bc8c38f5482fb05f471e42e386b205a20becf3900f60b8c7378ed10722286c1728339066205f41bf8a0b216e0bec15789f885cb3ce476883912112286a171c5bb00aa065c1d3823b010e073c8a687630ed605cc40487930e3a1ec41ee84ab200204f474b80df00520032135cf391e960e9c029826b23010aae2df918e84d73d2c8cd877b1c7a3ce40cf85c303d2079c1358f4b074e46947a282bb00a612bc39f8e97006e38f4016807d01ba0e9c15d8053095e1cfc74b8da7048e093c7ab85b305ca0f7417187a90f5a20243fa879f0e8a43ec08e8f5901be0aac084426ba34a3d1401685c3033e079c11b83a70bde17b432685911eaa10bc1e187a30fa61de4110917b04d5466e0298f39074e07dc8c0cf33032e16ec15f919b03a11dee7a58f390ef63ccc0cb80550b76469c75491811da21b4c36c8f5b1eba3d642df85930bd219343348f57072208f4881c1cf04da1d868818760a35b1b4c7ad86d90b7e45447ac51819e6616ec02a81971e7246ac2ef86d30db23d6c7ac8683230245fc0e782bb047a20647ab51818d0616ec02a83a70ed61e4c3d89180a3573ce48d586d30db23d6c7ac85bf0d061afc09686bca3573ce476883911e66286c06a8e6f047627941c0839923530cd412851a79e6616ec02a8f39074e0afc8cd917ea2ef12bc1ee477b833e07dc2e181e90ef63aa4173918e8ef7170c0fb819f03ce08dc0298ed1095e1b647ac85930bd20e441d3864d04da1dec3c987b107ba16cc8bb51a58b8607dc8c9c40f23251cfe01884a301c20f1408e879d100e1cfa8cfc3ad0082467a8d1d16f22c6446e0cb911aa34317d43075181a3020f72172c2e51eb5)) (q (ReplayFast.packedGroup 6 0x403a8cecf870ed646728e7c6552371468e1f584030812101c7f0900f2346401a8a3c5bd228d47360fb8f86a36707e40fe91b2a397163c8749093078910161fc83fd07de401c202900ea393170c2cb91c7a32a079c0e2824d038547160a58f22a387168c0e251c186ae0e648dfc33b046546f62d181c2a37700e40df51b9a2ae40728dbc3ff07e6403c8dac7451ff546ce8ce900ea36301740be4405880a3fea8d7c6db201d46b617a82ef057e2c6a8d5c35f234f148c0b651a38b5e0354730865f21ad467e8038fe122ee3a3a8cec6db1f6d453e019914f036145de2d79176a3371b5481044518e421e1c167444d889a13ec22851678b76015411e84530ff90f0601883c08feb187433b47c38b5a0fd41ed87ab21e21f0c3f191668fd703943f59000849f093c3fa50d7a1ae3d627aec0531eb93a9e18983988bf712bc7534229845217ec8c3519986fe0e6a86dc02d085211dc3e087bf213e43c486d5193809e1b0c11f85dea31f083c2bc47558d5e291a39cc7550e71462e2b38620a30f022c108518587060e7a853c587010e00b41108095214e43ca8c0c391101145fe2de85910cc617a2876c42721d90f0625183c0a2fb16442f446f38a3a1bca8bdc33502dd45e62e390ac901f013440751778b02197c2ec87e30c921f7a8bac14d058612c45094f59805a3d628b9c1d122c60f728b3c4770bb2108c8b351719466440c4cf516f9326440c4e04801847620028b6c5bf0bd9078e0bf83870712078a8b5c35902d945a601890faa2cf15ec1e6515584f603ba8a5c4f702d9451e33485e6a273067c2e49195004a09fc0775125999a440c55851238a36112c88ac5010a9944263e187a0a20714fc0c043e380ba0f8a880c05d0fb1439e20e808ea1cb3694285425b870a096a871c33f05e5437e21490f2a1b743cc2ab83da8e7b1cf400350d7a1224272865d09d0b0200c43f2909f07893d7e7af8f32a17316b41ed47df809a1f7a84ec5810bb140a62d6865f07b63d7e88084788187013411d81cf2296030a7add16305b13d6621490ec8ffb1ff47994f578cbe19747af4f55900e17ba7a9c3812111206e04b8024901f3d142dd823b0ff91fa683f87e8901308ec3bc48078e160e82402c51f02d52006060914b039d1ff63d8914d039d1fd62e481e68e7b0fe41f98f42801b1cf400647e18b9e0f9a3ecc5c107cd1cfe0a3873e8fa7173489147d18b5e438a0e9c57d03a51f3e2d98f54878701541e147cd808e449214dc5f70535091e1d682468f1719443c542f1874e0bc2172c05505c91f2e0ca90da8f8b1194873417982c205e20d6c195035906ce0ca81b2835706540d541b1832a06c21dfc3a5077d0f061d283c0878f0e941e3417b82c205ea0bbc16102ed072e0cb81ca87bb0e9c1ee41cf832e073a0e6c19703990f661d383d887bf0e9c1ef47b987fa42723c6c7d90f191e4e3ec87b88e4b1e4c39247238fa61c8a3d7c7d30f5d1cd63e987348f6f1ff43db4783900a1e0a3bec80f0ef91c8640787208f6b203c3da478f90361e3a3c2c81b0f091d563fa87548f8720043e144979012125a13bc80904ed1cc640487308e33201c38c455b8fc2156a27ac7cf09e91e3e3e584f48f1b1f4427a477d8f9a13d224bc7c5092d0cbe3c7832e8e431e3419742778efa09da006c72100191c6638c800c8e471c8c00647258e4a00327a5c6f10b3245527a2c5bb00aa11541ed46c3809e1b0a15cc3af05713ce60ce9138835f16240d74f3380aa4452290c6df0a4113be29c84ee9da30eb48724ea9870241d2737c3ad21bd1a2637086888423068410841e7833e079a0f2c19f03c910861d884209c7b063481441c7833a071a0e2c19d038907060ce81c0838706740e141e3833e078a1e5c3ad07950f461d683d08deb1b7c37a46f38dbe1bca1f3c3af07cd0a160d18284837f06740df46f98dbe1be21e6c3ad07990f261d683c88ecf172c3b34da780ca45f2125c3ad2195091e22183cc846b0cfc19d82ea800f3aa40038f4b22060154799819f009e39bc11a80591b4e38f48848f3905b6078c066824b048e42e41a2832306aa0c9271ec0071e96440c02a8f3303e638f2754c23502b638f274bc11f00491fae06280248ed707cc3f54007846a001c36d86cf0daa3ce47ad8f590972435a11ac76b1c7908c6118833504691dae3b587a71ea51e8e20190bc8ed73aa479980512206001c2d781971d2e0fac2018f450b023b4487191471eae1dac2e387930f453b467548f3300a2440c15d82c91eb6172c768516580ba42b28b0c5cb21793a5e028910300ba42f400385cb1d2d4276018909ca2b301748abc5c72179442636d8006a0bf166c8cf424d870a417a124c77704d907a60f9805b033e44242e48249049a07a28a7c2870211440e7a5800707ee1b6c36786d51e723d6c7ac87a70d063ccc8ce91028f4f016c0f987a6a29b1e4c3b55107806e0164882c0e5004a02a4291841d089d07a60f482d50689440e00388191eae065c2d683a7047a073c3b587930f6245aa3f4c5c50d791e8e3f487a2a1c7065c11e8655220d437688285d8a1a314b487150c7a2b617623d1c7a30bb11e9e0cf87a6a13b0e942c0914e9ebb0e9c8bb43c5874a0f120e8c19703a13d560cb86c3048645ca7a9ce97000d3b4600386d505be3d623f5c19f0fd53a5e3678f5a9c7b001c36d8f388fe7) (ReplayFast.packedGroup 6 0x17aa8b9c4ab057645ca8cdc72b09e9093e030824ea2e3002c3bf8294a2df15bc351514f807e070a892c23b04c91a9e33586a69fc3010c7f051078b1e453a342c6850509437e2d18047238d433e03282db2329431e02185a1055a0712826ca4b08ca2972814c583035540861bf9070a03b08441a246538ade157c35144438b46011c1e740418082110a2acc5a90ca6114c2ac500f8b2a102c1235007808a4132123c041048d3fee2c681aa8fe716d43f94fe183f6165c7dbc2a303893e1e03490ce9ebf0a347af406780ce43127b1c58f21e53d7e2c681b09e8b163c86f4f2384f20bb2730c5970bd938662e185ec8e33173c0f3444388860f2a2c5c65f07ea17622acd0c707b5101687990910bb106ae015821d21d1053602882bf03a1038670c80e11ec600e40a6805d0356156480784051f0e046c2c585cf03ce093438c458b8ab2403c0d580e11ec600e42c581c4880b053473084070806156480784052346467a760c4f7097d39860d5814d00ba03847b180391cc20714747c55d217939860a6805d0ab2403c8e781ab01c23d8c01c8405167242f42e785c71f0e407433b823d01b62bdc3df855d03851efe1ae906a8ab346c40a64405829a01741f591d101c23d8c01c83eb07fa3f842d183ce8247048c07741ab81c246cc7b1414d829a10140d58ffb01c23d8c01c8e1903fa165c0e2835d0ed63e1c2dd80550ab20fbc1f98fe1200e092c06c80db090e12147478e6120d617ac11d80870b7a407422c80c11816452426787ab07bd15660708f63080a07f401c8597038a0d740d587bf1d1e015c06a80831e4608cc19d90710ab23edc1c88b1e8ab310141ae80e10ab23d8a3dfce1901c23d8c3b58f87080a07f401c8597038a0d740d5823b0f7e401c06d906b15ed3a7e02c815b01051efe70c80e11ec61dac7c381fd0b2e06ac7fd84551e4615147af864d0cae17ac2de901c8ed707f401c805b239110160708f63236610122abc381206510160708f630072070c2cb85a12336403a0d5c0e11ec600e41f5807f00fa06ac202900701b2036c2088e8f1cc2403c04385570e33070c2c5c5a12335155e7f08e61005a03847b180390426155c0e285a1204243ec8b887a08aaf03847b1835d04660cec2ab8559854605a22abcf231f6e0e640aa8391136910167fd81ab1fc201f403f806f07d603847b180391c32118420991c90b2e3e1c0e281c306ba10147db880f1d1e03547918e61089a055421489b8880b06ac7f083eb01c23d8c1d182a320423a7c2c5803123ae1e748788f451d1e03540b441ab881e053680780e11ec61b5481086db07463eda070c1a5029a038406c80d5200e3984118802b043a06ac7fd83f3080a103c80785830cbe1f2c2d684798eb21f942ec440581c20364803814d01aa06941188e61043a06ac7fd83f31e4600ec1d6855911763b04571807b080a054474f9107079506ae02b840322ae4314803901d0cae403c33b83ff173903860a68e8f01c23b0402c8479200e036c2068e611e4600ac10e81ab1ff6155c80791cf0f961d5c3ad86490eee1f7c1378f8707221c622abc40d218906ae7478479200e036c7308087043a00ac0d28231029a10340708ec100b200ec027876b201e39bc21180950e5e1cd4324875d21d206ac2ab91d50e3a4734041476b8f9616b41fb875715c643c403d83dd09ae273a23cc0e11d823a3c0a684790a8a3c8a23cc05908f201340278f871ff61d4e2e787a288f301643a9847908aa115c8dc8ffa88f31d4c02c8479201e43147fd83f3101e4734598447987fe197c81484791ff61efc32487df23391c663b58fb681c33a3c0a6804b01c2401c79185450ea61c64807916f224a0fcc8da51258a8a05d40859124a2df11548da4719829a3a3c02580e1200e3c8c2a2875302ea042c1ff87191ff60174892845723711d4e1f58403081e3fec807871988aa40a22acc10b1ff6130425783f31731101680391b7139d03860858e8f029a069406d840d1cc208c4791821d029605d40498e9f01c201ec0ae8fb70722298c33f8ae081c326544e78181220615044ec84cf13ad024e043821d0056012c0ca80e101261cbc39a87190eba1564874414d9fc21d4c0358405029a1d4c03d807d22dd05363a9815d029945be7f08e9f09462cca27fc4ff0a991d4e3a98ec123b2401c8e2916ea3b31d4c7608fe1034a036c73082311e4608740a589af00fe01b420289ce829b3f84019858f029a401c06c80db1d1e3984043821d21d246be3ad91718e66024a0a6c7531d823edc0a68fe107f245bc03e807b1e460e442a28b1f166e3d548d7516f9fc20fe43a98ec123b203547478f2302ea15148b7807f22e147662308fe1034a3984118844d043a10a44e847539fc247648ed8e6101aa036c7478f23200e0fe42a291df1f6e47843a991dca3c700cc2c791d705161e9439381b0a3c300cc2c7909f0eb2475c0d88e9f050e475489651df82b63f8480383f900b2477c7c3876b1b4e07cc2098082a3bf45dc407900f1ff610240ff8082a3bb0e440aa8192a3b70164019858f043a43a43ad875d0e66432420290f30852401c06c8093010e3a3a8ecc1a5006e00d403a80731d3e3984118821d135e054479151d789460f128eac15702b63edc1458e9ea3a700cc2c191cb078a1e7484f86490fca073c12f85d8a3970ff48e551d1a18a))) (q (q (ReplayFast.packedGroup 6 0x1bb2905c6b124154aee55a8359154d482e543920b0c621bf295cc1d504a50a4e13983770d260bec35882930dba0b340d285d30392080295bc27305f60a4a94ac50d0a3205bc0548aaea5271a4c8205059956a2a9c5e38a7925260d3c548852520b229a418b8ab307421c2494a52b58e0e0e8294ac4dd156d4a4e94a9292a56716842ce86f8a53f0c641d05295956a2a9c84bc0a9212d40563239014a5272ad45579295103a4a7c55b8aa70e120d6c9498a9d06ee1ac41cf8381150e1bf431c8ab0a55714b48f65295978e29e49598ab5154e1ed494a87090e0e2adc55c85110c1211cc9555295956a2a9c1ad92950a4a1bd294ac525156a2a9c1ad9294a567024484752958d161e0455a8aa707420bd40b680f1054e2a4414a827325291bbe30585190ddd4ac61b390a0a55f146421d4ab5956a4a2a956c32d042a0a4a955c437082e2ac2954c417086d2ad628f8bc714f24aa42a6853d156a132c55952a9891e098c55c52a78a7a15428c6c59923194a963828552a547138c55952a18d260a5294fc4db15654a5e0ee912e978f2f1c94b46138c2e184c2bc529d86e24a6e2999258a5330dc437f5297a43e4a2e9458ab29d4f0dfc7535295953a4a4e1bf839ea5231a4c931528f86a21a5c375528d86220e62945c4db156d4a2681a91db8a5a47ba5e3cbc723b6487c943d25519314a161b180a702d203ec080806b00f6447492752838996325a940c37d24b149fe20b8c92a4f3121428d854c8147028c93c527da06a410e29c837d208549ee3188700a4f30264012527784f20aca93ac501089d497e354925e883b1074939c44f24af112c929c59b079d48563c68814a3b7476c5e39215243e0d8c0c69253014e28cc0b7908f02d2143467180f10206040407d8cd5187a1a5c1c89256a4e31aa408582eea4af0d3437588110f06492414b827104e60694637822d0676447409582e903b62cda8edd21505ea495c8ed818d243e029c519836302de423c0b48cd50a1a338c0788103187a49be1398697249149b6405903524d714ec8f750558a3e4152934c505089d47968f28430a4cf105c21851db978e485450d91db248a490c9198c9ca4cb1fe4330524386ba490a04ec51f216605b401e809d01f600928edcbc7242a286c92b82f506c640b46488c950a2a476c053852502d232740788103185e498e1399248a4c30724166524986a249228f3c6b10dfe479c36e521f86c6487a92bc36324ad497e09684bea4af48545e3921f24ad497606d8232a4b71c1491552598d5e1bfa92bd257143606345195257a4ae31bc18a8b36a4af063492ac4db1929494e48a818d128d493e053924ea4a3202c845524f82d208cc116810124954936116924b8b3a0712924c2950f062044375524782060aca918c1b50561484e1ab8b86978f4914909923106ae2f1c053815d02d14916053908e978f2f1c91fcce309b633625e3d2450a760df41ab839906fe3aa45e3923f101640d438091ef0c7231a291fd233247e33549118c3ca47f48fc87a524586ae490e0819241814e05a291fc5fd014e47028fcc48f23f148f635786b118d948ee34a8cd8a473105c22e5237a22a113a8eec06100492f1e5fd8bc717e62f548ee9222a46b18c43178bf0a4671a443498c38a46348549099228a45f015c069522d8e1648ae2478552a45328cc913c4db145d48868f78691103a203487a52158312062c9109214a44b02ac11952238a2e422a910d2132431487e28f91daa43b1ac4167521b8d221b9a90cc4e319a9485e153862aa42b483c28f8c98a427029c8e2521184760b2a907c36323b5483629f9050a4170dec1be8a86a4130d6c5c35079871241e2903c37d0dfe481681b8178a4071ef422d52018a6e47fe20b91f6a3f3147c8fc51fd8c721c028fdc81d101a422a8fcc21b06ae476a8fbc7010f7a11728e8c5170d221baa10dc51f0916086c1aa816d020647428f9d0770dd5479e394881ea3bb41dc8f7516f8f26208a680c53d0a9d323e3c688228437086c384835b090a147437a90a118f716648b78624970f0e041cf421ba3ce12145c38c8f18f633ac6238d010a6e086a688c0f109e3147c8b5421b86ee0d3c13982fb0d2647bc40e8781101a0a4c37586e909e2086c3904c8f970e479c68891dd191e317c139834f0a6e147c1ac816d01e247cc3bf82fb052a1a5468e51f58d6e1bfa8f9d03523dd47765c38d110c16146420b84610a3e0d648ee816ea3e314dc8f7c37723db1ac437f4d11970e122c2308ccf189e34441a785190c16341c1db86970dde204c3db84350122471283cc0cd22692f0e18e83a0970f479c2428ba7170e2eb45e18b7d0a3214dc1bb86b120f2422a8f5c5c303c9479e1bf91e7211147a62e58736a3cf122c24291e10a961c24230831306220e5c8ed89c309d633146678b9d19ca05bc28c860b082e477604891dd087547963c98814a3c30dfc85451df8842142a8eec8130f6e10da8edc0a702dd4766116820b841618828e8d1d1146a475626f8a52a3a313ac2f8503186fe0c2c81851cf808606fa8e6c10b0d520bb28e4c1d504a1471628f9094a373147c0b751b786fe0c4c1ce41ab8b1e06aa800c157200146d62cb91b38072070a8d1d101081204b404151018812440281fc05f207d467e2dd81ce8f8f1e3c254c7c709510a16073828480c7018c8ab519d8cd6) (ReplayFast.packedGroup 6 0x10543c68815251d49fe64e8c2f192a1a5c1a786ef24fe205290ac4851922324c37784172429127664e8c2f192a1a5c5c4834f02c2450c230848f090a324c64d8c910dd614e420b8607102620543c687b7093a10c293fcc9502c214d424a927f0f194b1e28b8c94a58b2454488851f211e48d404b80a101f601ac012443ba42a10ea939d2150dd93f9e0ea8ec9846a094a4a4c51f01523f9c402431f893a1e3a149c29309962f1c4cf8161022e0c7c1b7853b1d920a4c34a83490a3e49cc37f881d104a1e0440691d112922e645cf914301b6423a4a4cec906920c14131825d255a1e6c3c88271258e147c8a1853d2586123c8479235129a25246388bf9012e028407d812d252e0092939cbc7063e1aa435892c524e601ec59a52c799ba496c66f52738a3e450c939848f04c631c2962cb81173249ce09684c121620bba149c51f05261214054854d100a14047f3c10124e50a4e5e3829324b6335c1318b9685272f1c4cf811706de14ec76483490a3e4b0c29e8cd919822e5c7f3815905253b2695f8c39257e147c2658c3b2286123c76452c38a9a153c960c48f0e1d0c7e18f92bf8a3e415a91dc10324690c7e91d831ea4b302a484752478d5e125420b8515191e1bfa91dc51d02ba48d61b3816c9d932dcc1318c3e963f49f43d9431f863e0c547648117163d3b2618f8315178e050c7648b3b0a3e267c1b78b39091e450c59a853b0d5e1bfc40e880d23a22cca8e9c0a907993f9e92c8cd29d932f1c18f83151d910c7e08b831e9f23121489d4f69815205aa764c26315c50c7e03d831e99931a4c377880b1022002c3c192ac852741dc37741e98a3a332208bcbc7133e07a4149811700f648b459c41e58c5a07241c08252822f0d6408b8b9b00f63a9c59b852f03ca2c62670c103248e05a415780a10b42070a0f2cb3b1666425c910860b165d0566349923a822f01ec08b8ce109b6335a08bc70707420c641ad8b871d4e1494847816d0dea48d435081590c2a417c35185690d0645440f28b37022e136c63541178d623da4764901b1fce3e4408b85af09b6474a955c49b01dd41ce1c09072a047189c811523586b6428282ac35b0e120e7a80fc51f0a9d114629d837d0d6e1142149c1e9133e2f1c80f923525562e7c95f8b650c62411440e881f0f021e243948ae3063a4af45c0829316e60d5482a429386a20a4a95fcae3063a3d4a95ec3591d4d4aae3848bc315c548d61ac923517862e1c12f8af6a46b0d6480f92350e12207440692ab0c0e0d4c8e886ed0dd21464345869316660c741cc8339212e491c62152aba542446418e8b3aa46b48d4189853b208647bc634523586b2446491a904586fa411280fc359203d4a8e38683a0a03f407c5cdcb9b09b62e5a661ccc109b6330a950c25f17f5482e61c84db187941263869022a03f407c12f8bf6a08f0de4823501fa2320c747d9cb3309b62cda5fbcbf709b62fca75ec10302d12ad62ce81c284370e0483841e9933e2f1c10d904903160d6490c851f238a07a42fe9097156a2e4c3028b9f19931c248504ab58a3e0d643038609156a1c2466342db8a321bb20f4d097178e086c326899f2092062c90c83590a3e47140b6901f0e12189c01e81550296138c0f492350c8e3ecc75e805901060c4485b41e98e120d6428f816d0a760df432683810732332438088230e9e05ec059920b20fe41f48a381e904a2083c32085c501c21b2c367900d054e1a7a0f4c2db1af207a2905cebd05b60962664c62f1991407e3268b87246a191c80f86270dea1664312856f20b346441d0479b8d6209cc3cd86fea093412491442db85b6019485b5049939e412482c8a36a093425c51585190a76412282cc35b0e122e1c12f89e488a30464162c703206e05ea10dcbc7133e11441ac851f02da03c410d89cf146a1c2c5c38a2d13ca14e405e837d0c72081482c881d1042208c3c087710e9e09140bd8807073e26dc17a837f062e496c50589f9146e0b141a792a0a0b31c2c5168b8723fa279210dcbc7133e114482c87090aa6123c10d5059a38a025c84b922d173a331467286270c1614646728353129225348e283590a3e05b401e837d0a761bb4405903523de1bfc63886a906fe4164185827901fe0bb41758065004941666728cd70d2230fc31583071f6a0c4459c4ce38d623b22228d05919c228cc5cd8359212e330c29d845119c60d4c30585190dda202c81a91ef18de0dfc1cc8311166d11461ac837d02c21c1c29286f5170e0e841cf816d17ee0bd4153837f040a30f4637834f0d6204441398450a0b30584297818b139e28d41ac837d212e28ac2889049146e1c1c29286f5170e0e841cf816d13ca0a9c1bf820513f2282c1a792ab04e61e6a824c60b06a60d64376880b206a47bc505837f07320c444db4ab78166412255ac5fd0c0e182485080a9198d07062ce81c0952341dc8e8499f95222ae455a8aa72546267c95e8ab7241614b482c880b206a47bc54e906186fe422282ccbc714f2416455d835320c14af64cf880724170c745345061a3a22aca548cbc714f2416455d8ab5154e482c8308a91062e29a295dc81f102247bc27686eca0c30bd430383530d261ba4408878314d20c74188899f153a41840798ab2a52b03c40b4520ba0b22aec5e38a790c0e0d4c55a8aa725760e641c0837f153a482c40e880d252a)) (q (ReplayFast.packedGroup 6 0x168415953b7870e0baa15ac35f020e0ad401f8168a67709e499d53b581e24852197c74f065d4d3e158859d269d4ece1a991d0a763208c38153af8402016c85d53ad90461d3c29a439d873a0ac2120c373206a1e14120800aa757109c7b141398a8204e40c353a98b961afa9c5d38b05d94e9e29b8ca8a74b0a9c90a50a18e2a428294bc525242a0a9c37c51f78a6e47da095c12b252d4d5e9ab8b28a74708ac0b8504b8aaa0e6a14cc3732095089e1ae8299044d0e7619c839ca6bf1aa4085935ea7431c1c30d9234a70b16fc9c286bea73f18bc654535d86fa14ec9ae9044a73b18bc794539b89fa4cd29ccc6af190d4e5e13c82e8a72b4bec6324227844e0d129c9c35d020e02b40b45391901640d48fa538f8d3a0ac22eec5dd0af14e3619f822ca717173403081e6a71316fc35f538786f64a6a9c2c5610bd14e0e31c8d0c853b0a741a2538180b205029bfc30114494df602d919483d7080402d81eaa6f714cc93d537982220b3a9bbc10b05e54dd629d86f6a6e70dac17e8392a6e31adc168536f869a1baa9b6c4f30dfd4dae31886471e51090612086fca6d314dc37f53678d5218b43815365836a08c29b1c61d0461148630c8520a3fb14dc8fe5361a67e20929afd32726bb40dc0bb51cda64e47340bb532583be421284dc37121352ade8228ab7260149d627b9274a137202c40b8e97a64a4cfa196c1251d2d090619682410599034640686ec819f034406747f5834a0aba23fc47f0fe9183e84d860ea6b703fc0838024a6b30c2417f8a14a6af0c244e05355894e432a8c7c33f066a463a9a9ca57023226a2067c0cf00494d4607e80248d1328546438113154909f613e8688a69f0ac4159804303854d363038ba4a31f41bc8c78344a6970dbc1b58aa4a6930eb41d78412837706ec1185347a5fa1bda8b2d16508254d1614c8344a6870a8c118534186123bba99fc72d07254cf61b78178a6770e1c1a2415f8216057a99cc60505b54cde10691c8a66b0d7c0b65333840e08ba998c63d0c7e15e28f3c37723cd4a169219284a1b70fb486d455987ea156296ac34d25a94ab61a792aca44314b491051cb8066472a2c5c5ad0b15435e1fd90d6a2ef0fec8bb527b86f649ea963c465258d481e29d9206a4630d749184f4580563d128ebc03123ad1c76026871c892f0eac24b4277833609da993c53b264d47d61bb91f49ec700cc7b1519f80aa467a800c05920011bbe1a986ee85e3014c1785113870644d231dc4590ca216cc11f85f50c751a16367911285a71674169429f853e1a12022c59f008946f602391bc83d30d6c0f452818a4a4a028dac1fd236939be2078e6e8fc301a43f04f39808e3ce2996c37d207640d4996532f8706267a996c53b264e05dc354810b097d4cae29d880b207640d40bc9329847e4112993c37d0dfd44be0ea912ea3eb14cc8fa53258a7640ec81a817705861bfa04ec363013907660ec863f21094c8e1ae80a7049a13f40b8400d810e00a400645358a6a044c0bb50a58e0e4292870d0e10dfd47261c291c8a643049c1c382e8a63f061408b531d867e0ccc0da822ea3bb094c12b808923b94c6e1a691d0a633148c0b742d3807e08ac0e342d185a60cac1684329865213d2342c0e70d094c5e3ac9106808b01141e85315881e1d12989c0330b1e0f12988c05901ca055c0a051538b32454a987c2870c55156602a8558a1bb43740e7530d8b020ff43e850938b1e424a3fec0550ff9424e01990928f9f01543e7530b8066163c8745117803e445a849d0f3212643a23fec5bb0ff94c2621193078b0243ca855d0ab0dd94c16220824aa60700fc98151898b224622981c59d0456070a980c53b02f14bfe88490f2a5fb40f41c9471980d21c6297dc53b24d640dc37b52f9a0521dee96f826881ef08f43bd87f2801b003407b52f58066163c97a81aa9003013440052e78b3600ec20692e6a5ef10442f752f5a12643ca23cd0290b0611e2979c38d064d001622984290009462633785e88f83100c03144778bee4622002c3ed005a11dc86d87c1000a1cc404a52f18b8617a293ec22d0c4d40ae815927d0fa943ae8758094a597010c96552ef83e217a2976c0550fa1464e043845923254bae2fb910aa5d30b7435f52e788820f32972c5670c512c161608b04a5c7021c04a50a7885e429a970c7ef219243ca96fc7590ee94b763d787f6a5b7170c0f34d4f847a353a96cc36f07254b5e23c87caa1bf173c03490dea5ab144c83386eca5a706840cf8250a5a30cdc0b752cfa11e00f490a52cd826204dc01252cb855a2522964c20d04ad4b1e28892a8a58b18543088578a4ff1a6434d8578a4770e1c2a08139030543be2b4855d0d453af61c3812702fd2f1e2a081290301267e2a0812903050a5e1c3813502fd0a4e10e8296822f267c93f8189052628bc2658116939f075412a4117933e045c149923b1d7a49fc0c48a310a7a2f1c4e7851f04c643bc958c48f0a994a3e0ea8326a5030d9c37a527f822e0a4c50d84e3192948ee0c5818d14353af664c818914650a4e08b899f05263af291ac5252561485629292349d7b4a1c0c6807b166d25262d081c684b3149491d425584b20cec12a449d86be3af220ac53525010a4e08b899f02c22f1c28f92bf05262e24617834f258a32749638c950d2e127464b8535092a485493f8c911292) (ReplayFast.packedGroup 6 0x99aa55c21f21d152a6026823b21b942ae2398605215543762d790dca76314ec1bd84ef0c721d3c9d854a78c624342a52c183022d528e17f93ec8b1b14fc1c18182836700bc2c681b281f3016401b80f89fe71c7497187330ec93f5e7eb8ff307f23f323b0c055047a1fcc3b082669faf0f4c1f98fd6a94302a4226510f8b76443aa4fc1fd26054b86217802d25c21e2a96ed2dd0c7552767d183ef1f35526e7ce83ef1f293f5e7eb83ef1fe55266146821f0359525e7f183ef1ff93e061468fd49ef33e041f78f78a92b18bc5265493976a182c67950e18a5a4382825c357209552460558230873b0d541ce4aef8c122bba7a8cf5107de3d229e7c7090de904561398114a7470c64951452186b61c1c290538b86924e2a9cdc06125b549ce1be817a844f089c27e93a282430c5409051fd86f647f2664c353199147769e791dca49f0d34939479b86ee1e6a8d6c363249d1fae08591ac80bf017c3f5473f874a1cfa855c51321550a86151939b05414cae1b6932aa91f13a44ca548d8562401c157548b831e20a2a2cc18d28b125de84d92ae81a30d3406844cf899e13644bb54898d7a0bba091c0fd0245521e2e78578a7470d7415193a287cf15741f350e1a1c2151aa42c52d2531520e19c8331056151ee0ce947aa903149437c547f86e24342a3ed35b02d951ee0d0822ea8f3167431441238936048aa3bc4e9145551d62c98597056151ce1b09296a8e351c452a84d31a2d51c626e84c714b551be26884db159151b61b0927f0df151ae2918448814b029401254698aca15cc314427b8b3a46ca091c27b02454b962ae92e4a6a300f49a854678b360f22a32c03726a2020aa31c4e909a24d1626d8a4e85430a849a2546189a2136c6564ee1847e08ec77045698ad2157434e538f833a068c9c7545f89d2517626d89a4a8b7136c567531981524c629c7c5770aca4e3aa2cc18b1079419e98d834d20cd515e40692aea8ab136c4de54538a5e0dbc3a3c5470e8e05e2a28c4e914c949562729254a89f144c288850f19e9513626d8abea89713e40774a6589b628824d8c25d1361298e532825d14c55126289834d26361bb44ea860b14752ade81a903b040e0e1455b54478aea158c35153dd83124f728c6d281231a48d2925c2330086492a350c25f15fd07068de81c10d421132a10d27b20ee4ce29ead0770dd94d4e139943085ab0d1416a82508d134d4c3444c5d8b421a7a629cc5328423172629c69318a54d4e9ea9352a88b2c7458882f71651510e056810102d150160ad8182a643080404085e6a4a3501492840af8a460404057412182424c828ffc5370c5e47fa8f3c69323cd51069369222a87f0c4c1d0543d82e2431c11653c786ee4f1a9f9c38527e5314e3488c52a857181ca15543b86920a52057c0af02d54ed69da8294a8732f3c17b8bde848340d49b68240a86f0d34376540586a24f9e81a940509e647ba341cfc11f7e0b7c34193e6a86b094c1a1850a8d0f172c343474b8e964dd2a17c31d25691d2e3a58789285d50ce1a89260a86308141a78720a85f1ac49bc542d8a32422aa15c6930dd150a697d8c28a6f309cc17c9378a2bb15a48ae5427869e49829d6c37d275a4a6a008c011004204229afd215259e0422897c38503aa0df429d912f26be0baa9ecc35923094d369a68cff17821824692534da7b218149a653d9a7b22efaa12c365068917762f085dca847167431054218d2a346aa0fc537158d50761c9941ba05e49aa9eec37d27b950661c29084a0d30dc483442838dc20a0c1a254178ada15cc3205415a07640d455b54138d2e145c0799248a8230d24a01528d86fe4a329e3c533278d50161399404a81f06740cf8200a7074e0c60e940d8c5e302a9c1c6312705045608a9128a81709fc17654098706501e1ab839ea80b1ac4120540386e24e2aa00c795206a4a6a930c6b106ee0bec13981610a764c9c903879b103e02cc101878924c209429ffc4af02ed4ff62e0857882730e1c09c53fb8d0643bc35f53f9870642929fbc1d504b54fd61c281d506224fd43a78823264e4114354862d1d914fd6188837d0a764c040bb80b30216472419f912ea7170c141c9532184fe44ba894c3770d6e44a48fa41279d7a049c9c59320a7e740ec81a91cd067e2ada9f8d07725354fbe2cb8230a7db0dac1c94ab786fa2ada9f5c6a9097d4fa6139881d103e1e043c48295028e0b3a9f3c55d0d3d4f968fd926aa7c7011c8e153998d624e629f0c38121494f7e1b8907a865f0cbc9ba53cd8a760df40bb530186fa4c029acd35927bd4dfe1af8ce0a4334f3401c82ae946728cc27592189467294426f8a32a6b34d649bf53dfa6b231929eec393207a4dd29edc35522314f663058cfc813f083404f90e6a7af0dc429b8393205e47ba9eac11502222b429e9c62d016609529e8c2c710154f3e0d0819f04a54816822837d0a7648129e6c2af2772070a9e5d2fb17094f262ce8622a78f1adc38151838dc6460a9e2c5910bd2159c31142c7a06a0b1c9e1c62d20890b1e1ba8161207640d498082c70166002c1018256826b04d4097802480cb4f040328250858f0ddc29d9327058e05da9e0c25704a24e962e49194a2134e949404475a21211d2689c4e31a254efe34190810d394ef624d850aa39b14ec1be91cca777202c8e851cda07640d48e653b9855e)))) (q (q (q (ReplayFast.packedGroup 6 0x5320a9c14d010207e40a941b983720fd41fd8ddc837337b41f88dde82a70fdca5a414d810207e40f781fd1b9e36f40a68def00aa16ec0a982bb0582383c0e585c51c161fcc3b487af0d8212ac1ef845308b253320a9cdcf0dc21b7c0dc81531032383c3668e0d03a3168434e41539b7a0d0c19e82531c1608f40a941b99b7a37bc2dd8055067a0d0417581cb0b8a382c6e78337067a0e646c783910371072e2c283ef1bc106e636f823d0ef219343878e10829b07f40f78dbd01020fac0fc814d037208f411d8e0b00c6352a0dccdbd1b9e35dc15f8341067a0ba41f583430372018c1298152837336f46e78d77057e0d0419e82e90686072a0a6c1fd03de36f40fc8dcf01020fac1a1833d06821d9c70782eb058205340dc81cb84a2054e6e78337067a054a0dcc14d03fa07bc6de81f91b9e02041f587671c1e0b041a0833d05d60d0c19b94c904a6054e1cc8d8f07222f4a0a6c1fd03de36f411e823b1c1653246a5408183fa02040a681b91bdd053604081fd02a619240fc8dcf03de36f40a68d7721e201542dd919f05b2443c3f9871d046e0aec6a184ab22be382a0dcc08103fa054c32481f91b9e07bc6de814d1aee1b840dc8d4b0476013438e81cb2236169c15d84b91c1d06e60fe81ef03f20204a5883af02a619246e78dbd0dc60d0c2848503067a13f40ce94c904a6382c06c85b5047a07340dc82c10d0e383a0dcce0b1bc216742d08e091c1a12843288677182905363718051029a0afc3f985a703965314705408182a619240fc81ef0dc60cf41a091110fca427c0dc82e9010216bc3ef81d10dc2140c2838d6f1a7a015c1618d7f05e235cc25e80550d8e1fcc2e28d7a85e31b8c284850309fa06741d785cb0d0e16142ce85a11ae235e46be83bf1aea101c15c42c38a06141c35482c101ea12fc0e68d73047a45e46bd41d180a205348a281cf0fe6374c6ec8237298d02060f78341067a07e40dc82e902a643c43708d6d010252fc6dc805305e20f741ed8dc509561b1c2e290c0810306e40f78d6d03f236d41a0833d05d2140c28381d10b96371425f84b1058645d40408c6c83a30ebc37186e1033a15e42d094c0837307bc0fc91110fca427c0e885a70b5e06e4a5f41d182a6192437083e91aae1f7c0e882bb1a8635442e584b989721b1a6a8d0f10c921fcc0e882bb039e08dc36086e309560f74a694d438576054c32487f321e207e46a88dd91a86374ca648dcb0d6e443a6a8c1530c921fcc878833709fa446c6a88e1f299237dc88784ab262205b26abc3e903de054c8788d571b720f741ed84ab25fe532c85b52ff9b72430697f8dc11a82114c06c8dbaa16f07bc0fc94ba9aaf07bc0fc8db522221f9484f90b7297106e60f783af00721b8c370819d0b0a15e46db85a10372370c8b48d5702ae44b285bc3af0dc6142428184fd033a172c3b386870b0a101c2ce85a11b6e36ec6df83bf1b850fa6a6783e9299e00040f781f922221f9484f86e3216e015486094d1047a534ea638df2a9a3534419b833d0732534c1c8815529a943061a1833d04a617142c28ddd0f7243ec6ae8df502ae430285bc1ef03f200e40ce90b71b72013c6a094d1066e0cf41cc94d3072201fc08b8915018a04d285bcdb9009e3504a688337067a0e64a698391216e01eca6bc07f143553565f1808113c542de02c8145029e355c98890b700fe245406292cca9a7362c02a8d84a9a3372c02a8db4a99f07e4a5b54c9867a07e41d781fd0dc61b8419b850309fa06742e380630c8215e4203859d0cfa0e642a686c48f9f171c32541538fc61e740fc81ef03fa44446e78dbd02a637bc07a81fd03de07e43f191111b7a1e740a98def0b76015470794c9039e1da43d7910f09561f3ca65c5c529951f3e6de8e0b0f9e459ca66cd4b01b237eaa65c6e10d7953260fe8e0f03de36f43718237047a382ca63c5c50c95161637186e1033a0eb42d18578877f16142508427077d054e0fe81ef1b7a07e437183430a12140c19e84fd033a0ebca588de102a6383c343857b0b3a16847048e0d094243ec1df802d084e34cc6fd80d5080e09446a5823b17e5054e0fe81ef03f20ebc6e786e30dc20cf41a0819d0d520bac0a985790b421b3470654c5846e192a0a9cdbd05820d0c19e85c704a6382c11e8bd507c202045ee89e10962054c6bb93111ac152c61d78dbd1b9e1b8c1a185090dc2140c19e84fd068206742d184030d0e15e470782eb0b8e0b041298e0b047a2f52888c6e30a12140c27e819d29620ebc0e985a30d0e52da0e9c6e303a636d46e485af0f5a42746e9864d2221074e1d786e30a121b8428184fd033a074c34385790b8e53143688de8a98b1eb43688e1ea98738543d68de283a716742d081d30b5e530636b8dc283a7074ca5ec6d71c2d52c6a5894bd0db652fc37186df1b9637242c0909d0b16193432d907d1b9a376c6e8870d090a1882a5fc5ad0b5e36e2a5ec6e30dc206741d685a30af21714a5b54bb9b6a52e63688dc4a96f1b6c3678dd8a96352c4a5ac6db1b9552c6a5886db1ba552c62d686550f5a17642be94b10db63722a58d4b122ce1b6ca59cdd125ce3732a58c6db1b691ff611e87fca5ff43c432487df1b821b0c6dc457f8b0215fc6f3447b884e161c97f847a8f3316ec38e8799261511d69d5842708e94f3e1ad93cea95f015486e54ada5be) (ReplayFast.packedGroup 6 0x12679990b91b6e01240f346b59b120cdc19e86df1b920e645964601809e115485c41bf812217fc04084b90ab2356c8638043037e0a8c6fb45ff89724ea46ab819701021b8c36f819d0b2e1ad43f68de30bfe18822acc4b901020cdc27e80f10ab2378c98181708ab312e435a8de10b5a065c9d48ddf0ab215742d086011bd2209c6a18db6904f379c6f080f10f4e1b5c85b460189721ad4a5d45598d6a12e46f085590da237a22acc4b90d6a37842be93a91bbe1b8c370819d0c0215e42e685c51b6e15646f24601a7521ad425c8de10afa16b40cb8ddf0cb217643f18d57074e020437086df115e209c44d86010e361a3434e8de68d6b12e49d48d57032e020437186e10dbe06742cb87ed0bfe1ad46f485bf0af222bc44d860511551fb66ef86e30dc222542bc85bd1bca114c59846b5833a02040cb93a90972165c2ff92f10d621abc6a88db68bff377c37186e10bb637ac2bc86691bca114c44e44b9a752355c1d3819701021b8c37086df033a2c2c0188b3d0b0e1ad42cb84b9084e2cbc5a3889b112e43cc2bc879d0b4e16f42df85db168a193c2ff8e1f0d561c6a25cc6b50b2e2cf458593a91aae065c040819d09721b8c37086df1c06349c2538dd116a6228430285790bb62d4235acb3d161600c49d48d57032e020436f86b50b421fb42d68d2d1c06129c5a98b3f0c0a432a696d0ed212243f23f6cdfb1c1a109c2538b3e8d6b2cf42c38b0b00624ea46ab83a7032e020437186e10dbe06743f68d2d1bf6109c5a3889b112e43cc5a285ff0af21e7432785a70c92382c38d910b0b8a36f470786b505b134b63f68b3d2752355c0408d2d084e19645a24d2d8b5a2cf458593a9032e1b8436f865b1acd1fb659e8587161600c49d481970dc21b7c32687ed0b5a176486587e5094e427c8768d5e8fdb193459e85870bfa2c2c01893a91aae065c04086e306861b8419b8dfb084e226c87987a100721fb40e182132342382c885823301aa35c259ecb0b2752355c0cb86e30dc21b7c59e8dfd0b3a18843268d2d1bf616b46b3d0cb094e357e34e8e02967b2c2c9d48d57032e02040e893b9167a359c2538b33114245fc6af8e08a2ff020437186e10dbe0674981859d1a6615e42ed8620967b02042148b3f094e385c59e917f1c194ee62d693b90cbe435a9dccb0b03a216b40cb8d67094e197c86550fd8b5a196484e4d678102385c9818d389a4f1b7c599869116752c2e6938d67161537465a38691167d359e02180811ace0a8c8e780a7037d359e9d48081218e380c36c8dcc965b0e445968b210c1609ba1efc02d07bd34b63378e069a4f020458590c72752355c37186df1a4e109c2148d2d0b2e357c98186210cde34ea6afc597032e020437186e1033a385c6af85790b8616f46df91671c29357e25088a09a5b10a42138081218e357c6968081218e4c0c6e894bd1c1134b66968d390dae34ca6afc0811f6e0a8c2ce91cf014e34d2693d3a91aae02046938b3e967b38742298b3c9a4f02049d48d571136065c59783d30dc61b842818507033a104c2cb85790b7e12ec2658b4096174ea46ab80811abe349c5858b3f01021b7c5a38c5d21f9349e04084270852358c9818d2696174ea46ab8d5f16161b8436f869d01020cdc1a082b300720712585c081066e1b7c1a0859d0b424ee46b18d67084e2cfc5a386971615533606d816ea99702047db82a30b3a4ff48e754c9a94a3672974c6e10b9a4ba2a60d2e11a6552ee3688de09f6f010c7db54b9890a1c326b2ce1d218e3592a58c6390c62333aa43c23d15ed51968da93fd86860cdc92e519d8b7a46726abc0810a1213f422593030891065e0cb93a91aae45d29d4c0db25a313f496853558ce217aa97fc2bf07222c5a8bcc33709fa05b28bad17507f20fbc6f651759bba0fcc6ef419787d6020401c805d01060ebc1a18509033a065c06d80d9011e00940df812307c506fe0408343066e06fc0e2859d0465065e1f5819722be0efc8b9c5a30985457e040803900ba020c69e8de1237a490c9f146d18da21b246e48c5d1bcd45163648e1c81ef195402680f6832f0ff40cb4e8f875e02041a18509066e067406d8083011e08cc0128123037d065e1f5805d1d1e065a888c23f16d9065e0408d3d07d6017401c83af033a3d6c0e28dbd001a0fe46fd400d832e0a1c0418145074a0d0c28480d901b6352c699808f009a0094a3280df1ac2128c0064d3d833a165c69e50c1a94a363a6eac6db0daa375285bcdcf1b9237546ac865926a93d6e37186e1075e521a6fbcdc91bc21b5c6f341d18dc21b7c0e84dd9855a0b4a173c6e10b9a0b9c36343e58dc20f926bfc6d51b8535f637093a89af71b546f34d798daa37d26b9cdf50d9237da3e7c6e30f9d317637086df054a31726b8cdbd0dc60d0c19e82511a96192c4078d6d8b8e37ba6abc3eb0885286e32880f694171abc71348039006282c17f8a1a9aa33d6c8874d438b76015437086bd22e61afa69ec6e30dc20ebc9fe45b58dc6142428184fd1bd237741d7868689731b8436f869c87d318bc5fc43df885e43ca1edc6af17b9054e19b833d0dbe0e64387414d8dc24e22040c1ef03f202041f58153029a47a41a0833d05d2140c28384bd0d810536a67814c877f0ff41ff8dde85e30ffc6c642c39c0a1b446e641cb872236220a9c15301020fac0fc8767296e)) (q (ReplayFast.packedGroup 6 0x11fe2c185d887cf0d645c343df88524bd21dac58707bd07460e881c283c703540ad807d2162016c0f181170f4e0b0e2608b35054b0a9475084b11e110a9625784ad1d49089e2c494aa83a7092c05591bc83a307441f983ff1d6e05d474341d183a205d474583f71d09074675c83f71d69070e0e18f0d07ee3c020e1c3ff07e63c0a0dfc3a107320d6c38641bd8b06162a0cbc5f7224e188207acb5b0bae2cda058c0330789020628e93ce8093437c013c027009200342c2808127c603d46e682a51c061b5436580b081eb1b4c36d80b19c0a16fc6fd4049801a103422140278092174c040800d237a16142d183ad0dc61b8428185070986110c3e680272216173432f847f09762d442658b56804f00343e685a30886130c02485d30b0a02048de8343067a009c32f82530ba211fc36f8b4b160218e485181c2804f140c00685a30986141c2c285c509761f340248027010246f4058819701ea431c7db8dd4816300342d187cd0092009c04091bd0dc21b7c34e80b0832f140c00685a30986141c25d87cd0092009c04091bd0dc21b7c252869d032d03d66ae8d6301ea35a20cbcdf51c2e388c07ac61d0cbe12b45ab40b18daa385c30e865f16a10126013800d01024f8c8de833d0092103c7048227001a012420780b11bde16140cb8dcf01ea36f42e686d31c1d03d607a91671c1e171470540b1801a0ed4201915e80d3103c221404988860032013c00d0f9a02048de850909fa17f423080b1089d003600684611aae01240cb86e306861b8419b819d004e165c69e8ddd236a01a40de8df10466109c0e88df3037e03540e941d18dc61b842de857912c219a46fc41bd809234f400684611aae12e43378df880d301240138d3d001a11846ab864d0cba12e46f84027804e00340248ddd1bde07446f88197010206f469880691b7245dc06a8d4683a7115c6a34069809202040068ddd1bde07446f8842708c2355c19b833d00d2372c1618d8a80d3012403441bd8cb2160497090a7037a37cc1278d4683a301246ee800d08c2355c0cb8081260612e42ed8d310c9a084c01684291eb21e8484f87330fca4b8c6a381bd049e1eb46f941bda97e435a013c027037a0ebc00684611aae1b840ce81d10daa1b3c70b8e230972176c2e58612837b009c1d7800d08c2355c0cb80810dc60d0c370833d033a38246f093030b3a34cc7ad8579085236f42e38e0b04a608f45f783e100fa2ffc4f384cd17f9009e1d7800d08c2355c37186e1033a009c0de8de11c16109c2e385790b42383425084610a0613f46c7854d0a8a33c20dec1d31bca067437086e3075e171c0de857883a7074c00684270daa06747ad85a1001a11846ab80810a0613f42a68d970a8a2d0a161c39907222c820e9c00d084e19642fe83af08c2355c0cb80810dc61b840ce81d30b8e15e42d08d7f0b5e171c32c857d0dc617643f2909f21da0004a6290dc84f708dc3e741d38cee2d12013c00d0c9e18b42fe84611aae065c04080270cee074c2138b4483a715f4327862d06860cf40e980d504ae351438c94a91b6d074e2fe8343066e08cc697842b04422e9a013c00d0c9e17f46f084271bc218b400684611aae19dc01385a11c1a12846794027801a11846ab862d01020cf40ce8f5b236636f4842823d180500360248197058600342fe802728ca37bc6f0858701b6530413d4027804e0b0c02481d304f652d20e9c1d304f7065c281833d080e456406c931f1b29074e62e80491af1070e36a8e1c804f0b0c00685fd0102009c01c805d080e03649fe8e8f07ce070a0dec5a11af5009e02481971bba1eb43f2909f009237740408027037a1ee48638d5c837b372c6ee8337067a37d46c5839909420e445924027809237740cb83a31bea45a4a658d5c801b01240068ddd004e37c2034c7a7074635ca013c081260634c401680271bde01a46f981970f5a1f9484f9307084612e43398df880d3020413d8213260634c401680271bde065c33384b908464c1c3d0873325c603646a340278ce2020497b400d810206741d78d3d004e3784704859d1eb636f401c805d080e00340e24027875e1b8c370819d004e171c2bc86410b3a19b470d4027837a01a437186df004e38549e484870bb5009e0cb87ad0fca427c01381d3005a036c69a41d3804e065c04081d30386168487d8e1683a70cdc27e8043007e05c2013c19701022ad42ed8027261106f6024819d1bc6167436885b480d30ebc0cb86e30a12140c27e819d00d2530c3d6859d1eb61a1c0e98e1f18ba4512034c7e5213e065c04080691c2a4c0c69b802d0f7243ec6b24069832e020432a8069080e2ce2034c3af0dc61424370850309fa067403485cb0d0e184c2d086d51c2d01a62ff83af01020d0c37083370a060cf4283819d0e32173c08d80691eb6184c0de90ad0466477409984be8bff0d0c19b833d04a617fc339925c8bff065c0408dc7047a101c57b42c3809237b469e8dfb0afe01246f68d3d1bf60ebc37185090a0613f40ce85a10d0e317416145db8dc61b7ca3c457f8daa380a2acc6e306860cf432086470b92094225cc6e30dbe508a0dfcceb197e25542ed857880934ea46ab819701021b8c25c8ddf0ab2356c86385ff1bc216b42bf81bf1a5e4c0c6f186590bb21f8c3f390f10eee1ad47db82a30aba473c1098269046e0124229864b1bc9) (ReplayFast.packedGroup 6 0x210c8e280d72226219c08b819b062e0c44475890104cb0dd43a5419b912a005e455826503360fac2b58563002e133c32c4017802e0fbc1d683f7033622ac6f087a71141099630784df1241024e32685e6803f11143124017802e0fac2b1856b0bda07dc0fe819b0bce19ac33886750c9a007c30783af075a3d44a4b8fff1ef2087c3e7823d2959007e0cd801707d615ac2b183af075a179c33a8fcc802f024c307819b075a0ebc7e28ddd07d615ac2b1801f002e036406d8e7d1c9a099404185451e8607148e38f710476224410d88888a8b0eb41d7856b003e40a410e88910eae221432483570fbe3a9c8ca8f7084cb0ebc1d680db1c9a3f142b8856b0a8a3d0c814821d0eb61ddc13782650c9a195411b86451f9115161d683af1f8a07e436d88968127066c30783eb0ac60ebc00f801707fa024c04180d901b63c0c7438e530a8a3df411d85db1e9a07e47cf8155107e20dc75493db038d176e10e86d1035515161d78e531e0607cc0f78f9f1e9a055410e883f10660d5c1cc833b0459024e1d783fd1bde066c307856b0ac6007c00b80931e9a036403d8e87112207148e3821b1efa08ec4444093875e0ff4049819b0c1e15147be856b075e007c06d807b1ca622440f3821d1d522212049c3fd03360fac1d780d901b601ec0498e868a8b0ff40cd860f075e15143ad877701b603647298e87043a44922a2c3fd03360ebc0d580db1ca5066e1d7819b104e0fbc1fe83f91fd1066e1d783ad0a8a0fbc1fc85db03fa07fc35a949b0b1e00cc0cd8f5f03623fbc143944683370fac307854507de0fe42ed81fd0d6a0ebc1d681f71ef615ac2b1875b0eee179c7eb819b0c9a19bc7f68feb047a087c133454587d615ac2b185ed00f60ebc32783ad03fe3e4c7e1860f07d615ac2b18ef10a8a0554429883f0cb3201c2f3464f875e0eb47eb83eb0ad6158c2f683ad07e6193c3378fd10cd23f4c326860f03fa07dc35a8f73043e1d82307c89d07e6183c3f68827075a0ebc1f5865929360e4434347ed913a0fdc307884d075a1fb46f088ae8fdb0fac3f6884c913b0eb430783af109a377444e88af8f4e22ae27284df12f522761d6860f075e0fac41386591f260e4477846598ad6158c32c460f87de0ff41fc889d0722183a44ec3af0d0e3c0a307c3f907fa0fbc1f5856b0ac60ebc3078fe91f3a19660ff85ec8c1f036c06c83fd07de21341f583af0cb2133c7298e87005a021c04981f90c1e3d32049c3af1ca6158c00f801701063a7c39d8eb71d32024c7a6849d0389133e0ff84ce8cb30ff41f783eb0ad6158c1d786591f3d213642688ab11422274267c3eb002e3a7c2b58563075e17ac8b6848f0982133a455c89d03fe22861d688aa913b22741c888a0915722ac1f783f71fb922ae1d783ad1f9a0ff47fb48a1875e3c2c1d683ef1dfd22761d783ad2939226e29f901e912f0eb444b83ef07ee3e5a44bc3af075a3e7c1fe8f92909b0ebc1d68fd6904f0ebc1d688271f8a0ffc7e1482787ee0fcc7e747ed8ad6158c32c47cf843e4c2a3e6c21f0f311ee629f850a8f5b0e244cf473d909a24940c488748da34b7c13246b5875e0eb439e460f843a46bc0d545db87d615ac2b185ec899f133c4c284c912f50ab6156823088f71a4479041c387120612006c51f0da200340e1854d0a7a176a0e1c1c30ae215ac4a6851f094e11ec320893b0c5e3c42253c94d0ae215ac1d78641127618bc783447b838625341d883b308f61ad4285447b8a7e11d2006c6d1001a154a23ac93b10ce11542299204801b003436881c3075e0ec41d683b30e1611d4253851f0a1614f44a185d10d5e3bf478a87b91e1111d6368800d08ea0ebc1d68413243e46d223ac70b0c9a070c2a183af075a11d425384130cde19a47888ef91e3e3b54019847a894f070c1d783b10766245428f913106e2142c43385270a7a41144a185d110461abc3a793ff1e1111d60e183af075a129c7808ef11d9e11d422b860f26923c0c3679131240e219a307c58f0c9a19bc782821f084e4eac2fa860e88eb19342a1893b08ea1eb2253c3b1075a0ecc3e684a708a6147c285853d0ba225b43578efc8f9b070c1d883b30f72001c3e6893b0a3e44c422c850b10ce14f490384ad12851f362c783af075a104c3378f0f25c2087c71787cd08b2035473447cd814e230a3dcc3b1075a114c49d87ad0bfa109ca3589548f5b0ebc1d883ad0766147c285853d082617444b6866f0d5e0382006c6d103861b942b183af0aea0eb40068d891b3a362c6c18d8d0f5a365422989690d3a1a446cb47ad806619a43328d8f1a5a3642368c48f0916070c2b8856b129a1b443d3893b0c824e72368c48b0386253435ac93b0ae215ac320862f1b29070e35a81c3075e362c1f883ed0d0e363a0e1c6d10d6a1e9c1d783f90d0e070a3d3c3b1076615242a5850a8da31ad41d783ef1e151ad625383af075a0fcc778468787d615ac2b183af0d0e3c0432c8f0a8d0f0fbc1f5856b0ac60eb477f8ef30cb319d42f3464f87d615ac2b185e683370ebc1d68fc307fa3fa47eb83eb0ac6451a0ccc19903361c822ffd03523f9176e2b58563075a16d48b244a78bb6129c1d685490a96362483145db875a3bca2e8c56b0aea1af22e6c355073d16d603f85e8894f0eb477f43c7894e0f1a2c2c55d0ace189225cc2c1047a0732257c05b0e75))) (q (q (ReplayFast.packedGroup 6 0x230c598414d8e8a019c0a6819b03fe0732164d4b107d22fc20e6c5070a0612ec0138343066e0cf42f786690cde19d4129822f039a36ec6e28dc107e6114c2568cca839b073413d823d15ee2be41ea8afc84f7009c6d6821f1c2907365738ae307aa2ba20cdc02706860cdc19e8da51b7207fc2f786690cde094c6f9822f1be208f410f8ada829b140c283814c80cf0b947088067039a140c283819b029b053489082e68337019c28185070976389c1f2819b05ca38440338df9039a0b646c08e27067a0d0413d8dc705e607fc1648b1a85b3066c1728e1100ce37e40e68da71b8e1ac41cd82d887cb0b9470884ab14160b9e37085bf0d79066e17384ab0336371c1f28a0a83370b9470882e7096238842de84ab0dc2066a258c4b10c5a07241a1833d04a6521a258c00d0c5a07241728e1100ce37e437183430dc20cf4129823d0ffa235c31785dd17f10b9e1728e1100ce37e40e682e7096a38842d984b90f6245342588dc700aa1fca258c5030a0e12c225cd10f07ba371c0298da71b0112d600682e705ca38440338df9039a009c6d986e30dc2140c36f85070b7a07fc4498b3b22a215e4712857b0b2a37ac1e187a9221e371c258cda725d213121e1c033213e1d64058869703610b9e1728e11039a07fc59a42e585ce07349748dc700ce37e41728e2107ee009c6d9858325d90b960338df90dc2140c28382e51b8e1f4c17342e585ce0fdc47542c1847a2db2033d1e91c4e140c19e83410a0e0b046f580671b0212fc25887e11b8e0bcc1648c6d07fa44047084067a3d2389c36780671c210b068f482c10b820b92173c6cf1c4d0b961728e26858347a471382c105cb1b3c70842c18dc61b842ca9117217907366ed83430a060cf41a08507039a015c02d805d00b2354c1288dc71bf23604174823b057e16e471384c5096a2f720e6c1cd1b8e42c437085030a0e0b043e984ba858337e413d82e51bb60b9c16042e58a060cf4a64427b801a067c37186e107ee0fbc7088deb0b8616542bc41cd9bb607346c0827b1bf20b941e1839b8ec61d64353427b867a0d040e482e91afa36040e480271bb6140c2838e27097e12c43ec82010fd507366ed81cd0ece0b020e6cddb039a1d8c3ac81c9066e0cf41cd83431bf212e413d8e2104a608f43538be307223672353c0271b660fcc1fb83ef1c0e38446f5900f25ce34ec0d78e1a8b73009c3708af3271207aa25ccddb05831b4c713427b8b8a350c2e283f307ee0fbc7038e110d4e37aa0e6c6e3039a37e402a919f0fe6446c11b8e21298e389a0e6c7671c4e16e416084b9039a09ec71048eb8b8a350a46cc15924663102076c0e901da0cc40b64833867e0cd415747bf808e46f43df91c2814b087497c409b801a026c052481b801a028440d46b58d6a26d418289b28d6b0c1c1848b0689a71ad44198b4f09a62d32419c4dd099a2d5235ac9bd1382131c4df43b1801a1674975401799b6132c66a400d801a0ec435a80171065230e8fe903709dd22be17a93f29157033475e48a1819a0e24857489d86920c0c1c948978a82070a44ac10902d9224628f855091131434907484d86fe2132442c30b21a522061bd94a690eb0e048424867a04a08f47c64853814e08b2426c30b1e45212e38693d890870c4483046b5801a0ec403e86b4907f009c10f80068f9f0d0c3e74837a0ee4aba09cc0cd0271133e1aa84ce8aab1554a03483389b624fa417c21f212520ae2c080330809209e0599204838703340e1480786a61fb69ea90448f9f009c117449f893e1df23dcc02706860cdc11747a7869a4ce239ec3d508b51b4623285468d6b13a426d884a8d0f186491a466b8d62038232cc027238d158e98c92450ac5193e05380dc8c8b029c83543b1876225ec271885286570c14349834d2116492440b832b267d183e08481688bdb4d0c8e045db88ce4aa22e8d077208916d61c185758e1a0e7a2b8d05d25b115ae18b83a08ac7189491a43b386e20eca2a2c36702e1133e1859198894f148c7b44475a672181440987b708690ece1a4940128050ec600b807d128d0ebe98e9230875b0d349b9419b8d7a282a006c51f075a0ebc244854d223e14f4006887500fa135c415400d83360eb41d784890aa619a4382911f0a9a14f42e8800d075e0eb4385819b0bca01f439e83b109ae20fa1d8c189105d003600689731102262c3578f151e4e115c90343af875a005c28f83af0aa6447c3828544875f123c1d641c583fa07121d6c19b0ad6158c2da85e68337133c0cd83af075a0ec424584128763005c2b8856b07620ecc4a685750dbe147449d86410c5e11d425387b9022d129e3d38f2888eb005c4a6893b0c5e15c42b58641223e045c25384751e2115d600b8915129a2544006811720f2098446c44cf8336005c9158705099e24544a8800d022e41e449d88d9127e47f483b931a899f0ebc1d684890825066e0cd880703360e8400b83af075a1c24267851b090a447c209854592a2045c00644cf8e12066c267854507320cf43d34545866e1e9a267c5710ac6188400b83af0aea0eb4209894d12a224dc302893f0d3a1a442678fa48337005c2b88563075e15d41d6819b0826154c384870b12a225340068117223e146c49f869d126e18843488605200a133e32f900c8337122c0cd44458a7a12f20cdc01703360c7444a419b802e) (ReplayFast.packedGroup 6 0x3822058d3a901610536a2b8796816302c40a6905f25a10536058803b0a1213f40e88187033605340f9808303c60b9a0cdc503067a0614006803b01ee1b8c28486e10a060cf427e80cd01aa0314227819503060f3445d8b65172a04d42ae92cd0c722e043258b990d8e1adc70f414d83a2053405881cd01ee0d0c19e8117033608dc12982510c5a02cc031827b0372087c7048df11b7e160c32f94ae84f7481453c419b829a02c40e6818703a200ec07b82d903360b0413d82e50476203c5b2821f1be10b966de8db90cbe013c22a87c284f742f41df85c70cee09ec1648dc08337352c6a082e503350b6608b850909fa03542278195172636446c6842b1a51066e08b8d4b1a8235246a68d470b06197c10f805521ba29e44618b94830f07441a18503067a016c02c8057294a061c128806d03350b066fd8dfd1b76160c32d94a883a3019c0a680b103a2017402d82c1039a0d0c02d833d00ae094402e803b01ee1b8c16c864b0aba0f3a0e8c067029a074405842e7889e0f2a16cc343067a1b7c33b82530e1e0e3417382d904f50b9e6fd8e091bde382c10f865d0ec10b066de8db907ea36ea0e8c2c103a207cc28184fd0dbe1534386867709fa0cdc0b7833d00761b8c1a180d504a2192c2ae91d283a300ec2848503067a13f41a085071d3e1cec04180ef280a0f2c227809b01aa074442c42c1866e13f4160873b02d90b060e680f706860cf40f982e71bf638246de821f0cba0efc03186771c16094c16043bf9bf6382432e821f1b7a0d0c19e8d4b04a208ec5b691570ced0b9e0f982e707370ffc6dd42e7839a07cc07b8343067a0b9c12882e5a2ae09ee33b82e507360efc5b68c0d04f6087c22b8d4c877f142428184fd0a0e08ec6a7439b837238048888d4885cf0d0c19e80630cee094c16cc0d505b20b9632f865b1bf90b6628484fd089e06545d38b6d047a3854700842b1a6d073601d80f7004e001c6d483ff0a0e1424013850309fa36a416c90e51b5615f40038f5706860cf417281f31b3e52a469f8063039a19dc13d8253047a2fe2172c0270a060cf474f94a51b050b66013800707ea36ac2be858b0fc643c43008d3f039a03540ca41cd804e36ac003850909fa03542278d2b08562e4a0dcc83f1bf90656013819505b236aa0cac21f043a34d207bc02706860cdc116905f0f9d02c60a680b11bf6378407b8343066e009c1168503067a03546c7815987f24c7a07bc14d016237846fd83f9029a02c46f080271b52163c01981cd0dc61b8436f80f70c52108c7b187a50e4e06c4143869f1c1a128414386e10dbe1a9466c86931c1903de0a680271b52163c01986df0b32383487d87a50e4e05640d840b1839a02c437086df0daa065470140b1839a019c01383430a120cdc27e86df01ee02c433281b9089649f20dcc0d50ab102c61fd80b10372140c19e8d9501aa4c7a058c0b1004e0b9436a8dae85cb1b8436f81958b321a72058c5a907f6160432f86e30a060cf436f83df105611fc21187e50fc61d6498582130c52166417280d5263e365c01987590362427c0588195074a1b7c1e1868f19a218d438d42e58b0200cc3ac81b1213e02c434a8d388373009c6d683df1a6d03de32f80271b4603dc10e8d2f037236dc0138da30b060efca5480d51a8906e60138da301ee0874697803503e6016c04183bf03c503de1a18337004e0b94116865f037237941738db701aa03dc6a242e7801a00d41a08507033e07cc257805b1d3e03bc05141b9801a0d0c19b8027045a00d428386650c8e06e42e481f3219e12bc02d8099227106e66db80271b46160c1a1833d046e09440318ddd037252ba172c65f0dc60d0c19e82e503720b9c2e3866500c62bb432181f304a10b9e8588de5004e368c6db823d01ee02946a280d51a5d0b961a1833d173a2b8c33281f31bca36dc129823d16c907360a680270686142419b84fd045e11240e68ddf1b4637846f1865f0b12087c1738b9315c610ac69781f305c90b9e173855d1bc21cdc0dc42e79bc20efc0068de1004e368c6f1821f0b12377c32f84fd0a1211241a18337045e1b8c3708b93173a10ac33b8d2f22160b9606a8db7295235120e6c4fd0a1211240a68027039a0b9c2d2839b07aa15fc00683d50cb6009c37186e1084e0fec66282e5126619dc6d785790b8a1b246d843d5801a009c1a18337045e1b8c3708da91bf6087c213865d17262e9c45f83ed0cee35b42bc439b801a13f42848449004e0d0c19b822f0dc61b842d38579073636a46fd821f084e22fa1cdc19f0b5e0efc6dd842712650b9e0a681cd09fa1424224802706860cdc117839b05ce16ac2d783bf07aa109c5c9821f1b624ba46cf43d59c0a4ba46dd439b804e0d0c19b822f029a36a46fd821f084e0fe45c942e7877e196c2c3802705ca001c21380270dbe101401892171aa90b9632d85870066087c96b41cd804e1b7c6fe8dab1c12197c019858f07f60734172909d0fca1d6498781b085cb16ac2d780e125d236fa0e6c00d1c12009c37186e10b4a385c0e685a70b5e15e40cf8dbe839b009c6d5858f006642743f2909f0eb202c434a81b0829b05340fa81cd00c20cdc27e873b01aa05c216cc2211a550736006814d0b8607d403385ef0cd20cf433a90b11b4e140c0c386e10dc6067c2bc859506860cf412b850322ea4c7c0cdca6915ee)) (q (ReplayFast.packedGroup 6 0x111e07b837f088e03dc1bf85dd103a14ec07b836923d917762b28577121e17063518080888f207429d81610aca15dc22391db24f6243c48687070d464a02283c5250d46141c37c4447918e111c48445b3918e062c41845899212062c41d4337847e08f473b4281850222cc34a88c485030cdc2bb80f706fe15b435f82808a0f15cc2b29281212e1c1c31242818d164a041c1837f07021a2c04082810e0e0e54283890d04be234a283c52d033a1ac42c482fb1bae141a2c4c8d104be23e2283c6b1069e0bec3cd82151e7d0a0643b890911ba0a0447a4447840a0e7e1a7879a866f03dc2838337212e51a219bc38306fe0e0484b85770ada1afc19b839f0c16038434986b111c90e7e34988ec866f23ec43e890f11c60a061a781610a7606e6102879a81ef15942bb82810dbe0cdc2e0869f0bba06e41cf870d0c9a0ec403383eb0dbe15cc0cf819d1b5e370c10e821f1a72385ca3480f70846111c7068de70b5e20aa0dcc281066e0e7c2ee85c10aca0a0436f85730e16188c2fc85b30b1212144c7865d037117e62b285770dbe1a7c1d88e168b1315942bb86df0d3e06743038589043e36ba2eec5c10aca15dc14086df0d3e15cc46685071c4a177438586231192385c302865d117e121470145dd8b8215942bb82810dbe1a7c2838883119a389403388b3118e1c34289852d0bca422ca07880b062240d48f788b48b8340cc2e045d38d62243a2e0c5c10501171618b940e8b830cdc36f938f0632227c271882c8b7315b42b285e900fe413a2d9c5b3131e18244b145b38c16181c4ae45ab8442087c71f44b9843e3d9a1d8c4b90d260ec22d2c0cd04a1163679d821d1c8d162647c8693131d161e0cf801d0046068c09e93b7028115fe28d92368afb15cc2b2902d06c61884a3d457986e2488c82e889c8ab308f438144bb8dbe12ea284c56d033e15dca44450791661a4c46644d991161a4c45644c58442087476944bb86ce41ba25cc8fb0d2a25fa1d8c69111e10a061ac906e84af0e14103825706c60d1413f828101460ec225ac467247112c62a184b1209a2902258c46d08e628e2256c38320a9128697e817687cb006400783e48897145c3be43e98896285c64283e9191a136403e8c70889732141f484dd191907860f0825488930e24066817e880b40f427743e9990a147c2658c892286122c26f8c7087cb14fc17380c903010f561ac851f237205b42c683c322250ec6103825120d60ec411643cf8a7e44d40068182879b14f480f43cb8916154a1e2c02d0789025611080948787022401e800c877f061415ec33102dd09de28e853f06ce05b48dc92cf226a060c044800c81c7038c15e82770e8204721cdc34d23a241741d643418b224d52046c5f9011a108219ec66529710036006903e865b0034a3e42f1801a51b2175c00d26a10ba6006935a826b003409a42e7801a0cb2067c00d019d0b96006918e813b003404e42d9801a184a160c00d26610afe00692cc855f0034962428f801a49fa051c00d01450a2e006928480bf003402f422f801a44120f1c00d2239072e006910a838b00342bc4025801a00920cac05d0f45054e01c81c4816300ec1e540838bfe202a033c067010602c40a986e10a06141c3e994b682b303940ab8037262d054e85880678162009c04185d30402019c0a981e3032a03e419e83370732056436d81ca82b3009c1a08337055e056458341cb87fe0ff40e58dcd0076121c1e54195867a0cdc1cc80270ba60804281834105d2060c145828f045e36d46b783ff07fa01446e68dc901b619b433994b3032a286c6e9422f872208bc1cd82bf07fe35d2117c02706860cdc339822f15c2036c0ca428f8a0613f458b8a67031a4ac458e428b867a0d0417480270ba608041a1833705e235ac6c28d8701b619cc15f822d032a2b7a0f1c33d0162009c04185d30402140c1a081e301f20ba4a528b191ad6361415f8d8683c702c4013833706820abc584815983c6056213dd1e90979054e058815300cd078e36f862a830f061c0f18b750c0a2df20f1c60b0c0e311a0c3cc4916fe182462f4083830e020a0e5c1cb1b91061e03380b1030d07462ca803b079d073617e93dc833700dc8964187867a0cdc1cc850309fa1b7c38786c50cea15320acc02702b236846d7828f1aa9056687f828d0522356207bc5910cde188a041c0b122f2020c19b84fd01ee53346f08dcf1b1e0e4419e83370732009c6d483430a1213f46fd815901aa34cc116844b043a10a45c541599bf637846c78503067a056207bcdcf1b1e0e4419e83370732009c6d4834101ee401c158818716e1020e0138da91b9e020ca07820100b60a2c6b0819b1bc207341f790b11bdd073619b8503067a13f46c794a501ca206c0b74083804e36a46e78503067a07346f0808303c62c2414581d11ac1078e0e68de10106009c19b8503067a0d0415781d181f243020e6c0271b9e0cdc1a0819b291a07320cdc0271b520a341458e0d200e3582041c08307de37ba041c0271b52373c19b833d0682020c0cd828b1ac203e46bb90b11b1e0e646de82e925fd020e02e80271b9e0cdc19e8341055e00dc07c80831aee41c48588d8f1b7a4e5c97f419b8dc20cf41a090b1033636f46e7833d0682383c1758b04839b009c6d480f715ba061e10f821d030d066e3b385cb05d21afa0c3cd3320be) (q (ReplayFast.packedGroup 6 0x46843068227035a099c28c802f065507460158f0903563bf420182b90aba130a0d5c1ab1cda07441f8c0d91e2907460d58e6d03a20f7c04941d180563c2402e83eb07f6431478d41ab80563c2402e81ab1e2a45dc0be8f1a835706ac06d8e34835701342c7802b1e1208740d580870eae1a9432484290fe63c54020c7d91e4d00ae015804107de3bf2020c02b07d60744020402b80561e6478a40419e36160c1f892ed0b7636640158f15008240a423c87570eba196c32490f1219203843ef8f33221e4b9c2988efd25ea4c4c2168425096a12548cd43f187ee3c6a020cf1b1c6a11dc1f583f100823bf223bce350b0616ec0e787570f3a1f8c2ec864d0cb6038479792e71dfa00cc98593130362084c34a8f4b1e55073e32480d50fbe39b2015c5bb101e39b40158f1b0f96024a015c80f1cda00ac049c0d51c6900ae8b38f270b7601540d2809107be087477e840f012600ac3ab8649039e08dc23b8231173a19a4797402b805616f41138ffb01c23cac331904e812716ec3e58f1b0b7a0f7c77e859501251f2e32f84788f3316ec06d80d91c6a39b410e802b0e3a3fcc3cc876308463bf43ac8e6f0f963c6a36bc6d71dd91b6e36d8eec857b0d9ca40425786261b020a0c18102fe13dc15e40138026003c0a041cb870a4b4c103825103ba072c12b47b98ec24b62371d3e30899072e1c2820704a242bc37086e30f72072c30b907c8fc3186424394a08c03490c8d6457d8cda15f21e3c031078d045617c811484ef12ec13b44af86fe22121fac1f3095d0a461fa860083670a440d9476b8a7649ca172c33b05c910f6013876a811b10f404641538b2e054a3ecc40722b11f4e17d93e885ab0e1416a47cf86c650f23e1c1c90fd50cb61af832c8f630634a2947a3869e50aa1a1c37526f10b961a182e48f370dfc8524761a7e61e5230fc3650c3e4892336c76106ca19b23b3c0ab26c51d860d081a30ac61d8219bc3371d2208ec7c547618dbe5092367c7270d9d1d2e18d938e8e4f06840ce871b86c6214a367c6cf110516e62dc92d88df3067c0d0825304a218b441346cf80f620c427188c48d4f007445b81890d4d1b26994930084831ac412046a780f620c2352c02b21d643a22eec48b223d158e34785dd0ac6223a2eec3310ae6159492293190d4e18942ee85250df2159435245638ac61a3c364851d0e291b2692283310bba4c642b983310aca189437c85650ae61894352c5770d49190e77086428d8f0c3418d88fd25f620f2353c8a904c6220a2b1c3310ac51a9694b86a28bbb15b42b285dc8d1f491400e45dd8bba503a2b1c5730aca158a339c2f704e650ea336c61b28f5190e732823d1cd5184e15383208bff15942bb92bf0d4517e617f888c8ba3067c0d080f7282e094a2bfc4850afd171629f81828b831ac441d45b98f2a40ec81a84468b6749b498d45a58a2606342b8c34d060a15c484544c5898a38c4110821f1c59151613994128a0f08748e544b98a264dba223d30127a641121cdc8c704ba23721cac39b10dd0b164829067121d0a060cf81a1071216920dcc5250a8903de07b88b111aa098c47040f781ee22dc13088c881ef097412f892a803b15dc07b837f0ada1afc1ca81b907020e0c1b4819f003a008c1408317063204ec42c853b110e20b435881111d5608ec11e82c48503067407b83310372068c1588381088e221c441825f11524ad41404447833a03dc19881b903460ac42b285770d3a06e42e280f70662068c0ce82b1256a16e21cac1b901ee0dfc19881a3033a223418b82b10502141c48284e310750a062b285770d3906e607b837f0502223422380f705020e041c1888710b2220c44581610a760d4c0dc428181ee0dfc1c085c111a6239445a85b3088e1b94140856d0aca15dc34f84b9072a503c2e885dd80fe179a2e8d40f0972067433785d1060e01ec41d45d19e7a087c7da44b986a6067c0ce8f8f097208f42e886e88b83111c372828101ee0e041bf856d0aca15dc35f869f0b82234417d86b11f7a0e5481345c18aca15dc22386e50b821a7c14080f70aee0dfc2b686bf033e1ac48138867072a19a4a0745c1888e1b9414080f707020dfc2b9856d0aca15dc32186bf0d3e15cc2b286e50c46170445888e10c0e19aa2e0c19f0d62219a2d9c447050203dc1c0837f07060da442d885f10c22174139820506a601ec41482f90b661ac42ac45b390161bbc84b8868888f0a0407b838106fe0e0c1b4844710b621f442f886110ba0814139834f10b2141c41482f90d6215643bf93b48ab340d43c2800b059a13cc2ac4507863a15b42b2819f033a4ad49904447850203dc1c084471162238c283807b110d141e1bf838111a623441398369106a044417c85070f0e4872283c37f0702234c17c8273069e1e049da444781ee0dfc28384470b66170446189028b83008c1bf801d070604ec2bb856d0d7e0da42e088390d62044475245c182c209cca18874b106116ce03d844701ee0dfc44680f706d2222c0b085dc8a0f111c0b080f706fe0da428385f90b6615dc2b285c08bf315942bb85c111f5162631c80bd08a1141e07b83310aca15dc2c4850711f516260b080f706fe0da42c480f706fe0da403d888d0bbb09cca1888828b6723349a9890e8b1305842c493530b65111e29d80f706fe0da440e844711ca1ac4381863911dd) (ReplayFast.packedGroup 6 0x1b548eb8f2b1d26011476c81b102b20a1c03e8035220e039c03f811b0e320e1411b82ed25e609b2029c0011dfa001478d85810fca427c3f190f1003e101c78486d523ae3d747958e931d4a055c0ac80e50ebe3b62018c0051e36000477e803100663a4c76c81ef218e3cac36b83a31e56001436a8f1a809b1bc48a9401f800a3c6c00f8ee3009a07cc36d404d8072001478d804d05863a7c36d4039800a3c6c0008efd006a00dc01c8e351d263b642518506809b007c034404184fe4aaa00fc02b1db2000477e80051e36160402980e10b3a010478492ed1e4e17dc0268f150cce018c73680871c6a08ac00f40878b021f7c02a85af0ed21ebc1ee8763213e132c1e2406380823c241f8804d800a3c6c2d780011dfa16042c5865f0fc6435c0e78e348083001478d85af00023bf40208e6d00c63c9c04380d90caa38d486b8f148083000477e80051e3616048bb804d1e2a1f440204087800a3c6c0008efd01b6035478a91771cd9014e0008efd000a3c6c2d7858100a617643f2909f076a38d40e787e280a7001432d8f1a808f15bc3124005800a3b8c04980471d263f840524047810e16f4793804723623c2402980f91e2a104406c85ef1cda19c436192dd01c103e604385bd1e4e46c47848053000a3b8c0008efd08a63ccc3d4909f0782109c21480e1293e38d2043c08708223c5402391b11e12165c02980051dc617a4797866922ce3c9a052ceed008e431c0524087808e3982029c0011dfa0fac1f787451e11011e00280871dc501160008efd21e6475c21384291d2603846ec8e34800b07dc0008efd008a3a4c01885c3087a3b640238e35000a39b40298e6d1c6a3c540008efd0852087497187330f420fe47a2405388220d04070822300023bf4217803125c61cd43ae915103663caa002c0471c6a000477e843d1db2163c02d85c3008a3a4c1278f27000a3c54208834101c210bc3c587ef219245441e38f2a800b08740008efd0cae001407c404781b60354736805b1e2a011c02980f982fa3c22029cea50096000477e843d1db2163c2e1937d0576011474983d307da0a9439f4047806a000477e843d1db2170c9be805b008a3a4c6d38eed23463c241f6800123c63bf2022c5c3033e366c02284ab00b64df401b910125b60e1415280e502ae4004170802500be06141068501068a05940474045808a011c20883f4808f011c02d92da808f3c540008efd008a3f8476c80331b4e3a942e183f502ba0fac2048f0900a6011c736845507b21ea484f93ab21f603847959189054e0f9c193404780023bf412780d51e4e38d432b845321b501160cf805b006e4b6c11b804501f203941f58411081200940638f151e120214736804f008d011602d92db046e170c9be8385087a3b6401b819f00023bf475282ed04fe0094042804507d610442048f151e12014c0238e6d01120f7c71a404788aa177c1ec404580023bf402383d307de130459a4001808a3c6c00091a51dc500060ca8001008a3c6c20781ab01f20a942608ea500563b647f087c31dd906ae0228f1b010f07f40494045808a3b64043840d1e2a0fac0ca8f090b5a00040d587e321e23d741488ea51cda00ac771819f07861f2c71a41ab808a3b64043840d1e2a06540de8f08808b000436a8f2b008a40b49654195a62a100c0438f1a814b1b64795409380563b62043c001200e0122034d0b11dc5018604386da800301a478d80011db20184043c3a30091018636d8f1a80931b54795402f9e5e0a6c7954001800239b4034802b1dc63c6c01787590fca0124070865b00c2021c784406180c21d4a024c02b1dc6160c9738f150b163c242e78194805f40a4049400180d23c6c0008ed90b0600bc201840d1e123c54148915b0b1500be0008ed900563b8c0348f1b1d2600bc02480e10cb6089c3ac87e500d23c6c02380878b5a0fdc23f404980023b640348f1b0b06166c82f8e35010e087435284230791011e8588f088053089c10f877a800301a478d8e930b46029400080291c6a011c77187df0ed21ebc8b98f0905223c542068246808f168c02380b303de016c02493030cb23c2407085c90cb63c9c22c823f0c7606ac3fb83eb0f5e42e2052c5a3008e02cc0348f1b014a07bc02d80490cb23c242e4804f1e4e116432a823f03560fac85c91930f5638d43cf93030c7603820d5c1ef0496074c06e92e7090e1efc60640a58b4601a478d8ee30fbe1d8c3b487310f5e45cc78482911e2a1034973824b048e03842118e35010e0252034c0691e1210047c38ee30056110c76c406980d239b474980a51e2a403c71a80291cde06ac771900f1c6a021c20585950846110407080950e5e1cd43f8875d0c763c9c8ce81f1035e3b620d5d00f1c6a102c2dd802b1db24c1412580e1084608847f940a5881e01a423080a50b2a07dc70c40a59dc600ac76c80dd03fa103c0e94069814a01a476c40a587e200ac771840f0b8606942ca81f7262a035473785eb049e3c2471a87671e4e0fcc10e8453172900ae0158f0903563bf498a8f1b03a23c5432f82ab1cda1f04793823d01aa029471a42ab80563c240d58efd262a3c6c0e88f150cbe100c11d87df014a1d9471a877720be09a4133c21f01c107460158f0903563bf498a8f1b0b061f649738f2701c208f432a821f0bea074473687df0ec61d9415587590eee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa4428f82c105ce135c0b082a512e90b9e245914285c3207494d42c182c20eac1d480f1028e344416093cd0e92112c48f834d06de0c2425042c182c20eac1d481890a3e05ac90f80a91172246428c843a856f0d3496c42af8612419a148c2c1052212242a9870b123e132c0be8922854b0e941d583a90a2e1a443e34291855e0b041489097055e0b04148847d22750a460b083ab075214ec14884f70a7a0adc48c892d054a246a15bc161212a487c04882e112b2132c15b42e1874a0eac1d485190f1e1ecc4058439255e181446542a58a320a92160c3cb0a760b0216cc5190c0a493a162c78f27750b0e28d90b485830e34157870f09120afc28685190a2e450c2a682c1058617f487b880b206a10544ba42c38912255c054927485831a4c42492bf11e50afe0b083ab07521e3c3be880b103a4dbc3659326856f02a44ab42af852214f44c484cb13010aae29c816107560ea43858991054b0df4647907a85370d349b786cd25b10a4628f848b0a990a3e1aa910c851309e493b82b7061a453a140c38503aa094c2dc833f05ea44ba128d03b206a1b22127c3a907561df2123c3630c8908be17f830105f627da115c1a122f6023a113c0fb0341088e29f8215826a060a0f9c51323f6476a0f8c6e5050e1a4c3158eea83a70e141888fe683a30dc41a6851307261b4c36c91f3290903b6076850a839f18e486841c5841a023a0ded24524b2161491a41b388ce4f7c3179264836318bc6344015802a0f0a0d7c01507c906ae00a83ce834700541ea41a1802a206a04dc0150135003600a800c833f0054196419d802a0bc20cac01505d5059600a82e8826b005409a411b802a0b9a067c015019d03de00a82d881470054160409d802a0afa049c015055d021e00a828e80c30054051405f802a0272029c01500bd012600a822e808b00540e24025802a0092018c51b0a9a140405492570afd007e0b4816b0662007627b8182802b018400a801f003a0a0403f86cf0062097427288d680631394488401f802a007401881a1033a1c6c140801e8063005400e81a1033a1c6c14080f70047123c898401f8736249a00ac061008a00c400a807b003a48ac0244015808a00c4030801d033e067402982010cea01ec024870502ca012490f851f010e159400a80230aee1a7400f83b120a60654054811b0125059628f914302c9065600a802302da4e3c08441658ada15dc35e85870a11014e0308031008a01ec00e8565033e00540d080230aee0124043851f0e0a487c029833106be1a7c1d890530152024c0b280d504a105960b2885b04ba21720b2c1890d4e097441a409390c605841af88e7125e22dc1a385730aca0674314891701264abc7b0880b043a08540058e5f0512059474e4053803a012490f87050ae615b42b28577263218a402986bf023623f445b86b10126038208dc56d0aee1afc08d818909c621ba08dc5650ae618a442b85c11062211430580e080a700741868023002a012428f8894808b0074022870f00c20074018807b0092154c06d811a8093014c024411b8afa46e419885d0806300742b98565006215f402286230e1e06747928edb043e1b3a022c563097500c60308031004601ec9af9215211e0d9c336801d033e068c0ce804504020ac42f290070fc2035408d92350cc609540d59341032906ae0cf891d122e244446a83b71dc2399a08dc19f033a080433687050cd2095408d883d123a1374493411b832a046c27488dc832b20d412e8830808b423c25d801d033e51cc884830d0cca0e2c06a82548063018400e856d0aee0654018801f061a1afc02280010356218c414839510c106ae00f830d05ea0df435882c50d8d06562b285770d3e0ec42b98565033a3b5c367821d043e084c7198f21015218a20bec51f22850566359800082370974367408786e20df41bd886305022352030c01d00c206840ce8086814b14fc07c4061814a0184347888e80c32164030819f02361b3c12e88870b721be41c285f8823706840ce834b0e36220a052c8ad10b2029400e888e814b1c9c441834d00c2097444386f906620e1498c888d12ee2262030c56d0aca06842bb819d00c2007444780a510b2062428f882d257e1c6c4458883023622b434f84d904c622a4247914311461af420a86af103a3d94406821f2081046e25d85630bfe1c1494040f98a3a123c89f40a5803a0294441888f04ba0a0444340a5a43e0186052801d00c102960d0819d003a021e44782810e36021a00ec7270039021e441825d110d014e029808710ed024e497860b122d021e02494590312213a034c35f2631018e0c486f680c3223c42c818d114d014ea2c948a8093218ca2c8926805f40d481d853b005e05da022c56d0aee1afc2e9800080734c6c4059035253900d68f9841480630d7c3a5402fa4e24c9a00fc35f271d00161a681cc8003001478d80011dfa0ff400f402ba296060a00fc0051e36007c771802b00c23b6200fc01f000a3c6c0008efd00b600c42d385ad1e12101c78a8039005e0384213882f1db207bc32c85a1009100be0028f1b003e00c42d68f09080e16a479380051e361b540174031800a3c6c018864d0caa196c32f8f2701c23c5479785f70daa3cac2cc86f1067a1882018c0011dfa001478d80310b0217640298f1521ae38d43f2909f0fce1ddc3ac801f0826) (ReplayFast.packedGroup 6 0xfd61fa84008877144c2a39099255d0f6e35883da88731ac463b442d8c0a181c5d144258d620c04759441586d22ba2209c53720d1103e37090d4881b03bc012440ba3fa340a203d1fd1a1101c60388724880301c42ad43fb80e2465a1fac0710e450fc6038871e87cb47f45d4403d86be00f21efc52b148d0f661a890aa87ab0bf49a3422386b20e042ba40898d622a8a01ec51f237205b401e83870446022489a4015a42a005484743d38c72119490043cf8e0e44241d043cba3a20f2683b91da878714e431980bd09de1d3425a43ab8c7241a21d4c4650c7251fa1d3c5470fb61cb4a0843a58f2a202c1c986d909710da613c830d225d0cf61a691ef205e528a15fc70b07cd0a96384921284fb1d2440e9327279a1aa4085884c82eb126413e40cf8d961baa038c175078601c443c897909c6132c428801f130501c61e181750a760cf44288071131a0a9449482bf0a2e25e2038c175078625e403892810d16423c90a80a901e2033a19ec3c302ea0da2173c1892821033e19e82e680e30f0c0ba897909be25142718851019e21e41d3898d242a096407880fb11ee1a54173807106790b9e1d283ab05ce12a2067c3c302ea0e9c4c6897909c6132c4288983242a04a42a0810101f6033a1d3c3c302ea1b9438882a510a20da62718978854b0f0c0ba83ab075225e42658983265e21e40b0853b054a112c078881d22d649ac99384f909ee497c48542e782c20b9a067c175030225bc29b8175074e0ea405980cf06d2237a04dc06b044d01c6038809b211d0f1e0d0908e878b164c2c882bc8653129c0548523015e03ec19443c389b60f0a091c123093a01ac0d043c38786139403e893c803f007c5e3810101f60cb21e1c4e909b621221e0c3632481007e094899f178e007c19c8331019205b4a2581a087631504196818107620efa175c3430f120baa1dac5410be60e0c8479215002a060a1d8c09701390e8e24d813101fe45521b4c63923fa1ef422f4341869a528a19ec175067a25e428a895a82830cb40a0433d8a1e14444ab432982de0cc4196817f077e0494194811a865b03240628024852f032414b43298a0208aa00ec383003a45aa127c0f1094d05d6194824f02ea0cb426f8940865b132c194c24f12ea05d426a893c85d7207c99342e787560ea417542aba08a115c980424f849e0aaa160c51b09061532127c51f034614f480f854d071647e4230870b238a0244173921f0582093c43642c185820da44b842e785ce0ca429e8175074a3bfc2a78553087e0f2476889570b3e3a542528f2c85cf14f40d182e724f221aa173c51f22d603c438481610a760b9c1968964865314f4173851f0a9e1534155916b03460e2c078832912ca21ac0b0853b065b0a944ab4329a38a024438581a308c20e941d583a9067a146421987b306520cb443d432987520e9428c84330f6e05d408b83ab08ea0ca429d8340867b068c4c8887f058225c2155c53d0a3e153423082e7055605d41d289131232487c24788b9125a246c30483a31262423c04885d70c5e10d419e866087470e941d4851923ca4aba1c5c51d0e12153a173c53d24f10aae1c584df07160aac173896685570e8c1c584df055613541d8897d0906255a1d8c51f055605d48a1803112b10e8e1c584df109213ac1c5c175055624d41c58117073714fc93c438b82ea0aac49a927902ea14f44a084d707660e2a018c0af00610b9e23582e6872b034440e42e78a6e0e9c1d482e686d314640ba83a507560ea40b0853b0f1a13d440a87b7255e10cc45e846311810ae625e85cb05710aae1b4839b0a7e0aac0ba84df129602944a7839520a24c6c47f880b206a47c449c439b86d214fc155817512fa24f4247911f09f213ac26a884912ea06bc8a0812922c212f21b4c36910e20aac4be8175127a13544ba853b091e496c8a189810a1a0afa1cac4df09c621021b4c3a907560da40b085150a761e3c3ca817509be045c27194110717210495f88e886d305d426f8864868f0234076432d82c20bae29d878e82b30aec0ac42d98d620fa2155c32d06de0aac17583a507520eac196853b02c21e3c3d983470866024416c908f07150d1e0ba847104c6487c45e42d987560ea416c432d865a0d1c13b838906d20aac13088da85570e9c1d484670a6e0aac83d432d865a0e2e90f8263119d0cb60ba83a50752181428c834d2672204c3db832d08610d1e0ba88650683137c438433d8f261ffa196c47108ce24e2178d1432266154a0bac48b0a3e450c0ba41598d8205620bac175226221cc265887085c31df417042ed88ce47da148c48b2261093e1d283a7075221fc43d85190c0a18bc29b84310f76116a0bac175049e0a4492c895282eb122c148824f0a7614741d383a905e218bc821881f10421f24395845f05da05d48a1832d24b22562196c3ab074e1abc25b42ed85221474245914305e2410c127807d10461d3c1be925905d90bc614883cb0e0a093c92c895e85db211c29a8958849f0f2c14887050a7614740b0848b22860bb41608987082a2074127851512f90bb629d816112d6105440e824f05d714544b342c18a760e9c1d482c085cf0aac9ef42c188ce410c155c62f24050a46245855305220b0415584d713110aae24582c112e20b041738931055614348a142e98912450a173c38d0e1e12240be42c18a76)) (q (ReplayFast.packedGroup 6 0x33b44618ac488d301442fa80b900a214041c185412476060c2f98131065a144c2ac846d08d201dca3b455986f614b42a390d10faa18e481a91db18e9140602881b9118611b2028c4a900a105de27489ac813b13a426d89d480a302e40bb8051013a14041ac85450a8616d22a2c4db1515140602881770172150c425809d00a2144444084e91355110e27483a88553150c221409d80a205cc1544051894202e42808051055a0e0c2a085f3018a060c03b809c8a0314441bd90d10c72128a028c5450a2214bc2a387d5206a40ec9e6932702161aa4260805109d2160a028c7d5206a40ec9e6810b208a18b424685010e32102420180508a8b14bc288854704a21f520ddc6170375140618887d506fe0e6419991cc89cf140411f823d1ce91296788823d1dbd11be4ed92af14c10ae6302860913b905de25282b908de05da15cc4a50172139c2ac851106f6434431c852d0a8e1f549fc82510571139e25285110a8a15641bd90d1059218e427385ea8ab313a427289e48a8b11bc23984e9146914ae7d59146894b12a425244ef89d212c2252c0b9094a13bc2468f1689df0d6c8c282a8894b02e438382a9076a02e2154c4e90a22129427785eb0faa14ac15445019f0a08ec74644efa06a12948fe85ea894b265c4f4902b13e1128627484e5244d0f4e0f1856c85a70dec1e942a98a221b42013c2a9004d00fe01f82d2893f0e3435a428f86fe0a3a0acc4ab02b10d961b284a485433aa4103838106ae0a821b9c37b0ab109061b9824083370c14664415786de128209bc157033502e62a2855b0a8a04dc05c846928ed05de23284e9145904de24f81370a8a05dc0c7818d134105de2a2817708db13a451c417782ee151409b849f037213a41b789e71486140427741778a8a05dc2ad41b99342137455f417782ee13a42a288c313cd05de05c846d0a8a04dc24f846115122b0c12e8a7b0a86186c053843102ee06e411890c70b42179433b915d0d45151605c84a988ca128a09bc49f026e173c254818f247628341d189fb03e6290a09bc49f017211942e784a9031e04dc4f444a98b9e12a21e4c3c9255d127e05c84e9093d141e1b080870de9127e50e8465143d0fd63029436817313a405c83a989b627aa0bbc543014e10c430d8176855b265c26e8a8a8473499c24f90f4817313a405c41cf877a0eec1fa4177855a06e205cc1cf0a8a17640bb80b90a22230c51c40b98bb215140e78177095602e42ec81cf0a8a05dc28387b1017a0ea411c89fc8a0f14bc2a387db0e5a141a11cc25d0f6202f44e9861b0f6202f411c89ba875317640e7854502ee1ec405e85ea8473029c9b24177934214441d489a281730dbc29785470faa40ec0bb87db0e5a1f5c40687b1017202f40b08a4d069a1bac15b85a504721e4434680e28acb0de42b245f784ba276a2fac4e913cd04de1b68511026d17ae4408a4a8bbf0d2ca5145458b9e1764254c5430e220e8c2a241cf943e278c50e85d90a220dec0e74137a47615041d185df074648ec2a085eb016606140c08331026204dc0d084a902d200dc04e45eb8bd60f4c50782f713f917ae12e83d3141e27f452289d30d2e09cc1b180a7252a49222efca4d1432281c17b827307a647f4059881f03021e2408592108bb351440c6818f28ba51440c785432476173c1d1822f06421c442e885d38c563efc349869113fd174626d8a548b9f150c2e7808c874715041d185d10142025c196809d030117462a083a301da050404e832d095103b61af810702d102362a086df246a149484792cf011a03b41d845cf8a821c443628525211e485496783b101fe03b42e5c1b7011a12ea2e4c6b1141117068ed89ca8b5f18c465544a9830a0cec25483be8ac705940dc41c7838e010c01f81b881170094084808b03710a0e288856283db122485d41d983b2081c0f681d7219a4ccc030828301ed16b6740823d1ce50f861f085e88b53476c507455586ae15522d3c695159d0a86150822c8b4718bc4f4459f89d251522cec59127dd0f861f085bf0981163e1c1932f2476162e19183988b0f158484040519d463b7c7798f0d1e2201449864583a3b62782022c6b9008908ce11985730c4104ce85891e905dd010609980408b0315748c5457da3b208c22bbc5130a22290a2bacafb1606488c578457384661674116456d804a01840474565817a130a2b1c4731101156e26d8ce6874f14b41d342b989ca2ac2094c1290a820ae48a04545a4761426190822f1ddd141e1b6938a8a0340ec1a683a489eb0dbc9c544c38a5e1d1a25dc653057908be261822f0975136626d8be8898708bc25ec309060a27d225dca09060e308a25cc3710faa3a5c3ed44b789f23b0214ec27905e5009e013829c895313ec04741b78042126c8ef40ad815a06dc11844a58c3641aa251c4e909b62912218d281057a186c38a431f882e0c7c218449986f202f41e9420b845a08c42c8820a853f0be42a2428586b63a9a023c29f050a0af42b080468913006c007810881cf0084073901c85a7252416982bc890729643178a4688ff518c6898a5688fb1c14343447986120c145004277871209da23bc4db176106a60d381a907e911d63588c6288a70e1495c444b8d623222221c70d215100ae08f80fb0055110628b851919dd10fe405903523fa329a21ec6930d223142200c3632885) (ReplayFast.packedGroup 6 0x8e61bf82ac84334c440c0412f870e06140bf84f7025d05ae0e1844909ee04bc988916a80cb03340328448825f0a5c09781a120a600dc0b54217a59e44b490a4051a306095431f805081cf423c04b921506ce14941c382970342067c0738611097507461c180a7241e0b8c27b85b70306031401b800c823b150c23f40cf869a0dc40e883a50f2e40d440680cf29090106020879481c70d4c1e54009801213a426d8a3a813b124c3c740518a0e19940ce4009801215040e180508013517c004908f0122038c274809d023a182428084a2823b136c529409da48a0272004c0e300120634274811d1452289c5108239143d07be405903502eb410c50f411d80a20e0415480e38012014407193e1031a5142071c009031a514407184e9023a02742e892af09b6202c9448a10823b210c2cf40e380a20d94004818d09d201440ec8a2901ee091c50485fd2442288206fc9db0bbe0fa2060c9dd0682272a004c0e309d212c406084e901c605d43ea9035264e002402880410b8217241a5826309720fa2060c4e901c605d43ea80090a2240ec98080b300a240d4822862d04aa2adc10385430536149405384dd086207bc3e7400989d2038c004408ba77a4d7a004c4b102ea1f5402887d70f6a085c81a93270a22086400485a920560b62004d08f01224b3c81a93270d5241142d8903b26024f34025810b088e0e04a0a852f02c2144411b84ab057621340ee808b01be04743a0874322920024060902b0f8a215452983bd07e1002600484190f1e10cc21b8681092e0eec30183fa84330e04a0a82070139085e1c082a882eb14bc28884b10a8d038e14480510b0613a4254817506fa14bc0b085110956151c87084c30faa1f5c3ed903b206a1ed439693cd009601042e4834b25b212e425e82870d56038c00585a90432085c963417586ca14440ba846513a505d64e6837d0a5e151c87083a70faa1ac44e4817513950a26028858309d21444254852f0a8e0a2414dc37d0a5e151c3ed872d0fae203487085c905361ac450c458380a213a49f0858309520df4297851121c210ec3588a19108627122c1c1d9013915de541860b15b115ce5d786051759158e1c2910c8ab719e433d85910c5115661b18207014e15ca26ec2070e35103e861810881ef0e141b18207014e41ac2b9840f01ee028c99244b5818e032c012449983aa438c8e4447384f2460c38a84698a4a48d42c28506851301043ea40878dbe0d9c1c28279068a08348c1852503be07740ce80870ac6059430a8288804f4c8c013871a86cb029c1b24041a06a4c9c35490450c5a40ec9e6810b260202cc223838527e607740ea941525920c9c19a81650082068425b817082eb40d481d8385282a4f349938447041e042c35481df010e05d404984b703390ea619386b51ddd0ab685492450e190a86103846883b3081c0bb8469070242248548359048e0764332887482ef029c15040b9937240cc4fd405180a202e40bb82ad13ce062c54483b5074648ec6028bc917ae0a7c5fe42ad855a04c405c42ad81720ea40bb89a102c20dec156924513a20814239825f148111ce92289d1242a03c429283590e0e42941d086f506fe0bd4884868b141a27ec139834f22e10ab61d481770172290c2bb82ad13a228ec1a9846d23a10ab605382e314760ab4236c80b206a47f451c42ada44627ec0f6c5ed0bfa486a0bbc1ed02ee014405c846d08e60ab491d85f3016612d44f0849913d112d62f980b324761564296862f096a1cac41087dd09ba2f6a2acc4dd180d12661bb91fe855b02e4028817703da11b415689970932423c9228091138e18244f48501a08645bc96344efa08627a224cc2ad03da27cc05c8051132e05dc23689eb13d208e6302816108e614b42888417208620743da880d04710ab6028818b03da0ab2236c9f103162a3c1da923b074630845f08c15053e2f420f6c177017211b424c85f3016614b416983b50746292c52681ed13f91266a2f8499094511b605c813107510a3e90a86df06b20dfc14790c326bd0ea6277805083db0d44a10417782ee02e409881ed07510f269bb817a83db01440c582ad02ef02e40bb93f9017205dc38390a507420dfc91a9281242a423c8848611012e43bc0f684890c96034c19b4177817204c40bb846d017215641e4850113590f2628089950792266a280c4990a0115662ac8499108626ea0bbc0b902ee04c61c18541030604c42db835907460cb403a858e82ef156c028846d031605dc0c5837b0a5a523c957880b206a47f437f86b1153d156e028818b08da02e42acd23b02ee210c91d8a6b23fa20dca47450193a6293441b85a888db02e41ab8559241e029c27b82e308da1404a2f80a705c6156c2f685fd0932293450792211489156e24c855a8adb01fc08b455b949a283c0f989fc8ab302e40288357241e029c27b82e309de14061c183a30306163c03a912c89df062ca2f446d814e0b8c1ab837f247640c44218399091211a410480d301ba123439d407180e21e92234c359014e1c6c92582e283730dec9a940518372014405c85f508d2143c2898ce7118613a452183b5134111a61bd846d0c7213bc86841b980a202e423481b913ce30149fc8a890e0e4bec8f08bd6837311a402880b903724fe42748a42837314043838559118606e22acca39157a4bec8f08c748a03))) (q (q (ReplayFast.packedGroup 6 0xdc4957880b102e40ec81a872d0726016c0ed94110551016e036899300b6111a154c2f5045e4fcc4cc425180da076e1af933501fe06840b741b9a0f203064d6853b02c20dc428f848f149a105c52a8515007a450c52d403d892a0b82017c02f143a274412e89e6805f01040dc802f0a3200f44f189c7069a182c1b886ed1016205c81a872d2536528c1f8923b13c100f637281db139a0d344e6803d13ae48ec1d180c1139608bc4e48159a7ce1e5201ec3b302b2272401e89ca83b70974957880b206a47f450f402f8a3209444f189c7132e0d341b8860b06ca1bb44f08571101626c44ef830d0a3e4cd41af802f01fe46e40ed81a084a309444e6899526564c6c4ea425184ba26740e8d2af04a2202a0dcc0410172496c51489dd01bf09744f940418172010406f81d90082037c0e882a882d7285452b868926e1037e0208a3f017227640dc816b14064f8452f9031142a0f2c4d4889701bd0f2e1a9838104874f44957416b808206e4121889702d5090e4d489d9069e0e049308242837301040dc89a907060f2c501903313810f2e0dc89a913b2010451f83cb14be27bc34986ef101640d4098938714ad0f2e0dc89a900824fe405c41b993de27640208a3f0372297c1e58a032062285441b926a879727641a9837902c2081434986ef1016002c1398243942a210c4e041b993de010405c87070372280c2678a150d624ec452441b993de0de40b0879b142a0bec13986b10a7606e440e87490f0e1c0c980824305990d961a5897681db0e8c0764041947e010405c41d7a8365042020ca2503ae0104103836514be0d341e580cd114218b452483710a6e10c483491c926ad0f2e5128a5f13520dbc07b843086cb01041b281d68083075c51289d90696010452f92af1016205c39694a3142a0a244d488af056d010651289d90696075c11b804101ce2854a518795206a0f2a020ca2513b20d2c4d4836f008228549ac941c858f4d8494c40419352075c51289d9069601045018369010e4d5c2dc4041944a0ecca08804114ad075e51289ef06da11ec4ec81d714be14642188a2507820b1c078832b1405075e0eb847b944a09744f742a9855227ba218ca2526b2419c52842c7944a0a74528935720cd0aa64d488c314910a9683d8a4881bf056452b40b981720a9406f82a9076a0a3c52b815914290aa606f89a9017228fc52e924513b2423c30480911492410c40e87b50bb6145452842a581be297451280b904c6075e92289d881bf02e406f825b054a075c4f88709281241544d58a4b06fe11ec9d841d784b60a940eb425b810207a42cc87090c4a15bc82c84f083af1c24163419f8e12482206fc0b9243e075c4ed80df13e2097451340df83ae289c13b89ab01be40ec81a93cd26024114993810b016618b435486b1142e0e149fb825b03ba147490a908f259e025c0cf83270551037e3ca80df282228141b489c283af075c24984311399124e0eb826304c2271a0ebc1d7139a41e44ce8a1d0c120df44da8a1f08ce41ec31788210ff619842eb94d683af09dc90a908f012e098c4ca89af09261e54a0889c902ca0da406581d713960954358907f10320002249d03527be274a23dc6b1142d0b1e32384a31e51065e2e390b104a905d67cd8e4b08523eb205cc17501721c320bac0b9147e297c52e860502ea0f9c4f78631032d02e60ba8493243e189c23d89d11482181c1a9825f13ce0e04163880b0f4602e2163d035207629041c09079134212c416393f3141911ee0ba921f0c4e124c25489db08de182c405903b206a068c4d593cd24d64c9c0858a170d522134529862b08f512a6249921f0c4e068c25484bd255e202c81a825f09de265a25ec6050a3226544e39047103a203437384b98d222752254c4f101e2068c1ac86050a320e0488c82f509524abc405903b206a12c44c988432066266c94889988963111c82286570caa3c3c78c848b03ea17ba254c1a3132a26bc1c088432066272ca1989c8832f3c940cb8f28894718c42d14497882e0bb2249d21f13ba2984249825f13e5124e1c09079135a27149fa90331432509c50344198baa175c1ee4175883205d452f8a29243e0ef613189dc82eb10641de8a25143a487c4e692af101640d490f89cd02ea267483c843184be278a1dec419077a28fc90f83fb84c627421dec34d06e24ce4131880b102e098481a872d27be0e4c17a843107f60ef41e5c89707950ef61b88263069a4ce44058261206a4f7c40b872d07260bd41fd8493243e272c1de8994892726a41de8a1487f710c41fd93f31352487c4ca443193de487c4e344199482289c52e841907d229841a6921f13b611bc84d89ab04ba41e44f8441994c20d341b8921f13b611bc40588170e5a09741c989f105ea41e49f989aa87f727a483c80cd039627621e5c3f123ea0f2c50a43f194ae41e44f643cba0f227821dec519069a426c1fa43bba92a29821d3ca5d14be1e9c51243a5842e1122147c525211e491414b8289012e0a3c1149187033e12ea073c6df248a0a24073420d841a00920b8c16502e103b61b180a7055a03b40b4920f01fe13dc19682188683136c53e42d988ca1592156c0a706c64e4c72e8169052e13f407f81e326750a76053830d036a4194419820900da059200ac255002a0a72154d12d2816042214dc37f05aa06fa144c0cd025d) (ReplayFast.packedGroup 6 0x196017846f00ca32ec65e838f2672202c81a8395155a4e9ca108bed0f5a22ac65a91f518c90e562378065197a32ec017838f0c0a14649cf87ec871f0d441a98c3524862e3a032c46f005e0e3c22383f51a4a2b5428c87ad1156019468f8c8d269a0e548fa43f5893e019456b851907ea120c4054065840e019224fc49f0a320fd4405903527be098c5d5449f84c62f02223c46f005e111c24f44b987223eea223c46f088e14641fa880b206a4f7c1308c0a888f098460f43d3814e0cb40a0812507a50e3e237802f09720e3c20c8627269a111c5df438f871e1066103807b0c010e3e3898627269a12a4792853b04c60e441c7841917820c5418d85190fda2e145bd865523cd12e6237802f0972127e6928c1d097a490c68c8c5b2446127c40544bd84ba2efa25cc07b0571125624a8c8f278d12c6378934e8953098c57544a38166080224fd03523fa3432249c715078911be017924508dd120e81a93df158d11be38a83c887c30f842f7446d84be2fb2032c8ab071201ec03244479a4a1c5c7928b5b07223ee418a831b191a064c62d441988323c9221bc06b004910c613c937e88330e447dc43fb84ba2f3a1f8cb7b020b097c5e740fd81fa041401243cb97662e1434a86728793149482b83c5a46a31ec94043bb97560f0c5b542b984c22bfa152d2d907260db4546425b85f649420e9c62f0fd9066e3498351006902762658a52807f14f4448402f854a008c9168023054a00fc01781a323f214f404e8a4114a626ac525921f14c214544ed846f06a6182c40587ed206a18b431c932723e227c43548a1703a6270a04ec51d0e121542017c023054a068c01f8023054a00bc4d08a39013a487c4e8409d813a290c821881d101a181c1a986ed0a2e28ea04ec53d0a3a067c0f487090946279c2fe8551208e1fe40cd402f854a00fc011802f243e096c15c817d0916045c1dd82b90a32137c04e43bb877629344d690430ff206ca04ec9a5148a02744ea425b8a7a0e2a01fc2a5243e008c15281a300460a9401f8a4113a2268451c9043103a203412f89e7033e290c1a983c8807f096c313803e813b18bc403403f813a00fc52c83c5135500fe04e8519057200fc4eb8483100e269a01fc5190a661abc1e280e1132a268c4d287e906a6105c3178e13007d02765268a5b135a295420b853702c20df404e43c9a3a228ea1e2c37d05da0ef626589d481834fc406042c586fa0bb20cdc461091619842eb8a2a807f12541624023804600fc0cd82a4867b18b43f642ed906e4a6a0cdc48f143a496c514817d14460bb44ce907913c60dec0cd42ed86fa287492d8a291446066e90f89cd06a64a6c40e880d0679030628c92af21162722011c03f054a008c0608a3b014a290c83c89e708da4c6a060c9a1147614ec1b78a39018228f429e80f914864c6c2d9880b141a40ec81a91fd25321c044f386a90c5a26e41c281d5033503062658a3a80470a9490f803f054a008c060425381064aba060c2ed01820d3419e880b04a60e9e29e833f8a3e4ac2129d03520760dc494d89a713da14ec993904524d61aa43168a13070a26fc0ea89cf04a602cc19f83c88183496c06042ed85da0d3419e880b206a47f41b2c25d13a50cf628c92af09721baa176d25b04ba2772170d1fd0eaa4a62149d391255d00fe152921f007d080620b862f05d906ce23885d70cc100fe152803f036641e417089f0836706cc83c82e113c506ce83c826305c2271a01fc03f036507be31887ec807f00fc15281ef13b6147c513860b069a1464957881110261e0c3db8a4b082e08042308437012205bc402835f01e22814349830505250806372913a83df00fc100899d139a07bc9574201807e14641fa880b206a4f7c13189d2807f00fc0d9ca1d07f6290201fc03f14c20ef4514403f805e0a9401f8a4b135606cc24591d5022d06ce20b853b02c2289c1b8851d14a602748a18a58813b145401e403f854a00bc01f89cd0c12287c233862f133a0df483d88210ff626d433085d70ad900fe1708263138e423c06d837113a641ec40f872908ce18bc20b91f7016614740d985fd246a027401f8251135d02762fe82bd0d16147432d86dd0a9a14f404e41b393a606cc2eb856d135d00fe17a908f007e127c11781d50402095403f83c5228d0b8617085f7144d0b86130825f139905ae318841708ce05aa154c531082e118c39e42a59382071603f8a328373072412a419b939e094c059833f26ee1daa0b3c4fb02ce059406381c483270dbc0b08273033505ae05e91f6808306e402083e70e1a28fc52e8a4908ce105c020838d005e064c3a890f10c9206e41c0908905ea08dc4ec8609242a05ac44b844905124c420b5c62f0a6e26a41be904323ee207c41080bb0f121cac3fd89c108b61984421919f083212ac0b541b993b2297405cc25f13dd010605c8041144a297451f9245241e0e9c27b880b038640d44d4836f054902e65128a5d04c227ba020ca2514ba098c4ec402f805e010491680b8813b1abc4eb405b8a76058404e932c805f010490f8041017200bc02d9079134214ec50e837124b6290c19e8a0d14764c6c83388af1015016e247805b139a496c5149079133a0df4957880b0a3e40d494d91431445016e02d925b13ba146483c89950a7615c419e89c913960da44d7405b869641e428f925b0372)) (q (ReplayFast.packedGroup 6 0x2e6038832126b2071c07380b9186a280c6148a970696073205cc04100e2071c9ac832101ce02e409c80e7069e05645528aad06d64fb43588795206a4da45634159869e09941be853b18ca241c8348157072616e4087810d0f2a31fc81d90350c6a18dc9809327016e116422b86ab0352001c79b848d216104e65128a1503ae26a205cc071038e4d6419080e701720fec61a40e78a4a1b7c84792cf1d960a1410f854107620d1c77340b988f60d3c038935901722a945568a8d02b24fb205cc07104ca127c12e8c6480e301043cd80e700e206cc4ec80b903120a2454040b980e206cc0e2837116f60d244ec8303064e02e41fa8139150106ce0e281b300e20d9c144931914e2062401141b3869601c40e2828926ae0c9c1b883f514e101c603880e7838a2ca2038c0e706ce4c640388022834f097457f40e7838a4d5c02080e7034e2dec5b58a8106920bca0d3ca7106960a943ca903b26022bfc05e8b48820b06240ef40bb86fa40ec81a9301279a02cc08589cf26ce11ba05ccb7b07662ee2038c04101ce0624038408d97da2ab44618ca880e32a3412e8a8080cb3ce4226404180822d6c03d804114ba138c68c404180ca0d6c020807120e62bac032807106b6446417a80411d4e41cc10d8b11163a02e43588377011a207440f87810f120b3c08584490176108c956408da3ea4c9c5aa932f14e101c6038808c817729c45888b1d02c214ec1cf40b9962209cc58e407180f601060328071008214941da9215051e076c07f80c9270219fa038c06500e20104818855706b6446484b908f28e602442fe8a71163a2d0c5a7837d0a761ac428a86ff103a1ed42ed8b4880e301c4046c6a115d501c6020852504a1011e185827928ea17a497885bf095d01060329097008e01042718bb2808f011c0388897089202349889214811b01c4147806480e301941ad80b9008e44640388323008213ac2b64071808e01c4317806506b64a345a4407180ca0d6c9468b11211e02441ad86df168618241a78a71114a2d240b0904506fa119c40e8821092e1db43da87fb016602ec05b85db086a06cc14d85150406089439081a7262609d4038404780ca0234147804700ca02341c1835b0b15011e032835b011a0e0c94686df242a423c0238345045212ec8c3408d811a2a0412f8a8c811b02345d28b6b06f205ac5d5408d8d420104032835b251a0414234808c837b1f4c37f410596f62dac5c282990d62207c3c48342811b0104032835b251a0eec82286b1103e1e241a183f080cb0194046852506ce4c6408281bd0566161463283670a4a4d6438a86b10dea442416f41bd944a319461a82f906ce149438a83210d621bd40de82df85be3f02082c367263204141c2847306ce4c642494105811a11b45c740b9820a02e429283a303b60a5c142410581720b94082932f06b63a9c142410581720b940468c35020a225c0e18449115632d4293810b18ca32a435b827306ee18bc381807b103e511484342e581720b9419783b505090cbe05c828f05cb02e41d28105811a2fb438a936a817304140468b8f06b602e4172907315d50b9608282e51501041605c825902090a1636093990001041605c808d020a2ab41ad825f151a41cc538410581720414032835b070241cc7538b11069e498458e4065828a496403241058d420a1405c83a9063a041432383bb05f611a4774428581720a141d440b981722a044ec82e5279602345c793f515d50b961ca8b6a817302e44d481df89c62b2a05cc1df065e02e417290970082155c97d8b1c865f077c172832f25f60eea197d097005d02e617281df0172425c25494290dbe0d6c1c09215008e0d1410184a906fa05841a784ef04e60cba277c4a9097b138c64144a98702280ca138a1481730b9405c825f093f2f7c1328bce88d318c4a0642e583be210c84b804109c62d3a0efc08d144a2ab49ca82e5011a2ab4512827906c2023429283a9070a460c9d68cb50e2a4a042348507234e1aec0ef82a721a50ea6046846c85cb02345568a25186a0b941328c6485cb023424f8aad0e2a0ea42368ca90c5e40e4794935d016641fc83e810b23920b9435d846e893f2ab451293ad19690f5626b847e878b0dac0c483d4811b0f14046925919f90bce1798baa85670d8485040fd81fa0aca05ac0b7016a302a24cc3051621108e34a8b4e878b02341b3826326322e921ddc25f17bd02361c6842300ca05141dd83c526b21264646808d15a912661c6842300ca05141e293590776098c5c28a81011b1c543589281011a485436086131f810f161dd838d08461c5424c8263078a2b5224cc38d0e2a0eec2118a81078b149414b81db0789120e5468563152d0eee1c6842300ca06241dd848325f63232241c38d084601940c483bb04c64f2a1ddc483071a108c38a83bb177e316c12e836104f230741c284988777120c1c6842300ca06241dd826316f60da425443bb8312098c1dd4499a30611a2241c38d08460a1c249446f870a12620e3c3670a4a4acc0e34405a78e1ef4154412982522f1a179c4050549079e0f382f2888f507c94c4431879600ba1fac76107250f2e292836702da026c84742418a4a0d9c0b680f1170a0bdc139834904821dfc1e5439591862eaa032c02f00ca33f41ca83f5083230021fac26119450e566518cfd04c62e921c7c30f0861) (q (ReplayFast.packedGroup 6 0x29520fcc069020907861c081be831718142ed416b89f249a20abc65b15d9047610693c0821f05940b4400989a20022071c0090956518a004c10f00120474071924320620d549d080a709d2296c0b48a13149e17b42fe922081c7065481883cf09d2275c52d8a1301c6293a08ec009021e030405c816b023a062c0ab92432689055e0b5818b03c2055c0b5818b04b207864eb825f14b10476060810f0012150c0f0811d06320e84386907106760d54753861f0d82000422582830871078606080b9021e00240b5837902c20d540fc8229063209641418bbb1a460814081849d01220782114c4e9050629620fcc0c1021e002484b8cf904be2e8a0b5cad302d6097c0fc41e1a55e0d4c30581e08013048c004422589b6139466b421589ca2e5a004c10f212e00220f7c073086d0786405881300161dbc13887f50449043e0e280c1017207840f581ef042a063428882d92486043a10ad24304ba29fa0fcd24314fd07be28884e9134e063416c8a4683d70714a3041e1838a01a40efc4db19dd075e26d8bb6839f48bc06e415f82be38f20e4c5130a1e2b3a0e3c60706a607ba0e2c35f263206a609180088333136c681416b89d2269a060c0c109b62f2a093c27906be05aa060c0c1024e065e9218195a0e20ce418c835502d701ec67041578a864e8a093c0b9024e13640c68544824f049c28980cf09b1049e060825909b6305a060c127033102e605c80c1032a008c5e2932f0351049e0348009024d03060ab8195018203bc0ac932f032e097c0b5419789a231620cac0ef032e425c0abc0ef0172055c0e240c1818203bc0ca932f09a2136c6284195818203bc05c8157803e30cc2638c308183071407780c1032a0e0c1ab83990012163c0fc8766818307149fc80ef212e04c427489fb02ae28041bd80c0838b03bc05c84e913ed03be01180ee836718e42d741398d5e11d2077c3a328c502e607781390172007c0d4c4d11799066627489de817303bc05c81978012065627484d1140104e60778139003e09740ac816b89a22de209cc0ef0172002427489fb140204e40ab924504ba272205cd259071a150c388816b0172063c50084cb13fd02e627480b882d70e3491d822f064214240c785d3140d05661e0920f080203ec27d83d282af13a450341398a5a0d34a108a0513fa0b4c8fe863901662074410880d0e564abc15489c913f2123432740ef81de008c221412789d213444f6410f84ba2ea2077c02301dd04361c38279061e01ec09340ef820a496407781058012518a077d02d00d213a4004810501de0b8440e880d2891041629483de81df0e8ca384023a0ae12740508097004502e65038513019d02ae24380ab0c3a1b8c3b340b7824a19fa05ac48701520372051c07302ba103204fc0c7013d024e1c38214810f314c7df407196520ae45ad404b828a0f52020c37d02d5008e08d84f909ee060c0c0833901920cb40ca80ee802b49140388361263200545d984e3010d00560388041079e021c00a814500e214941d181db00da134a00ac0710082005405a8bed00461494940923503b61a6c34c80cb0126028c0f04023802a02d45f6804b18ca2ab4358853b06ea01c41b080410dfe207c41187890e9e02dc011935902220b3c16885250ed609c40e481db016601b412a8325096218f431f819c816f096403840b5802a012c6328aad0d620dd404381110a761bfc6548823017a1d3c3b5408780e20964017404b802a012c556405180f64862025c07104f2328c1b080410a4a076c0258bed070a021c065805080970814657851506fa0aec0b08ca9017247f200ac07104b200549ac8023020a4d2c1a583930f2a1e5c81a8139206a1ed481d834b02c24bec98093cd264e41140cc8c790096043435686ab190631fc28a841708ae02dc0ac401580e2149412e802304a24d5c00a818914e10056020807106e20d2c1b082870dbe0e4c3ca9035016a120c5638a8d067614dc04390690dfe18b43548014816b0d2c1c987970f6a1e5481a903b00e201040b0853b02ae4c0482293270332043c08680b5010e16e205ac5b11802304c60580b50d56145420b845702b318d40e79267044210ca09ccaa50d62111a073c1972179039606392c88173105c31c80bd0a76207441088230efa1dc4395874f048a117422f876b08c612cc6a8407180e2051492c843080e3010405c8521005e039c0388b8527f22a0408887070a4a45ac1f39281246a4d7c9fd848916d643bc07286b1012642ec755915d047a3b12073c0e7008202e40388521005e1c1c9fc852522d60f9c94093fb0742423c96780f10d1643bc244912d05ea025c85d8139152e2f3c08886b11d5608ec0698e6282730d3c13982950efe1e1409c8a8d0d620d0a09cc2050d620dca073c041017201c429084bd005d02e603880b913b22dec5c2813901ce225c08a8bb881cf01c4073413981722dec0388b8f04822daa073cb8516f627645c78a810312075a05cd215259e02e4073912d0891039e07381a71651039e073804100e2071c190928121de4ebc2f28a3281cf0104038935901ce04e463240e7808201c49ac80e702730c840e386b102720af49fd82671e7d04e619081c70de219bc0f586851f61039e12e8bde817302e403883672632008c0738c3503122a5a073c34f020a31945568caf06ea1ac434a87d3264d) (ReplayFast.packedGroup 6 0x15446278bd10a7a02f431c8c5908a22c4c4218c2a8257002462d851f241e2df40e48a05069604ac0e68c2a82570a840958c5885430df40e48a05038e315418490670542317a095c009054a2f4462d851f241e2df41a5837d039228140e385350e9e208c0958b12854b002462d851f241e077e12e8b7c839307240048c5b0a3e14f4152854e838f002462d851f03be316429e854f0552071a0efc2b3140a0a9415581df0566281415282b9186e317c15ec03918a90ae61598a05189e0d641f391b717a2162461542b38012316c28f8189186e0d648fc82b30aa22e1c627853d17a231642c491e118550ace0048c5b031230dc1be9097188e0aac5be870918be0bb41548c588557002490f8c5a8553002462d851f0a7a47e42a642a58012316c28f82a51532071c8fc91430393072462c42a58012316c28f8c550bba007c61f84c918b10a860048a0503120c2462d853d0a3a022c282800918b6147429e920f16fa0d2c96c932d0f29071e62a870f038e31640048c5b0a3a450c62a848b09be30fa0e3c37d0a76058492c81c7188d0a6e62f869118a9003e007801b0c1d0a662fd8f36851f1c3c278870c85070a0c0048cbd0a7a147c9614283850632e2142c009226232f2141c4cb19650a062cb92ee84eb0cc48df42718b1a087c1108e3684cf147c99a41958b7a0652132d37b20f647d45ec425980fa17ba128ca9123f909160048b7b1782488c5d942398a764cf2115c22b152a1a4454d422b8d26169a114c2290d0a3ebc369901684531a2c36586850db23ec210dc6090cd5021e004862b010d08160048a7083f3002424c8b2883e7002464c83051879078e0f18b530d262c320f1c6910d2a2c52030c36303c6018411641d78a6e0eaa046c00901190096012838e8393132c62a411f823e2dda0e3d247189d07162658cb0831f00242658d1a831b4e443754105a926181c3028ba081bf0bec9f340cf80124e6205cc0092116488c28c8cf0813732a4004c1c70172002406781f3031e063403480df0136086c4cc40df819e02e481681c7001207cc0c7818d01be041444b81d713ae098c1024105819e07cc0c6818f0012517206fc0df020a07140e480b9019e40b400481f3031e27ac12e89d48393002406781f3031e488c34b880b102240d43c191fd03f1071605c80cf205a00240f9818f06ca27a2082c0cf017240b400481f3031e06341c681c504ba265a06fc0b9019e40b408281c7001207cc0c7838d0392296c4ee889701bd07ce0f984e900122992112c3310305086e44b8a00842b30b44218b1481171b7c04540cf89d2033a102c9ab112e2962067c10503e6002410280cf28a10836862867681d303a408441f9838e02e44f684a7247603c433989e083e7425c05c41eb8b860bba0efd2590791075e06680b480af015c05a41c9945206344d641c789560024a3141c5932a06344e64105a4b202e600481048137026c05c89988353128c5e34009851600220cac3851d91011e1aa804682f3145c9374177a43e08e2018c0190061057e08e8288824f05dc1504125894228ca086d243024d038e455810c818303045e7409b850e038a018c0210455008e24280308013002403e8124801301f426d809b257a00240d4802309ca31ac0f98cd88047026c01184db285e057a011c07d0136136c011831d02bd008e00480230136425c11283cb09b606a41ac911909ca045ca278179254214bc1ec81c717dd05e608b8aaf05062a1a0afc4e51665047e1a992af23a2310a057ccf309be331204dc09b00fa495204dc0af01360f2c0ca85a503ad02be04d80230681026e05783cb023e14bc0c6836f038a4abc0af843b1016118481d81790166026a0e2c07b09b62d4a04dc09b01b9047e011807b023d06a62728c38815f002401180af079651340d484db0b4a33d20d4c4db1885057e1b7818d255e182c40592d520760bd40af41998c16348a0cac009032903be077880a815f01ec05784db164902be98c8335094e03ec05792590152148c01181a9038a0dbc0e48215033202cc25a84c308c201f4035841d01a507261b7852f26320cd425380fb015e4964054800900f6066405984b502f21d24406825d0ae907160d484a701e2496401180090392071453b832b150907160119259039206a498c8335094e03ec07880af0152066425a945b0656097406041a9a6320cd425380fb015e02a4011818d00f6066425a8a628333439c21b419589b62dda095d0450c5a0a02077d03b206a0aaa05bc27305ee44a2015c21f1f4d008e00f8329023a04ac26d946101de00ac2688023176100ae1c1835900564b3c1e3832d016d04ae00f811d09b603bc12e820c81df134460840239a2e102c41b8cee801301a40828023038a00240778069031a06a4a304121906e47ba077c195212e0412004c28701de002203cc3770401009618d8279024204ac03c8025018e4cda077c1f9033203bc0e2c12328dd06660fc812700f607ac0e2819909a22c6a0ccc52f09a207140fc90570a1a040c25382590436151c0cc846503bd086e3eb87db101a1cb42ef822883d707e410d81ea84832eec2168bbc84532ec498d8bbc824f0c3c09342158a26143c5db420d89a211da092c4db0429047e26d8a6c823b1124092811f115603341c4807300f60472013c385040e009a067c4db019e2952102c5130a1e))))) (q (q (q (ReplayFast.packedGroup 6 0x64e26584d714a6132c03d8b50813b02742658d1c813b079c108809d243e0e340958f910c4e18ac2658693060a33cc5da810503263ed41f4831516a1084695f8069005d079e26582b2838706cc2669079243e305412e8bb48367133415941af802a11ca0bfc371058d042624d810882730ed42448431022a0e1a079c0150e19017e009801502c61934389805f08d2191c0c0902d01e504be130847480bf193400a8713019a0e2400a805f02c6225c0d0812f02fe04e498884a68273193409c41a98706068e38685cc830306040d140f38c9a1244079900a8347120c13083728303097c13182d0819f1f7422b405f8322193402f8181002a1c3406740f584be0d1a067cbc3287e0e8412b80f5019d0606326816300be00543898159065204e6254862709224024079c46b08e211b2067c0cf0bde406a02fc0f303224834009804f20f219340d9864700be04e403d85ee82731b0409c901282c7058c0c04191978e04a4062849b03dd06060c08bf703222e6c0d0c1c309ee483a0c8c01304c64a1a0c0c01304c24a1a0b1c04f002603cc12f8101a43e2e22079c261009d02fe0d7853f0a3e089c080832d077d017e05f81af00bd02fe02780130bae098412f8b8880f32ef48e88bb0809f004c027907917d2013c83c8263243e2d9a027c04f00f20e6c017407980f2132c05f923b009e41e490f83a3011603cc1318b6281e703cc14f826316c103ce1318b6e81170e8c28f853f0dbe49649af808b0b96423a05fd079243e098c5b4407980f248ec83c84cb17d501e683c853f17a602fc0c080b317ce01e41cd8be4817f02fc83c804f13c60e8c2668bea817f013c83c89e3178a03cc5e982f9042e05e4141404f8652013c83c80bf003e2ffa05fd079034213241488bee809f06bc9069079009e004c5e9826300be2d8a027d0790c9a191c02780bf003e302205fd0790c9a191c027801317ce0ddc9068265103a20343d38c0f0a3a177426a8bf0809f0ddc02781a30946444a027c4170a6e18bc2338377034214540a2817327be098c100882101661cac5e3845b009e06a424a81631b26064439c80be835306bc83c805f16d1068e317846706ee068483c81a303522faa0d1c4170a6e1454202849517c6122c6ff41a1a0f2301c83c81a1241a2f6c1bb84d518222f1c1cd80b304022ff20d0c1a120f22fca0d0d20d20f214fc326848b058617745fe8bdb0a3a154c1bb870f222602cc1008c06830704145db416f81e205e209ac599056104c60fb939a81d715dc56140c9a4b60052009c13100250076265843a802703ac009816f0cfe00740648227026905be00980970142046c09ad097005e068c025401387060d640b4816f09ee16dc0c180c5001a040400940eb87060d64075816902de13dc82885b7030600dc02940eb852e057c1ac928d070602840d080a7012e04d4075827f042215bc2b386bd03cd03ae1c1835904f216dc0c180eb001a0d1427e916a84f30e0c1ac84f70a06430c8b5405184f2040c921835f00a100961c88155002a03dc01284998e2218ac2578f2c82ab023401783d3060a01a41d8408d828a127c046923b061212ec205408d86120f6418383a9028a126424f815506d2023225dc4cb086d12d600a871689670d041a38263063112b622c92b724150e962ca859b0cf90af616c860505c1056e199938c8147056c051422f8c0e0dca0e4cc150b120fa2095c3a502562a640e48c5f03be12b461b41df8392317c0958a99074a09dc92281df17a107260e48c59074a04ac54c81a3057a30da0e4cc5502562a6491d84b303921b941d281a30c5608bc19086911f7d12ce37283a502562a640d1870e801300249c14469801211a2038c00900e1069e00481a6802b002400a402f801200ba00bc009002d03d600480f48963002434444af8012314a254c009269912860049438893f00249ac449980124d5a24bc009190d124e00489a8891300244ec448380122daa23dc009151911de00489ee88eb002460f447380123492237c00919fd11b60048ce888cb00245ef445f801230a222ec00918f111660048c6e88af0024632445180123352223c00919e1110e0048aca8877002452844398012320a21bc009195d10d60048c128867002468d443180122ee2211c00919b510760048ad0881b002467b440b801232d2200c0091a3d0fee0048d20832300240c843f580122b021f8c00915490f7e0048a9687b3002455643d580122b521e9c00914490f3e0048cbc8793002465143bb801232ea1dac00916f50ece0048c448763002450143ab8012315a1d4c00918690e960048c5a873f002452b4399801228521cac00914b90e3e0048a5e870f00245c2437b80122a021bcc00917550dd60048ba486e700245c7436b80122efa1b3c00917650d9600489c086c30024588435b80122bfa1a3c00915d50d0e0048b1c86830024594432f80122d72195c009169d0c960048b42863300245ad430f8012343a185c0091a190bce0048d0485df002463f42e580122d22170c00918010b7e0048c1885b3002460e42d38012302a168c00917d90ae60048cfc8567002468c42ab80123232154c00914910a960048ac685430024626429b80122b5a0e3c009199904ae00481c718b6147c907812b186e425c15087090536189c0c3862b1e410a860048c5b025630dc8fc851f07ce) (ReplayFast.packedGroup 6 0x5bc23b84e30869048e23d853b0d260d4437282d10e220c140bd847705ce06243cb857120d2203428c862d0dd20b842fe8123001105ee168853b0352422c9f2819b02f6202c23282df090640d4096920f253213e427b93ea8353145c21a417b850e0b4418286e527ca11940d38315010d05be95e843528821192093d1fd05c9037e926827480171ac41bb82fb04e640d43c280df00161bf4166847b04060792091c4870cf1047e1a6835306e5046635884388227071c94393d708b103ae00a80bd071e01ec19740bd802a03aa028c1af0226014415580bd072a0a7c1594113825602f41ca811902260eec0c483d5074606cc2004113823204ac00a80bd072a044c09141198256046400a811f024706a41ea411f817a0e5402892fb055504660d783bb00a20aac05e8395075a1e5481a91f1061502f605e811902560c6c18c41198246046416c80bd05ea047c1dd825d06d5046602882ab04e60462091c0bd063a0c6208cc0bd05ea01441558123080244a402882ab0216046422483d48247005411187ad07aa06bc02882ab077616cc159411f835e014415580a706c605a40b782b2817b048c08f8123017a100402882ab024e0dac83a830b070616241ea412780a20aac05e8401024606bc1499097015d048e09180150e260eec3238009024d048e05e8401077614cc02882ab0d6e4a6440e880d035e10641b5817b052604ac03480ae817b014415580bd05b21eb41ea8123025649b40bdc1af24460aca08fc1e105b102f608f80b3178e0f5405e830a823f08dc0048015046e191c08f83d5265e0eec3898127897209e208fc015240a02341dd87130971023600a92a280a3047c028837f037d014600a808d023e0eec09383d503120e54028812b060a021a093d23b03261002089d09703890236089808d0256047c0d783bb060a07c2046c11f00a20e5400a808c823f044c0bd8395024e047c1dd4127824e0e540bdc3150631049e08983bb002a0f540c4808c82270054089408d88e6044c1dd808d023e0f541b790670565047e91d81c30801044e38691e08213115c08a840a814701ac0514035823e0ad483c80350d52425c4218127042a042408993270df629aa089c351103a203499c87a315c9042610a8843056a0e0482a90790212044c53a410987020d6401a908905ae460c15a91c50142025c16e851f09e24af484b82bf206214f435d810908421904a1a4113806a0e0484482dd257a425c01782b5057e415408984d719f5044e354932710461d3c1be853b0fd20954059817b0402044c6854215856a0e0484b8843057e047c82a9079006a1aa40578b5f06a21a4c28c86eb101640d49938a72823f40c41c082b520aa0aec10a9031212e4af44218127005e047c8188297056a04ac83c80350d524c9c120411f903a2034271811e852f0afc15a42418df62a4a0a5c105285a0c92082c3b5255e0eca074c361060e0d9201ac0e9002a00d414b8313071e03ae271843281d30a5c18980e9212e00ba074c38120aa00d414b831109c62d4a06bc51d002900d606b82b507ce1c2c14b90790dca0c441899031024e471484b828f0a3e189c050802f01d204ac05783510d2614640a580eb006a04120a5c62b225a052a082c0af0dca182c8a1824081d30a5c1899097005e0c4409382b507ce1c2c07484e3020903a60748693056a0f9c37280d7052e0c4c84b802f0e160c440938627051e41e4818912b0a7a4004315814b9e42052c75f40e9856a0a5c074880b206a0c4c84b802f20f240c415c84e315290ae61899097005e40c482184e3189503a681882b507ce035c14b8311024e425c372870b030e189c07086af0d9644ac374853d06a62de206bc29706260ad424283e70916019c38585490a960e5c3729031238a0a3c04b80a101ae0b54107842101d2142a15ac29706220c4c84b82b1805e138c19542ad89c60d9a14bc38521110a26144829715de2d1a14bc6070c0a2b92144c0af15da182c5af4219998e18245cf413183fe04c47b6418f85fa0c0c22f414d87520f3c21b829f08ad05069058693247d04be1a5814d0725021e388808680bf004c02f818102b20f0490780a709ee04bc15683a3272603fc10c8053028104be326801302b240b401780150e26055404383212476012a02fc12f00be068403f8346825f004c44b805f04c6102c03e83d3025e0a2422b412f825e004c1498115079201a41d4412f802600541e7812f002a225c0c783fa85230b44169847508f611941a6827f8a720f1213cc6470e263ca2132c4f909fd095e929857e846714eca1042278786324a10bc19319b90826004901483cf0cb488141c989f6445204cc4b72285023e1048099011e107c11941c5844e079c0e481c5031247e41e68cb683cf07240c481c503ce15ac5ab81c9031207140f3856b042e147c113c4e30565085e953831883cf0eec01f8cb6839306240e484e3196107260a2817301e647e481881c902fa04fa0e4c1c9038a03cc384903107d204448fc84f1054e05f42258d230d8234543488ec6839303cc384903107d204448fc81c9084a161c9df80af06023abc90f82b50c4e0f4475884271d59072628f805903b507160c480af039203cc0e287090996347490f82c5176907260c484cd19620d542678b870392341a057c1e70572147c8a1848b015d079e67c84cb19e5)) (q (ReplayFast.packedGroup 6 0x2968ab820c8117022c71d821f1ca9022e10e82211e9d016e1cc82f7076100fe009815f071203342248897007e061427b9311266900fe0af811d0892042c44b907900b641e444b803f019a41e444b8145034204e402f8051016a063c07583710712061429384490216022c24b84cd0871022e045840d07564abc139880b206a1e1438082cb0c5a06e2045c11505260eca02dc3b107a60e6405b839e807f04241d4403d876e0002012c35f02e1007e2758000802f0ddc0de40018002425c00b8001250e496464e8069185e1a4c00f8aa7022e12146498c950c56488c0778f12803f005c000839b250d000600b8001022e004c012801f19363244649921f20f2123c0528b8917c6094c14240018002005c6498001007a005c00f8c9b004a423490f8b8917c6324401f8c970a7a03e41298c9c807f005c17686af193a4ec40528aa6807b005c0008c91004a007c64d8c93082e41e4553837d0a760584247851f192a14548a1803d192d000600f8025243e00045ce80131572331401f837f006a41545fc81d119c900fe00f802523f206ba000c01f004a47e428f870b21524a9c1bf8000804b007c00b9287198601440098117251600945fb8381002a076415a923f173600fc1a98242804b330c012803985160492012c017250e005491f80132516045c0e88b9a803f007c6618017250e004c94581170072007c00b9287004a155c7d9403997ee0f0c0e34025803e482c00b92870026045c661864d0072009440588110f06005491f814106a2016c15a84ad034a137431380ba80b7005c943903500264a2c8238bf6807318140e14025803e4a4c0e1401f803e016c00981170072009432680bb243e189a00fc0e300b6004c08b80250a3e415c017801f155e022c4068112803f487c071805b003e147c82b802f0026045c2788039004a19343138101101a044c5598a790d223c8412f82a71ea62a1a089d2fb04fa00fa080d2af0dce1a445cb40e380b6004c08b8039004a193490f862719b202ec2718210817718ac46c8f208117007c37386911981016e00b8c91007232740128c93002e487c5c492af10261edc405864d00b62a9c0b085190a72119c18f8c9480b7005c0cd40398072193400b870900b6066c08b405b802e00e43848c910c9a016c5f1819b044e2a9a02dc039002e1c246488277154e32540b99282804b00e40128709002e32443048100804b487c01240398c9a487c01c918d02c6045c32680171e5218bc16483e7192500e60b18117243e19343138f25004b086430286071725007e28b85191981005e0128263002e00e4108921f004a007c5b9834920da2e5201cc02504c6005c90f84e3172d009600b8025091e4a9400b80390a7a0cfc012403980b6007c045801f002e009402d848f06e202ec01c8a31055e334a01cc34d003e05ec01c8a2e8177005c8988aba8117022c59a93ad136d022e00f800100b6022c66f93ad146d022e29d805b003e0d340d882b720d205fc3ca86af207602ec99e823f17e9016e012805b002e123c0be807b0365016e00b925b004b007c00b8025090a02bc6678417042e14f40458ab90be200bc66b851500b61e5427a92bf03bd022e10b8017003e0e3483c923b0592191c01f8191146a0bf477483a30641009610b8017071a0bc200fc01f022e005c0a8853f02c603e410b401f822e005c00f808b02a1005e00b8051025209845fb841904c62e6a00bc015004a00fc00b8025007e0bfc00a838d247e0d340894025802a0e3491f81e501c64a2c1b781c517ee00940df41c5838a09745cd40e3825222ac07181e117ed07960e28b9b0252045c455825d17ed071609481c502b2045a0e2c129038a10645fb41c5838a07861b68015071a48fc0f981be838b490c094c129002a48fc08b8371071a05540dfd06708a104a600a8151071a04a41d1849882a3045c00b803f24760e34094853f0a3e1534960889a825348fc211803908a1005e08b8017025205440e2921f037e097412d8517172d06fe83c89e5003e06fa0e2d07917f6097490f8b9e82a3005c094811720f2487c0a88bfb04ba2e7a0a8c3490d620bfc1b886930fa647bc276815124c5005e08b80172452138c2284017803e005a094c11702c6071410889f91882077c2478c39007230ec1328128838b045c0b1851f038a0e8c10b848f223d07162718c3882e714f40b981170202325428a912b0a3e123c6808c9319361c3c20b8609211e016c04887b30bb5070e00a923e837f2fcc2658bf483672cec5998039166906c61c683091006416c1b489e5118628b20cdc163193506361a0830306c105ee29986af061205fa01fc03f18c20634634803f18c205ec639845920f22f541a6825118d505ee22c817b022e058c0528c7082f7116401f8c61033605ec638419b807e066c630403f8026045c22c81b10e16123c01f80008363425c633845918e2058c08b8a9d03661c2463985190c0a487c5c0835303621fb20d9c3e717aa425c6338163153a0f0c634418d822e063422c81af82fa00020cdc4590e0a14740c68459254e00020c6c459091e31c422c817b84c6487c5c0412f86e204ba000c6c1247a00020b7c0150e21048e34983510dca0a1c0b782d102460c140cd846502f6007c0d4818d05bd066e91d82df099610d20bdc71108ca0c84358868282df004c23d81730246) (ReplayFast.packedGroup 6 0x16ac0a38fe5085e390c7148e570f9a38fa014c5e10b2207fc01485e3090a01ec040c01f005d00a600a807b011a1c5c0aa8fb88007165c2c885930bc2178c2ae8091010202bc001842702c610a40bf87371e9e3fe472a81ff03ee03547828fa11efe3a241c88f5f047609243ad400381221784001807b0325000e0ff81f7012217842f18081015e165c2c985910b2a027405a81870af6022406a802900060e847f18eff1e920c1c1c8821f020102262ce85970b2a1644044842b038e087c5d640899e8e393c10e8bac8007035401480031f8e39fc77b8f750b7601548c040299dca3e4c7b58e790b76015411d80c303121de2001c0031dba3cc41c8821f051a0404044812a8007035405d8ef11d9a399c2dd823b1002000c01440bb81aa0e4405d826d0eea1dcc3ac8649233e52647a140bb846e08ec0a085ac816b3f7c7e5842b03fe07dc7288efb1f323ddc06a83910b7601544048e82813b178c2ae8736812311842ca85912942178c0c580bb012211b4230817c8123178c0c580bb08da16442ae85610d7a024432e80e081231abc0114089a90640ca040c4610b2a1644a5040238a3e483c011864d013a013c84a80130122020407d80b5042240c4360864d0c4e048c1a9842d0882038404480ef019103ee5d48ba314fe2ef458f813c8103147c8b5920f03d2020406685990c4a15bc8c840b58046013c009809d0c9a147c907862701f602d442186c1024610b4070825f07b503ee28f920f0046193404e8627009e45ac07880131ea600d417a86c102460d4c21680fb01c21ac40d3412399f6086c64540fb8d8210b4220843d01c2498c04480c983a631f205aca6f16822c3c5ac8afd069e08ca027c04f016a2aac29d837d00460274650851f241e2e343048ca70c5e119c3808821164e1fec03f80210cc102d6011804f0a3e483c5c6803f024502762429259212e008c03cc64d2275013e011864d071a013c24292592275013e01182630a3e013c017920f00f62ba2027c0790046147c90782631752027453f8261009d02769ef88250e5a208c3a780410312018c1738b69170610545bc40798046147c90782631745008e03c80b5004648b40648283087e147c9078b8d276632b2011c023016a01e42718cad057e304203cc023028a147c907838d01f60c240cc81430c5607c421e8079013a304401f81290a7606241e285b91dd64a3c640407981f6066428f920f0286097403c880b206a0f920f8c02309c6345a0ccc199004601bc00f40fb819202d668a809d89c6008e0298023016a348c68a8517042204ac845880b206a18ac34b851f241e342420391f118360fa401f92bd15a632dc3878f91013a408a05ac3cb00a5008e01180b5012e01ec0f780fb242a2d62071c07d016102d6847807b16b1008e24782110dca10f4315807d07c6008c058819a80a7084428f920f14b200bc0718a2313ae02d423e9319094e296c198833501e200dc02985c5134e280423c8a4f244605e4405825d142640d44f689bf2786114a031c53900c5076e84786268333147c0ed409d815e02740cc8bba834f309c2658c24834b07847ec41a18342152c0d381a483cb060402841e1800205ac7fa405b80b607141e940178d621a4c1a8801683bf138c094419380a2038c017805124b2121428d870f03264a9c52c41d9840e0e14126840e83a30cc48d441c78b2e165471c41c580b6115c17c83a88387104c15240c18ad208a205bc0b7018106fe595862f164506f624785ee837344b426041a5834a3bd20d9c29f088d051e0a38ba309962e820a3c37502fa122c0c28ba0825329b40dc8a95037e2a84139837703662b340948acf037a29f4303834f04564aec17d86b10f061e241678295028e01ec4d241bf83662b340de8a7d037e2aa401a81c2825306cc56681bd14fa06fc55481290387097c54541b983662b342218a6d037e2aa42ab8a8b04be06e20dfc1b3159a06f41318a7c837b487c22141b9a43e29f20d9c1b31592135c4d2807b14d906ce1d38442836310d48fe82f2835f4914387419f833e3c0c0b58ef4834f00040af8ef2834b047478641a19dfe000478e419f82e60004778419d9a0213e425b91e90889066e0cd817102d63f520cdcfcb023a3fba04cc53d04ca09ec04c415d84ae0542051c19b02ba147c0b68333100a036c04b82650145037e19d833101bd066e03e8191830a0caa0c7c3eb07b900061fe8000831711ac000418788c600020c2c4df000105fe1dc800082f71354000417387ee00020b8c3f3000105ae1f7800082c70fb4000416187ae00020afc3ff000105462429122828319a4295400f86c6003a09ec5190315043e1af810e817f03ec05f41398b860a0202fc0d70339013e027805e8253067c00a412384be098c5f5411d87f2000208bc34d053e110c13f82f280b7063c02d4115834e0d1a089c29108ed042e131826115b504262708000820304ac1d78b9080cb084c032827081f314dc152400b86ee1ac481a936d0015005e00b84ed09e61bac005880a81df0aec3608013028a04fc0888ce3212e147c90782bb0d82004c0a2813f0e121c2c31381110d620c0417580e11d66061c18b828881c700bc05491c4808b05ac93a844f097e106c022405980b24e04135813c8043175c000401b8042006c06940cd802a1c241d040bb88e2000205bc12308e9))) (q (q (ReplayFast.packedGroup 6 0x1401c8021006200dc31686630b7a01640c4802f2942148c05484a700ae0e9401d804900890166075834d06e2004c15285370e02207440691d1025100de8d88021002600dc249801f0bca081201bc03100720e3400a87110cf217f4025880b206a0624993802f0d5201a425380370371012e075834d0dda43dc28b8033031210ea019c013006500c61c6815501d60d341b88039002600c41c980b30f2a40ec11c9067025100861c68021000900c6075834d000a004c018804b054a124c23d863904ba070c1bd8067053a0812025c53b006203ac1a68371002a1c440aa839320d21e543cb862d001240d440686790bfa50dc28b81b0806303ac1a68371000a00541c281cb006214ec0aa87b9072641a42dc87950c5a07540ee941501ca083c388832702ca46ac2ad84b280630014075834d002600c43168155038500c600989cf0409001602c8004804b03ac012834d00260054028871300620604323846900e2098423d81a90fda17f432d82bd292208240da81fb09423eea018c02500a2098c0028013006210641bd4031804a0144131800501d600c420c837880630d3400a9043103a203499c8419006212741224031883202a41ba4025886e001404d80eb0a2e004c1ec845723e24f9440e83a9101a490c08f91d0800b001401683d2800b0094018803901d60d340258013002a14dc041800500b606241f88065012e0974089806d010a02a40908062810b004c06e80c7021e0272032c03900260d8c053864f048e02b49b2809480b7020c0258537004a03ac1a68013002a019404b80a7048e4d94148805b03ad019604180eb069a004c032806302aa024a032c025006200e4054806900b60c840324083805e01a405740258106004c00a8085005e122412e80a90a46044c002809f015e01b401240af805e0e64075805b076210ec1278178810b0214075801300d202bc1f8845f031215e421c40af80d203ac1a68013039a027608b83de812f004c1bd83c5070d02160258537010617f40758013012e202c81a8155015e0272041c5fd0062012c0758013002a18740178085012e020c1484097869a0b6c0314085805e00c401c80eb069a004c03185190dda205c396808507e206240aa82b6810b0d340538363039a021490780dd02d2032c0b34063802611740e683f4806303ac1a6804b00260054028826104c6044c018881d104620343a78063048e17f404b4063802612241bd8063070d012e04d82a901d60d34009804a800b0d940758013040a0d0c0028340815f03ac0578189070e04bc22e40af81d6047c0e64089802a189c2548fb8810b004c1f883df053e04a203ac387255e1172016c4e3086d008603e80208027004c042802d011200541d1832100e9019e0a281c5060602241ef403180a24f7c0674021804200c495e816e80630084057854b025a02d406c8133088a141424d803103dd00861e6812d015e00e401085ef062a000c05d4021815e00e40288021002a019c80c810d095d02be04c85530132019c94080bd021a021e05a80af010d02f604c943e817702840f585e681334af40b7812d013102d618a80a2814317bc001908280cf028429e9279016a18ac28e865300ce06dc03583c6816b4afc050c0a1002a18ac81087108143028400a810d0c5502be03d81f8814304b40ce4093a55e024c09784568127205c396880b20764dcc9ba83d88097026c17781cd054900e60508039091e0054243848d08c201ec197804b068e0b941958093064a1bbc20b85170c164792050c48f091a049204ed1ef07e1025e44486ec8073123c2468038812b006c3074093865600f4192409186060ed2044d23b010b00b401f407582aa021a016c07b0059016603e807b0321012e348832a807f012c00ec01d08fd00ce3488128805b00cc016853f0a3e02fc402816d0142025c08d8224806700b4019826701fe041c1d1832d00b2079a019c02d0a7e147c01991b9100a0efc19880c5006e06aa019c02d0a3e035489b9103026e05b2016c02d006600fc08a403380260d02016d21f205a004c1e0920f02b203c427b802f01da0634008802d017a0d841a18179065500b601b8092805717bc00185e6805301fc03e848b09020ac2006c7370aba036c85991b2800f07840d281731f8d000e0fb85e30aba1cdc0ff8003005216440068fa70b2640142cb80070b2a3f440198f5f0eae19247c185e11fd601548cf87f3012100362bd85930b22165400181ff0052165c003821f00561d6c3bb87330eae19242ae85e30e6e178403d807520fa027411b84e701aa1294226802f001a0224098400d872209bc0a4814f0ca2396c75d8e9b1fa600b42178095010a003204ec2690ca23fb48cf8f84805700ac0d68f811f29024611b8fab2005022611e8fa8805700cc985802b1ebe087c80240298052036c0ff85e1011203348e2870c811300a403d85e30bc212d42428080805301ec06c80290aba178c39b81f703fe165c2ca83a1011205547cd80af1f4502260ff80db0b3a0364014855d0bc61cdc0fb85970b2a16442c985e10af6121437980890122027405780b51e6a390473885bb085e08840168ff2816b0a3410f81ad028e15cc3ab842f02c21924722871d1c5502be7b78f410f9a39ea04ec08b028e10bc72c409180f6121401786f301b6024410f82211c71024608481828113) (ReplayFast.packedGroup 6 0xe006800280a7014c001404f809e000a028c15d0005012e0be800280930844001404782a2000a022c1c90005010e93c800280830ba4001403f8582000a01bc38b000500ce8fc800280633d54001402d8a7a000a013c70500050096385800280471c2400140218aa6000a00ec54d0005006e28f80028033146c0014017800601f403d81bc802b000c009801124f201ec051807d0a9a147400a811d00023fa41c88f55000604740588553002e00f40bd86d90da632b40cd8ff101324efa00ac00301623f0c0af83911f8a3d5400a8187002f061464f4015830a3292009c00324f201ec051807d002600547ce80b1023a3e4a00ac003091e036c00a8f9325ce39bc1258fa11f3e09c41188156802b00042f78f9e8027000c93c807b014601f40b8817302d6004c24780b10bde3e5a009c07b014601f40588f948023000c008927900fa004c001807d00f6123c05885ef033d004e05880131e0205ac779401382e204747784011a362000c93c807d00f601ac008854d01620682008c003091e036406d87d921621cdc073800f001a190c262823115b500160028192801f161492285808017487c00140098046000a002c003005e121492c909700f1000e004801d002a001405b800b00a2004c00a80030536003c2378041061d000e001800fa12e0022001c0090006002c028800f02ee00441a88233003206cc22e401180160014007805107660104150400f80260014005805107be0fd41a880f928410026002800b00a20054007800904c202da004c00f0012000a007c003003205140058363014e05a490784fd004a137402181d8801303ac005801307b20d8c00283a906a214ec02882d128424c641e440058022002c0048071000a000c0da80a7002d0016008800f061a0012007c0110012003a008c00306ba002c00a81a30676006c116801105460b8a00dc0a70005005e034800306ba002c00a823102b604d42be40098006002c00480270049000e00a801b00060a0c00e802080070054005800304460082001c0170006006c1a0801900264c6419a80690042047c00d83d9002e00540a6843708a6145c19e40178036002c02880150952425c117828280130e0400b4003802a002c313801b00060144009828307b20f24389811f0a3200248084021806600b4005805104be0084008402d855a006200dc38d0032002c0288013004a12cc0c0826303aa0dec0c48369012200b200cc01b005e40b400580510036122400c826307a5006e145800b003201ec2594019a12e00bc00580150032040c147929e803300540059097005e0a2c31384a90c5612bc8244017802a002c0d140098caa1fb2001c00300120012001c003002e07d40084009802e000c0ea80091086005e00580150e1a000c2e1800b22fa04e400b85550006170c0228017001604e401590d922fa006402880f50036011c1aa8b8723d5006e00a8323006a02da00cc00b00a20e7482580e901123ee4240865d1f59005e00185c30016003c2f485590965003e00580708013002c001813900a2005c0c040038062054c00c903100060a2c8d88597001e002c009801503460e042f790f90e1a1044037803f07c204ec00d8009066e3a447ff900b08aa0b4a00cc00b001e00c42cb8005000643e400c4031802e000a00cd41900e1005e005801506c6029c816820a801f07f403f81ff0006002c0508017046a1c6a001c003001e07fc00bc00b002a1c341d08024801f004c0018045003204fc255800b0bde102400791b500a2005407a870d002e3e247fe85bb00aa467c8b1818e8033002c2f78409001e000c0228013002a006401884a91d864e1426084b08063002c84b84b28007002c00a870d006e00c4005800303fe01fc2f380a1032900c68f08030808b002c03d8258806f4784019c00b03c900c600584b2805b03ac08f801306e616e41bd4021802a0d6c18b80b6803b0f9c00cc00b01e5005e00a832f001601443028607064a52441a3401180160232007c00b002a4f12005c00f000a03ac00990970016005c00c803307ea004428c92af0dce0dec2fe80a70bda0b8a00cc00f000a425c00e8447003a002c00780eb000a005c00c811100724abc93588230e9e1dac059864f06cd0076271800a8033425c22e80750a3250b4053845f05c607b421c40178016003c00b84e30871005e40590350016004c93581de8023004c1f8801707bd002e0078005212e03ac009802f032e00641ef83f106a2002c40580108033003c00281970516425c075801d101640d400c401d8172041200cc00f264e046403e81848023004c9118442801f00448188015002200d405b800f212e210c00c880b206a049a00cc14b002a0cba008c00f003a0054141811f0022202c8e88436802300e400a8711003a004c1ec9035208a18b433d802107a6007c2f28340801f003c1ae828b003a00e4009801520620554388931901ee029c32793930792073c00d81bb02d200641e88061054605d2007c02d06ae00d414580390026029c3278169001e0044069402d851600741e9802d003b0e3401c8013002a0dc40758711003a19ec33e862d0bfa00c40aa80370096202c81a904501f21c0201bc34d06e20e4c834879709da0342018c38d004100761c6801d004300140868015010d00760188021002600740c484d7083900861c680150e22)) (q (ReplayFast.packedGroup 4 0x17400c80070149003601c80290017000c00f8004800f001c01280230016189a003d467000e19bc013803900021cdc00592e4800f519c0078007001a06bc06d81da801b1cdc00040078cde003c0154001800e057c0004007800e05c408e8fc4800f3f3c0b58fe8800305cc0008fc28007000c016800900fa05ea001c07b00fa01ac02180070022003401c80d901b61cdc0738003001e08c4009810b15c2097c57a401384622cac580825d15d9003603d807d000e004c00e80d701460032009d1b1000d004603e807b014600c401b8007001b1cdc8f480c0800f0044021807b014601f4009800d02e205cc0b5800701623f3c0188014800f004c008807b0146001c1d0807b00fa00561c8803c800f01f402180b100f600e4006816b02e6004c00883910bde00f40198023002a3f6c3288007009a189a00ac07b01b200e4051806b0c8e446401a93a503a1003603d807d00260054021800d00724b9c00883910146005c02a804da48a036c039807b01b200e4051806b074241d41ab804d01be0ce404780fc80ab01f403d803d830a2c9200bc00f0c4e03345908b25217e06fc01e8fc8801b004c0088043002a005c1c880db00fa01ec01c80a301c6001c0058055011600341d08ae080ab46ec8d9855d0abe017c144400d800e022c57080230511) (q (ReplayFast.packedGroup 2 0x11c93a8619015607042018003005e02ac00c86b50c9a014c89e8299077a18ac10e81e31c910046001807f064d003e001803f005d002e00d80408003000405880a9000200ec0284007801a00940104001801600040068045004219bca358003010100060068001000e003400e802d07c5001e00680210002) (ReplayFast.packedGroup 1 0x240008003000a00bc00380490152002a004c00d0096135c004400b8016003c26b804e801f000c03f848d00ee002c008802f001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30977 : (runProg 6 (evenMask 217) (s30977,get4 s30977 0) p30977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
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
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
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
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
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
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h44 h60 h63 h64 h68 h72 h78 h80 h88 h103 h106 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s30977 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,Z7805,(R u1 Z3 1)⟩,⟨(R Z1037 u88 88),Z4985,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1847,Z5554,Z1847,Z1847⟩,⟨Z2742,Z6616,Z2742,Z2742⟩⟩,⟨⟨(R u68 Z187 68),Z4248,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨(R u93 Z1293 93),Z5217,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u72 Z2069 72),(R Z5687 u106 106),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u49 Z2907 49),Z7133,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u78 Z496 78),Z4476,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u60 Z1423 60),(R Z5336 u20 20),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2319 109),Z5812,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7453 u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4667 u106 106),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),Z5444,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2525 49),(R Z6292 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3564,(R Z7604 u64 64),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3884,Z7846,(R u65 Z28 65)⟩,⟨(R u24 Z1111 24),(R Z5005 u106 106),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1920 u103 103),Z5582,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2781,(R Z6700 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R (R Z4288 u20 20) u106 106),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1344,(R Z5251 u106 106),Z1344,Z1344⟩,⟨(R u44 Z2150 44),Z5719,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z7298 u80 80),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z541,(R Z4528 u106 106),Z541,Z541⟩,⟨(R Z1462 u124 124),(R Z5364 u20 20),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2363 109),Z5855,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3323,(R Z7480 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4928,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5474 u106 106),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),Z6360,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3635,Z7700,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4083,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1161,Z5025,Z1161,Z1161⟩,⟨Z1962,Z5615,Z1962,Z1962⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6958 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4339 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1369,Z5280,Z1369,Z1369⟩,⟨(R Z2239 u108 108),(R Z5754 u106 106),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3048 u124 124) u127 127),Z7390,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z562,Z4567,Z562,Z562⟩,⟨(R u93 Z1495 93),(R Z5384 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2421 109),Z6120,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3424,(R Z7521 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z931,(R Z4947 u20 20),Z931,Z931⟩,⟨Z1734,Z5501,Z1734,Z1734⟩,⟨(R u113 Z2604 113),Z6436,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3690,(R Z7732 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4206,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1210 24),Z5052,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2030,Z5653,Z2030,Z2030⟩,⟨(R Z2861 u64 64),Z7029,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),Z4406,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1400,(R Z5316 u20 20),Z1400,Z1400⟩,⟨(R u44 Z2257 44),Z5779,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7419 u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4608,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1533 93),Z5418,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),Z6212,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3498,Z7558,Z3498,Z3498⟩⟩,⟨⟨Z981,Z4967,Z981,Z981⟩,⟨Z1799,Z5528,Z1799,Z1799⟩,⟨Z2667,Z6548,Z2667,Z2667⟩,⟨Z3773,Z7761,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R Z7811 u64 64),(R u1 Z13 1)⟩,⟨(R u93 Z1076 93),Z4991,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u68 Z1854 68),(R Z5560 u103 103),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2750,Z6656,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),(R Z4260 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1315,Z5226,Z1315,Z1315⟩,⟨Z2073,Z5694,Z2073,Z2073⟩,⟨Z2942,Z7140,Z2942,Z2942⟩⟩,⟨⟨(R Z509 u106 106),Z4494,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u60 Z1432 60),(R Z5342 u20 20),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2325 109),(R Z5824 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3306,(R Z7459 u80 80),Z3306,Z3306⟩⟩,⟨⟨Z783,Z4687,Z783,Z783⟩,⟨(R u93 Z1593 93),Z5454,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2529 49),(R Z6312 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3575,(R Z7626 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4054,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1131,Z5010,Z1131,Z1131⟩,⟨Z1937,Z5593,Z1937,Z1937⟩,⟨Z2785,Z6898,Z2785,Z2785⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R Z4298 u20 20),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1350,(R Z5261 u106 106),Z1350,Z1350⟩,⟨Z2161,(R Z5727 u103 103),Z2161,Z2161⟩,⟨Z2999,Z7312,Z2999,Z2999⟩⟩,⟨⟨Z545,Z4535,Z545,Z545⟩,⟨(R u29 Z1471 29),(R Z5368 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2383 45),(R Z6044 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,(R (R Z7485 u64 64) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z901,Z4932,Z901,Z901⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5482 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),Z6380,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3644,Z7708,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,(R Z4095 u106 106),Z88,Z88⟩,⟨Z1187,(R Z5031 u103 103),Z1187,Z1187⟩,⟨Z1971,Z5623,Z1971,Z1971⟩,⟨(R (R Z2838 u103 103) u127 127),Z6989,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u72 Z331 72),Z4354,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1380,(R Z5292 u106 106),Z1380,Z1380⟩,⟨(R u44 Z2244 44),(R (R Z5761 u103 103) u106 106),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u60 Z3054 60),(R Z7397 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z571,Z4574,Z571,Z571⟩,⟨(R u29 Z1501 29),(R (R Z5392 u20 20) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2469,Z6140,Z2469,Z2469⟩,⟨Z3462,(R Z7530 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z936,Z4953,Z936,Z936⟩,⟨(R Z1759 u106 106),Z5512,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2614 113),Z6496,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3719,Z7737,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4218,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 (R (R Z1224 u8 8) u20 20) 24),(R Z5198 u20 20),(R u24 (R (R Z1224 u8 8) u20 20) 24),(R u24 (R (R Z1224 u8 8) u20 20) 24)⟩,⟨Z2035,(R Z5664 u103 103),Z2035,Z2035⟩,⟨Z2871,(R Z7074 u80 80),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z441 65),Z4431,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1407,(R Z5321 u20 20),Z1407,Z1407⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z5791 u103 103),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7440 u80 80),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z4624 u103 103) u106 106),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1553,Z5425,Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6228,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3505,(R Z7566 u64 64),Z3505,Z3505⟩⟩,⟨⟨Z986,(R Z4971 u103 103),Z986,Z986⟩,⟨(R Z1817 u103 103),(R Z5535 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2676 u124 124),Z6564,(R Z2676 u124 124),(R Z2676 u124 124)⟩,⟨Z3800,Z7770,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R Z7836 u64 64),(R u65 Z20 65)⟩,⟨Z1091,(R Z4995 u106 106),Z1091,Z1091⟩,⟨(R u68 Z1863 68),(R Z5566 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2762,(R Z6672 u64 64),Z2762,Z2762⟩⟩,⟨⟨Z247,(R Z4272 u20 20),Z247,Z247⟩,⟨Z1327,Z5237,Z1327,Z1327⟩,⟨(R Z2077 u103 103),Z5708,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u60 Z2958 60),(R Z7169 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z518,Z4514,Z518,Z518⟩,⟨Z1444,(R Z5347 u20 20),Z1444,Z1444⟩,⟨(R u45 Z2331 45),(R Z5833 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7464 u80 80),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4715,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u24 Z1623 24),Z5460,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2549 113),(R Z6332 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3596,(R Z7632 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4062,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1144 u88 88),Z5015,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1945,(R Z5601 u106 106),Z1945,Z1945⟩,⟨(R u63 Z2796 63),(R Z6941 u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u78 Z293 78),Z4314,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1355,(R Z5269 u103 103),Z1355,Z1355⟩,⟨(R u44 Z2199 44),(R Z5734 u106 106),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7348,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z551,Z4547,Z551,Z551⟩,⟨(R u93 Z1484 93),(R (R Z5374 u20 20) u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2393 45),Z6068,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3373,Z7491,Z3373,Z3373⟩⟩,⟨⟨(R Z907 u20 20),(R Z4938 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5488 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),Z6396,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3651,Z7721,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4103,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1195 u88 88),(R Z5037 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1976,(R Z5632 u106 106),Z1976,Z1976⟩,⟨(R u24 Z2844 24),Z6998,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z343,Z4370,Z343,Z343⟩,⟨Z1384,Z5298,Z1384,Z1384⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z5766 u103 103),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R u60 Z3061 60),(R Z7403 u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u44 Z578 44),Z4584,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u29 Z1507 29),(R (R Z5399 u20 20) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2485 u80 80),Z6164,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3469,(R Z7538 u64 64),Z3469,Z3469⟩⟩,⟨⟨(R Z960 u20 20),Z4957,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1763 u106 106),Z5517,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2626,Z6516,Z2626,Z2626⟩,⟨Z3739,Z7743,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),(R Z4227 u106 106),(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1254,(R Z5203 u20 20),Z1254,Z1254⟩,⟨Z2042,Z5668,Z2042,Z2042⟩,⟨Z2878,(R Z7094 u64 64),Z2878,Z2878⟩⟩,⟨⟨Z459,(R Z4442 u106 106),Z459,Z459⟩,⟨Z1411,(R Z5327 u20 20),Z1411,Z1411⟩,⟨(R u45 Z2301 45),(R Z5797 u106 106),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3195,(R Z7444 u80 80),Z3195,Z3195⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z4643 u103 103),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5432,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2516 113),Z6256,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3540,Z7588,Z3540,Z3540⟩⟩,⟨⟨Z1019,Z4975,Z1019,Z1019⟩,⟨Z1821,(R Z5543 u103 103),Z1821,Z1821⟩,⟨(R Z2680 u124 124),Z6584,(R Z2680 u124 124),(R Z2680 u124 124)⟩,⟨Z3818,Z7774,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R Z7841 u64 64),(R u65 Z24 65)⟩,⟨(R u24 Z1099 24),Z5000,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u45 Z1880 45),Z5572,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2774,Z6684,Z2774,Z2774⟩⟩,⟨⟨(R u72 Z276 72),(R Z4278 u20 20),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1335,Z5243,Z1335,Z1335⟩,⟨(R u109 Z2121 109),Z5712,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2979,Z7259,Z2979,Z2979⟩⟩,⟨⟨Z531,Z4519,Z531,Z531⟩,⟨Z1451,(R Z5353 u20 20),Z1451,Z1451⟩,⟨(R u45 Z2337 45),(R Z5843 u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3317,(R Z7474 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4924,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5467,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R Z6341 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3619,Z7694,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4070,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u24 Z1151 24),(R Z5021 u103 103),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1949,(R Z5610 u106 106),Z1949,Z1949⟩,⟨(R u63 Z2807 63),Z6949,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z317,Z4327,Z317,Z317⟩,⟨Z1359,Z5273,Z1359,Z1359⟩,⟨Z2235,Z5741,Z2235,Z2235⟩,⟨Z3041,Z7371,Z3041,Z3041⟩⟩,⟨⟨Z557,(R Z4559 u103 103),Z557,Z557⟩,⟨(R u93 Z1489 93),(R Z5378 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2397 45),Z6092,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3386,Z7514,Z3386,Z3386⟩⟩,⟨⟨Z924,(R Z4943 u20 20),Z924,Z924⟩,⟨Z1725,Z5494,Z1725,Z1725⟩,⟨(R u49 Z2590 49),Z6416,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3677,(R Z7726 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4190 u20 20),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1199 u88 88),Z5043,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1996,Z5639,Z1996,Z1996⟩,⟨Z2852,(R Z7008 u64 64),Z2852,Z2852⟩⟩,⟨⟨(R u72 (R u68 Z386 68) 72),Z4384,(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨Z1391,Z5308,Z1391,Z1391⟩,⟨(R u44 Z2253 44),(R Z5772 u106 106),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R Z7409 u80 80),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨Z594,Z4599,Z594,Z594⟩,⟨(R u93 (R u78 Z1529 78) 93),(R Z5406 u20 20),(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2493 49),Z6192,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3489,Z7543,Z3489,Z3489⟩⟩,⟨⟨Z969,Z4961,Z969,Z969⟩,⟨Z1787,(R Z5524 u103 103),Z1787,Z1787⟩,⟨(R Z2651 u20 20),Z6528,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3763,Z7754,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z4235,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R u93 Z1281 93),Z5212,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2055 u8 8),Z5675,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R Z2890 u88 88),Z7118,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z485 u14 14),Z4454,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1416,(R (R Z5332 u20 20) u103 103),Z1416,Z1416⟩,⟨(R u109 Z2314 109),Z5803,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3209,(R Z7449 u80 80),Z3209,Z3209⟩⟩,⟨⟨Z748,(R Z4655 u106 106),Z748,Z748⟩,⟨(R u29 Z1567 29),Z5437,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2521 113),Z6276,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3550,(R Z7596 u64 64),Z3550,Z3550⟩⟩,⟨⟨(R u68 Z1029 68),Z4981,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u44 Z1829 44),Z5547,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2713 113),(R Z6600 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3826,Z7788,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,Z7808,(R u1 Z4 1)⟩,⟨Z1042,Z4986,Z1042,Z1042⟩,⟨(R u68 Z1848 68),Z5555,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2744,Z6620,Z2744,Z2744⟩⟩,⟨⟨(R u68 Z191 68),(R Z4254 u20 20),(R u68 Z191 68),(R u68 Z191 68)⟩,⟨(R u93 Z1299 93),Z5218,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2070,(R Z5688 u106 106),Z2070,Z2070⟩,⟨(R u113 Z2921 113),Z7134,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z497 78),(R Z4482 u103 103),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1425,(R Z5338 u20 20),Z1425,Z1425⟩,⟨(R u109 Z2320 109),(R (R Z5817 u103 103) u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7455 u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4675,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),Z5448,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),(R Z6296 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3566,Z7607,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R Z7847 u64 64),(R u65 Z31 65)⟩,⟨Z1114,Z5006,Z1114,Z1114⟩,⟨Z1924,Z5587,Z1924,Z1924⟩,⟨Z2782,Z6704,Z2782,Z2782⟩⟩,⟨⟨(R u72 Z285 72),(R Z4290 u20 20),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1347,Z5252,Z1347,Z1347⟩,⟨(R u44 Z2151 44),Z5720,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7299 u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z542,Z4531,Z542,Z542⟩,⟨(R Z1463 u124 124),(R (R Z5365 u20 20) u103 103),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5858,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3325,(R Z7481 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4929 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5475,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z6364,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3639,(R Z7704 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4084,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1167,Z5027,Z1167,Z1167⟩,⟨Z1963,(R Z5618 u106 106),Z1963,Z1963⟩,⟨(R Z2835 u127 127),Z6968,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z325 u8 8),(R Z4340 u103 103),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1370,Z5281,Z1370,Z1370⟩,⟨(R Z2240 u108 108),Z5756,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3049 u124 124),(R Z7391 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z563,Z4568,Z563,Z563⟩,⟨(R u93 Z1497 93),(R Z5385 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,Z6128,Z2435,Z2435⟩,⟨Z3425,Z7522,Z3425,Z3425⟩⟩,⟨⟨Z932,(R Z4948 u20 20),Z932,Z932⟩,⟨Z1735,Z5504,Z1735,Z1735⟩,⟨(R u113 Z2605 113),Z6440,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3691,Z7733,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4210,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1216 24),(R Z5193 u20 20),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2031,Z5657,Z2031,Z2031⟩,⟨Z2867,Z7066,Z2867,Z2867⟩⟩,⟨⟨(R u1 Z420 1),Z4414,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1401,(R Z5317 u20 20),Z1401,Z1401⟩,⟨(R u60 (R u44 Z2258 44) 60),Z5781,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7421 u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4614,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5419,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u113 Z2509 113),Z6216,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3500,Z7559,Z3500,Z3500⟩⟩,⟨⟨Z983,Z4968,Z983,Z983⟩,⟨(R Z1813 u103 103),Z5532,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2670,Z6552,Z2670,Z2670⟩,⟨Z3793,(R Z7762 u64 64),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R Z7814 u64 64),(R u1 Z15 1)⟩,⟨(R u93 Z1077 93),Z4992,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1856,(R Z5561 u103 103),Z1856,Z1856⟩,⟨Z2754,Z6660,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z226 65),(R Z4262 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,(R Z5228 u106 106),Z1321,Z1321⟩,⟨(R u72 Z2074 72),Z5696,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2946,Z7146,Z2946,Z2946⟩⟩,⟨⟨Z512,Z4495,Z512,Z512⟩,⟨Z1440,(R Z5343 u20 20),Z1440,Z1440⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z5826 u103 103),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3310,(R (R Z7460 u64 64) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z784,Z4688,Z784,Z784⟩,⟨(R Z1604 u127 127),Z5455,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2530 49),(R Z6316 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3589,(R Z7629 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4056,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1140,Z5012,Z1140,Z1140⟩,⟨Z1940,Z5594,Z1940,Z1940⟩,⟨Z2786,(R Z6900 u64 64),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z289 72),(R Z4300 u20 20),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1352,Z5262,Z1352,Z1352⟩,⟨Z2189,(R Z5728 u103 103),Z2189,Z2189⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7330,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z546,Z4538,Z546,Z546⟩,⟨(R u29 Z1473 29),(R Z5369 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2384 45),Z6048,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3335,(R Z7486 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R Z904 u20 20),Z4933,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5483 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),Z6384,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3645,Z7709,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4096 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1191,(R Z5032 u103 103),Z1191,Z1191⟩,⟨Z1972,(R (R Z5625 u103 103) u106 106),Z1972,Z1972⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6991 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u72 Z332 72),Z4355,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1381,(R Z5293 u106 106),Z1381,Z1381⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z5762 u103 103),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z7400 u80 80),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u44 Z572 44),Z4575,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u29 Z1502 29),(R (R Z5393 u20 20) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2475,Z6148,Z2475,Z2475⟩,⟨Z3463,Z7531,Z3463,Z3463⟩⟩,⟨⟨(R Z957 u20 20),Z4954,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1760 u106 106),(R Z5514 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2615 113),Z6500,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3733,Z7738,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),Z4219,(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨(R u24 (R Z1225 u8 8) 24),(R (R Z5200 u20 20) u103 103),(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨Z2036,(R Z5665 u106 106),Z2036,Z2036⟩,⟨Z2872,(R Z7078 u80 80),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z446 65),Z4432,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,(R Z5322 u20 20),Z1408,Z1408⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z5792 u103 103),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7441 u80 80),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z4627 u103 103),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u29 Z1554 29),Z5426,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),(R Z6236 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3506,Z7578,Z3506,Z3506⟩⟩,⟨⟨Z988,(R Z4972 u106 106),Z988,Z988⟩,⟨Z1818,Z5536,Z1818,Z1818⟩,⟨Z2677,(R Z6568 u64 64),Z2677,Z2677⟩,⟨Z3811,Z7771,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,Z7838,(R u65 Z21 65)⟩,⟨Z1095,Z4996,Z1095,Z1095⟩,⟨(R Z1865 u108 108),(R Z5567 u106 106),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2764,Z6673,Z2764,Z2764⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z4274 u20 20),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1329,(R Z5239 u103 103),Z1329,Z1329⟩,⟨Z2083,(R Z5709 u103 103),Z2083,Z2083⟩,⟨(R u60 Z2959 60),(R Z7200 u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z519,Z4515,Z519,Z519⟩,⟨Z1445,(R Z5348 u20 20),Z1445,Z1445⟩,⟨(R u45 Z2332 45),(R Z5838 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3314 u127 127),(R Z7465 u80 80),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R Z4921 u20 20),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R Z1629 u64 64),Z5464,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2550 113),(R Z6333 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3613,Z7688,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4064,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1145 u88 88),Z5016,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1946,Z5602,Z1946,Z1946⟩,⟨Z2797,(R Z6943 u80 80),Z2797,Z2797⟩⟩,⟨⟨Z300,Z4318,Z300,Z300⟩,⟨Z1356,(R Z5270 u106 106),Z1356,Z1356⟩,⟨Z2204,(R Z5736 u106 106),Z2204,Z2204⟩,⟨(R u60 Z3009 60),Z7351,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z554,Z4554,Z554,Z554⟩,⟨(R u93 Z1485 93),(R (R Z5375 u20 20) u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6080,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3375,Z7493,Z3375,Z3375⟩⟩,⟨⟨Z908,(R Z4939 u20 20),Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5489 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),(R Z6400 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3671,Z7723,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4104,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1196 u88 88),(R Z5038 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1983,(R Z5633 u106 106),Z1983,Z1983⟩,⟨Z2846,Z7003,Z2846,Z2846⟩⟩,⟨⟨(R Z352 u103 103),Z4374,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1385,Z5299,Z1385,Z1385⟩,⟨(R u44 Z2249 44),(R Z5768 u106 106),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z7406 u80 80),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4591 u103 103),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1509 29),(R (R Z5401 u20 20) u106 106),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6168 u64 64),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3470,Z7540,Z3470,Z3470⟩⟩,⟨⟨Z962,(R Z4958 u103 103),Z962,Z962⟩,⟨Z1765,Z5521,Z1765,Z1765⟩,⟨Z2628,Z6520,Z2628,Z2628⟩,⟨Z3756,Z7744,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z4231,(R u72 (R u68 Z178 68) 72),(R u72 (R u68 Z178 68) 72)⟩,⟨(R u29 Z1255 29),(R Z5204 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,Z5670,Z2044,Z2044⟩,⟨Z2880,Z7097,Z2880,Z2880⟩⟩,⟨⟨Z475,(R Z4443 u106 106),Z475,Z475⟩,⟨Z1412,(R Z5328 u20 20),Z1412,Z1412⟩,⟨(R u45 Z2305 45),(R Z5798 u106 106),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3205,(R Z7445 u80 80),Z3205,Z3205⟩⟩,⟨⟨Z724,(R Z4644 u103 103),Z724,Z724⟩,⟨(R u29 Z1564 29),Z5433,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2517 113),Z6260,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3545,Z7589,Z3545,Z3545⟩⟩,⟨⟨(R u68 Z1023 68),Z4977,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u44 Z1823 44),(R Z5544 u106 106),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2681,Z6588,Z2681,Z2681⟩,⟨Z3821,(R Z7775 u64 64),Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R Z7842 u64 64),(R u65 Z25 65)⟩,⟨Z1102,Z5002,Z1102,Z1102⟩,⟨(R u109 Z1905 109),Z5573,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2775,(R Z6688 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u72 Z277 72),(R Z4280 u20 20),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1337,Z5245,Z1337,Z1337⟩,⟨(R u109 Z2122 109),Z5713,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2990,Z7268,Z2990,Z2990⟩⟩,⟨⟨Z534,(R Z4523 u103 103),Z534,Z534⟩,⟨Z1453,(R Z5357 u20 20),Z1453,Z1453⟩,⟨(R u109 Z2357 109),(R Z5845 u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3318,(R Z7477 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4925,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1654 u88 88),Z5468,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2554 113),(R Z6344 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3620,(R Z7696 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4074,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u24 Z1154 24),(R Z5022 u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1950,Z5611,Z1950,Z1950⟩,⟨Z2810,Z6950,Z2810,Z2810⟩⟩,⟨⟨Z318,Z4330,Z318,Z318⟩,⟨Z1360,Z5275,Z1360,Z1360⟩,⟨(R Z2236 u108 108),Z5743,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3045,Z7373,Z3045,Z3045⟩⟩,⟨⟨Z559,(R Z4560 u103 103),Z559,Z559⟩,⟨(R u93 Z1490 93),(R Z5380 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6100 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3413,Z7517,Z3413,Z3413⟩⟩,⟨⟨Z927,(R (R Z4944 u20 20) u103 103),Z927,Z927⟩,⟨Z1729,Z5495,Z1729,Z1729⟩,⟨(R u49 Z2591 49),Z6420,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3682,(R Z7729 u64 64),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4194,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1200,Z5045,Z1200,Z1200⟩,⟨Z1998,Z5643,Z1998,Z1998⟩,⟨(R u24 Z2853 24),Z7011,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u72 (R u68 Z392 68) 72),(R Z4391 u103 103),(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨Z1394,(R Z5313 u20 20),Z1394,Z1394⟩,⟨(R u60 (R u44 Z2254 44) 60),Z5774,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R (R Z7410 u64 64) u80 80),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R u68 Z599 68),Z4603,(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1530 93),(R Z5408 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2505 49),Z6196,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3491,Z7544,Z3491,Z3491⟩⟩,⟨⟨Z970,Z4962,Z970,Z970⟩,⟨Z1788,(R Z5525 u106 106),Z1788,Z1788⟩,⟨Z2660,(R Z6532 u64 64),Z2660,Z2660⟩,⟨Z3764,Z7755,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z4239,(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨(R u93 Z1286 93),Z5213,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2056 u8 8),Z5676,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2891 u88 88),(R Z7127 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u78 Z486 78),Z4462,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u60 Z1417 60),(R (R Z5333 u20 20) u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2315 109),Z5805,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7450 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z750,(R Z4656 u106 106),Z750,Z750⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5438,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2522,Z6280,Z2522,Z2522⟩,⟨Z3551,Z7597,Z3551,Z3551⟩⟩,⟨⟨Z1030,Z4982,Z1030,Z1030⟩,⟨Z1830,Z5549,Z1830,Z1830⟩,⟨(R u113 Z2714 113),Z6608,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3829,Z7789,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,Z7809,(R u1 Z8 1)⟩,⟨(R u29 Z1044 29),Z4987,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1850,Z5557,Z1850,Z1850⟩,⟨Z2748,Z6624,Z2748,Z2748⟩⟩,⟨⟨Z194,(R Z4256 u20 20),Z194,Z194⟩,⟨Z1304,Z5220,Z1304,Z1304⟩,⟨(R u72 Z2071 72),(R Z5689 u106 106),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2928 113),Z7137,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z499,(R Z4486 u106 106),Z499,Z499⟩,⟨(R u60 Z1426 60),(R Z5340 u20 20),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2322 109),(R (R Z5818 u103 103) u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3304,(R Z7456 u80 80),Z3304,Z3304⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4676,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),Z5449,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),(R Z6300 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3572,Z7608,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,Z7849,(R u65 Z34 65)⟩,⟨Z1120,Z5007,Z1120,Z1120⟩,⟨Z1931,(R Z5591 u106 106),Z1931,Z1931⟩,⟨Z2783,(R Z6708 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z286 72),(R Z4293 u20 20),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1348,Z5253,Z1348,Z1348⟩,⟨(R u44 Z2152 44),(R (R Z5725 u103 103) u106 106),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2997 u106 106),(R Z7305 u80 80),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z543,Z4532,Z543,Z543⟩,⟨(R Z1464 u124 124),(R (R Z5366 u20 20) u106 106),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5864,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3327,(R (R Z7482 u64 64) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z883,(R Z4930 u106 106),Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5476,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2574,Z6368,Z2574,Z2574⟩,⟨Z3641,Z7706,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4086,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1174,(R (R Z5029 u103 103) u106 106),Z1174,Z1174⟩,⟨Z1966,Z5620,Z1966,Z1966⟩,⟨(R Z2836 u103 103),(R Z6970 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u72 Z328 72),(R Z4342 u106 106),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1374,Z5283,Z1374,Z1374⟩,⟨Z2241,Z5757,Z2241,Z2241⟩,⟨(R (R Z3050 u124 124) u127 127),Z7393,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z565,Z4571,Z565,Z565⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5386 u20 20),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u44 Z2453 44),Z6132,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3427,Z7523,Z3427,Z3427⟩⟩,⟨⟨Z933,(R Z4950 u20 20),Z933,Z933⟩,⟨Z1736,Z5510,Z1736,Z1736⟩,⟨(R u113 Z2612 113),Z6444,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3699,Z7735,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4215,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R Z5194 u20 20),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2032,Z5658,Z2032,Z2032⟩,⟨Z2868,(R Z7069 u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u65 Z434 65),Z4422,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,(R Z5318 u20 20),Z1404,Z1404⟩,⟨(R u60 (R u44 Z2259 44) 60),Z5784,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3158,(R Z7434 u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z714 78),Z4615,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1535 93),Z5421,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2510 113),Z6220,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3501,Z7564,Z3501,Z3501⟩⟩,⟨⟨Z984,Z4969,Z984,Z984⟩,⟨(R Z1814 u103 103),Z5533,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2673,Z6556,Z2673,Z2673⟩,⟨Z3794,(R Z7767 u64 64),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,Z7834,(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),Z4993,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u68 Z1857 68),(R Z5562 u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2756,Z6664,Z2756,Z2756⟩⟩,⟨⟨(R u65 Z227 65),(R Z4266 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1322,Z5230,Z1322,Z1322⟩,⟨(R u72 Z2075 72),Z5698,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u60 Z2947 60),Z7148,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z513,Z4498,Z513,Z513⟩,⟨Z1441,(R (R Z5345 u20 20) u106 106),Z1441,Z1441⟩,⟨Z2329,(R Z5828 u103 103),Z2329,Z2329⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7462 u80 80),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z787,Z4703,Z787,Z787⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨(R u49 Z2531 49),(R Z6320 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3591,Z7630,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4058 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1142 u88 88),(R Z5013 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1942,Z5596,Z1942,Z1942⟩,⟨Z2787,(R Z6932 u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z290 78),(R Z4306 u20 20),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1353,Z5263,Z1353,Z1353⟩,⟨(R u44 Z2197 44),(R Z5732 u106 106),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z7343,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z548,Z4539,Z548,Z548⟩,⟨(R u29 Z1477 29),(R Z5371 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6060,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3339,(R (R Z7487 u64 64) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z905 u20 20),Z4935,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5484 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),Z6388,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3647,(R Z7711 u64 64),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4100,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1192,(R Z5034 u103 103),Z1192,Z1192⟩,⟨Z1973,(R Z5627 u103 103),Z1973,Z1973⟩,⟨Z2840,Z6992,Z2840,Z2840⟩⟩,⟨⟨(R u72 Z334 72),Z4362,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1382,(R Z5294 u106 106),Z1382,Z1382⟩,⟨(R u44 Z2246 44),(R Z5763 u103 103),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u60 Z3056 60),(R Z7401 u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u44 Z575 44),Z4576,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1504 29),(R (R Z5397 u20 20) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6152,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3464,Z7533,Z3464,Z3464⟩⟩,⟨⟨(R Z958 u20 20),Z4955,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1761,Z5515,Z1761,Z1761⟩,⟨(R u113 Z2616 113),Z6504,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3735,(R Z7740 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),(R Z4223 u103 103),(R u72 (R u68 Z173 68) 72),(R u72 (R u68 Z173 68) 72)⟩,⟨(R u24 (R (R Z1226 u8 8) u20 20) 24),(R (R Z5201 u20 20) u106 106),(R u24 (R (R Z1226 u8 8) u20 20) 24),(R u24 (R (R Z1226 u8 8) u20 20) 24)⟩,⟨Z2038,Z5666,Z2038,Z2038⟩,⟨Z2874,(R Z7080 u80 80),Z2874,Z2874⟩⟩,⟨⟨(R u65 Z447 65),Z4434,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1409,(R Z5323 u20 20),Z1409,Z1409⟩,⟨(R u45 Z2297 45),(R Z5794 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7442 u80 80),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4628 u103 103),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u29 Z1555 29),Z5427,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2514 113),Z6244,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3528,Z7580,Z3528,Z3528⟩⟩,⟨⟨Z1017,Z4973,Z1017,Z1017⟩,⟨Z1819,Z5537,Z1819,Z1819⟩,⟨(R Z2678 u124 124),Z6572,(R Z2678 u124 124),(R Z2678 u124 124)⟩,⟨Z3813,Z7772,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R Z7839 u64 64),(R u65 Z22 65)⟩,⟨(R u24 Z1096 24),Z4997,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1871,(R Z5568 u106 106),Z1871,Z1871⟩,⟨Z2771,Z6676,Z2771,Z2771⟩⟩,⟨⟨(R Z270 u8 8),(R Z4276 u20 20),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1330,(R Z5240 u106 106),Z1330,Z1330⟩,⟨(R u45 Z2084 45),(R Z5710 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z2962 60),(R (R Z7201 u64 64) u80 80),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z522,Z4516,Z522,Z522⟩,⟨Z1447,(R Z5350 u20 20),Z1447,Z1447⟩,⟨(R u45 Z2334 45),(R Z5839 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7466 u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4922,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1639,(R Z5465 u103 103),Z1639,Z1639⟩,⟨(R u113 Z2551 113),(R Z6336 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3614,Z7689,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4066,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1147 u88 88),Z5017,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1947,Z5603,Z1947,Z1947⟩,⟨(R u63 Z2801 63),(R Z6944 u80 80),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z314,Z4322,Z314,Z314⟩,⟨Z1357,Z5271,Z1357,Z1357⟩,⟨Z2209,Z5738,Z2209,Z2209⟩,⟨(R u63 Z3012 63),Z7362,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z555,Z4555,Z555,Z555⟩,⟨(R u93 Z1486 93),(R Z5376 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z6084,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3378,(R Z7500 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z920,(R Z4941 u20 20),Z920,Z920⟩,⟨Z1712,(R Z5490 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2588 49),Z6408,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3672,Z7724,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4105,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1197 u88 88),(R Z5040 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1984,(R Z5634 u106 106),Z1984,Z1984⟩,⟨(R u24 Z2847 24),Z7004,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u72 (R u68 Z380 68) 72),Z4378,(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨Z1388,Z5303,Z1388,Z1388⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z5769 u106 106),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z7407 u80 80),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u44 Z584 44),(R Z4592 u103 103),(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u93 Z1527 93),(R Z5403 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6180,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3472,Z7541,Z3472,Z3472⟩⟩,⟨⟨Z967,(R Z4959 u106 106),Z967,Z967⟩,⟨Z1770,Z5522,Z1770,Z1770⟩,⟨(R u60 Z2633 60),Z6524,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3758,Z7745,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z179 68) 72),Z4232,(R u72 (R u68 Z179 68) 72),(R u72 (R u68 Z179 68) 72)⟩,⟨(R u29 Z1260 29),(R Z5206 u20 20),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2051,(R Z5672 u103 103),Z2051,Z2051⟩,⟨Z2883,Z7099,Z2883,Z2883⟩⟩,⟨⟨(R Z481 u14 14),Z4450,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1413,(R Z5329 u20 20),Z1413,Z1413⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5800 u106 106),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3207,(R Z7447 u80 80),Z3207,Z3207⟩⟩,⟨⟨Z729,(R Z4651 u106 106),Z729,Z729⟩,⟨(R u29 Z1565 29),Z5434,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2518 113),Z6264,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3546,Z7592,Z3546,Z3546⟩⟩,⟨⟨Z1024,Z4979,Z1024,Z1024⟩,⟨Z1824,Z5545,Z1824,Z1824⟩,⟨(R u49 Z2682 49),Z6592,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3823,Z7782,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,Z7844,(R u65 Z26 65)⟩,⟨(R u24 Z1107 24),Z5003,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u109 Z1906 109),Z5577,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2776,Z6692,Z2776,Z2776⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4284 u20 20) u103 103),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1341,Z5248,Z1341,Z1341⟩,⟨(R u44 Z2138 44),Z5715,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z2993 u106 106) u124 124),Z7284,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z536,(R Z4526 u106 106),Z536,Z536⟩,⟨Z1456,(R Z5358 u20 20),Z1456,Z1456⟩,⟨(R u109 Z2358 109),(R Z5848 u106 106),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3319,(R (R Z7478 u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4926,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),Z5469,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2555 113),(R (R Z6348 u64 64) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3632,Z7697,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4078,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1155 24),Z5023,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1960,Z5612,Z1960,Z1960⟩,⟨Z2817,Z6951,Z2817,Z2817⟩⟩,⟨⟨Z320,Z4331,Z320,Z320⟩,⟨Z1363,(R Z5277 u103 103),Z1363,Z1363⟩,⟨(R Z2237 u108 108),Z5745,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3046 u124 124) u127 127),Z7388,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z560,(R Z4563 u106 106),Z560,Z560⟩,⟨(R u93 Z1492 93),(R (R Z5382 u20 20) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),Z6108,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3417,Z7519,Z3417,Z3417⟩⟩,⟨⟨Z928,(R (R Z4945 u20 20) u106 106),Z928,Z928⟩,⟨Z1730,Z5497,Z1730,Z1730⟩,⟨(R u113 Z2602 113),Z6428,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3684,Z7730,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4198,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u24 Z1203 24),Z5047,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2001,Z5645,Z2001,Z2001⟩,⟨(R u24 Z2856 24),Z7012,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4402,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1395,(R Z5314 u20 20),Z1395,Z1395⟩,⟨(R u44 Z2255 44),Z5775,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7413 u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u68 Z605 68),Z4606,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1531 93),(R Z5410 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2506 113),Z6200,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,(R Z7545 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z979,Z4964,Z979,Z979⟩,⟨Z1789,Z5526,Z1789,Z1789⟩,⟨Z2661,Z6536,Z2661,Z2661⟩,⟨Z3765,(R Z7758 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z4246,(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨(R u93 Z1287 93),(R Z5215 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2067,(R Z5681 u103 103),Z2067,Z2067⟩,⟨(R Z2892 u88 88),Z7128,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z488,Z4470,Z488,Z488⟩,⟨Z1419,(R Z5334 u20 20),Z1419,Z1419⟩,⟨(R u109 Z2316 109),Z5807,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7451 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z767,(R Z4659 u106 106),Z767,Z767⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5439,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2523 49),Z6284,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3555,Z7599,Z3555,Z3555⟩⟩,⟨⟨(R u68 Z1031 68),(R Z4983 u103 103),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u44 Z1832 44),(R Z5552 u106 106),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2734,Z6612,Z2734,Z2734⟩,⟨Z3830,(R Z7790 u64 64),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3866,Z7810,(R u1 Z12 1)⟩,⟨(R u93 Z1070 93),Z4989,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u68 Z1851 68),(R (R Z5559 u103 103) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2749,(R Z6628 u64 64),Z2749,Z2749⟩⟩,⟨⟨(R u1 Z195 1),(R Z4258 u20 20),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1307,Z5225,Z1307,Z1307⟩,⟨(R u72 Z2072 72),Z5693,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u113 Z2933 113),Z7139,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u78 Z502 78),Z4493,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u60 Z1429 60),(R Z5341 u20 20),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2323 109),(R (R Z5819 u103 103) u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3305,(R Z7457 u80 80),Z3305,Z3305⟩⟩,⟨⟨(R Z776 u77 77),Z4679,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 Z1591 93),Z5450,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),(R Z6308 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3574,Z7625,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z35,(R Z3910 u20 20),(R Z7852 u64 64),Z35⟩,⟨Z1128,Z5008,Z1128,Z1128⟩,⟨Z1936,Z5592,Z1936,Z1936⟩,⟨Z2784,(R Z6712 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z4294 u20 20),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1349,Z5258,Z1349,Z1349⟩,⟨Z2156,(R Z5726 u103 103),Z2156,Z2156⟩,⟨(R (R Z2998 u106 106) u124 124),Z7309,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z544,Z4534,Z544,Z544⟩,⟨(R Z1465 u124 124),(R Z5367 u20 20),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2382,Z6036,Z2382,Z2382⟩,⟨Z3328,(R Z7484 u80 80),Z3328,Z3328⟩⟩,⟨⟨Z900,Z4931,Z900,Z900⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5477,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z6372,Z2575,Z2575⟩,⟨Z3642,Z7707,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4087,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1186,(R Z5030 u103 103),Z1186,Z1186⟩,⟨Z1969,Z5621,Z1969,Z1969⟩,⟨(R (R Z2837 u103 103) u127 127),Z6987,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u72 Z329 72),Z4350,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1376,(R Z5287 u103 103),Z1376,Z1376⟩,⟨(R u44 Z2243 44),Z5759,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R Z3051 u127 127),Z7395,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u44 Z569 44),Z4572,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1500,(R Z5388 u20 20),Z1500,Z1500⟩,⟨(R Z2459 u64 64),Z6136,(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3460,Z7526,Z3460,Z3460⟩⟩,⟨⟨Z934,Z4952,Z934,Z934⟩,⟨Z1737,Z5511,Z1737,Z1737⟩,⟨(R u113 Z2613 113),(R Z6448 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3707,Z7736,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4216,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 (R Z1223 u20 20) 24),(R Z5196 u20 20),(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨Z2033,Z5663,Z2033,Z2033⟩,⟨Z2869,(R Z7072 u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z440 65),Z4426,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1406,(R (R Z5319 u20 20) u103 103),Z1406,Z1406⟩,⟨(R u44 Z2260 44),(R (R Z5789 u103 103) u106 106),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7439 u80 80),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4623 u103 103) u106 106),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5424 u106 106),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2511 113),Z6224,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3503,(R Z7565 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z985,Z4970,Z985,Z985⟩,⟨Z1815,(R Z5534 u103 103),Z1815,Z1815⟩,⟨(R Z2675 u124 124),Z6560,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3795,(R Z7768 u64 64),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,Z7835,(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),(R Z4994 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u68 Z1860 68),(R Z5564 u103 103),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2757,Z6668,Z2757,Z2757⟩⟩,⟨⟨(R Z244 u77 77),(R Z4270 u20 20),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1323,Z5231,Z1323,Z1323⟩,⟨(R u72 Z2076 72),Z5703,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2956,Z7165,Z2956,Z2956⟩⟩,⟨⟨Z517,Z4506,Z517,Z517⟩,⟨Z1442,(R Z5346 u20 20),Z1442,Z1442⟩,⟨(R u45 Z2330 45),(R Z5830 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7463 u80 80),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z796,Z4714,Z796,Z796⟩,⟨(R u24 Z1620 24),Z5459,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u49 Z2532 49),(R Z6328 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3595,(R Z7631 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4060 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1143 u88 88),(R Z5014 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1943,Z5598,Z1943,Z1943⟩,⟨(R u63 Z2795 63),(R Z6938 u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4308 u20 20),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1354,Z5268,Z1354,Z1354⟩,⟨(R u44 Z2198 44),(R Z5733 u106 106),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7345,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z550,Z4546,Z550,Z550⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5373 u20 20),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2386 45),Z6064,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3372,(R (R Z7488 u64 64) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z906 u20 20),(R Z4937 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5486 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),Z6392,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3649,Z7720,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4102,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1193,(R Z5036 u106 106),Z1193,Z1193⟩,⟨Z1974,(R Z5628 u103 103),Z1974,Z1974⟩,⟨Z2843,Z6996,Z2843,Z2843⟩⟩,⟨⟨Z340,Z4363,Z340,Z340⟩,⟨Z1383,(R Z5296 u106 106),Z1383,Z1383⟩,⟨(R u44 Z2247 44),(R Z5764 u103 103),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z7402 u80 80),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨Z577,Z4583,Z577,Z577⟩,⟨(R u29 Z1505 29),(R (R Z5398 u20 20) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6156,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3465,Z7534,Z3465,Z3465⟩⟩,⟨⟨(R Z959 u20 20),Z4956,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1762 u106 106),Z5516,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2617 113),Z6512,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3738,Z7742,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),(R Z4226 u106 106),(R u72 (R u68 Z174 68) 72),(R u72 (R u68 Z174 68) 72)⟩,⟨(R u24 (R (R Z1227 u8 8) u20 20) 24),(R Z5202 u20 20),(R u24 (R (R Z1227 u8 8) u20 20) 24),(R u24 (R (R Z1227 u8 8) u20 20) 24)⟩,⟨Z2041,Z5667,Z2041,Z2041⟩,⟨Z2877,Z7087,Z2877,Z2877⟩⟩,⟨⟨(R Z455 u77 77),(R Z4438 u103 103),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1410,(R Z5325 u20 20),Z1410,Z1410⟩,⟨(R u45 Z2299 45),(R Z5796 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3183 u61 61),(R (R Z7443 u64 64) u80 80),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z4631 u103 103),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u29 Z1556 29),Z5429,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2515 113),Z6252,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3531,(R Z7587 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u68 Z1018 68),Z4974,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u44 Z1820 44),Z5542,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2679 u124 124),Z6580,(R Z2679 u124 124),(R Z2679 u124 124)⟩,⟨Z3816,Z7773,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,Z7840,(R u65 Z23 65)⟩,⟨(R u24 Z1098 24),Z4998,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u45 Z1873 45),(R Z5570 u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2773,Z6680,Z2773,Z2773⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z4277 u20 20),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1333,Z5242,Z1333,Z1333⟩,⟨Z2107,Z5711,Z2107,Z2107⟩,⟨Z2965,Z7207,Z2965,Z2965⟩⟩,⟨⟨Z529,Z4518,Z529,Z529⟩,⟨Z1450,(R Z5352 u20 20),Z1450,Z1450⟩,⟨(R u45 Z2335 45),(R Z5841 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3316 u124 124),(R (R Z7467 u64 64) u80 80),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4923,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1645,(R Z5466 u106 106),Z1645,Z1645⟩,⟨(R u113 Z2552 113),(R Z6340 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3615,Z7691,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4068,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1148,Z5019,Z1148,Z1148⟩,⟨Z1948,Z5604,Z1948,Z1948⟩,⟨(R u63 Z2804 63),Z6948,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z315,Z4326,Z315,Z315⟩,⟨Z1358,Z5272,Z1358,Z1358⟩,⟨Z2215,Z5739,Z2215,Z2215⟩,⟨(R u63 Z3018 63),Z7364,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z556,Z4556,Z556,Z556⟩,⟨(R u93 Z1488 93),(R Z5377 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6088,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3385,Z7513,Z3385,Z3385⟩⟩,⟨⟨Z921,(R Z4942 u20 20),Z921,Z921⟩,⟨Z1723,(R Z5492 u106 106),Z1723,Z1723⟩,⟨(R u49 Z2589 49),Z6412,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3675,Z7725,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4114,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1198 u88 88),Z5042,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1987,Z5638,Z1987,Z1987⟩,⟨(R u24 Z2850 24),Z7006,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u72 Z383 72),Z4382,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1390,Z5305,Z1390,Z1390⟩,⟨(R u60 (R u44 Z2252 44) 60),(R Z5770 u106 106),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R u60 Z3067 60),(R Z7408 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u68 Z593 68),(R Z4595 u106 106),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u93 Z1528 93),(R Z5404 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),Z6184,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3488,Z7542,Z3488,Z3488⟩⟩,⟨⟨Z968,Z4960,Z968,Z968⟩,⟨Z1771,Z5523,Z1771,Z1771⟩,⟨(R u60 Z2645 60),Z6525,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3759,(R Z7747 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),Z4234,(R u72 (R u68 Z180 68) 72),(R u72 (R u68 Z180 68) 72)⟩,⟨Z1278,Z5209,Z1278,Z1278⟩,⟨(R Z2053 u8 8),Z5674,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R Z2889 u88 88),(R Z7106 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z483,Z4451,Z483,Z483⟩,⟨Z1414,(R Z5330 u20 20),Z1414,Z1414⟩,⟨(R u109 Z2313 109),Z5802,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3208,(R Z7448 u80 80),Z3208,Z3208⟩⟩,⟨⟨Z747,(R Z4652 u106 106),Z747,Z747⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5436 u106 106),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2519 113),Z6272,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3547,Z7594,Z3547,Z3547⟩⟩,⟨⟨(R u68 Z1025 68),Z4980,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u44 Z1826 44),Z5546,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2708 113),Z6596,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3824,(R Z7786 u64 64),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R Z7845 u64 64),(R u65 Z27 65)⟩,⟨(R u24 Z1108 24),(R Z5004 u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u109 Z1917 109),Z5579,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2780,Z6696,Z2780,Z2780⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4286 u20 20) u106 106),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1343,(R Z5250 u103 103),Z1343,Z1343⟩,⟨Z2144,(R Z5718 u106 106),Z2144,Z2144⟩,⟨(R Z2994 u124 124),Z7285,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z539,(R Z4527 u106 106),Z539,Z539⟩,⟨(R Z1461 u124 124),(R Z5363 u20 20),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5853,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3320,(R Z7479 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4927,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5471,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),Z6352,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3633,Z7699,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4080,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1158 24),Z5024,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1961,Z5613,Z1961,Z1961⟩,⟨Z2820,Z6956,Z2820,Z2820⟩⟩,⟨⟨(R Z321 u8 8),Z4334,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1368,(R Z5278 u106 106),Z1368,Z1368⟩,⟨(R Z2238 u108 108),(R Z5753 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7389,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z561,(R Z4564 u106 106),Z561,Z561⟩,⟨(R u93 Z1493 93),(R (R Z5383 u20 20) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2412 109),Z6116,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3422,Z7520,Z3422,Z3422⟩⟩,⟨⟨Z930,(R Z4946 u20 20),Z930,Z930⟩,⟨Z1733,Z5499,Z1733,Z1733⟩,⟨(R u113 Z2603 113),Z6432,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3689,(R Z7731 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4202,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1205 24),Z5049,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2003,Z5648,Z2003,Z2003⟩,⟨(R u24 Z2859 24),Z7028,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z406,Z4403,Z406,Z406⟩,⟨Z1396,(R Z5315 u20 20),Z1396,Z1396⟩,⟨(R u60 (R u44 Z2256 44) 60),Z5777,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7415 u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4607,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5413 u20 20),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2507 113),Z6204,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3496,Z7552,Z3496,Z3496⟩⟩,⟨⟨Z980,Z4966,Z980,Z980⟩,⟨Z1791,Z5527,Z1791,Z1791⟩,⟨Z2664,Z6540,Z2664,Z2664⟩,⟨Z3767,Z7760,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),Z4247,(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨(R u93 Z1292 93),Z5216,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2068,(R Z5682 u103 103),Z2068,Z2068⟩,⟨(R u49 Z2895 49),Z7132,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u78 Z491 78),Z4475,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u60 Z1420 60),(R Z5335 u20 20),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2318 109),Z5809,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7452 u64 64) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4666 u106 106),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u93 Z1580 93),Z5441,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2524 49),Z6288,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3563,Z7600,Z3563,Z3563⟩⟩,⟨⟨(R u68 Z1035 68),(R Z4984 u106 106),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u44 Z1835 44),Z5553,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2736,Z6613,Z2736,Z2736⟩,⟨Z3831,(R Z7793 u64 64),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30977 ok30977)
