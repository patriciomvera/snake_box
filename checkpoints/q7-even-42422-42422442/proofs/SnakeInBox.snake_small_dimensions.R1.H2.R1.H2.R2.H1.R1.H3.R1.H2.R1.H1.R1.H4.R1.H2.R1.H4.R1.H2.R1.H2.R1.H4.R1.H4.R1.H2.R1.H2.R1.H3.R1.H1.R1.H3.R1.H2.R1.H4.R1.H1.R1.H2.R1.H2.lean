import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s31951 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 16376266868) (lf 57349)) (node (lf 90671650296583557193433100) (lf 963886881576763476) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707800064226900869260) (lf 819754093462863924) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175145129) (lf 1130531059885998102) (lf 16175145129) (lf 16175145129))) (node (node (lf 335881) (lf 3408241) (lf 335881) (lf 335881)) (node (lf 16308953267) (lf 7084333443002902364200) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 9371864823832450269238) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129722695729) (lf 1130538760896692312) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 98966046916740) (lf 13086867500) (lf 98966046916740) (lf 98966046916740)) (node (lf 1548459) (lf 954858784151683116) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 9298113888429124780108) (lf 6510321749) (lf 6510321749)) (node (lf 69827109511283) (lf 7305658327697637818380) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 88859811120685952419553314) (lf 1135014320695902262) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15369674949) (lf 1117015860944044076) (lf 15369674949) (lf 15369674949)) (node (lf 7047258181) (lf 9298276029010826690656) (lf 7047258181) (lf 7047258181)) (node (lf 1139548161054703836) (lf 134150485868566) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1597579) (lf 3211591) (lf 1597579) (lf 1597579)) (node (lf 91277957943850287122137102) (lf 1080981565829988419) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131956429430988) (lf 7896125296833490157620) (lf 131956429430988) (lf 131956429430988)) (node (lf 68727060930637) (lf 1130522264866586662) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3020005387) (lf 3441021) (lf 3020005387) (lf 3020005387)) (node (lf 134702322573461) (lf 8264961092519480180776) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571222) (lf 9150666024534118629430) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8892402629997261095088) (lf 6493884492663606050824) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 188437) (lf 95668451000366) (lf 188437) (lf 188437)) (node (lf 8389107765) (lf 1135006070465789996) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 963886874261880910) (lf 1826911) (lf 1826911)) (node (lf 136905775440055) (lf 13959790604) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8486322024707295297670) (lf 1008911876090257472) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638077639) (lf 7822239238048180518958) (lf 15638077639) (lf 15638077639)) (node (lf 16443547813) (lf 1130533257969762312) (lf 16443547813) (lf 16443547813)) (node (lf 3162371) (lf 8707755006783841157158) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959783715618958) (lf 1135030259721961539) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 64327135158341) (lf 9150539922645040398388) (lf 64327135158341) (lf 64327135158341)) (node (lf 1080994218402152652) (lf 16845766704) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5301985295) (lf 810740302842593320) (lf 5301985295) (lf 5301985295)) (node (lf 135801968418967) (lf 9371864816135868874792) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622509781) (lf 1080969471202017344) (lf 123709622509781) (lf 123709622509781)) (node (lf 2007157) (lf 936839991085285384) (lf 2007157) (lf 2007157))) (node (node (lf 1564823) (lf 98966985883700) (lf 1564823) (lf 1564823)) (node (lf 12953575599) (lf 1008911876090232876) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348696) (lf 1135039055815114830) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528440393817) (lf 1071971070053826574) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 7046766629) (lf 963882476215304259) (lf 7046766629) (lf 7046766629)) (node (lf 972891882010476680) (lf 7896125293534955274286) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15638257863) (lf 1130485979371716622) (lf 15638257863) (lf 15638257863)) (node (lf 3457297) (lf 1062963873080770608) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764917767) (lf 3490145) (lf 4764917767) (lf 4764917767)) (node (lf 4362477609) (lf 1144052854756982908) (lf 4362477609) (lf 4362477609)) (node (lf 121510599237781) (lf 9372080995515052818484) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192090799) (lf 1130534361642156102) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10109185075051545919507) (lf 1135014319756378152) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 532533) (lf 9150548923247225389096) (lf 532533) (lf 532533)) (node (lf 778315) (lf 9150666030031676768320) (lf 778315) (lf 778315)) (node (lf 139104933028053) (lf 6493920523659648335884) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 29140078370853) (lf 1144013272338382900) (lf 29140078370853) (lf 29140078370853)) (node (lf 581699) (lf 131948912164908) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 9372026969911710318676) (lf 1990885) (lf 1990885)) (node (lf 1121531563521933528) (lf 9002983966861419020308) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 792726454291169416) (lf 117653516173379) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12249124496039062568972) (lf 8265105211006091182126) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13282196222757368004648) (lf 1130511268542185492) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162407) (lf 127556503011396) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 130856380121176) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 1080980471888609364) (lf 1433647) (lf 1433647)) (node (lf 43435743043599) (lf 9150404814656219037748) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040960235) (lf 1130538756467507222) (lf 16040960235) (lf 16040960235))) (node (node (lf 1138699) (lf 3178869) (lf 1138699) (lf 1138699)) (node (lf 3557187621) (lf 7084360464600666636328) (lf 3557187621) (lf 3557187621)) (node (lf 103367511405016791359471638) (lf 1080963973643878454) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1657386792527921200) (lf 1130534363923857512) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 116560313360516) (lf 123156241842220) (lf 116560313360516) (lf 116560313360516)) (node (lf 2056383) (lf 1116988373152940076) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 9298122895628379537484) (lf 6241820749) (lf 6241820749)) (node (lf 66528440148023) (lf 96766418878476) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 96218610196615) (lf 918839888039215168) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670172895966150788) (lf 1135039055815114796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 9372063014101892137072) (lf 7315693605) (lf 7315693605)) (node (lf 9335178535360133824700) (lf 91270471270436) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1089541) (lf 3375437) (lf 1089541) (lf 1089541)) (node (lf 105015240155303) (lf 1135024764781297750) (lf 105015240155303) (lf 105015240155303)) (node (lf 7718232147) (lf 9298077846437966217268) (lf 7718232147) (lf 7718232147)) (node (lf 68726792233005) (lf 1130537658029604902) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5167751181) (lf 3359103) (lf 5167751181) (lf 5167751181)) (node (lf 1098981675319574692) (lf 864783492666884136) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1777753) (lf 9372062982216054931510) (lf 1777753) (lf 1777753)) (node (lf 7986913395) (lf 936826796945555464) (lf 7986913395) (lf 7986913395))) (node (node (lf 729111) (lf 1008913530592428078) (lf 729111) (lf 729111)) (node (lf 12953559221) (lf 100060793061420) (lf 12953559221) (lf 12953559221)) (node (lf 6376054863) (lf 1135023662652096590) (lf 6376054863) (lf 6376054863)) (node (lf 135805995245751) (lf 127552744914956) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 22542605918217) (lf 1116998268757737507) (lf 22542605918217) (lf 22542605918217)) (node (lf 15637995657) (lf 9150404811357684154414) (lf 15637995657) (lf 15637995657)) (node (lf 7449944167) (lf 16845438984) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 1062963872409681958) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622125) (lf 1117024657037197347) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327403610133) (lf 9150548929844295155764) (lf 64327403610133) (lf 64327403610133)) (node (lf 1957999) (lf 1044942873944719428) (lf 1957999) (lf 1957999))) (node (node (lf 95667109314694) (lf 918826693899681832) (lf 95667109314694) (lf 95667109314694)) (node (lf 1107989974220161190) (lf 1080956277062484008) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136904298930391) (lf 7896161332227578953792) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528305913909) (lf 96766150443016) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 122058542596238) (lf 963869287243235380) (lf 122058542596238) (lf 122058542596238)) (node (lf 1564855) (lf 1144019866924613676) (lf 1564855) (lf 1564855)) (node (lf 15101321433) (lf 1144052852273938510) (lf 15101321433) (lf 15101321433)) (node (lf 8121147481) (lf 936831195797438484) (lf 8121147481) (lf 8121147481))) (node (node (lf 57727649128457) (lf 1008918479804039244) (lf 57727649128457) (lf 57727649128457)) (node (lf 1044953874766004360) (lf 954858784151945262) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16040911015) (lf 1130512367651176462) (lf 16040911015) (lf 16040911015)) (node (lf 3424537) (lf 9076770958549554233392) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3195235) (lf 11208302727) (lf 11208302727)) (node (lf 132503030849705) (lf 810740295393443880) (lf 132503030849705) (lf 132503030849705)) (node (lf 134704470204565) (lf 8265006136212335362102) (lf 134704470204565) (lf 134704470204565)) (node (lf 140203773485231) (lf 138003206504536) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12013723795) (lf 107214061027372) (lf 12013723795) (lf 12013723795)) (node (lf 532521) (lf 9150593959243499175976) (lf 532521) (lf 532521)) (node (lf 1827037) (lf 9372062987713613070400) (lf 1827037) (lf 1827037)) (node (lf 136905641074869) (lf 8707529812508821061644) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 125906229469349) (lf 864791188510081078) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 963886874261880876) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 9150593984532266614870) (lf 1990887) (lf 1990887)) (node (lf 1024123) (lf 90170020102166) (lf 1024123) (lf 1024123))) (node (node (lf 1044931881915957384) (lf 123158389325902) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130306155323595) (lf 9371909855430677545006) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145191) (lf 1130522263658627092) (lf 16175145191) (lf 16175145191)) (node (lf 3375405) (lf 13960265798) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 135255500439656) (lf 1335429)) (node (lf 61026184060943) (lf 1135023665269669972) (lf 61026184060943) (lf 61026184060943)) (node (lf 12322920480632667160590) (lf 7896071253637961613364) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040943787) (lf 1130512369127571492) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412517) (lf 8855247895680004816936) (lf 64324987412517) (lf 64324987412517)) (node (lf 122610110881943) (lf 9150539923744552026166) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507192074449) (lf 1130537662727225452) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 5838921751) (lf 131954482479148) (lf 5838921751) (lf 5838921751)) (node (lf 1126004373065187498) (lf 864790088797028396) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 761933) (lf 9298167931624653324364) (lf 761933) (lf 761933)) (node (lf 113038991888536552793096246) (lf 936857583540027404) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 127004935774343) (lf 105558351306816) (lf 127004935774343) (lf 127004935774343)) (node (lf 12027736550504384708614) (lf 1144052852273938476) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906709733) (lf 1130485978969063432) (lf 15906709733) (lf 15906709733)) (node (lf 14093884496544902398014) (lf 118758262374436) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483134469) (lf 3539277) (lf 2483134469) (lf 2483134469)) (node (lf 96218744414351) (lf 1144031966183538774) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309199059) (lf 1008905279020580916) (lf 16309199059) (lf 16309199059)) (node (lf 132507057873101) (lf 1130512369932877872) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13691363466) (lf 3473791) (lf 13691363466) (lf 13691363466)) (node (lf 1098981675319459988) (lf 8855301938875533361192) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 66526963769431) (lf 8265060184905422045248) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986896947) (lf 81372987424776) (lf 7986896947) (lf 7986896947))) (node (node (lf 729097) (lf 1116988373153112110) (lf 729097) (lf 729097)) (node (lf 1564735) (lf 1080963973643681836) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 1117010363385823310) (lf 17114603743) (lf 17114603743)) (node (lf 9372063017957968363734) (lf 7231871352502177021966) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 57727649128487) (lf 1135012667535679552) (lf 57727649128487) (lf 57727649128487)) (node (lf 15638143173) (lf 7822284274044454305838) (lf 15638143173) (lf 15638143173)) (node (lf 7986864231) (lf 138002669076492) (lf 7986864231) (lf 7986864231)) (node (lf 3449251) (lf 130853024677926) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 1006706695) (lf 1006706695)) (node (lf 4362477615) (lf 1135039060579942512) (lf 4362477615) (lf 4362477615)) (node (lf 102762089264516544363790356) (lf 9150593965840568942644) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856700463) (lf 1130537660042870852) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3288440841) (lf 1008898681950724136) (lf 3288440841) (lf 3288440841)) (node (lf 9076653868811560468630) (lf 7896161319033439420456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885013) (lf 9371900858127027437632) (lf 16711885013) (lf 16711885013)) (node (lf 112434676557187076642734132) (lf 118756383326216) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 319523) (lf 1008913530995081268) (lf 319523) (lf 319523)) (node (lf 2089151) (lf 1008918473160097836) (lf 2089151) (lf 2089151)) (node (lf 15101305041) (lf 9298122900026426048596) (lf 15101305041) (lf 15101305041)) (node (lf 8121032793) (lf 936856484565254164) (lf 8121032793) (lf 8121032793))) (node (node (lf 128104447402149) (lf 1135019267223158860) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980235) (lf 1135002771931119662) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 1130533258372415502) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440925) (lf 129754184122416) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3178857) (lf 13355835527) (lf 13355835527)) (node (lf 131953275027624) (lf 92364211585064) (lf 131953275027624) (lf 131953275027624)) (node (lf 9002984002601856041108) (lf 9371810780636921724982) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1080995317913796782) (lf 138005085552756) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 172051) (lf 105564055535660) (lf 172051) (lf 172051)) (node (lf 516157) (lf 9372026945722454507560) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 1008918473160114252) (lf 1827027) (lf 1827027)) (node (lf 134705544077493) (lf 936831195260567564) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1026919682362613922) (lf 963870386754863158) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 55531042086981) (lf 1135023662652096556) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 9298239994716249522262) (lf 1925315) (lf 1925315)) (node (lf 2056435) (lf 107762206408726) (lf 2056435) (lf 2056435))) (node (node (lf 11745452171) (lf 136352529055822) (lf 11745452171) (lf 11745452171)) (node (lf 130305886871693) (lf 9371954891426951331886) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905372803301) (lf 1130538756333289492) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359023) (lf 1108004269548552280) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 1335431) (lf 1335431)) (node (lf 61026049777679) (lf 1144030866671910996) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206733) (lf 9298023803242437673012) (lf 15101206733) (lf 15101206733)) (node (lf 68727060930667) (lf 1130500274633703462) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624500363) (lf 3219847) (lf 13624500363) (lf 13624500363)) (node (lf 64324987297813) (lf 7527091329569755938856) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164759) (lf 8855446061760190873654) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507057660081) (lf 16846274670) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14429642887) (lf 138551552344108) (lf 14429642887) (lf 14429642887)) (node (lf 532541) (lf 963869282075574316) (lf 532541) (lf 532541)) (node (lf 16980386013) (lf 9372026965513663807564) (lf 16980386013) (lf 16980386013)) (node (lf 140204444672231) (lf 972891878117277708) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 6715398561535624495238) (lf 963875879145439267) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14564253893) (lf 8264952088618760306734) (lf 14564253893) (lf 14564253893)) (node (lf 16443613413) (lf 1130511267736879112) (lf 16443613413) (lf 16443613413)) (node (lf 1148555360443678910) (lf 8560081975002093977638) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4630814725) (lf 3539279) (lf 4630814725) (lf 4630814725)) (node (lf 7010555477762724118670) (lf 1117015860944044067) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16309182611) (lf 1144013269854961716) (lf 16309182611) (lf 16309182611)) (node (lf 139104396091597) (lf 1130533260654116912) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3154239499) (lf 131954482479139) (lf 3154239499) (lf 3154239499)) (node (lf 65424633258023) (lf 918826688195428392) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510288981) (lf 9371864829330008408128) (lf 6510288981) (lf 6510288981)) (node (lf 16577880275) (lf 6493992579054663139336) (lf 16577880275) (lf 16577880275))) (node (node (lf 156136825651220) (lf 819754099167117364) (lf 156136825651220) (lf 156136825651220)) (node (lf 4228309039) (lf 918839882200645676) (lf 4228309039) (lf 4228309039)) (node (lf 2089183) (lf 1117015860944044110) (lf 2089183) (lf 2089183)) (node (lf 9372063017957162926262) (lf 8781442890692871716878) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 3288670245) (lf 112155421147203) (lf 3288670245) (lf 3288670245)) (node (lf 14564335753) (lf 9150449847353957941294) (lf 14564335753) (lf 14564335753)) (node (lf 7986798631) (lf 1130534357749841932) (lf 7986798631) (lf 7986798631)) (node (lf 3358987) (lf 936857585955946544) (lf 3358987) (lf 3358987)))) (node (node (node (lf 1543626759) (lf 3318163) (lf 1543626759) (lf 1543626759)) (node (lf 3288703017) (lf 1135043453861691459) (lf 3288703017) (lf 3288703017)) (node (lf 119311307530389) (lf 9298239976024551850036) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826438291503) (lf 138002669551686) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 149536802717704) (lf 1080971124227833896) (lf 149536802717704) (lf 149536802717704)) (node (lf 532535) (lf 9298113868637915480104) (lf 532535) (lf 532535)) (node (lf 761939) (lf 9371909865326282195008) (lf 761939) (lf 761939)) (node (lf 139104664576213) (lf 936826797213990924) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1368227) (lf 1116991671687995444) (lf 1368227) (lf 1368227)) (node (lf 12953559217) (lf 1144026463994478636) (lf 12953559217) (lf 12953559217)) (node (lf 942181) (lf 9298167936022699835476) (lf 942181) (lf 942181)) (node (lf 136905641238745) (lf 1062963871201722388) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 97318121808009) (lf 1144026463994478659) (lf 97318121808009) (lf 97318121808009)) (node (lf 42336231399437) (lf 8855392014166615818286) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642281) (lf 16845488142) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178789) (lf 1062963874422947908) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3309933) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12282405043) (lf 1080956277062205480) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254343) (lf 8265060179407863906358) (lf 65426915254343) (lf 65426915254343)) (node (lf 1974385) (lf 1130531064315183192) (lf 1974385) (lf 1974385))) (node (node (lf 5704687637) (lf 112161125400620) (lf 5704687637) (lf 5704687637)) (node (lf 417835) (lf 819750793317302316) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 1144026463994495052) (lf 2056403) (lf 2056403)) (node (lf 9150688575524852891828) (lf 6493992581253686394892) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1368103) (lf 1116992774085738550) (lf 1368103) (lf 1368103)) (node (lf 11953940565910645915652) (lf 1117010363385823276) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8929278100447367282850) (lf 9372081014206750490710) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050138345532) (lf 13959872534) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 26941055082509) (lf 139648916504654) (lf 26941055082509) (lf 26941055082509)) (node (lf 121509793800333) (lf 9372062977818008420398) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835899561) (lf 1130511268676403222) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424565) (lf 1071986467645800556) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155653) (lf 3506491) (lf 16510484598) (lf 155653)) (node (lf 90673421184014633310388236) (lf 1008922871206674499) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8707854109071898132620) (lf 7896026217641687826484) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712016041) (lf 1130533258909286422) (lf 16712016041) (lf 16712016041))) (node (node (lf 11342520455) (lf 3457393) (lf 11342520455) (lf 11342520455)) (node (lf 16308920467) (lf 7895990182247599030312) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151174) (lf 954863182198456374) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312605488510992432) (lf 14496522328) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 116558232961156) (lf 116553870237740) (lf 116558232961156) (lf 116558232961156)) (node (lf 2056381) (lf 963865983540641836) (lf 2056381) (lf 2056381)) (node (lf 6510321741) (lf 9371900864724097204300) (lf 6510321741) (lf 6510321741)) (node (lf 69827109511255) (lf 936839991353720844) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 88859811084653856798556166) (lf 1144014371850010678) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295801989) (lf 1135030259721961516) (lf 14295801989) (lf 14295801989)) (node (lf 7047258149) (lf 9372063005305799114848) (lf 7047258149) (lf 7047258149)) (node (lf 1139548161054703804) (lf 135249997512726) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1335443) (lf 3260743) (lf 1335443) (lf 1335443)) (node (lf 97318524510375) (lf 1080981571400237142) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 8265060178308352278580) (lf 1728595) (lf 1728595)) (node (lf 68727060930605) (lf 1130531060959739942) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 368653) (lf 3473789) (lf 368653) (lf 368653)) (node (lf 103915996881045) (lf 9150404808059149271080) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076770979996205891734) (lf 9298239977124063477814) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1085498367919390896) (lf 936825697433911304) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972877333) (lf 1008901980485435427) (lf 5972877333) (lf 5972877333)) (node (lf 499757) (lf 1144013269854748716) (lf 499757) (lf 499757)) (node (lf 6510338135) (lf 1008922871206674510) (lf 6510338135) (lf 6510338135)) (node (lf 136905775308983) (lf 8707836057283482812428) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1384489) (lf 1008913531800387648) (lf 1384489) (lf 1384489)) (node (lf 14027382921) (lf 7896026214343152943150) (lf 14027382921) (lf 14027382921)) (node (lf 15369543845) (lf 1130534357481406472) (lf 15369543845) (lf 15369543845)) (node (lf 3187075) (lf 8781541983078813581350) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 1135030264486920288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 9371900851529957670964) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135039063399416012) (lf 1130512371275055172) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 9961593105863866925062) (lf 819747502097350696) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802505322663) (lf 954855485617061928) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564384981) (lf 1116998268757852224) (lf 14564384981) (lf 14564384981)) (node (lf 68727597867123) (lf 91268592222216) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1826967) (lf 954862087988478004) (lf 1826967) (lf 1826967)) (node (lf 1581247) (lf 1080969471201902636) (lf 1581247) (lf 1581247)) (node (lf 193520556818524) (lf 1144046255204073550) (lf 193520556818524) (lf 193520556818524)) (node (lf 8121147509) (lf 13959806990) (lf 8121147509) (lf 8121147509))) (node (node (lf 57727112224777) (lf 963882483530252364) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044949476048404616) (lf 8265060175009817395246) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15638257831) (lf 1130494775464869902) (lf 15638257831) (lf 15638257831)) (node (lf 3522833) (lf 1071971072335527984) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 4765048839) (lf 4765048839)) (node (lf 7583703081) (lf 1144052852273938499) (lf 7583703081) (lf 7583703081)) (node (lf 134704738771141) (lf 7527136373262611120182) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203907735783) (lf 1130538759688732742) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10134659219) (lf 1144006675268616232) (lf 10134659219) (lf 10134659219)) (node (lf 8120705077) (lf 9298122875837170237480) (lf 8120705077) (lf 8120705077)) (node (lf 1007711) (lf 9298239982621621616704) (lf 1007711) (lf 1007711)) (node (lf 139104933028021) (lf 7231790286609372577804) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88255274378863047984037892) (lf 1144013269854871604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 136347495546924) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 9298276022413756923988) (lf 1876163) (lf 1876163)) (node (lf 136905708339416) (lf 118757188632596) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1044931881915957412) (lf 117660831105102) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12249124504285601153036) (lf 8855401021365870575662) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13282196226605860044840) (lf 1130512368053829652) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3211559) (lf 130855037943876) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 134154915053656) (lf 1106053)) (node (lf 61026184060971) (lf 1117009266760155220) (lf 61026184060971) (lf 61026184060971)) (node (lf 61028197523471) (lf 7527136372163099492404) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906726091) (lf 16845553686) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033287691) (lf 3277173) (lf 5033287691) (lf 5033287691)) (node (lf 3557187605) (lf 7527082322370501181480) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038939215052822) (lf 1135007169977630774) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507192107241) (lf 1130538761970434152) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 123151745310764) (lf 1237015) (lf 1237015)) (node (lf 1466539) (lf 1135002771930857516) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 9371909871923351961676) (lf 8389369941) (lf 8389369941)) (node (lf 69826975260759) (lf 936856484028383244) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 127005338443943) (lf 918839882200670272) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 1144046255204073516) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 9372081028500401651824) (lf 7852564549) (lf 7852564549)) (node (lf 2089087) (lf 8560081973902582349860) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3391821) (lf 2483101701) (lf 2483101701)) (node (lf 97318524477583) (lf 1135024762163740739) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839151123) (lf 9371864822732938641460) (lf 5839151123) (lf 5839151123)) (node (lf 110016824881924623630630988) (lf 1130538757541249062) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9463480452) (lf 3383707) (lf 9463480452) (lf 9463480452)) (node (lf 1098981675319574676) (lf 7822284270745919422504) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287348821) (lf 918839882334961728) (lf 53332287348821) (lf 53332287348821)) (node (lf 7852679251) (lf 78074452492296) (lf 7852679251) (lf 7852679251))) (node (node (lf 172041) (lf 1080959579020197934) (lf 172041) (lf 172041)) (node (lf 16980123837) (lf 954863182198259756) (lf 16980123837) (lf 16980123837)) (node (lf 8523604055) (lf 1144030862041055310) (lf 8523604055) (lf 8523604055)) (node (lf 140204310323415) (lf 129751768203276) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 57727112241189) (lf 1116998271643877440) (lf 57727112241189) (lf 57727112241189)) (node (lf 14564335813) (lf 9371765740242601426990) (lf 14564335813) (lf 14564335813)) (node (lf 7986815079) (lf 666609718919331852) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 13960003622) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221666949) (lf 3539287) (lf 13221666949) (lf 13221666949)) (node (lf 3288719405) (lf 1117024659922944112) (lf 3288719405) (lf 3288719405)) (node (lf 51132995510293) (lf 9298122882434240004148) (lf 51132995510293) (lf 51132995510293)) (node (lf 62129856897071) (lf 1130531062973005892) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1006739465) (lf 918841537642201128) (lf 1006739465) (lf 1006739465)) (node (lf 1107989974220161174) (lf 1116985074618318888) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711885015) (lf 8855392024062220468288) (lf 16711885015) (lf 16711885015)) (node (lf 68727329169461) (lf 107761266884616) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1843393) (lf 963877534721294388) (lf 1843393) (lf 1843393)) (node (lf 17114325175) (lf 112155421147180) (lf 17114325175) (lf 17114325175)) (node (lf 15101321425) (lf 8265105231896812109908) (lf 15101321425) (lf 15101321425)) (node (lf 66528306077785) (lf 82473304375316) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 7046766601) (lf 1080976073842098252) (lf 7046766601) (lf 7046766601)) (node (lf 1663051) (lf 963865983540903982) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 138002669092878) (lf 16577781959) (lf 16577781959)) (node (lf 3522841) (lf 118759067680816) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355786375) (lf 3228003) (lf 13355786375) (lf 13355786375)) (node (lf 132504104607919) (lf 819747494782402600) (lf 132504104607919) (lf 132504104607919)) (node (lf 9003002018649834406084) (lf 8855301946572114755638) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203773452463) (lf 138004280246376) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161207443) (lf 98966985670700) (lf 14161207443) (lf 14161207443)) (node (lf 8120705065) (lf 9298167911833444024360) (lf 8120705065) (lf 8120705065)) (node (lf 1810643) (lf 9372081002112122585152) (lf 1810643) (lf 1810643)) (node (lf 139104664461525) (lf 81373255860236) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 125905424130181) (lf 878307492667850806) (lf 125905424130181) (lf 125905424130181)) (node (lf 1663171) (lf 1008922871206674476) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 9298167937122211463254) (lf 1892547) (lf 1892547)) (node (lf 1040507) (lf 7305658333195195957270) (lf 1040507) (lf 1040507))) (node (node (lf 1044931881915941000) (lf 131954482479182) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 114912724082829) (lf 8855446057362144362542) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712016103) (lf 1130533258775068692) (lf 16712016103) (lf 16712016103)) (node (lf 3391789) (lf 118760544075846) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 135255768875116) (lf 1597573)) (node (lf 25841409253391) (lf 1135023662652096579) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920488879339945998) (lf 8265006135112823734324) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 15772246187) (lf 1130531060825522212) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 3277175) (lf 13624254603) (lf 13624254603)) (node (lf 3557072917) (lf 9150395800859894513704) (lf 3557072917) (lf 3557072917)) (node (lf 135804250415303) (lf 8265105215404137693238) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507192074417) (lf 16846258284) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12282159251) (lf 136350381572140) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 918833285130780716) (lf 1548349) (lf 1548349)) (node (lf 1024093) (lf 9371954907919625748556) (lf 1024093) (lf 1024093)) (node (lf 140204444672243) (lf 7969885229540465754124) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 100617059360903) (lf 107215269249088) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503909063) (lf 810743595673223214) (lf 15503909063) (lf 15503909063)) (node (lf 16443580645) (lf 1130493675550572552) (lf 16443580645) (lf 16443580645)) (node (lf 14093884496544365527102) (lf 127554355527716) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971407) (lf 1080987066810892384) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295916691) (lf 1080962874132250676) (lf 14295916691) (lf 14295916691)) (node (lf 139104127639757) (lf 138002669371440) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112159649513604) (lf 3506559) (lf 112159649513604) (lf 112159649513604)) (node (lf 1499191) (lf 9150449844055423057960) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 8855355995265201438784) (lf 6510288983) (lf 6510288983)) (node (lf 16577896691) (lf 6124994647185017716744) (lf 16577896691) (lf 16577896691))) (node (node (lf 1261056275651919880) (lf 1135002774548742190) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 4362592311) (lf 1116992771199516716) (lf 4362592311) (lf 4362592311)) (node (lf 1843423) (lf 1135024762163740750) (lf 1843423) (lf 1843423)) (node (lf 9372063017957968363702) (lf 8707610878401625505806) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 2751782921) (lf 1135014321366990912) (lf 2751782921) (lf 2751782921)) (node (lf 14564237449) (lf 7896071250339426730030) (lf 14564237449) (lf 14564237449)) (node (lf 7449927751) (lf 972854493581082636) (lf 7449927751) (lf 7449927751)) (node (lf 3482023) (lf 135251071254566) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 3440987) (lf 1543577607) (lf 1543577607)) (node (lf 62126769446959) (lf 1144046257687216240) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726248130400632852) (lf 9298167918430513791028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438324303) (lf 1130538759554515012) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1225005487863463944) (lf 1008913530189774888) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 4362526773) (lf 8265096200508301541416) (lf 4362526773) (lf 4362526773)) (node (lf 16711950553) (lf 8855401031261475225664) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028083) (lf 127552476479496) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 352291) (lf 1080962877555081268) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 1080976068271767596) (lf 1581121) (lf 1581121)) (node (lf 15101272273) (lf 9371909876321398472788) (lf 15101272273) (lf 15101272273)) (node (lf 136905775554793) (lf 9002893894868871446548) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 97318121824393) (lf 1135019264605519939) (lf 97318121824393) (lf 97318121824393)) (node (lf 15772246155) (lf 1144009971320078382) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 1130534357884059662) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 130853695766576) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208417415) (lf 3211625) (lf 11208417415) (lf 11208417415)) (node (lf 131954281685166) (lf 954855485616783400) (lf 131954281685166) (lf 131954281685166)) (node (lf 9003002017000365523092) (lf 918834384776822838) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144046262788374702) (lf 138005219770486) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5704425491) (lf 105557613084716) (lf 5704425491) (lf 5704425491)) (node (lf 499755) (lf 9298275998224501112872) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 1080976068271784012) (lf 1827019) (lf 1827019)) (node (lf 9298276040563618513108) (lf 7969669056758351577100) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1026913085091496068) (lf 963877534855512118) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 11953940565911115702338) (lf 1144030862041055276) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1925283) (lf 9372026971011221946454) (lf 1925283) (lf 1925283)) (node (lf 2056427) (lf 108861718052886) (lf 2056427) (lf 2056427))) (node (node (lf 15772016811) (lf 138549404860494) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323589) (lf 9150666020136072118318) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145189) (lf 16845537300) (lf 16175145189) (lf 16175145189)) (node (lf 3408175) (lf 14497218648) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122169894) (lf 1008923970718318659) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16174948557) (lf 9371810779537410097204) (lf 16174948557) (lf 16174948557)) (node (lf 68726792478797) (lf 1130511269750145062) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 909820592747806859) (lf 3375485) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 93091568025196665124454420) (lf 819747496393097256) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804116066455) (lf 9150593966940080570422) (lf 135804116066455) (lf 135804116066455)) (node (lf 132506789224625) (lf 1130538762775740532) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14429905047) (lf 139648916504620) (lf 14429905047) (lf 14429905047)) (node (lf 8389140541) (lf 1008905279020367916) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 9298276018015710412876) (lf 14832804045) (lf 14832804045)) (node (lf 140204444672215) (lf 1044949472155336716) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 8486322024707362447522) (lf 963875884313002048) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15637995717) (lf 8855247898978539700270) (lf 15637995717) (lf 15637995717)) (node (lf 15906676933) (lf 1130512367248523272) (lf 15906676933) (lf 15906676933)) (node (lf 1148555360443547838) (lf 96768163708966) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 9463472261) (lf 3277139) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715651750) (lf 1117015860944044099) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8929188018558074372242) (lf 7896161325630509187124) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104127590605) (lf 1130534360165761072) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5301723147) (lf 92369915838504) (lf 5301723147) (lf 5301723147)) (node (lf 65424633159703) (lf 7822338313941447966760) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901717) (lf 954868679756595264) (lf 8120901717) (lf 8120901717)) (node (lf 16577880243) (lf 90169080578056) (lf 16577880243) (lf 16577880243))) (node (node (lf 156136825651212) (lf 864790095440904244) (lf 156136825651212) (lf 156136825651212)) (node (lf 8523341879) (lf 105558351282220) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 1135030259721961550) (lf 1843297) (lf 1843297)) (node (lf 9372058511608756486326) (lf 96766553096206) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 26940786647049) (lf 112163272900684) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638077577) (lf 9371810776238875213870) (lf 15638077577) (lf 15638077577)) (node (lf 6912794663) (lf 1130537656284774412) (lf 6912794663) (lf 6912794663)) (node (lf 3162383) (lf 108863462883376) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 2617368583) (lf 2617368583)) (node (lf 4362477613) (lf 1135043458626453624) (lf 4362477613) (lf 4362477613)) (node (lf 117112149942421) (lf 9372026952319524274228) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826438094895) (lf 1130522267014070342) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 149536802701320) (lf 1116985077504344104) (lf 149536802701320) (lf 149536802701320)) (node (lf 8120705079) (lf 9371900844932887904296) (lf 8120705079) (lf 8120705079)) (node (lf 761931) (lf 9150593972437638709312) (lf 761931) (lf 761931)) (node (lf 139104664576181) (lf 78074720927756) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1400995) (lf 1116999922052169780) (lf 1400995) (lf 1400995)) (node (lf 106115624304816) (lf 116553870327852) (lf 106115624304816) (lf 106115624304816)) (node (lf 106994141370981130044981282) (lf 9371954912317672259668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531563521933528) (lf 1071971070456479764) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 128104984289445) (lf 1144026468625399884) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928551661581) (lf 9150539919346505515054) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282196226605860044900) (lf 1130485979774369812) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195173) (lf 1071971073677705284) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (node (lf 12148170899) (lf 1116985074618040360) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 8855355989767643299894) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856946281) (lf 1130533263338471512) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704687637) (lf 112155286855724) (lf 5704687637) (lf 5704687637)) (node (lf 11585104751533025017898) (lf 864786790262095916) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 2056395) (lf 7896161338824648720460) (lf 2056395) (lf 2056395)) (node (lf 9298262528114529304756) (lf 8707601870102859120652) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 30239724199943) (lf 1116992771199623222) (lf 30239724199943) (lf 30239724199943)) (node (lf 14295867589) (lf 1135024762163740716) (lf 14295867589) (lf 14295867589)) (node (lf 1876069) (lf 9150666047623862812768) (lf 1876069) (lf 1876069)) (node (lf 114852565098911132447113276) (lf 118757322850326) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 59926672416805) (lf 139646433083459) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886822541) (lf 9372080992216517935150) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241449) (lf 1130512368188047382) (lf 15638241449) (lf 15638241449)) (node (lf 3359035) (lf 15839395948) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 127557845188696) (lf 286725)) (node (lf 90673421238059478307651596) (lf 1008922877850550356) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854107422429315212) (lf 8264961099116549947444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052579048063144) (lf 1130534358420930582) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11342520453) (lf 3482023) (lf 11342520453) (lf 11342520453)) (node (lf 8929043885775664726162) (lf 8264925063722461151272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103366625961301253300994070) (lf 963870381587415094) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1657386792662171696) (lf 16846094424) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 116560313360530) (lf 116561319460908) (lf 116560313360530) (lf 116560313360530)) (node (lf 1564851) (lf 1008901980485435436) (lf 1564851) (lf 1564851)) (node (lf 8389402717) (lf 8855401037858544992332) (lf 8389402717) (lf 8389402717)) (node (lf 69827109511223) (lf 91268860657676) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 88859811120682653817520134) (lf 1144014369366499382) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 1144037459110920236) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852630117) (lf 9372081019704308629600) (lf 7852630117) (lf 7852630117)) (node (lf 1139548161054572732) (lf 6494001601647080685604) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1597587) (lf 3293511) (lf 1597587) (lf 1597587)) (node (lf 97318524510351) (lf 1117010363385823299) (lf 97318524510351) (lf 97318524510351)) (node (lf 5839167571) (lf 8855355988668131672116) (lf 5839167571) (lf 5839167571)) (node (lf 62129722466349) (lf 1130533259983028262) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 630797) (lf 3506557) (lf 630797) (lf 630797)) (node (lf 134702322458773) (lf 9297978760649094119464) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061472918) (lf 9372026953419035902006) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1085498367650955440) (lf 76974940848136) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 188425) (lf 1008901984982138926) (lf 188425) (lf 188425)) (node (lf 8389107757) (lf 864791188308672556) (lf 8389107757) (lf 8389107757)) (node (lf 6510338127) (lf 1080980466318344270) (lf 6510338127) (lf 6510338127)) (node (lf 140204310421719) (lf 9076770938758344933388) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 26940786663461) (lf 1080969474624847936) (lf 26940786663461) (lf 26940786663461)) (node (lf 15638143175) (lf 8264961095818015064110) (lf 15638143175) (lf 15638143175)) (node (lf 9003074085041038983332) (lf 1130537656016338952) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3195139) (lf 108862791794726) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 1144037461594194016) (lf 1450033) (lf 1450033)) (node (lf 64327403610181) (lf 8265105214304626065460) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135037413930598604) (lf 138002669535300) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11745222795) (lf 864783498371137576) (lf 11745222795) (lf 11745222795)) (node (lf 135801968320663) (lf 963862685006020648) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762043093) (lf 1135012667535769664) (lf 136903762043093) (lf 136903762043093)) (node (lf 68727597867093) (lf 936845488643506184) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1564815) (lf 954862082686738484) (lf 1564815) (lf 1564815)) (node (lf 17114341567) (lf 1116998268757737516) (lf 17114341567) (lf 17114341567)) (node (lf 193520556818520) (lf 1135043453861691470) (lf 193520556818520) (lf 193520556818520)) (node (lf 66528440295513) (lf 118756785979406) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3288670217) (lf 1008918477656555596) (lf 3288670217) (lf 3288670217)) (node (lf 1044953874094915720) (lf 9298077843139431333934) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16577847527) (lf 1130500273023090702) (lf 16577847527) (lf 16577847527)) (node (lf 3358995) (lf 13960085552) (lf 3358995) (lf 3358995)))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 7583834161) (lf 1144052856904466556) (lf 7583834161) (lf 7583834161)) (node (lf 134704738771093) (lf 864791189248278582) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192058031) (lf 13288562758) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12013707411) (lf 1144021519011135528) (lf 12013707411) (lf 12013707411)) (node (lf 434217) (lf 9371909852132142661672) (lf 434217) (lf 434217)) (node (lf 680011) (lf 9372026958916594040896) (lf 680011) (lf 680011)) (node (lf 136905641205973) (lf 936830095748923404) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88255274414891845003001860) (lf 1144021519816441908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 138546787237932) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 9372062998708729348180) (lf 1876131) (lf 1876131)) (node (lf 136905574121688) (lf 129752305074196) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 8560081976655523119240) (lf 123156241842254) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827939107644646129676) (lf 9150548926545760272430) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13282196226605860028456) (lf 138002669142036) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3309863) (lf 134153572876356) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 135254426697816) (lf 1138821)) (node (lf 26941189316623) (lf 1117009263874179139) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879339946054) (lf 864790089736650804) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 15906726059) (lf 1130500274499485732) (lf 15906726059) (lf 15906726059))) (node (node (lf 9814001136676590682123) (lf 3309941) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 7852171315) (lf 810740297138339880) (lf 7852171315) (lf 7852171315)) (node (lf 103367511432038389123694614) (lf 1144014369366589494) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507192107217) (lf 16846225512) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3691175955) (lf 123158389325868) (lf 3691175955) (lf 3691175955)) (node (lf 2056371) (lf 1144009971319816236) (lf 2056371) (lf 2056371)) (node (lf 761941) (lf 8855446073854818779212) (lf 761941) (lf 761941)) (node (lf 69826975162455) (lf 8707745985290935238668) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 100616656707719) (lf 918841539252813888) (lf 100616656707719) (lf 100616656707719)) (node (lf 47834057990151) (lf 1135043453861691436) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564517) (lf 9372081032898448162936) (lf 7852564517) (lf 7852564517)) (node (lf 14093884496544902529118) (lf 96768029491236) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 4630585349) (lf 4630585349)) (node (lf 131403519221927) (lf 1135024766928781398) (lf 131403519221927) (lf 131403519221927)) (node (lf 102158438002440724053245970) (lf 954862082686828596) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 110016382146554406048989228) (lf 16845684774) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112159649513604) (lf 3408255) (lf 112159649513604) (lf 112159649513604)) (node (lf 1098977826827436180) (lf 7896071247040891846696) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882133) (lf 7822338327135587500096) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852679219) (lf 6051198663690790535176) (lf 7852679219) (lf 7852679219))) (node (node (lf 5972860937) (lf 1080971124630487086) (lf 5972860937) (lf 5972860937)) (node (lf 16980091061) (lf 963870381587218476) (lf 16980091061) (lf 16980091061)) (node (lf 8523604047) (lf 1008923970718318670) (lf 8523604047) (lf 8523604047)) (node (lf 140204310323383) (lf 8559955861018387841038) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 3288670247) (lf 1116998268757762112) (lf 3288670247) (lf 3288670247)) (node (lf 15638077637) (lf 7527136368864564609070) (lf 15638077637) (lf 15638077637)) (node (lf 7047274567) (lf 675616918174089228) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 118758396592166) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3211609) (lf 13221798021) (lf 13221798021)) (node (lf 62125695688749) (lf 1117024662070427760) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327135043605) (lf 9371909858729212428340) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826572574799) (lf 1130533261996294212) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288457229) (lf 107213658636328) (lf 3288457229) (lf 3288457229)) (node (lf 1107986125593821334) (lf 1134999473396236328) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272277) (lf 9150539929242110165056) (lf 15101272277) (lf 15101272277)) (node (lf 112434676557187077582258228) (lf 1044949471886901256) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1835200) (lf 1008905283517022260) (lf 1835200) (lf 1835200)) (node (lf 1564847) (lf 954875276826345516) (lf 1564847) (lf 1564847)) (node (lf 123709890961617) (lf 8855401042256591503444) (lf 123709890961617) (lf 123709890961617)) (node (lf 8121131113) (lf 8707610881700160389140) (lf 8121131113) (lf 8121131113))) (node (node (lf 97318121824421) (lf 1117004865827602499) (lf 97318121824421) (lf 97318121824421)) (node (lf 5302231115) (lf 1008901980485697582) (lf 5302231115) (lf 5302231115)) (node (lf 16577781927) (lf 1130522263255973902) (lf 16577781927) (lf 16577781927)) (node (lf 3375389) (lf 9076843016143592292400) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134610055) (lf 3260771) (lf 10134610055) (lf 10134610055)) (node (lf 132504104607913) (lf 864783491727196200) (lf 132504104607913) (lf 132504104607913)) (node (lf 8117540287063797563540) (lf 9150449851752004452406) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144046262788374758) (lf 138004548681836) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 945853788350218387) (lf 107214463729708) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 991297) (lf 9371954888128416448552) (lf 991297) (lf 991297)) (node (lf 1810635) (lf 954875276826361932) (lf 1810635) (lf 1810635)) (node (lf 139104664461493) (lf 6493929530858903093260) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125906229436549) (lf 918841538581725238) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728707) (lf 1080980466318344236) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 9371954913417183887446) (lf 1892515) (lf 1892515)) (node (lf 2072827) (lf 91269531746326) (lf 2072827) (lf 2072827))) (node (node (lf 1400875) (lf 136350381572174) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 9150593962542034059310) (lf 130305886871749) (lf 130305886871749)) (node (lf 136904835915945) (lf 1130534358286712852) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457325) (lf 127556637229126) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 135256305746036) (lf 1138823)) (node (lf 61026049810447) (lf 1135023667417153620) (lf 61026049810447) (lf 61026049810447)) (node (lf 12322920488879339913230) (lf 8855301945472603127860) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9224444023324234301610) (lf 1130533259848810532) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 7852171301) (lf 9371756729744811786280) (lf 7852171301) (lf 7852171301)) (node (lf 119311441649815) (lf 8855401025763917086774) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507191877809) (lf 1130537662861443182) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14429642899) (lf 136352529055788) (lf 14429642899) (lf 14429642899)) (node (lf 4362575925) (lf 98961281417260) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 9150666036628746534988) (lf 15101305045) (lf 15101305045)) (node (lf 136905775538391) (lf 9076689873965052117004) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 127005875364007) (lf 954868685058244672) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575395639430) (lf 7822230230848925761582) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 1130494775062216712) (lf 15638241477) (lf 15638241477)) (node (lf 115457101795695841518534718) (lf 134151425392676) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483200005) (lf 3408207) (lf 2483200005) (lf 2483200005)) (node (lf 105015105872015) (lf 1080987063388209219) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309215443) (lf 1116991671688085556) (lf 16309215443) (lf 16309215443)) (node (lf 139104396091621) (lf 1130522265537675312) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13691363460) (lf 3539327) (lf 13691363460) (lf 13691363460)) (node (lf 3691307031) (lf 9298023796645367906344) (lf 3691307031) (lf 3691307031)) (node (lf 8120901719) (lf 9150503900445091135552) (lf 8120901719) (lf 8120901719)) (node (lf 16443662547) (lf 7305586267904576503816) (lf 16443662547) (lf 16443662547))) (node (node (lf 156134677839884) (lf 1144009973803499566) (lf 156134677839884) (lf 156134677839884)) (node (lf 4362592303) (lf 1135007169977434156) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 1144031961552699470) (lf 17114587351) (lf 17114587351)) (node (lf 9372063017957968232630) (lf 91268994875406) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 7046766631) (lf 1144019866924638272) (lf 7046766631) (lf 7046766631)) (node (lf 15637979273) (lf 8265006131814288850990) (lf 15637979273) (lf 15637979273)) (node (lf 7449927719) (lf 1130522263121756172) (lf 7449927719) (lf 7449927719)) (node (lf 3514795) (lf 936856486444302384) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3473755) (lf 2617319431) (lf 2617319431)) (node (lf 7583703087) (lf 1144046259834699888) (lf 7583703087) (lf 7583703087)) (node (lf 102762974726246480931749908) (lf 9371954894725486215220) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826438324271) (lf 13154345028) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 149534520999944) (lf 1080956277062172707) (lf 149534520999944) (lf 149534520999944)) (node (lf 450613) (lf 8855392010868080934952) (lf 450613) (lf 450613)) (node (lf 1117015867454570708) (lf 9150548936441364922432) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905641320661) (lf 6124958620587021942796) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 417827) (lf 1080962874132160564) (lf 417827) (lf 417827)) (node (lf 1441187619047702576) (lf 1117004865827602476) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1013431976714764496) (lf 8855446078252865290324) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 136905775554777) (lf 107762072190996) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 128104984289447) (lf 1135019269370642508) (lf 128104984289447) (lf 128104984289447)) (node (lf 1053954476615417994) (lf 7896161322331974303790) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 66528037642343) (lf 1130537656418992142) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490077) (lf 8560181070686570725444) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355901063) (lf 3178861) (lf 13355901063) (lf 13355901063)) (node (lf 131954281685160) (lf 963862685005742120) (lf 131954281685160) (lf 131954281685160)) (node (lf 9003002018649834291348) (lf 7822338321638029361206) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1144046262788341934) (lf 1704059) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 434197) (lf 107215269134380) (lf 434197) (lf 434197)) (node (lf 1007677) (lf 9372062974519473537064) (lf 1007677) (lf 1007677)) (node (lf 2056415) (lf 1117004865827618892) (lf 2056415) (lf 2056415)) (node (lf 9298276040563618513076) (lf 9076473701182937939980) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8412526037914533249156) (lf 1008906378532118582) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953868503918561476612) (lf 1008923970718318636) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1990851) (lf 9298276023513268551766) (lf 1990851) (lf 1990851)) (node (lf 2072701) (lf 1062963871335940118) (lf 2072701) (lf 2072701))) (node (node (lf 15771984011) (lf 138546787237955) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323533) (lf 9298239972726016966702) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388457) (lf 1130494776001740822) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457327) (lf 1062977069367787624) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 91277957880799342247591950) (lf 1008923977362178134) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 132506252353741) (lf 918833285265195060) (lf 132506252353741) (lf 132506252353741)) (node (lf 68726792478765) (lf 1130512369261789222) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 7822239234749645635624) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 9298167919530025418806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1085498367919587536) (lf 16846323828) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 963870385950048390) (lf 139651063988268) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074925) (lf 1080962874132037676) (lf 4094074925) (lf 4094074925)) (node (lf 16980353237) (lf 9372062994310682837068) (lf 16980353237) (lf 16980353237)) (node (lf 140204444672183) (lf 1062963870664851468) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8486285992611741450374) (lf 963875879145463872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13356277897) (lf 9150395804158429397038) (lf 13356277897) (lf 13356277897)) (node (lf 15906676901) (lf 1130522262853320712) (lf 15906676901) (lf 15906676901)) (node (lf 1148555359906676926) (lf 7305793449980110340134) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10000343173) (lf 3293523) (lf 10000343173) (lf 10000343173)) (node (lf 8781442908838841073806) (lf 1117015865977405536) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1744981) (lf 8265096207105371308084) (lf 1744981) (lf 1744981)) (node (lf 9298240007368016167116) (lf 1130537658700693552) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3154239495) (lf 107213658357800) (lf 3154239495) (lf 3154239495)) (node (lf 100617327796375) (lf 8265060171711282511912) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120967257) (lf 963875879145553984) (lf 8120967257) (lf 8120967257)) (node (lf 16309182643) (lf 6494001586253917896712) (lf 16309182643) (lf 16309182643))) (node (node (lf 1279072875734794252) (lf 918833290969448500) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8523341871) (lf 954868679756480556) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348696) (lf 1144037459110920270) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2039929) (lf 107761669537806) (lf 2039929) (lf 2039929))) (node (node (lf 57727649128485) (lf 954875276826345539) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638143113) (lf 918829986730311726) (lf 15638143113) (lf 15638143113)) (node (lf 16040927463) (lf 16845471756) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 972891880533196848) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764852231) (lf 3408225) (lf 4764852231) (lf 4764852231)) (node (lf 62126769446957) (lf 1144050655733727352) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704470319253) (lf 9298276004821570879540) (lf 134704470319253) (lf 134704470319253)) (node (lf 110621361578709332567834670) (lf 1130531063107223622) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 3422724115) (lf 1116999921246863400) (lf 3422724115) (lf 3422724115)) (node (lf 450601) (lf 8265105207707556298792) (lf 450601) (lf 450601)) (node (lf 1007709) (lf 9298167925027583557696) (lf 1007709) (lf 1007709)) (node (lf 134706483601589) (lf 6051198665889813790732) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1466531) (lf 1135006073083625524) (lf 1466531) (lf 1466531)) (node (lf 1597507) (lf 117653516173356) (lf 1597507) (lf 1597507)) (node (lf 1892581) (lf 9150666041026793046100) (lf 1892581) (lf 1892581)) (node (lf 136905708437736) (lf 1098992668220751892) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 128104447385737) (lf 116553870327875) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124504285601153092) (lf 9298113871936450363438) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 108807751488355205487820840) (lf 1130494775867523092) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309861) (lf 13960249412) (lf 3309861) (lf 3309861)))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (node (lf 16308936883) (lf 1134999473395957800) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 9150503894947532996662) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856946225) (lf 1130534362850115672) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136283283) (lf 112163272884268) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564861) (lf 918829986595848236) (lf 1564861) (lf 1564861)) (node (lf 1126021967398977738) (lf 8265096220299510841420) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9298276040562678857908) (lf 90169349013516) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 56628540203047) (lf 1116999922186387510) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369609413) (lf 1144031961552699436) (lf 15369609413) (lf 15369609413)) (node (lf 7315726437) (lf 9298240000213807661152) (lf 7315726437) (lf 7315726437)) (node (lf 139104664527069) (lf 127553416003606) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 59926672416781) (lf 139651063988302) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707854109071898132676) (lf 7084369478396991160372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712081641) (lf 138002669158422) (lf 16712081641) (lf 16712081641)) (node (lf 3391803) (lf 1099009164921700462) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548871) (lf 3375425) (lf 129756868477016) (lf 548871)) (node (lf 90673421238059478307602444) (lf 1080980466318344259) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854109071898083468) (lf 8855256909476329340980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449976939) (lf 1130537656955863062) (lf 7449976939) (lf 7449976939))) (node (node (lf 92368171745412) (lf 3506545) (lf 92368171745412) (lf 92368171745412)) (node (lf 1482805) (lf 9150368779262130241576) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1008906378532208694) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1657386792662138928) (lf 1130533264412213352) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 954862087049461892) (lf 117653515894819) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564843) (lf 1080959575597105196) (lf 1564843) (lf 1564843)) (node (lf 794717) (lf 9150548943038434689100) (lf 794717) (lf 794717)) (node (lf 66528440279127) (lf 936845488911941644) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 100617059377319) (lf 1144021519950659638) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747289221) (lf 1117024657037197356) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693637) (lf 9298276037806919712880) (lf 7315693637) (lf 7315693637)) (node (lf 1139548160517701820) (lf 8560036937906308562980) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403519221931) (lf 1117010368419266646) (lf 131403519221931) (lf 131403519221931)) (node (lf 5704933395) (lf 9150503893848021368884) (lf 5704933395) (lf 5704933395)) (node (lf 68726792429645) (lf 1130534359494672422) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 5167751181) (lf 3539325) (lf 5167751181) (lf 5167751181)) (node (lf 846776247694688404) (lf 7527136365566029725736) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 9076798001593970114710) (lf 9298276005921082507318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1085497268139327664) (lf 6493893499862860808200) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5972877321) (lf 1008901980485607470) (lf 5972877321) (lf 5972877321)) (node (lf 1024061) (lf 918834384642424876) (lf 1024061) (lf 1024061)) (node (lf 8523620447) (lf 1117009263874179150) (lf 8523620447) (lf 8523620447)) (node (lf 140204310421687) (lf 118756651761676) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 2751782949) (lf 1080969471201927232) (lf 2751782949) (lf 2751782949)) (node (lf 14564253833) (lf 8855256906177794457646) (lf 14564253833) (lf 14564253833)) (node (lf 1892455) (lf 1130538755527983112) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 1044949473900167206) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 13221601413) (lf 13221601413)) (node (lf 26941189365801) (lf 1144037459110920259) (lf 26941189365801) (lf 26941189365801)) (node (lf 48933972254741) (lf 8855401024664405458996) (lf 48933972254741) (lf 48933972254741)) (node (lf 1135039063399366860) (lf 1130522266879852612) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 11745222791) (lf 878307491728326696) (lf 11745222791) (lf 11745222791)) (node (lf 855784546461073558) (lf 1008898681950814248) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272279) (lf 1144019866924728384) (lf 15101272279) (lf 15101272279)) (node (lf 68727597867061) (lf 8560081958509419560968) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1826959) (lf 954870335466537012) (lf 1826959) (lf 1826959)) (node (lf 12819292335) (lf 1135012667535654956) (lf 12819292335) (lf 12819292335)) (node (lf 193520556802136) (lf 1144050653250650190) (lf 193520556802136) (lf 193520556802136)) (node (lf 8121147497) (lf 130851414065166) (lf 8121147497) (lf 8121147497))) (node (node (lf 7046832169) (lf 1008918473160097859) (lf 7046832169) (lf 7046832169)) (node (lf 1044953874766020744) (lf 9371864819434403758126) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 16040911047) (lf 1130511268139532302) (lf 16040911047) (lf 16040911047)) (node (lf 3424531) (lf 8560262124484747264048) (lf 3424531) (lf 3424531)))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 106114751783081) (lf 783718697226567720) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510330671253) (lf 7896071254737473241142) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203907735727) (lf 16845946950) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161191059) (lf 95668450738220) (lf 14161191059) (lf 14161191059)) (node (lf 991285) (lf 8855446054063609479208) (lf 991285) (lf 991285)) (node (lf 12765696389844770111562) (lf 9298276011418640646208) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 136905641205941) (lf 7969660049559096819724) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99517145063557) (lf 864791194952532022) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 139646433083436) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 9372081013107238862932) (lf 1925351) (lf 1925351)) (node (lf 2056315) (lf 134150351650836) (lf 2056315) (lf 2056315))) (node (node (lf 1044928033423917192) (lf 123151745400899) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124504285601103884) (lf 9298122879135705120814) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 136905372803303) (lf 972858891627593748) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326247) (lf 1062963874557165638) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 134155988795496) (lf 1204357)) (node (lf 61026184060967) (lf 1117009268907638868) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322848423038629232654) (lf 7822284277342989189172) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16040943819) (lf 1130511269615927332) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 3162487) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 8264952085320225423400) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 8265096208204882935862) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192107185) (lf 1130534364192292972) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5838659591) (lf 131952334995500) (lf 5838659591) (lf 5838659591)) (node (lf 2056363) (lf 819754091852234796) (lf 2056363) (lf 2056363)) (node (lf 8389369933) (lf 9150593979034708475980) (lf 8389369933) (lf 8389369933)) (node (lf 69826975031351) (lf 107761535320076) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 127005875314855) (lf 105564055650368) (lf 127005875314855) (lf 127005875314855)) (node (lf 12027736546106338197510) (lf 1144050653250650156) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 6778560549) (lf 1130484879457419272) (lf 6778560549) (lf 6778560549)) (node (lf 14093884496544902529086) (lf 13959987236) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 1409392645) (lf 1409392645)) (node (lf 131403519221903) (lf 1144031961552699459) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150867) (lf 963869282075787316) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091627) (lf 1130511270421233712) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112159649513604) (lf 3441023) (lf 112159649513604) (lf 112159649513604)) (node (lf 9002857884217955877012) (lf 8265006128515753967656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401685) (lf 7896125303430559924288) (lf 5973401685) (lf 5973401685)) (node (lf 7986896979) (lf 6124985639985762959368) (lf 7986896979) (lf 7986896979))) (node (node (lf 729109) (lf 1116988376039227438) (lf 729109) (lf 729109)) (node (lf 138551351550132) (lf 1008906378532012076) (lf 138551351550132) (lf 138551351550132)) (node (lf 15101321431) (lf 1080981565829988430) (lf 15101321431) (lf 15101321431)) (node (lf 140204310192311) (lf 82472901722126) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 26940786663433) (lf 1135012670153392192) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027366537) (lf 864786791201767470) (lf 14027366537) (lf 14027366537)) (node (lf 7047274535) (lf 1130512367516958732) (lf 7047274535) (lf 7047274535)) (node (lf 3416479) (lf 127554489745446) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 3359067) (lf 1105927) (lf 1105927)) (node (lf 3288719401) (lf 1135039058432458864) (lf 3288719401) (lf 3288719401)) (node (lf 102762974726248130400632900) (lf 8855446060660679245876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826572574767) (lf 1130534361507938372) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3288457225) (lf 1008898686447255592) (lf 3288457225) (lf 3288457225)) (node (lf 1107989974220062870) (lf 1144006672785195048) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136904298930389) (lf 9298113881832055013440) (lf 136904298930389) (lf 136904298930389)) (node (lf 112434528969722038816768052) (lf 13959757832) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 303139) (lf 1008905279020490804) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 963882476215304236) (lf 17114325167) (lf 17114325167)) (node (lf 15101305049) (lf 9150548947436481200212) (lf 15101305049) (lf 15101305049)) (node (lf 8121131097) (lf 96766955749396) (lf 8121131097) (lf 8121131097))) (node (node (lf 92919941079177) (lf 1117004870861127756) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772262603) (lf 1116988373153202222) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 1130531059349127182) (lf 15503777959) (lf 15503777959)) (node (lf 3391773) (lf 127555160834096) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 105564995961000) (lf 918826688060948520) (lf 105564995961000) (lf 105564995961000)) (node (lf 9003002018649834406036) (lf 9298023804341949300790) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372026984762366017710) (lf 138004682899566) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1220629) (lf 105557411594275) (lf 1220629) (lf 1220629)) (node (lf 991273) (lf 9150666016837537234984) (lf 991273) (lf 991273)) (node (lf 2056413) (lf 963882476215320652) (lf 2056413) (lf 2056413)) (node (lf 139104664330421) (lf 7305586270103599759372) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 810740302977712260) (lf 954870335600754742) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1613893) (lf 1117009263874179116) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 9150666042126304673878) (lf 1990891) (lf 1990891)) (node (lf 2089211) (lf 96767089967126) (lf 2089211) (lf 2089211))) (node (node (lf 3154485291) (lf 136347495546947) (lf 3154485291) (lf 3154485291)) (node (lf 112713566560397) (lf 9298167915131978907694) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257833) (lf 1130537656821645332) (lf 15638257833) (lf 15638257833)) (node (lf 3506477) (lf 1071975472529522776) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 1204359) (lf 1204359)) (node (lf 34637770711055) (lf 1144030862041055299) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644899552838074382) (lf 9150449850652492824628) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 16845668388) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3187075) (lf 13624270987) (lf 13624270987)) (node (lf 7852171285) (lf 7084369471799921393704) (lf 7852171285) (lf 7852171285)) (node (lf 135804250415255) (lf 9298122883533751631926) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057856689) (lf 1130538762373087342) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12282159239) (lf 138549404860460) (lf 12282159239) (lf 12282159239)) (node (lf 4362575917) (lf 954862082686615596) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 9298239989218691383372) (lf 15101305037) (lf 15101305037)) (node (lf 136905775538359) (lf 108861046964236) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 127005875298439) (lf 954868679756505152) (lf 127005875298439) (lf 127005875298439)) (node (lf 14027382981) (lf 7896017207143898185774) (lf 14027382981) (lf 14027382981)) (node (lf 15638241445) (lf 1130500272620437512) (lf 15638241445) (lf 15638241445)) (node (lf 1148555360443678942) (lf 936845490656772134) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 1080987068958376032) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 1135006070466002996) (lf 14430134419) (lf 14430134419)) (node (lf 132507057823949) (lf 1130531061630828592) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1171471) (lf 112163272884259) (lf 1171471) (lf 1171471)) (node (lf 7986405415) (lf 9371810772940340330536) (lf 7986405415) (lf 7986405415)) (node (lf 66526963769429) (lf 9298077853035035983936) (lf 66526963769429) (lf 66526963769429)) (node (lf 16443662515) (lf 82472499068936) (lf 16443662515) (lf 16443662515))) (node (node (lf 156136825323532) (lf 1144021519413788718) (lf 156136825323532) (lf 156136825323532)) (node (lf 8523358271) (lf 1144014369366392876) (lf 8523358271) (lf 8523358271)) (node (lf 1827031) (lf 1080987063388209230) (lf 1827031) (lf 1827031)) (node (lf 9150697582724241866934) (lf 936845489046159374) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 57727112241161) (lf 1144021520621748288) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638143185) (lf 8855301942174068244526) (lf 15638143185) (lf 15638143185)) (node (lf 7986798663) (lf 1130531059214909452) (lf 7986798663) (lf 7986798663)) (node (lf 3547567) (lf 107763951239216) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3539291) (lf 4764803079) (lf 4764803079)) (node (lf 35737416605737) (lf 1135043456478969976) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704738771155) (lf 9150666023434607001652) (lf 134704738771155) (lf 134704738771155)) (node (lf 69826438291535) (lf 16845930564) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 149536802717708) (lf 1080956280485314600) (lf 149536802717708) (lf 149536802717708)) (node (lf 8120623157) (lf 9150539916047970631720) (lf 8120623157) (lf 8120623157)) (node (lf 778333) (lf 9298122889031309770816) (lf 778333) (lf 778333)) (node (lf 136905641320629) (lf 6493893502061884063756) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1351843) (lf 1116991674574110772) (lf 1351843) (lf 1351843)) (node (lf 12953575601) (lf 1135019264605519916) (lf 12953575601) (lf 12953575601)) (node (lf 843877) (lf 9150593983432754987092) (lf 843877) (lf 843877)) (node (lf 136905775456473) (lf 972891878654148628) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 128104447402121) (lf 1144026466477916236) (lf 128104447402121) (lf 128104447402121)) (node (lf 1679437) (lf 8265096203806836424750) (lf 1679437) (lf 1679437)) (node (lf 66528037642341) (lf 1130538755930636302) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522845) (lf 1044949475913433156) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 1008898681950535720) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 7896125297933001785398) (lf 1761367) (lf 1761367)) (node (lf 1144045712696983726) (lf 2056400) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 696341) (lf 112155286667299) (lf 696341) (lf 696341)) (node (lf 516139) (lf 810743593928343596) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 1135019264605536332) (lf 1728715) (lf 1728715)) (node (lf 9298276040563618382004) (lf 82472767504396) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1026919682161262724) (lf 1080963973643788342) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11953940561512599404548) (lf 1080981565829988396) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990819) (lf 9372062999808240975958) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675216444) (lf 1071971070590697494) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1053937981793255562) (lf 138551552344142) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130306960629957) (lf 9298276001523035996206) (lf 130306960629957) (lf 130306960629957)) (node (lf 16712016101) (lf 1130500273559961622) (lf 16712016101) (lf 16712016101)) (node (lf 3522863) (lf 15570960488) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335435) (lf 3162439) (lf 1335435) (lf 1335435)) (node (lf 91277957943850287122169870) (lf 1080981565829988387) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16175079633) (lf 7822338320538517733428) (lf 16175079633) (lf 16175079633)) (node (lf 62129722662957) (lf 138002669289510) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 106507) (lf 3416479) (lf 106507) (lf 106507)) (node (lf 134702322573477) (lf 7896026211044618059816) (lf 134702322573477) (lf 134702322573477)) (node (lf 8191327264458147414166) (lf 9371954895824997842998) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1085498367919587504) (lf 16846340214) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1543675913) (lf 864786796906020910) (lf 1543675913) (lf 1543675913)) (node (lf 499765) (lf 1116991671687872556) (lf 499765) (lf 499765)) (node (lf 16980353229) (lf 9372081008709192351820) (lf 16980353229) (lf 16980353229)) (node (lf 136905775440087) (lf 1071971069919608844) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8486322021408760414342) (lf 963877535526600768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564335815) (lf 7084369475098456277038) (lf 14564335815) (lf 14564335815)) (node (lf 16443547845) (lf 1130531058946473992) (lf 16443547845) (lf 16443547845)) (node (lf 9408965512754617893054) (lf 936856485773213734) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959783715651726) (lf 1135030262339436640) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972369477) (lf 8855392017465150701620) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135039063399416036) (lf 1130538758212337712) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301723143) (lf 878297596123529256) (lf 5301723143) (lf 5301723143)) (node (lf 135801968418983) (lf 9298077839840896450600) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900407449987498068) (lf 1008911876090347584) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 9224480056519836713138) (lf 7305658325498614562824) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237135) (lf 918841538447507508) (lf 1237135) (lf 1237135)) (node (lf 12953575607) (lf 963875879145439276) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 1117024657037197390) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 66528440393833) (lf 936857583674245134) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 2751766537) (lf 954875284275494988) (lf 2751766537) (lf 2751766537)) (node (lf 1044953874766020804) (lf 7822338317239982850094) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16577798375) (lf 1130484879860072462) (lf 16577798375) (lf 16577798375)) (node (lf 3408145) (lf 1044949474571255856) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617434119) (lf 3473761) (lf 2617434119) (lf 2617434119)) (node (lf 7583703085) (lf 1144050653250650179) (lf 7583703085) (lf 7583703085)) (node (lf 134705007239381) (lf 9372062981116543303732) (lf 134705007239381) (lf 134705007239381)) (node (lf 140203907735787) (lf 1130533262130511942) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5570207763) (lf 1134999476013858856) (lf 5570207763) (lf 5570207763)) (node (lf 991287) (lf 8855401018067335692328) (lf 991287) (lf 991287)) (node (lf 778323) (lf 9371954901322555981888) (lf 778323) (lf 778323)) (node (lf 139104933028069) (lf 6124985642184786214924) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1351717) (lf 1135014320561684532) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 123151745400876) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 9298239993616737894484) (lf 1925349) (lf 1925349)) (node (lf 136905708437720) (lf 13959856148) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 128104984289417) (lf 116561319460942) (lf 128104984289417) (lf 128104984289417)) (node (lf 12249052438445024641036) (lf 9371900848231422787630) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13282160193960349040680) (lf 1130500273425743892) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3326245) (lf 118760409858116) (lf 3326245) (lf 3326245)))) (node (node (node (lf 73733) (lf 3375473) (lf 73733) (lf 73733)) (node (lf 12282388627) (lf 1144006672784916520) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003847) (lf 9298077847537477845046) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129856913457) (lf 1130537661385048152) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 117110136283269) (lf 10939383852) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548467) (lf 95662746484780) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 9150539935839179931724) (lf 1810525) (lf 1810525)) (node (lf 2023543) (lf 6494001588452941152268) (lf 2023543) (lf 2023543))) (node (node (lf 88858040197222780681601030) (lf 1135007172595253302) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758931077) (lf 1080987063388209196) (lf 13758931077) (lf 13758931077)) (node (lf 7852597349) (lf 9372026976508780085344) (lf 7852597349) (lf 7852597349)) (node (lf 139104664527037) (lf 130851950936086) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 59926403915789) (lf 963886874261880899) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 7527091336166825705524) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803241) (lf 1130522263792844822) (lf 136905372803241) (lf 136905372803241)) (node (lf 3440955) (lf 15973613678) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p31951 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x116427e50b78a4e42da3ddc8970f7545be0fe858707b644e23fdc8ab0ff60bea8b6c6b30e6145ae2c886090d161902839c5b3081643e223ac15920e511c623884eb08e94576031915ca2d31c8c2515167807a021a8b2c4f709e612728b1c03b010d45861808238a2bf0ad40c2515da27a0fe42dcc1510b7144e6303862c85770d8415d82cf22860fe689c882487df0fe41f784fca2b708240645159808602b2447c7130af121a602b913c85870afc161831090372264434855a833f05640cf47ab8f56206a444c889112e223a8abc08f019145560219153812202aa8a8c01d016543fe0a880550b7316e487f514f86be00b41bc514d8c1219c28a5c47722930acc08e514783e60c428a2c02d0949450e0a885bb030945064129139030544fe02190d6a27b0d842db8479072144ee83a8820a27321643f2513789e60ff289ac57d0bc144ce2e2873b092315bc33b448f8922123c27e51318bc243e4897d0e110e144b61078182a25715bc37944a586be162c22283788947128c27884a4a25310bc25051278d66167c2bc5125888e0de2880c04322010ac615d82b0859f16dc2408390859b0b3418282cea1bb053c86e42b182a20ac2891c151056e06d40c290e90bc544863cd8676856316bc02f818482cf059c07f82ad85620bfc156507380ee41ca88fc31b062a0c5c59050b38e3a42ca88ec157008a05ba37ec2ef05d2305a37bc0e30201191e37e85610ded190e323855f0c85446e20c8517080d44663b4850f014e4324314820511461fb644287eca22f1b1c3648ccea22b16b42f051138b4605da888c2c503c5116e22d84fca21f023c055510d868e0b1a81bc21f0ed640da884c2a102011fae88487eaa217038c08347398c12191239ac7350ad21ce2884c89f1159441e0ac81a18b9a0682882c3670a2a145c1c451038e661cc4162849ea203023c0564fc988621afa7e3cfc91f8d43fe15b8184a1fb00642bc50fb8b7643e61b0838ea1ef0d840318390911721f444550f584f20c42879c04b020543c60ac85c90af143be075848f087543b62ef90eb830643a633a8870889f113c4508841912a2102818c7692061439e2bc87710d7213f2872c5bd0c09438e00487d9112e1e8244ec89d0f5f1ebc42e85409dc70d7c1bb4031806200e477150e1912e207a0b1c14f02c5437e3b886b509f943761498583006a059286dc5810bc143663778784a1af038c08150d5879a140c1ef40b58a720d443ce40b18162003405a50c5a18a1502869c51b06f60ffa868c76f0a6a1cbc3cd50cf8bfa106c35350cd868a1dbc389879aa1570cd485546eb8dd61b642bc50cb8ed61c0c3c650c9864a18a43bc50c78a8643161aa886110c620323c3c76f068a14c43cd85c5065614643c386090f4d0f9e29890c087c30f8426d83e6a1871db428e86e10f1143063b783450f3942fe28f8786a17b19347ff47a78eda1e143c386b30b3215e2084c26b0d3d0416082800f02111e9600487a70f4942ee30783d4872b01d41ca50b98ede1c4c3cd84f10d7d42de2a187931f9b40b442d47c9912a1f221cac3690936172c1ca4fc79f8e1d247e64fc98ea21d1c7e450b58cfe16a42f150b386961e6284cc1590b8607540ce4007800e000484c50b18a36100a857c6e90ec142b613c82c8a1570c6c1aa50a9865a05da853c89710e14296071811c8f3f1dbc3cf50a3885e13f2850c59b07ee0e22446d09d0bc121ee44b887a8f571eac446509f9ba613f284ec7db10e5426e42c881a8fb722643ed47df8d661cda3d6c0e300920a9408342298f5a1f7a111c22904460c4284cc5810bc2419c1bc5097a1160f1281dc59d0c8120de81d8836a12b182433650938ede06842e485cd0f3d42462e6819ea11f05640d04833906622ac42d508d8a3611b2845c369072942268368542a10f0da42e78394a10b05642e781a0a107145c20c83fea10310bc2394891915620ca43bc89110ed41fe35986f2a0fb145c1ff507b8a3241e619690778eda1e1a83ac899102941ce2e7819e902f21dc4488816908b22ac42250718f9e21723d9c7b3106d41be44f87eaa0db40bc42e484990c621223d8c7b1108d41ae133835aa0d3206c42c87dc909b205444c884c8f331dbc3cc5067902a226443950658d8e0c843bb50638c1218fa454c8a90d0941861f484fca0bf15a42b7866ca0bb15742af866ca0b71ed445250598b8a1cca82bc64d20a61a1c454c8a9115621fa82ac0ff070e11d2441c7b3110540fe191903ea0a71dac296864d0f19412e18f904aa0a3056c0ae8310a0531dac3269028a09f0f4427e504d860208ea407c769101d412e3b485130d8e1dda824c8090f9f227c3e7504786d60db427e5045864a144c8105043884a121a820c623040940fe28986230ef140f62898138a05740bc404486789ae40aa407c5130eed19d644b87e08ce719cc2b386748f6f1edc40747f78f6e1fda3d1c7a310ce156a81bd0370f2540ee44288b0a073087c81bc8b10feb22143fa47f191561fc281ac42f08dd40ce0b381e6a0631a143bc8881205f227c44e502d915622a2815c4db082540a619b852d0f26409e1aa9025915222ac4035023866a0c6412483550146203409d87b58f6a1f52810c0a30276407e06b901d8f9e227c3df501b814602945aa50198a4a150a80bc507063204e22a3c3cf07f915162a384d70a89) (ReplayFast.packedGroup 6 0x3aca75ac0531d7e017c75a405380a6015402b8f6aa413165c903c03f02e548160738026a40716ec0c1517b8df21bcc13c917aa3a301bc8e8520186a21e6a8c9c44d23250dde159837722f941960379064a3ff16bc3a890daa3fb1fec3f48204a3f701140b951f9892a422a8fbc6b7050947d62d1804d02e547ce02485a1054a05d28f8c5a3009a0e228f7c61103ed47b6073843aa25b15bc2af86f88b6b16d4896458d852a16328f5c58f1dc516362c68164a3d30f3c30a51e784f20b2a8f2cee320ce177a8f1c037052605928f0c05f056a45f28efc8411075427601c8165213a4452874c1b1230a43a486d51dd8072163c8ed8293103a08a40b251db888e45fa8ecc03f22bd1f9e3f3839082c7163c0b1906922fd475e2cb8172a3ab00fc0b751d3807e021a54fc2cd056a2a7a8adc22f0191101e1179156880310042768406a29319d48ad9113003a45228adc5bb00c619d48ad8182a3a308dc8e7c5c9211d419611b906488c30d24165445988c211628bbc06122ed0b162e682c48fbf1b4c2bc42c5858a1f7a40cc6a9094a1c444288818a39b01a48b351cb8fae04ea8e4c60d0121471e19f835a8f8b1fb43e251c58a821ffc42e51c384f20a9a8e0c5cd033946fe1408fc8a37b07cc2bc51bb90e6176a8dcc469071144c62d68581226146de3088091812207da413c5c5104d46d6374846aa36711ac08351b1a0ba43928d7c5910c0946b60358086a357164c2df87530c0946a62998554a34f14cc28b8554a34b0d2c18851a3a0be1cea8d0c5190f01467e2e3908a903f017c40f519d90021f328cdc51508d9466628b83fca32f03f407651958afe1d342f051938b1645fa8c2c20d030500d615a8034a2db16fc3a9916ca27744ec1c8517188da45be27b83fea297074c03490928bcb160444a45e384ba40a22abc5e50aae178a8a0c8710bb541063a39040a24f0a0c07651238e6e1cc41a491198a720522884c3d10135440e18582d086eb41d41ba50eda1b2160401b887320ea45fa875c05b041a16bc0c150d98b02177a01ac03507f30fe488950cb8eca1acc3b150c98fce00d27c3c57f0e9a1792413d05f0e611f9e41387e7030506b68648f8b035a3e1a864c1b5038e3e12849c22d20cb17240ce4467a08e119a82ac5cd22050e3e2e2838ea08316bc89150218646408281fc04322e122ae2d790ec913f15f48a548978b5e43aa44ac5af2309224e2d99140910b0c9488c487d82b2424a437c32520812016039880490db19f48b7486b86ce449a15dc06305750b3e1b082ce90c7039488448618ed243223c3c76d21b10f9e3c383e690b314ac86548578a3641523bdc7690ef505960a7816486e70d7c1b9437586be0dd20bfc15102fd0e461b08390830705440c1418182a206023c7c76b0f1d1e563b587948f231dac3c8478d8ed61e3242ac769207d20463b490648eef1da43bb47798ed21de23c9c76b0f251f5e40887d68f9720443e547c390221f0a429c86310c120be431882e885b216421647a990b21ea2412c859104920b6442882c8f8322143e047a1912a1e823fcc8950ff11ffe44f87fe8f73227c3dc482b913e20aa400c8ab1001038645580e0811b22ac04647fd90fa1ff2428c87d1125002644b80088ab721bc2ad484f90da156a41ec86b0ab5139e42b84e69077214c273480390aa139a400c84f09cd1ffe42884e6885b20f421647fd907610b217dc80305f51f1e3ff82fa8f8b200417d47b98ffa0bea070c7c501c11e863e380e0811b1ee404640098f4200223d4c7a9001146462b7863ea0e70174839514380ce458a889c063228543ee0ab91129f931dc47e450ef86da43ba01ac06321f500c601a8030a1770dac85d50bf8eda42fa86ec1c121b942a60ab90a8a1430d9c85046bf8ee21afa0fbc15b03ed1e5e3b787968f371dbc3cd479d8ede1e720cec1590339066e0ac819a87ab0dac1ea417782ae05da0bac15702e905c60ab817082e7055c0b9419982b206621c4c367071118563b986148f0b1db43c247838eda1e0a3c0c76d0f010a160ae828488770db421d416f82ae05ba3c4c76d0f11203e193880ea12301cc84850d18696434205ac76f0169421603b9084a31f0c2c18382c8a31b19e433651838d661cea0c2c5af02a2460c0c2518b80d205640e9822b0339462633d85daa24b00dc89251718202007405550ed836243b2853c06923111f862d687e1214e44528afc067010d1f563ea82fb10c6200a402c0e323151f9e40287e6a297071c8b8481f836a457a3f0c15106c21f8440f818522960e428c5c2c5023946260e98086a1d706c40a890b5041e43aa8c3c087001a0322876c151041e19fc8764899a1d2177a40ac11d001e021a225c5c50c1215e21c7c3670d66449c334873a86f300dc86d906722490dde01b83610fc61f9c44c8805102a209c1bb837907220e3c22584430a520f34423c4e7108e121a8c2c1b50e8e16e48c1d0e90bc142460ac82c521211f7e3aa87dea303217441fc89f107d44961af8581224945de1b0917688cf437c27e80eb0875116e233845aa2ff0d7c1bc517d82a206128afc1510b5e457a8bdc32d062145060a89073043245020d0c07302b20b140d051798a2a15528bbc47b072144b60a8912ca2eb139c423c847112a214a8b9c5810b5219fc2ef47af8f5e20fa843c077210d45c634085de88b3)) (q (ReplayFast.packedGroup 6 0x1a929c4c27d06214e1e1b38369077d16961c086f10b4933f698a8cfca70b15842ae8736a7074c5455e538193d20304494537f878e0efc020915ea6fb457c88c537b90e243848394047808e0e229bcc01d02394dde35c8578a6eb0f241df806b21154dce0329118a6e30dec1fe536f812a07da9b6c64926d714e43cb53698d9e222c42753678cd615e2855c25121554d963938578a6c7030406c5361814e49529afc43108d54d2e268934aa6bb203c07786c108e14d6e3e79314a6b319a48f453578e3a4802442c31b10c2221445382f726ab1edc1aa535386920c429a8c0c1043d4d3e27b83fca4d31884934534d8a264a529a5c37b08e14d2642a851320b64a529a3c579268a065416453458e2e1c842bc482f905e1fba230c27908c14d0e3f68204a683029c956533f8cc219942bc50e98b5e43a285bc76b216d41361a0904ca13b163c84e5245867a491298fc523263d46262d49188a67b015c87c52a78a5a4a9a952c51f2549487e18f921ea3ff06d48ff51db806e476a8c2c05b230910b61b2842c8ffb0d943fe533b86464b3a90bc33b242d4c6e196931aa62f0c9c98b51eb807247aa901c0632405491e2859246a32700dc8c95259864a4962162c497058943ae0d890ea859f018416740e5854203928dcc59f237149d61959274a413077490450fb809a43ea225c3452182112c3cd53398a06150a967c511259d4cde283831f097a150483892c6a45f0c9c28987cf205e04e4917880ea66b142c07b832702714cce0c3910ca42f14ac90b53318e2e1c84966532f8a620d2c3cd532d8a2e10742aa532b8a1a4a5298ac51126294ca62938540a64f148c2838540a64b199c05a4db59b6a13f2991c25f20414136135904d06b54c862a08fcd9f9a1e4298fc4ab20853afe1a38ebea40314e4900531d879a1424273531b8dc61e0a98cc31b24394c5e289813aa62b029409d488f8e32223a989c3510a7202d43cd8663111d44661a8911887ef0fb41fb84fca62316b401685812622445425d84b5227645fa988c02d10e621c483a90e122fe12bc971465d8c0e1972072c0e523ed46e602591b8a31315f48c4530f8072163c8bf530d80ce4292985c4cb0ec54c261bd83c8a60f22640c15305856a0612981c3f30c79432603190c89127018c44950fd803643f2864c5bb2191478e2c791e2a6030f5c97fc5811dc542268448778a5fb011493552fb8e5e0b4297cc6970b22190297bc5c50ce14bd601e8102a5e7118c37c52f18a260c9c3bc52ef8fae229c3bc52ed8e361272975c6d30d7d4ba60e88604a57b012495e52e78ade1912455c06311554b9602586f6a5c7015c1c852e18c1243c296fc36706d20f1296ec6090f394b6e3708784a5b3159c322487990f2426c77152d78b86067296ac60107854b4e0fc92d1814a23f215cc1ef0ed608148fe87e9205a1fc43ca82b904351e1e28e832d0f0d4b3e054813aa59b18c431b8578a5970db41b4849ea59314dc391811b09414b1e283921ea58b03fc3748470a587045408c8026a583149c3b585070ffd4afe21784c308d94af6152928ca57707c411f52b986ce0dac1fe52b78a06495295ac6350c5e15e2959c6db0dda15e2958c52724264abe7e68540a55b096404080daa54f07bc06092a6a55715a42ae86f8a5530f241e085c121154a9e125833d0cb640da952c63908094a8e2839294a4270cec90952a18a0e4a5494fd0710a814a76292929b8a0e4a5494cd0710a854a5e2a280d70f871f0c43242078bd20e4c1df4203840e0bcc10152958646028c09d52938c160f52948c425095e114a947c50f1ed64962944c31704924a22946c5a102ed4a2e38d82418a6a1e6a11ec241060e08f2944c1ef04094a1e2128800a50b061c16652838cce49ea940c6ff059149fe0c3918f0475494e3819252a4fb0b0c0f3527b869e1e72457c8af0f2149e632d821ea4ef40943c852758a3241da939c1ef04962212938c0a71e5549be1959076a49b01bc0cc48a1a49a2282936c535218149ae2ce81728fef087c3fb8412a45f03bc917520f8646483c36587d7114e4962934c50f0ef1499e35c843aa4cb01cc0cc41718b3a05c2931c71d0f35498692c905b0279497e3f787b5027949763f8821ea427149c909525b83de093410252598c52143c3bd48618a1e218292bc5ff03d549561e683e2a4a710942568486a4a31b8c3c248a98c9a14b4454524f89be114a926c84108a5064e0c9910c8f531ea42ad52338a5648ca925c3370f2148d62969234a493229c90d524786421b2c3bb522b9092121a440c8a90d0a13849158880a48b193c3c9524384f20aaa920c4f3080506360c682c6a47f40ac3bc523d9036208291dd02d0f2548e60d48f98a46f1f5c42152358c9a1e4a919c7030f211a262ec82630d1148c6217849ea45f1b04155522d879a104a454c8a90f2548ae41583e2a34717148d152298b8a1cc2913c52d079a20da912c7050f29488e32d8792a4431c143878d6ea43f03d409c48378f2620dc209521d8a161b143bb52158a5a485290dc6c5101d48661a0823e88af115c27e52178e1e1e4290ac33b24271c143c85211a41a0f7a907c31d0a1202a407d813c8fef1fdc41c520d905a1f4a424c8491165482e41788a49ed7228c41683e29d7f061c11c4eb58b2e05c2759c17102de1574005819c80a7014c75a806300c2) (ReplayFast.packedGroup 6 0xa1c05b80bd018202e4a51824b03de109c69b8d3d1a72348c327833d28f2143407b89232655109e051832306864fe467e87d30fa21fb43e48841040a080430b858920ee13a427f8149021634e4691814f01ee12ec0998453010201fc1b2842721c5248e3e687d1205a2104927879290cf187c1a186ed0db61bbc371876d06521b041438923124e2c145f68bd717e2028c28680f7265612ec3e687d30fa240b43e0884128e6114c29b84df10ce052405b8d7d17d6097c04681ed05ee45eca0887909afb0d6c122826d01a60204542486782360b7c5d2461fa91e4114a4d93fd014651146be941f293a224469d865110ce4c8a046c0a30646143407b932b09761f4c3e887c10fda210406982050402114c015808100fa187c0b284e5084e1f640468008a95309e464e548b8fa21f240995445a91e4114a5693fda9361b045c183272946203c45188a50f821ed406c812b20794e0607b9248a08b0ca41a194a90ede414429c948f292e4304122826d0c92197c34a86630d1e480443586b3295e028c8228a43283e2bac2bc80810de2034c6ac93fd0f7d4116051832303de4d343e687d30fe21fb41009381288a08740d49044a703480435980c127022b1ca4582ef1a7152be5c18b5f14ee03040409445013a02942008b50a95b1b04a4c50e3a1c60592a55c53702360522a54d48f29521b04a4c8d85254e34eaa54cb83170a0cf4360880f1136529e81694a5a4462d7aa51c0c116bd528619c833d193d527e3f487cd0646028c67e82050c2e42fa67ec323265633f2459c7b5116552763de80d6a93709541258b7ea9334f3c9a65497868a0d6aa4ad3c90401523e360948ea7df4fbc597549383823e62a2ac7d728a952460519444a91f2fbc9e793dea91b028c5c1548b8dce15e444786630f3118c632f8630a91313e4277846ca90f1f4c3f68202a90b07bc3f68200a90714e482354818182035aa3ec5cd0eb9220612a833d0c9e220291cd01d01b53e2e286947c9f0b01548be4eb99d723e2c91c8ec69d733ae40db81c31f0920de2968836a8ff143418c947d81ee04e2a3dd235158d51e625d8d22a8ef1db490080b50a7217149fd54759d923e6c0d48f8c9d733ae40d58ebca8e72f5c5f0947181ee4a42a37c56b0ae219b2a36c2df154151ae0098025020551a68b3803d002e040aa27c2dd289d519e2e18604a8cb00540cc5463814a04daa30c3272629517e193903ca8bb10d438a86d7275549ee29a927aa8b709e4163537380ce4dcaa1dc09d287551667648f4f023e3dba9c8c081272251129f3c3270a264f9aa2bc1231d615156453877aa81f503c7645453a8a2071c6cf54519b2e072c71b48878f6a221aa27c2ef1935513674681c11c2d512e74681cb1b5151262e6806f03394926193903d0fae4922a23c43b09f9511698b901d01a5510e91b9290a88350f40da81b31da550fe19e9232853b0a74188543d9d8606fc7c4543b8f6a4c5a8c3c065230d50e67bd81251da150de033811ca86b0b2437f8794a86701cc849543186820d6aa17c06700ca052240ac067102950b6034819ea8570bbc6c0542995d60b7464e542786860d6a883c1eb03c601a4883542583d6078c8e7c069239d063608b818ca8470ba446754218a564912821c4af2085505e32d9416a83f030469d541d8e46506e08d82caa2831e8c8a0541980160662a0bc0c10441505617482d9154121f629c835110f9504e18d87768f3f1cbc3cf54118e0a2e92a07cf0901963ceaa06c52d0f2118c631891e8a817036ca04c15f00f607aaa03d32b1ab1501605194050402057c15382ad04ee1ba43fd8d590f9a4caaa02c7e90fde1fec3da827726560aac3748d58a807171439d52dd855a0aac2ce830525ba19029fac7f1016a19249fa5401816a4804324871b1ad634ec060852901ae1ef43df88910f9e104c26d813aa62702d432f9312855f167415753ff840a185c31290bf1a254eee9dd9314a7fb1f3c99553fba08e1e9a8e8c15f055135565bf932b1aa921f643e91d126d54fe631c90bea7ef0c6498a53f597de2e0c69d81ef26a1488e2969222a7e74c5468753f18c061d929f7d34919314f863e7825b27c14fb62ff869ea7d7057c1565045a08a29da9f4d32515d94f9e3bc905b262d4f962749240a7c74d2458253e190120d529efd34d16094f769a68b2ea7b709dc3fd53d98a260c9c9e78138a75b031c9d653d79f560ad47bc53d590c2482c9db53d3a28605229e8c0c1049641129e7d05b101d4f36051934d27974a249e4c7ed0fa54f1e05b9118a78b4c545e153c380e6067240bc4af1aad18b640b862ca4bb07bc92e934ca7831bcc15653bf814a4ef64169254a77741241aa53b986f610029dbc50f0c524d8243ec1a110fa01bc88c51d1a3a221f40398148a76b07b418853b39af64d245c053b186160c048de53af86160c0415453ad818a009a9d5c27d0d7d4ea615482ab274f01240b953a5921224342bc53a3946628dc2bc50b984fa1b5c85c53a1880a0eac201539f84f6009a9cec6e70eb94d3e28d837b269e11aa92ed25d0f994bbe192851325de4d329b2c72d26c94e6e9ba800b0082422c1e35399879e0f440fb539783e2090a8ded051237a0c429cac25104b62c129c9c04523ad4d8e5af8b0501024d8a9c8cc8701822e929c7c08101b1221612d8884a71b1a3c05a538b8bfa))) (q (q (ReplayFast.packedGroup 6 0x8c4886541d885e130ca0dc51b06f611aaa0bc1170226009aa02d405029950461a0940786520d6aa02c329286200aa9c4c77127115006021804505594ff69fe8a7704be2b9a9fec25904c62dfa9fac0a317014fae1969250a147146c85151ef814602945a84095812a47ba9f1c01501554f7e0408a769e6f3b1479b80cb1e0d352e25d8d4aa7b7147c85f863328ed4ed605c8ac6a7331b0c3d153958f9e4a529c8c84909054d8e8129353862e0d5296ec349283927164e289c9004d49e6295870f242e12bc21281112455498e8e891fb054d493e5c1824b17dd49261a59262a3a30a9c2d082aaa2d71b043b251538286119a815c349059135f603a811c9ab70cf4060865b0a5a0f343fb418d86920632691c27926a502369ca808d176933f605c8b5e910335fc05c8d368feb0aa42ce93a88f77029c314820287c30204575437183c607ac034908e82fb4e6418840c38bfa4c2a046c25104962d02015c14d0fea00aca4d817d065a02343c387830f0a185c27484ff0a3e33f45bf8b51014a030c5c2834521824b741ad860922d603bc138864128c605a43e982a90f8209e406d807b10fa079a061c0a51101022e9da8d5a80a3185c31287890a3e2f0a015cb050fea2fac12f80a302fa0cb404682870f0e1e0c3c28bd70c2e13fc28f932b17861f4c3e087ed105a4c8c1f180db07c2080c92a808b00a200ac1b8815f05520c141ad8271034605943ec87bb01851fd60be832d011a1e1c3c193f90c2e1fd46918cfd8646028c12581ef19fa35569e482049a4702340be832d0f0a13fc3c1861727f2348c3df834306b60914136936314ed348e5a880a5105649545af47f5811a05f4196878509fe1e0c30b93f90f0e2c145e180a319fa1f4c416925517991ea608d945a8f1f0cdc1aa417d829a023419487f50f1e348ca4d817d170652346c081ef1ab609e416f8c9c82fb1fd43c78d2329360ca4046817d014607bc92782791ab505f628983270f1e348c3fa8329011a2dfc5c0817d04f20cfc15482ab009203bc6be903d24922e143eb8b6b0ede229c6aa417d8f1e2e0469182df27dd05ee0be817b0f51355629c92690ef20c445a886172732146c22d91530809348e3fa8329011a35545c1948d0646092c0f78d5b04ee348ca548b8303de092c19c87fb0ed64fd46c24d2386461f343f481351a4608026adc32305520aac0af80ef205535563fa8329011a1da41938d550146092c0f7934d0f9a1f4c3f6820102be0aa413b82790ff65284a4b826d1ab535563fa8329011a2e046aa8279055635f45c2949704da40e61778a769afb0c9c077903d0f9a40b419e94a49aab2e0416f8b2e8f1f1fd4194808d1afa526c6aa827905520aac0af80ef0f1e2e0ca46832320711e3e19f949b064e40f43e687d3205a1fb49ab878f1163028c0f782008f1f2dfc5c2833d0c9e50843c788b116e935563fa8d7d29360ca40468d550646028c0f7924f193a0ce48e8876b1b0a526ca0051d181460c8ca0280ef026a1f343e987fb0fda09dc8e88200a49f07bc051832329361da49a687cd0fa61fb4100886f02be3264154833927b535563fa8d7d293602345c18d5516fd438e2629034a08b48d45af4d5586860c9c597832906b63554871928b016a480443e8b750c921bfc0889045055a03bc81e87d10f92493c099807b0c06079a927c4a927e141169458b7503b61d945af84a901821df43e69044a1c72cbc19c8327170a193c87182ad01de40f43e687d3205a220c3c786ff0eba174c34350e3970a076c3b2875d0dfe1e3c45687cf208b3e2c78ec4d116d535f63fa8329011a0d0c1ad824504da35f413c935705520aac9d4815f01de17c43ae86ff0e463c7419180a3207307bc815d49502693c765c18b8516ea0c9c81e833d0a561f3481687950cb62d7a6bec3290fea0d0c1ad826d048a0234a148d5b8ed20c9c6aa80a303de4d343e687d30fda08040af82a904ee1fec19c93911541355653b82dd165d348e07793ea99e3505c5af492380ca021a458c6ff28351fd630f8b0501461fd2433c53702911fd61948bef27be1f4c3e08b0506860d6c13692ad15091df62948891108a104c27284868c3f2fbc9f18bea889717f43b2408d811a0532213d02b06a902f69a6940681730cf40609278811b02e430f80b5240217143248329068a0d6c122876d20a214e437686db0dde1b8c3608287017a109c3fa81ef293e1fc422580c125ee087c10e8611067205448bd89751932326c0468c8e8897028c3b68329068a414437686db0dde1df42258d37217e02c42108cf10c4a3c723bec76d0042004c51b946b208e2814055851f0efa03dc4e486251dd11fd63b68329068a414437686db0dde24345b593a5089603dc30890bf062202c42108b5105421fce0528ee4884f02d490085c50eda0ca41a2905106b61b8c136865f2566234c1778a3c817b1bb436d86ef065224a45828bd708964acc051850d26562f3485f865f0fa62f0c5f5882d0c4a495205cc61f06861bbc37183290d82219c05c80bd049607bc21387f326564a546aa8d5b09ae193c19e903924891fce051824b203d109e051824b27f2407c67e40bd970a2e045b5833d0a1a03dc25d80bd29362dfc32789231f160bcc10f87f30fea20fc458845309be491205ed3f906b62d44122826d014a518c53b87d301021f0406940b98652) (ReplayFast.packedGroup 6 0x1dac051832303de187a147c28f04010a5e14b8ebe8ff31b04871429786164cca119c327052d02f605e814c841708bc13940958466025205ec0bd04161fe46c0802b05ce314a3fcc7f9193a00ac16a8c528ff352349ab8d850ed600ac629831f17061fe45f7924f03de0cf430fc0f5026a0a263e687d30ff61fb4144420b817a233c437820b00561fe430f826d11022fb41738b9891034d343e987ed0f82028c19286011101187e9a687d7114e187c12581ef27ea412ca6f518f84ce0a32437c8cf017a1fe44374f1d807e4a3267ec2c902f2086a3fcc3430ff121be05e88cf04164d343e987ed0f82028c9ab8325068621bc13685ff06b60bfc96e888117e22f84295934d0f9a40b497794990c2e1b049e8869e85130be414482009103092c0f7940b040121be05e88cf04164d343e987ed0f9a1fc405193570c3e092c0f7886f1101082e105802b16362e04678d4d729a10a360c3918f051a4a12105c34304162c143fcc26706b60a6e17f830126660a3609f8ebe84174d5c5c2802b16360c7c289876906860cf49da826d0bfe0d6c17f94d125ba03d43e687d10fae2dd481687c90ff22104453852b053633c4146820a853714ac948877b16d6185c34f86490f2a1bfc2688762841740b419e87fb04161e5437f82cb0eba1d8c08586c1095204cca04829a99e300ac58d94d10f9a1fc467882f919f933c60158b1b29a21f443fc87cd0fe203d42ff8cf10d821b2c78e876499e30cf40158b1b063e0a6c0af81e302f233c29dacb85067a00ac9f78b1a919f02f446793e8a42b0b5459748cfa42a00aca5e88cf242a0b541928ba527ba092c0f780a30fa61fb443782050402326430b815f0bfe09b4a12869e919f4ed490a82d7119d485690a93e9a7d22cba9f7d4d10f9a40b436853e980560b5458d5215805648549f48c0500564d343e987c1014625344a8826727de4c9405a9201189e19a4447862304be17e4a059486a7df099c015934d0fa620b43e6902d18aa537c19d85ff186214b49db8c2327de19243ca86ff0e1e1d8c2658c44a7df106c35253e9a7d24c949f754b989a21d929f4d21527d24fbe16a93eea7d317fc9a687cd205a0b5464f8c870a5a4bbca4c86170d8204249e8c75d0c921bfc3c6521580564f446288c05269a537c3e6902d242a4c9462a53d185aa4ed61738c9a919f34e49e88bec817b52e4575851314ee4a543e788090f9a1fc40158a8f063e233c12293e9017a09ac54281ef29a64ed457654d3a6ae0b9c57453e9848a09bc55782750f1e4fa2467d4b915d629dc05e851314ee4a543eb88a700562a3ca698a77269a1f4c4168ac7276e2af405188d3119e17f4867861726625154a75c6c10eb953a617c8200a77f4efc45141758b2e05d2a73c2810daa3f22a72cf09223a3e32a71c617219d538630b86a684430964a48421d84420bdc10e54df80562c6c9a48c4ea9bb1fbc3da94db81ea04d29dcc41b27715366a5284f721a5535e3eb88a7209522c60b088b0a9ab0b941778c50a9a7412c57446e58dca1b549b354d18a26487aa67c6e50ec9533634980b4a9970c7c28680fb0271532601e8100a98f518482d9268a42b485461854b9a97600aca5c54c5867648d2a61d0291861530605194b32699521e051948726990a5e3e7902f207a0a5c40754bf84d650c2a5ecc53297a2e62a5dc02b297552f658d93d1186152ee16e82e5180952e654782d5154152de0078017010d51b63728578a8ab144c1939455262d513e1b6836708d541160228043054d1b468228b7e8d9b3e2c5b545598da215643665405866e48d29b3c66926cd00ae015814c87c3002c081408b85e21e42015c3e1011600ac1a0832d0eda09e4188914720a251b41338223044a1e1ca2d82c929565014a57944f0e4216fc2e584d5078a47d402582a6a95f435ca47546d865a50c2a27c32d00264acca15c2ab00920aa29cbc4211e0d0f869cb808b065a0f843c2851f23de02c42108f2087c300ac1a0808b065a0d6c13386e307c15016a348a32a7bf008400980aaa7670cb4377851d0f114e5e015834101160cb4135835aa11b49545635039870e03fc8464a3f8a36101427b84729467523c01f82a687c351b4a278ae8817b4d24573408b829a28cc5c18a43147e00ac05e834704f25014122832904ce451c0c98aeb07c252340459429285528de2b585c5272e009a519c14d005602f413c9405065209ac133819314664ecc81c934905de2b9a519c02b048a4f7c9a4802b04f20d1c8a38a37146652bca1480a301170aac04591671b514f7e13c8347228e24344848a7727be50a49d482a90556165c8b3944b1da6088ca5ac1b51d8552c605380da817b02f40a65415a962505463454b185ba505455740bda80a00ac13380bd2962513c57540bd8056501413394b1170652345758323255a1efc3e780bd026a1ba407782ad23ea134423854b1a80a00ac13394b1165e2a849ee80a3296552c6a02802b04d6099ca58934905ba29daa59c7d30f824ab2a58cc9905ba2b9aa57c08115cd52b62b785670e6d4fd66bd93f5269a4f2443754a9898610bca52c37b2119527e1e584048327045c0c9549d8b3218fa0b6c16d055951f62f3947ca92b056c0ac823aa8db513ca36548f854e47440b954798b3a18faa3bc18b04795116324878ca85309e437386d7268d451e3b99146a83f)) (q (ReplayFast.packedGroup 6 0xa9a7ccc76f04f24692763c59f0de53af67638f9903963af2763c1b3036a3b1aa4dc53b0299521e18b831b122d50d6a1a9486a91b14142818cb6a73f41449cf8310a90f521c127824b14d9521e57d82591501109e18d8427282551ee0d89202a8e712f425c8ccca8db12cc25e84b91a9d50d612d825104c2299a9bcc01526f14a3e3148325251d50962ba856b0e6d4fee36a946ca4b74cec8249352a48b0d449ed47eba4b61fac92247e98a3a1fa2366c0a90c4a1b3288ed3fb029105c68fa8171223a1002375c51d0dd61e12a05c511243d3ce63288f38a3c716448315069a0d2478a440c5a10de90436440810d18a522063638880a7fb16740bb53fba6ee0c429f7c35126ae4a2c08e53c5a7062bb29bbc2c127891f1600687c48dbf411c9bb84fc80a30144a0546b78dbe1e0a028c6b726ae52ec02853db8ede41449ed53c581d22bb635d828495cf14b406093c48517147423542898b321bea09ec289051604f235bc6b727de2bb401582e518a91b4629b91288d6f4fbc01593fd0d6e0d4c3688b1b062e2b9a368c6b7062a4fbc9fe833706aa201c816835304ea00ac02886d102c2028ca7246b7a7de00ac9fd86b7182522063628c3c8d6f00ac35b94d5151d1ade01594df18a6313c58d832b1102028c19193fd0c7630f499587d30fda081417b86b6a817014401594d4a813041477553ff8c1a4dba9fdc2e500a14fd6195863aa7e708647cd53ef834601429f4c27f26654f7618d8778a7a31c5438f92cca1cf172c87353c981f24a4267ec55d19f90be63ca86ff05f10c760f7831d0f714f1632d922ca77b0c843bd53bb8aba16741b853b58ad212429d1c51b06f61012325c59f0df1175632585d50d0d4e5e04b83d4a707007400b80c8821b1b246ac40e1821a03829a1c327298d4c260218100a5b70a0416452cf88721afa8c1c76323061d92952c26520514a367678f5f023e3de293ec56d0ae619b2927c01d001e02b2912c60309a24c2290ac251207b0c649dd47f9a07a203c07787f8a3fb532c82d9246a3df055c0ac81e299fb157c33b463b8a3a4b6a17cc2f904ee33f2028c051029902f631c878080a300ac31d8b1b017a014453b921504ce430e19591c6a11b1894835d3bd0fa535fe1b3836b27be4a926bdc51f1afd34de30086a69933078c78e81e88c7718ec0a64ae79826530c6274aa1865652fa454c51124a918ee05e832b0c7652fc028463b80a20d0405e832b115202f4028863b0162028c5508267272d2a86051832315ce2af49c185110c4a1f4c416908c8c770d04195863b115309141ad463b86560d043b6905127b600ac31d88a9151e3154133833b238e3012454c0a306460cac85f861705ee5374102463b86820cac31d906b15d918ee19590bf0c2e00ac31d8c4f0d6f22a4618463b81460c8ca6d832b0a3e1e1485f863b0c66185c1a0876d01460c8c3e687d30fa240b43e087ed108208140f683110d6e2a8464c943104ce51ea64cc34115ce4e8c6bd8d3704ce062c29691c704763264324922495431b041a0832b0dc2412c56980f50a1a4a4406b8add016e0b54a558aa0a0970d048354dab86561e126bfc63b0dbe1e023cfc34b0f3d1f7e28f90bf0f0a18cc31d87de97d717042bc48cf884a11423f4c6e10f011f1600580c880a301440a64683816e0ae61a494aa85170a4c14587c504010a2618e828880a302f41a1832b0d0629dc10d868300562c6c18f80bd065601443b6834320a24f6c5a893150fa61f0458291ef05711a0e05e832b00a21db41a1905127b602c48f787e90d0521be06090208fd300ac195876d0686414405a92010b8a14e432f93fb0a3a02d4a4b826d0d2a2a3c08280f51dc91a0e01580bd065601443b6834320a24f6c8f78683189e2e644408c2306461b3692d93c9259d1a0e1a180bd065601441ad8271048a1db482893db23de02d43249201063a1b345f593c517860b543e98625174a1f043f68883040652c4102868302be01ec0f685d324f91b3605e805103de0c741a1832b06b609143b6905127b602c48f7802b01ea0b9c09a86cd0fa64d5c3f6887d040a185c93790c309fe04146d58edf0512085c81046cd9af64fcc68787d30c4a4d0a028c0bd06560d0c0288a7704362e14582832b067a1fa48f7851f0f0a529c0158b1b063e1f3436686e105ce2e023f4c02b163603d418f81350fa61f0415cd49b2946035a10dc26d06b5014619180bd065601449fc80a3068600ac1ad824504da2a3c5428aed270607bc3b5833d0511014605e80510572086c30fc32b284d0ae6a508ba506762fc210dc21b048a0cac0158c4f18aa2e64602864f110207bc0518323040a0ae43f784d70f6a4a5210dc21b05aa2e9210dc1ef048a028c195861f0435014605e832b06860d6c051802b00a21fa462a833d17311fa612282f706460cac10d833d17d603d409a87d30fda081430b8625217e2f0a10dc32310de35fa028c24501460c8c1958343005601446278c551732193c3b581ef110208148fe87e90fde09dc81687f10f6a086c94a817909ae50d2440c6170c4a42fc61140518656028c191805117e235fc0f7886f81ea04d43e987ed27fd01461a1832b01460c8c30f8beb01ea04d43e987d10f821fb442080d7016e52ac028886f05ce2fb2028c78500a213fc28e8203052a51ca437c6c10dc22f5c28694728c3f) (ReplayFast.packedGroup 6 0x37ec107919f1c09370e6e18dc91c120adc88983a71bf537263b783a71bf6018c90188790b6a082423b91331c09370e2d791e08cdf073c0008e6921c237d433795531c3a45dc6e9466f8002073c6fa83a702523882000c1cf000216bc33795528003068c0e781d91cd2001c33a87710ede00046e190eb22fa0acc6eb8dc90b9639ce24d873a9b9343840d186750b6a45f415990eb09f61dc427a84ef0ede13e46e4873b0b8a04fc84f4dc988ee0e4409f8dc89baf068c73486750b7204fc6eb4dc38002068c0e781d91cd2001c3378dc31f0e1dcc18783090ede171473986769b87553c6e14f87839e387473490e11c5644f46e9ce210772387a337c1cf231900060d181cf03b239a4003866f10e641d433a877309f613d427781570002374c7c383690b960e9c8738e250b4247fc7108e1b094a38a28ffd0eb027e37346e384a51ba93e1e0d181cf03b239a4003867523fe04fc7c351ff839e387402e8dc3827e370a6e9c1a3039e076473480070cea374c09f8f871c3a01746e14f87a1d6018c6e44dd3827e374c0d181cf03b239a40038675231a43ac15b8dd69ba70c240e781a303b239a400386750ee60c3c3b7813f047247fca9d90eb041e3e1c6e9553b8ee61dbc6e182111f0e389a8ffc1a3030246361d18e1e9f0f171c33b40078cea38642d7881f1bee3e1c4399075231a38fc15b85b9222638c41d38e3f0e8e38d4003839d1c5d001e000803f06f2001c2528ddf087a38f4152910aa31b19d4870918d1c620e8c719518d903e37dc3b79203222621e410482b308ee44cc71d88931b8b04fc6e24f87903e37dc2d7876f231a465471f8e3d1f0e38d41d38755092e38c4a9d87349cd307640e781dd03461db440988711cd238dc70c85af232a38f42d0918d1c7e3e1c71a83b30eaa38bc83f8581087a45fc23280371bbd3e1e8ff8f86a31b16bc3a385e10b023e1e71783af1c6539ce09f82389cd307740d181cf10e219bc7464e258ee61dc40ab83670b4615e244fc2090ced19be3b984fb0ee213d427781570cde0da444f85a321ce15e42e38e250ea21d1c1d98e809c4b42d41cb8e6e913f0da43b984fb0ee213d42778157113e439c2bc85a70b8e38947278e530e8e42d2712c58122e617843a38e96913f16742d0889f0b5e389471486811f0d227e44f91951d2119be3b9876f2aa239a4aa9866f0412555470d8e7321b217148c655559cce51ec3f2882510f211dc72b80630ede160486c9549112a19e439e88271d3d19be33795538b5a16bc70e466f8ee61dbcaa985c50cde19e486c8e56aaa73a7c3b787470aae19e43394e739c3a386c71587472a9139a63b9877102ae0d9c2d185790b8a39a41d78e1e9cd339a4739915d075e3962739c3af1ce5554674c90b522e6395c3a88e6987660ebc73450c9841e4322aa7d0e10cea43ac71390731c3955362c0857f1ca14c1e0d88063260d552e3eb9460aa93160488a55478b7a17240f255458b5e17828b7c51b22de11ca983c5af260d550e32790b6aa830c943119088a4a30cb428c9250895703dca2f9071095554fe1a2879aaa7b00b42c3917eaa770acc8895531aa623b440978eb0aa6304c40958f62a87b50f40d99530aa730a4c14a8f66a2eb04a475b50f7834e3e6a246d175091921e62dd90f690db0f6c019887910d912ae2559326a4ef0cdc295927729bd54de3e7945eaa6b146c20255338a2a11aaa98c1a71d7554be27b84ed08d513c627885549f9b149c7e6552d8a3611aa23ac72308e90f8600b83e0a53f4a7c09b552b86561e0a3d7c5010a461ebc94850358a2a130481a55298a2614f4836880eaa4f09749a955258dc61e22a91c64d20325486342888310bd547e31c87e8aa3b12f42a2551b86564fe2a8cc3532935228692386cb1141545e03792d6aa2b0cf499054638a22518a988c057262153d618c94f4a6b307cc9ac5223867a488a963c31f258d4b3e14192ce8fc3018c3f0514980da452240cc74110312a7e0858a9ea11314148445513837a06947d352c58e46127291dc52724761502902c6e9289e4b148da920508e1544625e84b316f1543e1928776aa1b0074081550b864604eaa7ac32329e954262e5873aaa0f3b140d48f96aa0b1f3c99a459f8b3e0e22a81d05b10c15406a308b909d473cdc06780cd1d4553fe42e8542a9fb005400580aaa6f7173c2bc404787f6011a0fac1f50c2946269bd91888f130cb43c44fcd9f9a150a91dd23b10b553ee293924a9d83149c19b90c681cf039c08141bb834a06ec76054f987860d9c1be8578a9ef47c41e15453866e42daa28d45328a153d61938b46a9e7003c13d80fd291d465e219919688bf09f422f50218a0e4082a29c1c528a5536ea2894daa9e3231c12888bea9df0db42ba856b0e661272a76c5270a85539618c813aa9b738c46cb8e3729b638baa6fc31b0f1d53762ce8644a9b7015c89854d784a22bf2a6acec503663e5a895c59922561912a69c5930b2e0aa2a63c58111551c16382870f19a9530e19b8426a97b12e42598d50a97741b43bb54b19176096c46253218a4e4c82a23c27b288d4b9e2b092e6a88f0c3413e944683c3055c0f0519784f6465aa55c5650ae61912903c59d240d4b662ae92d8a94f1bc4154445f8dba3f2222bc45f08ad528e65a933b168907860ac81e0808f166c02354a186961c9c96d51a585fa)))) (q (q (q (ReplayFast.packedGroup 6 0x21c433a90e1030645f41c88209056611dc8998e4f112604fc6e343778562013401a81a302ae0ddc70d805508d21d5687f867510e21d5202fc69900bd1d562d790410bbb44d433c805f1c9911a672187710ede394c1fd849b0b9615ec39d82b303090dde1588035034616041bb85dd08d241d443985e12a8a554c1ca8e2a88d3068c01a82b106ee17743aa84690fc238a48c98ddc8fc316043b8876f00aa0614159812b174e378c24b95088eab16048a7843d006a012486b45dd8b020c2418686ff0b560b242f0887310e241d433a90ff1c3a38a403a9145232638846ee849521490dde2c081a30ee21db42d083770b561784439887120ea19d48a790ff087a1bec15287e486ef16842c0877309f61dc427a84ef0eda055c1bb83690af2439c2d385e110e641d48a78469087a0a9437d43778b021dc43b68e1d1cc655144399075229e04c421e87551cb50ac6026803503461dc43b6876f02ae1cf43a3874d1d3a16843798881087a0a94a44837705620fec8a788130cea11a424b87350e620acc2d385cb1f0a3872234c12b1be10fee3b984fb09ea13bc7298e4306d2439a1bbc5811cad0ac601a804d0e7a1d3474e87710eda220415285a10de61f9402b94890e8e1d440d185ad0e7a042c3b3876f000e395c6f9849706ee1cd2026c2bb0bba0fec02687510e9a39fa026c2b1057617741fd8035174e038c0d1889f009a11a42bf81311cfd11a609887e1019601b46e643fb974e11a45d4404d83460ac415d85dd174e227c01a80e3009a13ec27a84ef09f20fec09887e127c636d21fdce250eda15f42bf8dbb1d220fec96c4ba98b461dc43b686fb054a2e9e098812b1bd117762ee8e2c8fcb04ac6ee45dd85760ac471285a3006a1dc43b685dd0b8a125c3f284630eab1d5437947e59c4a169c0d18ba70fca224c5d4919510e245240958dbe975304ac6f74ba781c60eac7378e71112615fc3a68dcb00da1f822eec2b105763a7c02b8895208215f42bf867900be3a4495e85b4857700046d442b19c4a169c2d183670002174c0f4877309f613d418484ef061a055c15d8d951b36054487385c70592369c6d18747056e0ac41cc8d9d0bba000495e812f1b1d17766d385d303461dbc6d287610afe1aa4650897b1952177413488731752195440d42bb9cce0aec2d183670ee613ec27a84ef02ae439c7168e9f00aa410244fc1311c4116e60988e5a8577389433c805f0576387472f80550afa19ec73085c5112a398a15dce250b460d9c3b984fb09ea13bc0ab90e70b8e0aec74b867b20250aee71285c70b723a3c713857d05751f960958dec8b7319ec09883991cf516d60958dea89271dbca37405387b63b8a01ac5b503b600d402989730b6a00d40298493113e2e9c02f87470b56014c0d190ff0cea21c42dc87e4974f1d1c02981a30cf2155c438867521fe227a249c0350b6a014c24981251c0a1a546fe449380be124c2be87e5824a380a249c89f0577015444a405f8ee61db4a3c405383b600040d18d9f1b2a36443a3805300be0ac46d185c70576366a02fc05f20810ac63b9876d0cf219eca3c8da080a7068c158867510e216bc00087730ee21dbc0ab8e251b321604aa485dd1b3619e41b485790b3a368433d866d1b4500d62da81db061a0c24163800103461dc43b7803500a6367c6ca8d911b4e16bc40f85cb0cea389439988711b321cf486d4053913e014c2e587e480a701541b487730ee21dbc0ab8e250af215ec2d08973174e1cec2498052974f382474d874d2609014e2d780550ee213d43b784f909421ccc39e93050bc237e47038dff00a621ca4b9c1251c01014e83a9144806b16d40ed830d06120b1c00081a3006a389402987710ede25cc5d38d9f1b2a369c6cc82b50e66160439e8184974f04944b9c7710ede38047048dfb1bf2554c39d873308ee1cf41c8912f2a9100d600080351b2a227e0928df4806b000401a85c51b4e1f960928e08806b000402985b503b60c3418482c70ba200d415a8e0a806b169c00081a322fa1f94412803508ee0e446fd81251b3500d60d185a722fa19d4438855d03b600043b9876d0ede1cd439e8e671c1600d4134863f024a367c6d18da10b7315f433d85dc806b1dbc39a873d0346169c8be867510e2076c0008e0b006a19e400081a30aae04946cf40358ede00d42dc8ba7175619be3268e988b731dbc3378ca50ca216e2337c65b0b7304946d145b5800207a42f78157061a0c24163800103d2165c2da87730ee215e4301830d06120b1c71684f509f20da4253876f1d3e0adc4c389730e0625f22dac7730ee213d43b785bf0e761ccc2bc87572595077602d90e883030b6467040078e8e3a7a000c1dd0002001c0c08e5c800f00040ee81a31cd219d40e78e2303b238dc0038e0121c21dbc03185bb2406444c43c85b5230a08241598dd708ee44cc7444181800207740d18e690cea073c71181d91c6e001c70087710ede06046e7820d00b646140bf85b90b4e0acc7398e8a830307740e781d9000238dc0d18e690cea388c003813f1c01001e3b9876f00be478415a85b50b4e05fc44f8e88800339a4870867503b2073c0d18309061a001c00082c70cde16bc8758dc323c21dc427a876f09f2370403281811c1237246fd849f00c61cec2da85c51c0937261d18dfc830337fc27a84f90dfe0adc8ae84a10302) (ReplayFast.packedGroup 6 0x46ea0bac67b0c0e22e452a8a230e061c2c8a0404d876e0aec2cb838b00021dcc3b884f506121dbc18684f902ae074402686ff093a05d42dc828d06ee39fc3a181c515ea2b8446e870f0af22a8c2e182c886ef0edc0e8804d057605d42cb85b9051a13d41c584f90dfe127400084790e920714570428d89f213bc23584f507161bfc24e8e2f1c6a0a3471e417589ea0e2c27c86ff093a165c00087730ee213bc0ab85fd0bd615e487e8021002605d490283771c5e38d423c8a01088e11146ef91f31c790dde181830906ed01360e883b70576165c00087730ee2055c02685fd0bd617bc2bc437786b60dda2f7c30306120d6c1bb85a3826238d21bbc1c511b20994463404d83a20edc15d837707161dc427a876f09f238bc72985bf20aa013470d4377876e13e427785970b7211ac0e882bb071600043b9830f0ee20c0c27a83090ede055c74f85bf20aa15e4302869104760d6c2d183771c5238f4026c1af0099168e71a8e21035e53c21bbc4450e9e283a0e8c3b70576165c1b0800109de1db427c805f0d360ddc872860528ce169c2df85a30b7211ac2f7860703a21d543808e531d363a047158445228a05446ae8d5f2732204a3aac5870b0a3942380c60709ea0e2c27c85bf093a169c3b78e8506c211e44348d6f1ae6287c41287010ab517be27c84ef08d613d41c5849d1d22393473d828d202507461db84f909de165c2dc846b0576017c000869b21ca18142df85a30b4e519c0e883610c0e17bc7288e471c36394c2c2815110d21aa491e45ef9d0a165c34d80010c0a169c2f78e9c8d4306cc87f45ef8eda1dbc22291451026438499e864d1a0618846b345b980021dc43b691f329121bca2d1c0011c9e39f47478e97005a161c434882120ea12948ed8e9523e637b21bbc1d10d36017c1db82bb0b2e00043b9877109de055c2f5857921fa00840098175240a168c2f783770b721a8404088ca8d431db4310808111c116e63b9876f0b7117be000876d0ede276c5328a190c42393473d8447088a37ac8f98e908b47020446c449387b636d21bbc64d06ed0ff672b8e85228a3a721bbc08111990aee1dd8da8851b11143a084791a9d07460e8800109f613bc02f93930809074600084fb09de0ffc97e83fc83233a340b5c1570b2e060a01ac6950cd900060008e6702ae00d40c5816902d616842ce85cf09260a3415d81cd03a2068c27784f9032238dc71e8e391c66155c2d183768aaf1dcc3b786790cf619b471d419182ae00d40c5816902d616842ce80770b9e124c14682bb03a2068c3b9876f03221a842f785568d43068c01a81d10576055c0c5859d0b420a3424985cf00ee05ac0b4819112e5155e1bb81251c0d0dde3a6855710e641d41bb9193024a10f40828dda83231a847358e711cda06443a686811bca155c83391928d4313bc27c85a3873e11ac2d145ef8cf21a0433f85b98cda3a3a2d1d10b174d124e14682bb0002390c72283ab82620e7c723428d8576000401a81570b46062c72c83ab0b71064627784f901c647e48d9418b8ee61dc41b4937a80af0da47334001800236a402b803503a23a3202bc035039a068c3b987710b5a015c1b385a31c4a43c42e6818b000e1dcc3b691350aae19e40c890b51cde4c0c74741918ee61db471c93031c65062e01a80571c4a17340c8818f03161dcc3b885a306ce43c40e6887121c20a3471f8e3b059e41cc6e28df6851b16b443890e125c611dc098812b024a033c1468dff075637f2146d379023a03240718dbe80af0a342d68057006a068c3b38493005a4c442f78e7f0256049470386a10e7a1d1c74d84970fc117be01a81a30bde0a94162d311005a16b402b8767025604946f48ddb058a37c43a386a1aa9244c4439887120ea43841bb92ff25c614242128453079a14a48ef45ef8b421dc43b688810df61cf421e954920ce0dda249c28d1ca204c409581251c8e37846fc84650f590a362d68057006a07340d18493232a21c487092e321f211dc3b9876f025604946f08df9100a01cc071811d027e0a340c78dc70cee102c7274493834600d42f785ad00ae07340e8802d26220ddc97f84410eaa21c487092e321f2124c01a81d1024a0f3429485090d821d9c41d87b120861bfc3ae44938b5a015c87090f9079a4b8c29484770a1210f42bf83610ece1d34092883b0f62124c82186a90d41124e71a84931c651a8606880cf079a20043ff882910b620d41f1853f245a185c34086490c0e1e8c5248a39083e1a823f0c7710ede17723aac5ad232917be2d6907510e646522eec5cd0e61124e2a984d488d31d2c86d43f99ca21d2c72343778b02453a026c7710ede1cc4399847705660ac201ac04d1d1a17bc01a41db8e063a7a01ac1570b2e060c0ed82bb006a1dcc3b885791cce0ddc1fc8603061a0c2416481a30ede38b415b898712fa1c0c15843f983460c3c184876f1c7e38ac300849304763a5c10790c9126e193449643778c06068c3b8876f0e621ccc23b84970566227c158c3f910f1060e3b9877106d22faa026c2bb009a00d408581a30ece0ac41bb85ad00ae060c016858126225524898887310e204ac83a867521c2453c7718391087a142421283cd0a5220ec3ff87b110ba121c29f90ff1c42377470f85530092038c01581068307015c2d68e1b0eaa394c0c185dd0aad060e02b85ad0ede)) (q (ReplayFast.packedGroup 6 0x1e01f91ac800b017c0c88e77000e001473383a31b51001e02f8e77073e05ac73b8007006a04c473e40358ee61dbc2e38034800f05ac73b8001000e16bc2d581311c423a0409290911bfd001e2e9807b28a2001c2be817520ea21cc2ef91350d02155c2e58fc682eb0da43b9877102ae04c473e85c70af216841fe416b9cee05ac0d881b702ea365c1cf85a282eb39dc0db81b10b52001c33d8da9051a41d415d839f000e15f400281570396177c438867502ea39442d0818b07f61a8470d4175805a4bfc0988e7f0b4205d215dce77000e06c46d4828d05761b0483a83fc857739dc1cf81b6851b16a433d857d10e6072c2ef41b78362001c0028e431b3600b42d4867b0afa072c86c887320ea014c97f8daf07ae02c20d8c0050746399a0b5ce7700be0e8c73b805f02d60eac6cc416b82d609142e9945122e621cc83a8e7700be16a4003867b0c92000427784f92a7a43b46c791f303620e7c23541b1848a185c34f8ad482d709142e9945122e621cc83a8e7700be00040b5839f1b3a44942228d8f23e636920b5ce7700be0e7c0988e8480bf00147334007800a399c000816b000e3a1c97e805f1b6e38dc06883a31b3d001e1b487730ee2055c00385c70af2167474940078576001a02ac4a520ce11a2003c15700aa001c0c5859d07460b12003c1b11c3206dc1d18006836306c40e483a31b29015602a8e4100020a3474792fd240e36e40688da2851b45cc4399075051a0b3c01683a31b410b3e1468581000245fc16781730b423a44252839f1cf50b3e02480f71bd50a36000926b051a00a49804055800a055c7268e4f1c5e16740c583fb1c361d1c44b805507463662146c7730eda53720e8c069010d06163b985bd0ede19b2036c4d1099a2ba2002c0051ced014e0198052809b17f49c3400580020014254818500da16b402691f3059e1cf40e8931121b60de44388d8f21c200fc2d6837683a30134002800123e637840e881231bf107460268005000247cc6f091d9025a3662026c06d0b5a061400284a9009a0e2caa681d107f2178443890e122ee37e4254828c86ef45dc8af8dda83a301b40c28005262216b41bb84451b4a1d440e890db1c0e21c4870917686ef01b400284a909f213bc2358185009a000425487510eca2b5a167c5a10b710b166d081c91c710616026800509520e2c1e28005009a061409481d11c0106160c28129000906160c2803f0002457c0da8df483a300fc000915e830b01a401f8001010d0016000800503a201b41678e471d021d340c281cb036a071c6ce8e211c6a173402f914b231639ec73e91891b9906163a6857f0b5a1d9c8ca887310e241d433a90e123260b146f48d9d030a4734710418580c6207c0c288791bfe0acc23b930c859f01b40e8800507720ddc6d4857f0b5a4654439887120ea4384167437787720134a2542cf9cae1d9c162c5ad005a453c09292e3267a3b8c2128529079a14244234175800213ec27a84ef09f2017c0ba41d19d0a000474e91f31be604ac0e8406180c244ea0bace7b23f6124a002c0050cf216dc026838b1cae05d473c87470b02176c43890e1059e37fc146c00123b20f120bac06d1cae00140ba81cb03a30ee46d441758b6e19e486c887121c20b3c2c0817503a241cc705813f1bb107460008e991c5a1a541dc90651c8236a40678dd882eb018c44a40079b42017c6cb4005800a01343b9876f1d1a3a6472b858102ea3a4c00381d11c821a04339866d041217249838e2c83a305d4749876f20ba160400081d123f636f41ed92ff102641d48708873059e4454705828d058a50cc71642c5836e457c6d4428d8ee61dc4009803f21e236a40db8e2c83a30004014817282eb160400087730eda1dbc97e859d00be18f46de8e4107ae00cc77188130cea03346ec90650ce638b4104947a800b01b4002867f0cf60aec7204005809a01b47428001000a001c57783b92895001602686ff0eba0e2c026800500da3a1437f86490ba2000436091f31cae0ee4a2582c51b5101b60268e8c800b01343b9877102ae0744002857900da3a342db83610ede001c146857d02e9001e37f8006851b00048f9804d07160ee4146837700be16d21bbc0010bdd01b600081570ee21dcc2bc85b7009a0e2c1b0876f00da3a34aa6817506ee0ee42f7cda100be0a321bbc76f06c216dc026806d2a9a0ddc0bac67b02ea132c526437780020e2c026806d00f60a3415dc05f1d250a363b7945111b2239433f864d29b50016026859d000a3a4c33d8e8c800b01342d0806d0b3a15ec2db80051d0e176c43890e1059e41cc701813f1ba1001602681d10b4201b42bd85b706c2000430380051c9639442ed86a910e621c440d90e102a2235416790731c360ee46fc8dc7278608aca284005809a1684002806d9d1a1cfc74e40058b4215ec0e8804d00023a3430385b706c21dbc2ed887121c221ec1679073000a1e8c3548e071baa01b4146870b0cba2bc41dc82091b4a06740db8e28851b4b8c1dc8da4800b16dc2ed887320ea001452492ff09a60f5c21041d18b6e1bfc026838b06c213d427c8e791c8e12742c081d10b3a168473d8e7f0cf6181c354873f0bb621cc40d8761149107462c080010ee613ec3b884f509de1db43b784f902ae15e40ba8e7b25fa017c31e8db51c6a0f5c019867f1dc6295451190750e06) (ReplayFast.packedGroup 6 0x22e67708edd052a07ec3bd48b784d6014244fc0250026040244bc2870b451c0607787008eab0b844d147018eaa03d44a8883b0e0122560b982ac91030ca4921487b8a3e4faa434c6e3108f0cb4155483b86ce0db4377881b8a3a11ca408d049027120167ee83db1e411f9613c833f058d1f8622189d512321ee63b3933a8f5b17f43534767a0e215123aac0f7140915d607b89be894b17fc3ae444d888603dc50a4107820e411a0edc4431429041e1b38e5700020c0c18680250026076c21e844d1be60aa40834299866e4c820edc4a500020c0c18682990eaa0004181830d05521d9c261876f12ca256c2b585750e62076c4a5476780020a5470b475589a20004181830d05330a6415489468533000470b802500260a1c14c81071be512961b38e570002385c01c83691cce15ac00d836d036e11ac74284a5088a204c50290e1097a12cc5078a0110f216e471693f1033d1d3e1b5836d1d3a13f23a4c695016919be91688910f990e3607b929e836f0e340db87490cdd1d3604383c08cdf06dc28c91a88c7b0c64814457f8a32111e2988554836f004c31e80210afe14c42aa8517015a14540128367036e275450a80a51e163c6422381031dc915fe3b7857e8c7b1d3c31e85710ad619b40db89f7217a299231ec5710ac619bc20c863c8cdf15fc20c866f137627ac3a689f68cdf15c42b5866d0cde1d3e0db8a508cdf19bc53289db0e9b188474947498eda15fa3a1c743139618a448847438c42188c47e47078a5e127a380c44314851a8628c852f0aa918b60ff862c8cbb1204779462d87b623f2145c6e105151786194949685170d9c1b6828a8aff0dac1b6857e8bb717fc134869e8b730da41b692c48b6b3e2c19189188b57181c316457f8aa2152c27e44f989f2517a2a6d503267515262f794608a1321742a2415382a605543dc4493865252fa221c053036e02860508a0523fa168a1fdc443100106de0db82c58aa615242a78e77208d06de16280a1036e004c01080ad0926142414683fa8a1315447f94493836e124c1468e850a66411a249c01300420b1405680a107f726fc1fd80a5083e3c821fdd34314110e361b4801b00260d9c20f83c1077e180404340a1814213341fd40a1887a014c2d1838d0142134467885aa871b004c01280210036014c28d838d1389112619483ab84f248ba1c6c5710ad6158c2ba838d114a1ed499d93a4871b15c42b585630aea21849d240a186ce0db428440538a2602841c68053036e0d9c42e87cf205e124ca2f9317101e4bc4077809d0d82185c51f8401083617821c6c1b7071a21743e7902f262e0f6c978438d8a2602862a285430a4a028425e89f086bb15fc51840a18a421122029c51300a60eac2a185210719014e45b81b706ba0d9c42d885d108a1f3c817849328be4c5c40792f1137e00dc029858b0b72153440989cf0952130c36189c301e2148c4dd80a111f90e361b4836d0a8a150c25485230a4e270c97689da859f13842a141b7859e06dc1938513004a006c009836700420e342da85db0b72217432e89e9138a0f3498a85ef814a48422edc5b50bb60e3416781b7064e144c50289bf08920ddc2a145b58bb60e3416781b70a260db42da85ef101e22943da885328be03bca528a050cbb11242a145ef8b6a176c0db85130d8217bc32e8a0513be406442e87cf025e517a32ec51b289d17be1b38fde8b6b16d420d85db059e13442f0ca09269224122edc38d059e06dc28991fd0b4611242a18469aa0a21721c6c51309d214841c6854310ba1f3c99a836b06ce148428984e9071a150c42e902f25e2185c3e79317013a101416785b9014a26fa1c6c2cf036e0c9c289836706da0e342d191fd140a11a4a27444986d20db429185250a4e278c22489fc8b7313442a6444989964bb2167c2cf0b690eaea8e89ce859f06dc16783270a260dac1b38e570892411c290854310ba1f3c81783ab262e4bc404e8617080a176c90e9315137d11261b381b7059e112425483b9076e15147658fe110ba1f3c8179317101e4bc43a6801b06ce00842ed80cb01a2106c79e8fb7149a456c33d8fe2889306dc16785130eea158c2ba83671fbe16e42ed851b0de6283c4f88fe508924064838945e8bb7004c1b38021015a273c0528f0e8b730d9c7ef81b7097a0b3a0dbc5b50aa206da2dac3671fb90b3e1678a3d0a261dd42b1857506ce168c01591fd10221bd450288a508e21ed4077945e859f1dd42b18575059e28f42d1802b0d8e1bd4012801306ce03d40808f52859f0d9c1678fdc858b1064162438d8952132c26984d1143a0e3450245ab947a1334507438d884a3e2c07b810f8fa2210422840a18142187400487a3021e0e34383848a858b145c16245a3805625422bfd2cb06d2046ca774557897a12cc513454d8f9e40bc9ae945e8a1311a423544f9a0b64bc2249c7cf205e517c226880e87f70d9c1b6851507f611a623683fd8d8203bc9ec43fb86ce0db4a9943f98ede14c482343ab86ce0db43e7902f28be203c07786c108e50dde9ad885c859f15340db42c586d60d9c95c83ff0c2e0aee04e93e6851b111422393d8836f0d9c72b854b208d06c620d938683231714347914c831715742b3864082eb0c9431185050ef1014e2c38052800b14646d54001800247d4002416b8e3e127202fcaa705b22a6201ac3930939))) (q (q (ReplayFast.packedGroup 6 0x161c00080250b5a07247068e3b007219ec8f281c30772365a0e4c58700021a041fc85b323ca07242c745b3800200b42c7c3b91b2506f6000802506d20d9c71c8e5f1d1e38547268e870cfe06f42d980390b1e4792083c5b9020e02dc1bb84a909de1db40a580a106d60d9c122874f080a027494b474f8ae2158c34c863e8b73041c00d80210b721d3c1bb85b9004a15c43b685630c8a1a7c18183090d360d6a3a7c26b019118b60098021015d16e62b8876d0ac619143a18e92820f015c6ec84f5095213bc3b6876f029602842dc89fd13ee240429385050a7a2174817950f0d82041a2dcc02508163a621bbc4ef06ce0dac1bb93df07fd12de44e877886ef1db42b885630c8a39b40098021015e00041b38f8f1c8a18b46d8435d83fe23f2162c9f7137618a448041bb9f1e06eca834107820e1d3a012c025036f028416281b6804b19242dc850728a6192425b85b9004a141c4c68527216e150c1788376804b22fc01285b90a4e12dc1ae86490a0e42dc2a182f10676216c42e902d205e1e3455083691fd216dc1b38fdd0042004c0568f210066141c2b885630c8a1f847fd84b3103220143bb89d491a709b4a1345b991a60d743cc84b713b6140c2a1885d0f9e16e2469c35d08ff1e6444b402586ba1e6423f8025112f14944fe402586ba1e6425b847f13b60094283854310ba1f3c9fb89b68b73276c99d891c88ff149c3b58025096e141c3249453216e150c4c6833b10b621744b5902d11221e344c983cd082610343ff80b708fe0ae44cf4025804a0d7434a8329284d110e19491c6804b12dc1ae868d0d2a1e642218025096e141c293854310ba1f3c2dc89cf267624522dcc4b70a0e149c2a1885d0f9e4cdc437444393b6158c0098021016605dc48e80a91e123cac029c1fb1df9009625b889711a60d743cc8649088612a425c84b3004a004c1b3836d00a6040449690b703b628b4236833b09d216e44c04443912e23d4221895e913f0cec85b4897896e0d743468507113e1fa43cc8367112e259449f89470a4e03dc25c838d1eaa0f6c7b248f58ece4b1a44bc35d0a0e227c3cc8897258e03d43eb88651ec6150c25c85210515225e254889713fa259429288b691d3029446cc4b9071922fe1ae87990ae215ac33b48978a4e22da25bc35d1afe113645f844312510fe62c08039037a4792026c4a9096e013446c435d87f251bc1ae84a912fa02842a2885d0f9e225c474851b0a3e110c22689b291d3225c3f0851d0a8a21743e788e911ea4cec2ba901691eb241407b901691d323d499d898c8fe715c42b188e90c810fe61fc946f06ba15c42b189190fe649d448686408fe725cca3780a10fe60d741fc891906560d142b8856327b64804320946b09aa125c2108f7502423d624d1c5250a7d25cea37835d07f2246430b832b217e02849ef84a906ce151442e87cf254623f42108804923312a44b980a103b6151442e87cf088616d240dc52525411d0e3a18a51123218944ea43f9934651bc3b7835d10360fe2486c35d0aa624321fcd46f06ba12a42b885630c7e4f7c4e187e1014214541fc49c386d60d9ca9a49bf80260dac1b38021015610124d1c53928dd261e19a835492fb0b141ae49738a9e225a4b7d5210a8925b612f868490370dac1b3836d08b2115c40d495b85e249a24a8c0f728c5252e94c933a926f0c8c0fe813a86bb06dc050844306ba27dc494d29d12310d76494851f112e51ba145c1b70142149c2918a1905160d72366c3230d9924a60db8421125124b62218a64925306dc05085710ad6158c1b483670ce251bc3f983c1077e18140ef81b701421fcc1a7814d118e23640db80a1097a3fca486c5710ac60dac1b393df07fe1004474c51f0c7d1f9e2dd80630fcd1fce3cc853b004a006c1a8889709fe526c9ab928b27de23a49fa851f0842008400980ad004a040c4868a01138603dc3f9490d8a4612cc486811112de25b4052838c921b3d2477880a50ae923a61a8889709fe526c9ab853921824a2c012801b27de54fc37f81490886260451680b70c92148c259853f0222216c3be89f691cb0c6c934444d889a405a470d299243d2376416885e91b3110c52d48d5897214fc8388f8a917f110c4fb48bd86a24a2a437c93f267623b23ccc79910de526c29c801b002600848609325019244648af8021003603242b1801302e64f7c45f8901117a23a4040824f01823a9a45fc56b0036067445f82591d721a4479b48bf919a22fc05180c104963b5a437c89709fe14e43cc85630036004c122949b218209ac0b990930d26021ca2088bd119a21bc45f47998a761e64136814c8f33526c2b1801b00260084a4b832902ee1e6446a80c90c024804888911891ab199c0c3904c8f33525c19480130ac605dc18083450ad61e642ff83712506199c0a3823e8f33006c2b587990cce423ca4b83290ac6004c0bb860103c5234e282850313a91e661a290c10f3214d4a1248cb868a231e195835a916f14fc458d071258d225e3b794828eab532c91b84528b4717f496f40a18b4602843aa4701880a1a641ff461f8dfe479a050c0510c3e09140508a43116e24a444b8951063e1c04136951b11a624344e488b10146144492f461f8142187c52148b7868222dc44b8951063e1c042b1802500260d6c1958a43121a05dc9ef851328be028c3eb88a70202) (ReplayFast.packedGroup 6 0x276c4ef82b7056a15b42bb82d9025e03dc49d894306863dec82884c50ede1cec70449df82b2056c0ae82d505b2048449d8df506860c424edc011004605740ab82a9054e1ba408149d591d61b1c48b49cf81ea23aa4e5c95d05c226ba4e4c2e11311271605188ba93870bb44dfc0a3122526ee31789bb0f3a13a42799077060218524ddc2fd060e41dc276861492031cac48049b7830e42b24d9cf371d463aa40688ed8880b10841d68404933f08fc33f8238932703643e18542931b15e444e85bd077d260611f94950fc125f628a837b2106133427b846c8cdf19bc98a49738f9e51fa4b5c12b024a3d2a4b2c3cd0f8220b43d980d507be103c03d836f07160f124afc7c301b1251e2598540927f161c3cd492d8d92114a494c72b0e4a15e248ec4b3264d24660518d552545245618d923f06a9244618c80a327c2542a3fcc7cf205e1fe2486c0ef2a6d241623792e508d5237646e83dc920314d43cb48fd8a3214bc2aa86e1089a0e5c91848ed865a1e123aac5310a321e6c2c3879c81f7143407d8754919b1e14274879b20a21d0a45fc56704f215a42ae867a91570ab48fa8a3e8b0f171483b86090b0d228638e932e913b18242e38578912f034c80e813a86cf134c1b348938a021502447c30d0eda0c0c00082a70df5223639b8f990e6121be305809307a9004e009939e8dd7004c375486d80264fea41dc013282d20de00993d08fbf004c3ef4819802650a23f9c01326cd1b9600986e48fc3004c9d647a7802646f23ccc01327611d3e00993128e9b004c9b247438026223a340c013266119fe00992e08cf7004c9a3462d80264cfa2dcc013268916d600992c28b67004c95a45ab80264b322d1c0132565163e00990f087cf004c1f3458780261e9a2bcc0130af1009e00980268afb160c44690dc8aeb141429393210a820bc4a5d44b78a0a149c25b45718086443a2b5c50b1141158e8e082cb0331155e2ab85631626188458e45638c52188c612455798522c843128c588963170c0eb942c88ff172411b8676889b10bc260846a87f303dc09b438d864e02a4930437786160c04153436d86da0b9c1708ab286db2a241768a9286d70dac56984b315a10dae25c84af15b90da612d9352836f1c0c9254013802606da1b3c5fd0ec1004e29d801302990c26298879685170d2c3ce41d58a7243020dec263271d041e19f91e6814312f447a4025867a550a010cf3b27e63f4a00dc26d238d004e0a580a106d20084a8d87990656006c009802527ea234c04381bd020e141c29f885d0f9e0d9c968838d120906f625485a2804b052c05080210a0e00940de854310ba1f3c94a81d4837b052c05083690042546c28380250a7e21743e7929525a222dc1c6886f0f0e2412012c0a10a4e11fa010c14b0142141c012885d0f9e216c8168369037a4a540108539123a4b1c476850706122404482923510760bc402bc0ef027100860a5802106d2015c210851f208d00960a580a106d200942a185450a4212a425c90c105150da60a5844d01410d9e191933b027203bc2ba80f5107621ba1aec2f124690c267c582f106462444480923512390b16136925683b74e5442e41bda52a24420dcc1cb03823aea0d6c1ad0372069ca4941098bfa1d8a026c4b125410086010814b01420dac1b393df07fe1004869810909fe147c30b8799020e076c026854110ba1f3c81792f10b6904261b5836707fe1fcc20041078a4e225a059c5050a8502be0dc8f8e804315c42b1836900260d9c01081070c8204241e180b31f1e05cc0e781d9015e0c24162835d1fae3c6c0de8fbe858b009478f8fc303fa0b121aec57d0026008405783690cf6272c48880a71e223c1c4558f02861300941b483671fce3fe47ec8ff51f52531c7e040b38ae2158c08380b2858b00941b38fdb0026008447e83db015e3c7a084c10702120d9c1b483c124123e3c2b885630167190405941d5897a2452059c01306ce00847fd80b3100a0d7479041098ae2158c08386410ad6006c0098021077a02bc084832b2a561d64302904b019206c67908ecf01963d0a084c5710ac619043a18ffa820f0da400d801306ce042408383c28213004c2b885630c0205cc7c7810925f2004c01080b31e424b4c7e241098026158c30081731f1e00941b4801b00421a8c1359099019204241de8fe91ffe3eac7a181b11125042600d836900260d9c3a641078212041a0dec58710d906c613590991d9e06a47d5410984da021a083c0250d49015e1bb876d00ae15c42b1863f09de26fc0a5842100af006c0108057019200940de81070eda15c42b181b10c8a04220e4c3cd03870cf432d80c1106d015e01281bd020e1db42b885630362191402b8dd91d323a4c20582c4837b00940de83bb00020da40e48dd91b52385c7338e990386102c0ea81bf11990726000802506d237646d48e171cce3a6471681a9112506f6277876d0ae2158c0de863f1d2626fc3a141c386060c241ad41bd8776041c27a84ef029602841b4836b06da106c34d85fd0c5a04fc24f85571b6a36740688e34820f0ddc1db85b906ee1db42b88563020e106c31f4107820e16e41eb8377037a0f5c000802506ce070c7278e2f1c1e392c33d81fb083624420e1c001004a0da40e481c31cc23844718867b0b520fe20e4c58700023a247098e370cfa47ac0fd85aa8387)) (q (ReplayFast.packedGroup 6 0x93418184c9098207e42b285770de63d9a126c1a90376130426487a8837706a4126825703760bac461c2ed12e10bae0ac815d02ae259c17e945b05921cbc47c82eb048a078417682e911b51ea62b28011004615dc0ab81032781109e1a487a88377095c12681a90aca004401185770375095e49a824d835202b44ed82fd049a245c461831904ae496c4e8852f265a293c945893914c1095e48b824504ae078446f424d815a276c17e81a902ae4a2c126891b12f2091417481e1117509360d480ad13b60bf42a68353015a14bc0ab928b084e25e41228257049a078499688c8884f109c996934914a523e619983370236260a461c337066629844a1897e8deb1b04487442793ae153448d41bb8dea040481a81ba85d7144c18c8355121a109a166c50d1221094e05180a511f106a616682eb0352144c176891304a64d24525425392ba02d449789ed0c920cd40f78249252a1f343f89350837706ec18193d883530b340d48531249200640118949023a44620d4c2cd06a602d4298924905d6004400c8023003e02ac12993ef2232082c0f0899b010e0ccc4ca88c3014606a24cdc35304a60044289801903c2021c488899582b2055ca3a88ba85d70bac49ac2ed14ad0bae1668a290032008c450811d12fe0bac08889170022007c055825b01463bb2175c353016a4464117894904e50b3649a82eb1452245c29582e905b2237c4bf82cd0dfe0cdc0f08791048a4d8a175c935066e0bac05681570a2625e412281e105d2244445d424d82b2056c122824d24fa08ea4bcc5132986537c486c6c110122434156493585d6298448d82e911c614cc05193170fae229c49a885514a524d62ff91ef04d224d49e684d30c524cb44eb496782ba055c15483fd054d0bae2b685770e620bac166c15913360b32175c96705d625c616c897885d70b6c175897f12e2230c3819277048a07824b3c98305b629724b0c53126592576298928292a712f4958411f9da23dec08f8f6292870d240ac815d02364bea05ec51f017924ae29784c10aa9243e077903491d7149c3c948c1814604d2449c4b9112522e63b7835120a10c0e07b80f5128507864a991ef00a605640ad815d03c226ac30082df12ce0c0c75f813f22190c0e029896083c307848f781a300a605640ab82d90c020ef41da83a90776094c7dc8f9722260ac43f18f8f1f7a3ed483a84af261d094e4ca89a504be23c2126c24d11ce247c12e892a849b09344788253121d0936124824d134908ce0ac815721ee3e32029c34300a5083e32480210422083c79a41fd88364dc2029c05306060d6a029c15b02ba014c1958310834b0ebc1dc847080a7414402989170a260ca447581a5122602b4484823310ba406447f41a5922e0ca42b285770e7a275437a832911d6055c9ec8f9501de54e2029c1a509de055c0fe80531e1207f60ab81ff03fa3e320d4c15902ae3bfc75081a91df107e60dd8a5712ba1b2450841bb8376250c362895683771b1c3658a0a834b414419483130022008c0ab801f015606ec0fc8101034a26fc4e288c111be22ec98b851301ea1f5c45388b8937f07e40f041a580460044080815902ae09644e780811d5a069475741f98022006404391ef13be06ec194815713c63e3c0fc85650022008c2bb89530202273c37a89bf13aa3d724f1c1a30022007c05585730aca008c0ab81010c020ef41da863f1e1a3bec79191dd1dd1277e1dd91ee837715cc2b28fd10c7e52ac20d8fd10022007c055832902b2055c4ef81e103763be477f81a71182237c14a9454837707840ac8157037627124efc9df0022006404349df8ae6159431f860123dd272e1a1832b20a1272626993f09337056400c802302ba40ac08e499584b609944874961934a247c12a85730ada006400f80c90ce2263c0608f38922b185c48a40ad829602b24a9c60323dd0ad620f938a815b02b415a89ca927340a44f942b592720ad41708995099e14542998555083e26949a1894d883226224a4c019003e4c9406449399276253449c83330a2625224a6c51326ae258419b8949922223aa15ac0ad02b2057407b82b512a60d249ab894d05c225244b0947f0a561f3481692812495254e05680f7056a254c4cd86cb13be24e24cdc0ad01ee0ad4170895c92a74f644ae82d312fd0ad621e893b135e0ad428686cb0fa22104948899b129a277c4b3494d82b205741a4811b0e460b4215bc515099e1552056c4d3015a13bc4a6814b056e02944e442b7815a008c0088101056e052c4ef815d05c203d44b389951dce4b74257899a929b14644a0c533127b10642aa4575883e1552277c011003e02aa237c519265a107431c9240856b532c4ca40ad815a057496e8939056a0cac4ef40ad82b205744a48941015a042c088893906920b1a056c9490a3214cc0a5893b0aaa14a418c85330a321db42b980110032008c00f841f0832254c49e80ad07aa09949fb80a5079a144427e90290f9a108c4b0880127de36b215bc5190dc2133c238876508de0eb427842b58046276c00c82b5023a277c1a1905113c60b54277876d0ede277c0118011020205644b0895d025e03dc4a184c521c6388436082b7029615d44a649e3804600440808df293bf0b5416c893a856b008c00889db020205640ad815d13be0ad418882d505b20d0c49d42b59bba0ad46ed49df85aa) (q (ReplayFast.packedGroup 6 0x46a21eec3dd106a14c40a58351108615fc4d8893922f2265a49cc935097612bc4d6928b133924d6289835f06ca03dc0879334908720d40a5835f06ca12a426984cd135a265c28680f708a2210c3eb82df266a3e2c4b489b106260d2a492d2371f1523ce3e79460906b052c41a89b1136a2644296876906be0d941b18513100220a449288f313152496289836506c61da440087cd07ae0c9c28993170272027407780f7124920d60a58835132123ce05283de906b0f740a589b50ed60d841b1852d126a269c326840d106a1f3c29985190aaa1334479932b132d24d6299836506c615d447989970a1a467499543dd8832107c1ee814b06c20d8c4da898b1322269c3b5852d0c9a103441a85110ffd0f7620f8419029624d41af83631362262c4d3850f0c420f74aa58830926b0d7c1b181e11316269c1a8875511e61444189862507ba20c43eb93148bdf0d7c1b193f70a2217ba499d4fd255124be3b4836506c620043e69334925303dc27f835f06c602949089462924b265c4be898a924322044c2491f8a2e24f2227c35f06ca1b14285844f26310d2e1a58754922f14dc918490f865243d2484c2b9224523fe2dc814891773b4c0d98fae908f09e442344db9176136c0e148f1913a41c4a0548e78a1e53b23ffc36306ca1ffa471c3272111237e28d93d9101e03bc452943b22e115ae25c92470ad6229426f88531125235e16a82d9182d04360868c511aae1b2c6c048c98086454408148c5868e099c93f48bf867e099c9999285030e0c2c37f9445047522ee19e865b216d22e699a84b90ecd227628194ec90db07bc1258d5a84a70d14195851f04a520360f8809a81672034429852701651f7e0ec91d2802300443ef486b8022243a41dc0111191094e0088252854f0044153430380220c0a41bc01111391fce00889288fc300444c645878022161a3aac0110ea91d3e00888be830700440c1474d802253e236fc0110dbd1bae00886ea8e87004443646f9802220ea372c011106d15de008857689df0044277468180221fca316c0110dc916e600887e08b6b00443a745b380221d322d5c0110e85168e00886808ae700442b94579802218b22b6c0110b71159600885b487cf00442d9438f802216aa12bc0110b4508ce008838e83fb004443541e180220f9a0aec0110af1009e008802680a707f427b94a48023057402980110465014e00881e100a507ee297908a83530cf481b405380a607ec46240538022014a0abc32d0df102b6370941c804702a49e5933a803f069c7d74011802215940568257004609a40ab82450352007c2b682e911c515b612b802304d2055c0d480ad048a537c40688531256508a00fc31b13f224944f240198a5e1324996401184ae008c13588f104d223140088019003e02ac051808701023a922b2c257264a008a056c257004609ac0ab89af04d222e2011c157015a008c48b929d13e5008e01180ac82b34fbc88c40ad80a2055c05681a911e226949a489ae815b095c0ab856d0aca004400c835904ce021c056860502b2237c45d934911ad07ee0ab81fa91730ba446f45758a2a15d2056c9db0159095e0088019003e22e4473825711e2247c05580a30192263c0608eda84af004400f835706b2052c82880ab04ae2422473c8b90046055c008801f135e245c1ab835920a202ac12bc0a31b79008e29d8011003e02ac011814d06ae0d644b39051020236f412b8df29173055c49088b90a0e24bc473902311fd24be8118916924322e40ab893311ce2482492c5051d8122e60ab81a9124a2424015835313ca4a9c522832f1171239e2828157290e091429290c7066a4a74473492b8a0a406223ac42f098a44a423a849e92374c549518b568fbf0cac3ef49138d4a1824353490f818e0314013883b27d124362ff826911f307a401f81e28afb07042be48db8e2e0a0416548c98a3a1b843f486350c5e1e143ad82ff0bce3f242bc48c38bee533a273c50f079a139a447c5332659164e2c985910f0115d6266857490df003c005811c837706ec96348398a4a148c56241fd8a3607f240cc771111d0fe628683f8871b14441c641b78a4e06da3fbc00128991ea628a892a8f331a2c8f1444d867e42b2187c51508990c1e183830e8cf70fc4437413d864604f20bdc15102f515de2e68a368ae70d1c33d44ef868e206226bc179153d11be2c893ba861f0c3c3cc43038a6a24a43cd42a786560d14129c93f218109361a2928a841f0cd426b84db08261fdc41c82f326a90836122820f1e8e08347d841fb835205320aec24500a609140f0815c83f3092c060902082af055c0fc814c82bb52c4130825911e1056e28c855482af052c0ad84ef02ba055c790415d814623c20abc15b0296055c4d284ef02ba23c40518f2b0c4a25320aec1570ae6159420c864082af052c0ad84ef02ba09344c488f126761f4c41687c10a2224ec129846f131e107c0ab8f8f02c207ec4628f07290209a448f415d82ba055c196878706060a9a237d255131d0c0e00880230205093612685190aca15dc31c841d08de1004979878085d70cb4691415b89de09343b682eb02b60574188834911850bae1968023002204040ab89c305da3bf4775829312ad095e05189ce849b494405641f98eda272a0acc15902ae51020ddc7cf10ba24720d4c011004606a40dd84c10206) (ReplayFast.packedGroup 6 0x1cac3758935142d0f961af872b054e141c1b283630ed247141b0843d0a8a2174817880f0d820a9c2928523127e27821b0c2a70a0e15221afc2a70a0e0d941b1879708e60d841af89050a4247121b0c4730f2e0f943cb82a70a0e0d941b08363238a24a474183991cc90f961a982a70a46151442e882b107e0f94444893887cb0f9415344738f2e1bac1538473142e03dc498894c88e71bac15393f514be1afc29b842f12761474375876d054e141c1b283630a82471499b885d05ea258c3e7813927661bbc077871b08e60fdc4ec46bf8dd64fd452f82a70a0e0d941b186bf0a82471499b885d05ea258c3e781390dde0b7c07789208f2f1bac153846327ea1e5c25e8a5e8f2f118c29c89048e570d4c37582a714c61e5c25e84b30e551e5e1538943054e141c2a0885d0f9e0d941b191c505ea3e2c509931512aa274a395c93d14b11c6e153861711b9118e37582a712b2259a1afc51d06be36ac72a84631d051c56374941c8dd70a9c293850706ca0d8c96094fe8d7f0a9c2918527145d161e19586ea891b17cc35344858c6a54aa241c6e911010f9607b894c85c7422c1ca807122310a0614092ea85b71db49f5931b065a1b8c27584e90c6a18bc46685ab060a1afc3cb866307cd0b4e3f484c5107618d431782d18e3e1c540ae42a785a20a9c52382db05a6280a16dc2d105b626844b982d105b626841538a4707ca290428982e3138e146c18c8483100e202446f87f91435120e16882a7148e0b6c4d083e514820b844a786e929be0b64122897505d2242c13c88d10492059c493933310d63afc20bc1f10df10f9616882e3138e0b6c4d082a7148e0cdc1f282ed1476547c51a952712150f9616882db1342201c81688fd05a20b8c4e382db13420a9c52393b30c722522171c2d105c629042a6890a85c7144416882db13420d7c1b184170fa620b448580a905da0f941718a3a882f0b4499d890a85c7185c3f442db85a20b6c50182e30a2629049fa8a3b005625c2171c2d106c60d941538a470ed60b8c40087cd05a225da171c2d1054e251452342db85a20a9c52382d38ed60d941b1850d0056253ca6587cd128a2002153c2d1054e280c16d8a1b095e0b4401582d1054e280c16d8a1b129e532c4f384170f990a9e16882e314820a9c51d93f5134214749f5894f26ae0b4c4ba42a785a20b8c520851d05da0a9c4d044178a520d941b0836311222114242810b2232120c05b86ff26da105a16dd20105a21cbc4ba871b14761cac1718a4106be0d8c2468a030a1a0b6c47d82d7129e0cb412b858712161e0c28f83230c2e271c05483e5239620c247dc2d10cbe014216dc2d10a6a43044d0871b14761cbc16d89748f67197c4dd448d85a20b8c5208535120a0532171c2d10f662684015894f13ce0d4429c879b0f3a1bfc324848d05c6286c38d8a3a90070cd490a47b385a223ec51d824d143602d490086490dfe279c246c5130ed20d941b083630a52200c24687b302164f1c20b448d8a261da41b2836106c6123247dc2d112f21b1c47d4979a79e0b442898977a43e23ea4b9c2ed147525c6173894e8acb14dc2b2814892d317f43b186e5219d23761af83630a06237499c4967897212f45064959897212cc50b824d13fd255e4f784b3049a27824aac37b125125361af83650a0211424a4ca35280a279a4a2c52d13cd240633189008da3130c36849438a4a27d249fc9b9283a277249eca2b049a26c249dc52513f524e64de89ff132e14d41294931a3021512497c2d102990a9e29c82a692530d7c1b283631caa4712482c51d054d240e29c825291fb0b844a748fb929e0b4401548df86ca0d8c3b5852b100122261af8363014a14441ef454986be0d8c2a44843879e057237ad02f0f9e517c37a880e906b23f437089048d931db483087e88bdf2224367445584ca40f21eec34f0ea90b461ee82d108320d7c1b085ef11f602c40518f17072e3c3a168c53308aa056c299845505a2155428b851513a624a4509445585a20f7425484d3098e13343648843066e115441a89fe8d9320d450640fb8d9203ea421c3dd06320d941b088351426285c4ff853106a21d543cd832d0dfe240c4a280a301ea04d43e6884511be120a41ac35f06ca043e28680f7021e51fa22ac36506c214ac381939124650b4616884cd09a612a41ee893510850b461ee82d1106a115419b892f0bfa223c49889bd01ee45ac9ec4931814a40f49f3824529c124be1ee892f0636281c132902913b924be8fe892f12aa24e416c8a21089e25da497c26529be1e7e4b9880888ab0b4441a845507ba1e7c2f789d88f3f0f7445e879f127217bc4de479f8bde270222ac517088e0f7450b91fd12c624d42578a2f05b22614227c27925b90b4616887a9089d0b461ee8513089e14bc497835f06ca0bb452f8a0d01ee51fc3e887cf1082202422a86cb12b20d4485582d9126225ec397879f04f20ae408d823705a1113e299844f144a45e49c089fe889f0f7441a91a70bde113a49cc4af1269237e29489dc889f26f422789cc85770dec46f86c1269e54bc30b82bb21a5113e256844e925f0f7449c852b1276144c4978842927724e41ee852b0ed20d941b1851305da20043e693f728be4c5c4e680ef013a536249cc3dd12720bb4512493987ba1ea42898843125e4e0429689ee90870bb450648358a2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42ac4038809205a1f3c9a688a2911342ac45285132046222447d48a590121f3c2988363114921de43b8be326922c0a43bc003054e036485588090f9e2224452483d90ee20f2490c2ed1a61237e69090291aa5200e2d99200854f000c46f87d30f9e20b440482a710062f2c9db8b02854f42ac5e0417b854e05ea004c2a7001120f6153883c8ab70a9c2ad484f854e213a3d1c2a70f451e9615387a4921734144428b7691fb0bb468340038d56000a1f2c6a70c2e168c1f248fb96f24e045b448a5a69a4cd45b448a396ba488c5be40d581020352225c4d30895226e31083e2911f4d2464a485381ea03dc61d47fd8a161b2c9de46ab82960362001c0d90006226a30dc34d0291139e20f87ac8007000c20e84e719aa4e044298cc889cf000c269888e8007228c66c8caf197a0a9ca3087d7114e203c05293e70c36189c3e9882d0f9a2244816851313321da429683cd09ce05e41ef86ab109e1e8c22088130ffa000c8bf48a38a6625749008bb305c632f44518caf083a229466a93810aea3322452cbb301822284633887d1e8604fc9eb48a38182144ca3080a5079a1f4c41d87c1105a093c06a83df155a01ec1b7841f25a9111e28b841909a6111a44dccd326922cfa444c41910a7133415d483ba03e4c5a414c6210a1e4954414882d205a228c4ad92348e370efc2e593748dd7154c768440da156537c5f4438785c2311a167c2e118990a6e1748ae4842b18a405388a3114a20b442982cf07c505e632b878d0b6e103206cc14d01b235ac10a80510a7243049928d2d0c922f840608b750a2600ac622921f0fa61fb43e687f1064e028c12581ef29220874100807b010205e40af8add0c0209b40f2421581b2014406c8d6d042a09ac1c3802b188a0b54649829b0dd50e1e135904b238e2b7416e8c92842b03646b58be100563114289921f0f9a1fc45ba824b03de02e469640d98e36036410a9325070e20ec292892b25362174a8887cf11c622e4a94931728be237c30b8b690e571b04349c09d01de226a1c3c539219a02d434085f7264a4d5c349883b0a4a55043958b2d0652412c16e83868e571414aa0854311622c62349c5051a5e2ddc292934d01461f3c46c885d1a9a14fc316872a842b036438d869304290e1e53a954115bd0bee2929540842b085417d850516fa2de4a88951d19e24ac442e8b1908922cb210ac2fb0a0a0d0c5bb8b7d2686149c10a88b9169e238c42e8b690c2e1f3c81792c7262e517c4078b19013a03bc360832909060ab451f82ab165a0e1c8fa830b04f6227c133864913011a4e06c871b04d61a4c44448dfa69a51845a748b796f215346834889a822222494e8b1919e22de2444cd351a622d743fcc5270f2d1a4e349852709261fe2349c493189a4b1c3e9882d04d6141469a8525116e12a425c8d530bfa1a4c68593b716f91a4e20d837b0d4a19949ba40d98e361a4c06c47ff813a4e8a349c7ff0d26222246ecb79269235ba444c8dd125621743e7902f262e4cd4a2f9461101e4bc404e80ef0d82185c4448bd511362f0246ecd2f1a6254749a1938110ba33bc69088d18f9e40bc98b945f101e4bc4466c09d01de1b0430b889b86f628fa444c83b0a4a07e4060892b16ee216c9a1865111c6224430b84130796222241dcd2f26922d72349c7ff0d2620ec5cb82e717c920ee41d8cf1185e07e458c4693a40214e486086630ffe0d0c194888d06160ca490082e30a72430432f876f012a07dc88c800d013217841368693291e4df4a57845908b60f12446d389111920ee69881f916f11ffe05a85392a7e1c643ff883b26924d0c97b914d0c1e22265ae8b4f125621743e79317266a02749d18b6890772f8c69781f916ed1ffe9ab834310761ffc5cb82d517451ffe1a1935710fa20ec2da85f10ffe09b40f48c9908de1d941dc86a68fff1ffc0fc8b1905aa2cb241dc329043620ec58194c1150520ee3ff81f9165a0b7453a47ff990a0b7456240d981b21c6a3cbc4bd2541036606c87ff0f2d0a46153902d04960cf40f787fb0f261e4410081550d62196414893688fff149c3fcc5050a8621743e7934d258e2c623cbcbe916fa07e469a472b89521d9206cc34301b10856282892b0a86149c69a40d98652141406c821b042a0bee94d93490a4e35ca10acb7d160600945bb40d9864e14143b485490e56149c94d8543160629d442e885f10a60cf4040922f0f8242dc06c8277042a0bea395cb7d29822b9238dc72b0e361fe429c953f219a02d438c82e30cd21a0469985f70a4a1e5c6258507116e12a4a5e874307024fc41e2847126e6459a3cbd357192e0ca482587968ff335d4a8e885d0f9e4a8c5bd479785ba2b8a395cd790a4e4a6c5bd471b97ce2dec0fc8d328dd731141728adc8d7f03bc9a545498a922c0c12c8a828a93092c1278a7488e7196c91343098e320c22231c62900450f96a75877a86c7133c99640e981d20d8a1b2c337062e488c124902686c701cc08e43618c9a514a1afc5130f9a226c49b92f0816702cca6f42e38b960b8a153c92f0dd60a9c1af872b06c612a42318365096628bc217836113b250741fe94a486c30d7c1b0872a86cb0d7c39582a70a0e1da41b285250ffe2174495436586c60a9c25e895686c711cc1f282a70a0e0d941b1835f0e561da48e285250a4627744f09381049a27ba239c3e506be) (ReplayFast.packedGroup 6 0xab24c4c0972525261e15c94190ac9071e0e381cb1d8910d621a873288db010401e846c930b019c03592309307068424f498183ca551c847400f803a003c9c18564835f06bca6a497f92fa1d9249dc93b1e8505ae27584e902d525f61df83c712f701042cf401f803e06d40e08f8881a33e3c0e081a71f4d007e00f8f92819f1a944898676819b503c0668eab01a23b6a066d40f019e033475242d185a21d8a0d7cfab035e3b3a4bcc5fd0d3d23a62838c2b187223a462148d58a0e2352474c52511d1131621784c5236911a6234889292e71b8c4b9886892ef0efc02083c692eb14d49414973a856435a4b8c6e70be21d92444c6f11111259e25e8d1c92c734ac69392131905256e199845492b303dc68143fba04a42aa17ac5070a4a4c5405283cd28c60bd41fd90d492af09444c343fda83a0ff4a544955885e1314964494f81ee303a4a6c0f518152526768894581963c9a4a1c8df1ef524fe307939691af250c46b893f18d9250e46b82ed05c230224a0c2d9194d24fe1738bfc8d8b1b1460b8ce70d963332362d11718321b14607493d95660b7c54b48d785be235a45dc4c5122d0d8e1b188ba92773f140668f209273331c0608bba926b257c2a2492f8a4a48b2490cf5f02423de214ec001053923fe2f585f702b9237e0908f628ad70d3447f40f981f215aa3e1c5450f86036a46ecff31ef2049c76748a58aba1bec3ae4889870a54b2443c64f19e521de0928f7884ff09fc163484f897a12e46b2480b897a12e469346c9996e32b49238c0a8d570b64645440d8a8a12f46bb43dd810229d21b2d46d1a9635a218ec5790d450b3e107814d059e0c741ee93f9065a22241b243dd883a0e1e28c853309a615521b2c41d0a3214cc2aa93f9065a304426982e719a90c760a682cf0162107c14d8f20859f0b3c1c38d2f07ba35cc19b852d11ba2ddc05182d926a60d9464a880710162f8c1a4902d0f82492c17080db0dfe311c04089b715bd0b3e1c3814d041e0f74167831d0632099443b902905c21e1c617431d841e053418e838707ba0b3c29982650a3249446bd84cf0dc218ec3f4831923520bf4319840d0d920fcc051843308e203bc08081350fa61f0406b80b7029221bc2b6875e859f099416783190d5640a449046ab90ee0b3e13292510632237c286840d059e2442206cb7d20522d721eec20f029a0c742239245065a22241c3c31d029a083c1c383dd19a632f446e8cd90c9a335459f80a306461034664837b099a24e437793b308e2185c0778685110e04d2206c0a30c9a0fe43e687d3205a220c82987470d0d0f7618e820f029a14642698940870f0c74107838719aa49141968938870f0c74223814c863b0c741c3840d070e0c7413283dd0d5633bc31e8d0a8d5721dc19b845487bb083c0a6831d070e1aac1ee832d11110e1e18e820f029a49441c3820f029a0c741328319109e24bc9288455059f0cdc167484f829a083c18e88a124a2213a355c8a504e61aaa18ec31d19a632bc0a6820f126a336465e864d11ba2cfc312933b110e1a1249cc2e7182124d628880a507ba0c4c59f8cbd211a4c5218ecbb3195e0c7466949319ab60bcc337431d8d9a2cfa18ac0c10cdd0a3e8378315066a07bc147831c8e2702d49008d7b0e2524be685902919dd1c4e389868081d71ae4075843a925751b426a8fca925333643828c6691f7173439d48dd91f62372493cd7324423252485cd7304be2df2483c90714ea097c56f490784c609645bb483d8b0a20f2473d46120e2239a47dc25b04be334a46ecb3f04ca2dda452c8a5176609945f148a584a2095466948a38ac2464235ec4fd0d7a10ea447c3270a2618849df926891170fa4a23483d907a44e2355c0b105363c2232bc5050a8641b44304405880a100a1b1c1cb29690a6e05280a3169d083e06c829b041e052c4478cd6841f0a6c3558cd701b2083c4518d7112ba35e419b888b06320d5440487cf0cae14cc1b1947f1aa1228e14d86ab19ae34cc18c90291af2195c14d86ab19ae036445082d9192d083e06c853305362f9c4518335041e0c641aa88090f9e51fc2ba8d50841f0a6c5f388a3066a222c06c8d711a660304328820f06320d5440487cf28fe539409c8d51013a03bc4be48a385361aac66b488b85361aac66b888b111f096c5bd488b85361aac66b8d0901b240f419b83331af2325c450865785da35d2220c6251e550a9e20c84cd269d0a6e06c8441054e000c4458657114a096ca6f829b05da4bbc9a48d770c2e35cc2ff841d04d21a9a32bc34d07ae241c5be8337111e201c404902d205e4bc44078b5d0b0a14b491a87932496194c32b91390d5220f2447c2e116320b64a6f82ed165a0914132826116f22ddc53a841d136e17fc2d186a69117257444582d905da223c45088dc9117222c45082ed16f1222e16c8b2c88830a9c00180d91116228c19b851312222d3c2208b5c9147342c4428b7c91172574485934926862d3a444c2ed05c2312214dd4df0535213e17082d918051b3e2c285ef8d9e222c427444185da14b428982e10ed24fdc05283cd0f9a1f4c3eb93e705b240b44488801105a229c313817924961abc1ef880f0e2211042f7487785da35da206c2ed1add0a9e00180d9054e21dc4448b0304b6228c20688a590121f3c9a648a38a26244419982ed174622845f248899112)) (q (ReplayFast.packedGroup 6 0x236633288d88dfb061c8818ebe85a732ec59d82d30a9a33121b6c36d05ca1bf2443d21f26762c82415d21f26762c7a412c7cf10ba54723ead21f26762c8a3dcc527255e1e322adc0a501ee26541fc84e109be1f4c3e8882d10820f8c2ad84528d8718a46c5461da62e4cec5c8455b8c2e156a2ecd33b015235522ebc4cb105517563ea9294842b04147b140e581ca085457e929d1779085628382148ab71b04a9542f5a43e2c4a148c89320e24caa083c11b020d0856072949b0a760a44210821505ea093468c867319f219447ff42f5a936039414882f5042a076c292854310b6217c448888303f2030429285370a762d4c5ab8b5516b20954328868721a2241425e8935082a174c2ec887d00f60e2c537898503cd076e5a58cf503b6547217ac0e5052211dc17a81f9018214942a1885f11062174817885b11222d4c5aa88f704aa194434385d511c6203c4c984150bae4b8c30c86c3104a156a17accf326922d2a10ac33d042a42da148c0e529360a4417a824d19f207e45ac42f581ca0a4417a81f916aa2d64868832585be2c9a17accf919ea434416f8c728523039414887b905ea12e426d8ced05a633da148c0e5110e149c3b587b90e7a0bd425c8325252a526497780a30f9a1f4c2c2861d0fda0a42443c4db169520ae39181088f730bd425e84db19e90bd619e85272476196c9508b4a842b196c443421199ea254c63940e581ca140ca4d8211042a0bd405387b917ea097c312882b17ee09345fd952317a120aea8e885d10564adc5e847b98a06270a17ac2150422039458393431615085610880e52936085417a824d0f7249cc3668d8a8f7309345c593431721086625e84b916dd08562818527004a4a6c4738b8884230394281949b04221ee4126821917f626c410a8b0c8f73039410888f30f7212f45fb93d5179d24be0ed854491e72bfc5858525267223cc42e421981ca0844293929b11ce2c2a108c21101ca0bd4a4d824d125e12a405285fd043249cc0fc8d488433140c5b395010a4a03044b242118a060cf485b80e52936227426d83430162270405280b70422086415c8f091e0a09b44d5492f85ea02c405284cb1e4d1e6e47988f1164111ce28188e7166a4ac45c642f581ca526c058853705ea1a0c23980c113051a0e0528f2685eb14dca4d834301ca12a42a2885b11220bd4860879b0c92125c88c80b7125e270217ac4a90a8a039426182f5134a1a0c4e042f590be1f0442e882b0f9e216c8169223137e0bd45b949c190be1f0442e87cf014a035c125946116c9269642e87cf10b640b44a8896288e7260c23985252672430442d8649138111ce4c18525267211cc42e87cf097a26924e0c891125d26c65fd88611619260e25e89c092f712f46a34485890a0f520b6c6f101fe05b2487c0fd01fe009a474c983093923662f486a48eb7033c2e486a48a6b12e469540e5a936236426593f50e7a039428180b1113617f43ad810511d2149c2a1885b10ba217c81688910f9e20ac3e0890f0a6a02944bd83cd21aa3c9c7948eeb268205e41bc490f8a06132c19e8fcd0dfe0422474c1050162029477580f511d12366072949b0a0602c444d887711b2149c2a1885d0f9e20ac4878535014a4adc30b926f0a3a4a544bdc3f91601243e28185270a8621743e7885b205a02c491180a5252a2d8c25e83f91e4e130c5ad48d9814a236440dcbf917a62c3425e881a91b30caca13824504da1a6c34c8f2924de147442787c3252e072c0608ace913702c429d842110ef02947904805849609545c54535a6762bfa242c6130621090646c8bda81cb526c29a8905049a14ec07281fd901612e425e852525362dba072c345001e02c429a879b0e4a43042e290d106561db4072865f0f0621dc1f38aed090a0c440fe936f2232125c793900707b63f7a072c535068a1e6c86085c5120a4344195876d048210848a686111fe654ac7fd8311092e0394402897b251911ce19e84728e5f143c44d42a38e5e26c214ec2a30539000e3ba8002867f0cfc48745e3862e178a140c7170501271e0329162936f0d1c4db474f868e1d3a3f0c6090fc11ebe25987ae92330c8c48c47838f660cb44e2825709d61e0c31a83e70fe64eaa4e2c32d04ae1e123adc6e328ba4c6c3ad871f07cd270e32b88610c5213847b549bd9692153465c494ba91a32dc6758b470a4e252a313d48d0c4e270c293854310ba1f3c45c89bd1959189e65b8ceb199e2d1c2938626938722e466848d99aba00946b246278a062362216c42d0c4d27065b1854d1a89092619a824926a526fe053824b290126f6a7a933b1f162cf246cc0a911b126ee19686ed0f05189e313855a93730bb45aa49b5971618845c849b193622edc12f8afa936309541258b42935f193c66049ada8ba1b9c0ae41f587a607d2397c26504a2096c583413ba9ea04ea368c11b0e5e1b424c5d42f131526ae9268986932f265c7c7499b80820e224c2c42129ed11b64c2846d010d261e15c9465130d21de32f899a841b04fc43b4021841a00824d3c08506fe0f0a4d2cd1d28c236324b2c9650fa510d621a84a29343141c4a9499d83723b4a4cbd513132d266e1a28302892341642e28490933312f425c8cfe932f3e5c0d58fbe848319cc97b8240932b141c46c499195b64ac454e498f872616fc251498d89d244da4c5d16723a6) (ReplayFast.packedGroup 6 0x108442e87cf02f21e523eac1790d9a1f543fa842110ba1f3c4349295167121a6210885d0f9e216c81684b30a4605e44348877a5422d62434c787065a05e44349233287e0bc47c594bf177d21a6259852302f24a845aa47f58faa108442e87cf0fea211e65b934d167120ae14e81f1004d1fd6210885d205e1f3c42d902d0fea347468f945f101e03bc360888105be32023fad02f0f9e485c3fa923305e204e4077891b101e1b04440934d164d1fd61948d1b075631f23eac42110ba1f3c2598523243e4a8458947c3884221743e78795a43e30a49a682f48d9b05e406f8d0b195e037c0bc85270a761b346838795243e308434180d88f2b1f3c42e889319f64fd410746cd8a4e12f495893370a8231dc610885d04f20ca43e7922f1a121e1c67d829b07f11aee9a68b588d6f231c17a4699908a4c7a34bc8452085120e05a865f264a48041a8876f0d760c440fb936f0905091e12394848d1b044438790428d070d0c195821b27ea1b8c98d93eb280e1fd434b869909d209ec13e875d13160f9c2e583c323e243cc1564627865a1b8c98d82790c6a18bc3fa856d094914fe19e87948a071b2c9e444598dd252e2210c523128d05e6a4d817901be1164281832b016214ec43b80b508421a3435b85b48a07083c29184b31136140c29f885d0f9e02c41a880a50c4e3c843a494068c3b097c5a2455796864d846604459a93605e429c85570966037c29d80b108b2241426a868288b305e429c855706a2037c22c889b264a4304331865f240218741948653911a156e04a81f709074de488c44598a0605e429c85570966148c29f885d0ede037c2ad845909060cfc30885e1044e110a2f0d2f70ce217242264459896614e43b7853b264a197c90085b30c3a0ca42f0833f04f247443a481f71fe6026422c84d48c3b140c25985230ca614fa241d02f0f9e140c241455b816a05e22abc0df0a76083c14d8905016251b429ec4d51e4d120e443921f0aae4bc20bcd51902f1105e20b8d22881b348c306903b275d0a5e1348187121a21ac75f8417052d05e60bc949a87b31b8c423417982f2037c05880a507b210342418523123a4a6c4ca885d16e61f3c9fa861c8907083c6b98b7d12164fd478486cd0ab6099c5f4440d87b202942818f2106861034a0382450d324c6c1078523096614fc3e1885d02561f3ca31440d8a061f543e7885d2032247469a43d9814a10341ec933b0c3a0fe43c38b72881b140c3ea83d98f9e217448e840c84831c3c9154179890605e405885030a4e12cc2a0885b205a485c42e87cf262a4a6c1ec82f12466090459593f5166509061a184b30a06149c2a0885b205a029494d885d07b21f3c98a82f1246620ac3c886ff0482463c790853d1e4d20ae1958f211e4e086c29ec3b91d4a020453d93f514e50f6641f87cf0966140c21280f707f24b041ec8450890705e406f85030a4e12cc2a0885b205a485c42e87cf014a189c98a946311ce4a6c1fc82f101de2cd45b89233090620aa120c5270966140c29e885d0f9e216c81680a5262a518c47883f905e203bc9198241113a00945ca93f51739090613c8869108e1bbc120489d987e4fd462b454981de0f76377884682f30d0c06f853b01620a6c7908421113a217c3e0885d0f9e083c19588d307ba036c0bc854887bb4cec1ee49cd85e248ca382c7050e0631b24e5c2e71819270e3b182cb059217fc2f393c2938340b445bcbb919d2488c661482b8a0622dc48e885d0f9e4cec41594a308922e3245bc8b71ae90d7e403835f26a526f616c8b2693630ba41708a8a81cb0b84072498585c2309a4bac08104b224d206fc0df2935259e90f8c0a8caf21743e7947f05b231d2148ccb9167232b42938290864b0cdc42e88650f9e1edc80b835505b204bc63f8b27126e12da072c2d917fd037e192824d01ca25d406f86571a322d642839349252a028c68f87d306561f0482592ad1581195e19280df0cae149c283854310ba1f3c42d902d25360bd45a5844f298a2c9a32bc97501be2d4c94e8cf2864b037c32b850712ce076c868852525360c945aa465792ea037c283898503b6149c2a1885d0f9e216c81690530dfe4a6c32b810705e926162938984934b4a545a949859a2a1e5c5a94983814230724bac0e501be25d44c18b59253a33e24c1c4930a0e149c2a1885d0f9e23ba4b3c0df16b2259c4a5c507125d23be94d82f4918f487c9958c1e8f37487c613465796aa254c593455b8a064cec3e987c126822b6c25c855a84bb189412e831681bf226c06f897501c9037ea8c80de88e72d8c4a98b28885b0ae408d833f04621f9206fc89b01ca0d3406f853b029a05e613588c681bf10b423980df01ca124c28186570faa1f3c42e901902f1195e24985030a4e150c329c85d0f9e189ea30888688e711cc292852702f111ce281854310ba1f3c99d950108e612f4a308b8c885b10b429d814d0656039413591c6885b14ec0a680e50a0610b40bc80a5203221743e7861c885b140c293854310ba1f3c99d842c8bb3471c17f92dc885b09ac221879a85a7182c32041798bb22d9a06fc50308ee189c4a5843d137a0b4c29383cd2672195c42d885d11de2c9481688910f9e40bc960889f067653d43c8817928be1de4357865301be10b22ecc54d1a910c5e18b925b05ee17624b2c2690cca51da479d1671465))) (q (q (ReplayFast.packedGroup 6 0xb6c09546fd8226465a371d29d17251b3e584929d179d1b36585929d17a11aee9518b088d6f14ec3c384d528da3fca356d34d16c51a369518b648d0735949958b8e8cfb4a8c5c6465785da250230fc1b7194d186619b89108c0f4a8c5c845ef8e2e539a2f6c6ad02aa149c3c988930cb217ba2dfc72d0e4e0e3c26c458f8e3a42cc3ae865f0cc61d0a2c2cf8d1d6a47547598ebc89bb45342ae906289b310048588385108512b69cd859e894b038c87944878016040212bc25706c9120e07b850d28850d16295868c84af12d440b412b84ae0cb405a83450cc604aa226c60f0b1d112613c94d30c0a519c2df844c885722cca6244298bda0572206c6ef28390f761e88026851f1f3ca85813509ba0a3a1ecc3470df90d86182830b04fa267a1afc3cd05e90d16480878281f7109425680fa861309540d442f58a524a1a157c31b0e5e482c9344299865a1d52148c347030e15b496d42498b664cba0eac41f1a6d073636d83e682f7198c18441798a221894054906b267505d61e485c1078104de2f8815c825748042418736805f039401780b30f0e05e428392010dfe04ac09b852309661084088885b108a410c9508b4c826f05e406f802f01ca1e1c2838cfb053612e407b8767026d04ae0bc80df03aa05d463b402fa93614ec06f80d902f2141c210885d0f9e1fd429d80df01b205e405981d501ca05d408885230966141c210885b108a14e4124953f0dfe121c2158429263e0d14a03885d205e1f3c194931728be4bc4407802f01de161436082ad05ba04ac1488299209607640e689a508923b0c04f817a8533262c55d84d11da10a46072832902f2234c55c929d14dd09260bc81d50a76037c06c81750a0e108442e87cf262e0b7c80d41758966148c9508b2681cb07540bc80df02ea0394167417582ea02cc29c817901be141c48281050492108442e87cf0d6d0926429829b048302c477540e583760394605417b8c3205ea0edc081049e24d20eac0b302f2037c0ed824126ae092448e885d0f9e075480b947f01de0bb425241d590ba1f3c283825703aa1dbc1968d2304f22ce4191932b027232b407793b30dde1834157864084af1ecc05a92010cc61c9c2d983e71375092616781d58ede0cb469181d52402184439685b304ae26ec2ce93ae8483076c05993570a7205e406f824126ae141c124842110ba1f3c4b382ed0f3509266108d07266e14946774241816605e406f853b120a266426a81051ec6084607a80f7183d076ea4d850702f2037c107842110ba05d419482790f9e48bc3fa41758a0e037c0bc87c3041d02ce06f81790166342c259852310ed02ce1248175016605e406f82cf036e31ec63181790a0e0d8463941b78966149c19d870f0482136499040b383b606dc259817501661db412481790692084419682791a460f74148850712e6187c14c421182f2141c210885b10ba40b43e7896705c20cdc6129235183906de0ba80b3049205e406f821105ea1e1c283842110b6217481687cf06be1c0c0db905319550d7e65a947f19fd0bd6283842106be41c44b3421199660bb468a41db82ea09240bc80df1a0a32bc283836119dd05d606f8179049202cc0ba81db04224fd4283842110b6217481687cf242e31d49958b268423037c0bc8249016605d40ed82f50a0e05e4210885b205a485c63e870320a6084217acc7b134234520edcd0518ee0cec28389531a0e4fd467d84b924761934677417582ea02cc124832b0eda149c0bc81db0a0e108442e87cf05ea1b8c206931a85eb141c47741db8a0e05e417a832b0eda108442d885d205a1f3c1ec82791a460f74303870320a6076a303ccff26562d52224d2a115f90f769d986ef0c1a40ec15443d98842216c816885d0f9e1e6c381905313050bd6283891d07b221720bac0df02f202cc29382f51a0e4fd467d84b902e90bd629384bd02eb4a845a740b38a0e037c0bc8249041e108443287b710ba12cc17a80b31a2e32dc19b952716ad02ce81783dd02ea02cc59c43dd99660c6435d8b5285eb037c0bc8249041e108442d902d242e217481782f518fe31ec42a8b2685eb05e412480df041e108442e87cf0fea108442e8449205e05e41ec81750f9e0bd21ecc7cf134902ce19b80b327ba19f491d4241a42e0444120435f91fa12cc14c870313090c961708c2a8493141c06f81790d06092419284b3084221743e79017243e0b64077835f185625641ee8c8086bf21743e7901701de0b6490f947f05da0a6437f835f065a181c1ec863b0cad181e63e84a587ba33fa1afcc1f0f3626c437084a4864b342c29382ed05c2341c61087870c4e33ec32b889284930c641af842110ca1edc16c832519020bb468e8b5904922f1c174829715810c9618c842110ca1edc42e87cf243e51fc25982ed05320ba4385870d0d9a0c94817860716ae2afc12482971789181e19b923b096e1aec3bb860711ee1b3a366cd1b0d762d521afcd0b1a120bb468382e11842149c2348cfb066e2d3c1af902d29f61bfc35d84a90bfa42ba35dc3370a4e431499484b710ba1f3c49b46838a0e1a0a34bc6970f991a0e3ea86cd02f2108442e87cf0d761e543c3868305211e564b393f50d6d1aee366842110ba1f3c0bc8795108e0ca4210885d0f9e216c81687f507564c5c43492170d7521a60518b268feb4a545ab47958d9a) (ReplayFast.packedGroup 6 0x7de01280210c06068c0599519041a0d0c39e853b03ce02140bb81a71fe612e4259819d01b2003c08094a8834f009429d83af0746066c25c819d0966146c06c92bf001e04020cecb1703f230b20cdcfdf200a3e4484e8fea833307640bb81978eca4af4a9841778a7612a426884cb01b205dc3ca870c82ef1cb45914021804200941388177008a093c7e781c10b0905de01080251d6a09c4022824f1f1a069c0df8f9b1d9201a496b4021aa32009410680212a3602ca0b7c1e311f24ff2037c4cb05a1011654681f914d10086a8c8025041a0114010800b016601bc13685ff11f2421c04285ff058a43ec20d83c280df087413b92d7033a47042b4855d28fa1d8c26886fa8043011401280b32a3208341a18021270604fc080806f04da17fc20d90cf019e1a949fe85c903c501be29d80d90966248c0b7821d287a50e4127924d2a2e516446d87f706b2066a010c02501665464106806f04da17fc010841b0eb500860f1802119fa05da037c02502de087403780870bfa01a400f406f804a08740b7853b008a036425980b32a3208341a1943d00de13d40a182b10332236ca1c819b08360bfc1ac80cf032e158a0cdd0870166134420d83c306fa1bec3ae82c30b4615b4308869c82433adc0908eb0833306640cd8015002e53f42b48567050a07dc188835901990ac62f885e725ae066ca7e88db02ba0e3c9f2869b0d22471c18091e880df052493281a100e64f0c37c82bd25ae15a42ae947d07a2270c3fb84570df5011603787c52a32009410682b1010a09b4162804501990ac6a8c8025041a0d0c4c3821d04ef09dc8ea85fd003d09dea1e8eb506c501be13b813f01be14dca8c8025041a0d0c158892302de0874a1e924d08ea5124a8b806f033a236c452427781be5464012820d068609dc158c26d099625a213bc5370292046415c8025135605bc043943d043b2a3426d8a94841b303426d8c1a82fb2b3490d8ac282b31a5c7c5415182d2529a03ec7670cf90096012807d293503c6070883313450386060841280fb01f4017409fa40202d432f87f30c6e1714194853906a20d6c3a4820c80fb480429c825302b21dbc05a817d0bc24bdc30794ad21461dbc1948351016a4bdc308831104ee05642f094ad08ee1924a13824504e2068c283848d0432151442d87f11122175429280c10b62087c10e8413082a01f403f809f02a21394158887910421e9407880e0891b252c0fc880a82fb05f413dc0b50cbe0ca43b7827900360cfc2218095236e07dc3a491190b7e09ea0bec32902fa509a0c8c41b091905f61948159240202d432f84d90b8a14e4129824503221d24a66826d041a05f226cc5c506a2194a106c76f21461c943f983d109b21bc4a0080aa82fb21f405a853b0a0e083440585d52542138c291827702fa03622eacb6316ca4e045ad44e383de4a8419192a30146138c3e985d50fda0ce41008a9b02be007a106c5250182264c1068f428bc31784308833e8d632e1c5c4938116d905f629c83510ede0c440be80950c22428c88c81f704f70034a574159805e093429c953f016a0d44a03819126361bfc92483290ede196497b82710c22183c188827b0d621ba49d1816729fa443c0ac46b1816a192429d80d90a0e148c25986b102224a8438b8b348d63148c259842110b6211498f86a925422d6a354c0c10ef919661a89407016a093429c953f05c61c648668329043616d432f8749299a1b9c4c5874c8cab196c4d7462b8e0a24a22f6c3950ec516c6060895f134516263288cc6843f030494b417d89f605f20aac7cf205e05546b3932b17210556283832708d21de45b986231ac1054e81787cf064e4c5ca2f8779013a03bc30b88aa804b546401280b302a607e426d887b02aa546c5a4415589b607e40aa84bd171d0556283901910b61fc426d81f902aa03040fc8525171620145b9865111aa0bcc178821e82ab136c9d9861717162014328896e82a702cc292850703f2136c80c885d0f9e40bc0a9850717222d241938469262e517c3bc877706860ca45b9809d01de185c360821b1155054e283901910ba40bc3e784db018207e429285071722201419384691076517c3bc8777119a2dca012c0b32a320094397852702a618e4a8d887b276651cc9508b3a82a71cbc1eb853b02a612cc06c865903de0c8c19e85270ed619e428392a30146092c2ea87cd0fa61f3c48c8155205a1fb442e879111d608042d886b10caa16243d188750c5652643a085ec8cb32d9425c83fd16b5054e19e86790a0e48eca8a86550cb2149c283854110ba40bc3e792a10d1a0c9c3bb86a90a4e141c2a0885d205e48ec3b58327096e1ddc0a9883c8e5f331c3aa84b30e5d1d56a8d8d490a7603645b394990d820ff469593811a8e17f426587648e5f148c9508b66804b141c3aa872f0f0612e43c380248f070cf4283923b0f2a1e0a397c5070eaa14ec3978795097212cc06c879b004b0094692479b8a0e00941fe8d408f2b149c950472f8a0e1d5429d8795097212cc06c872f07fa2d923cac33d0a0e48ec3c1c64f16c11d566a182550eaa352428f8b6703de4a8c48c87cf0c2e2174a92897b0a891d569a48b668e5f00945b6472d8a4612cc950471d841e148ca5e92a08e2f11a4595470d962e2c84591870b8a4e11a22dfc5bf24010b6e28f86ef276610bc1fb90808257)) (q (ReplayFast.packedGroup 6 0x5742bb8034805b0d344338119057201f40ba926d240219a41ca87f3212215ec1be83d703fa3fac7d68fdf10f2208483a91eb1dc63e4401691d31da105d60fe8f450a8a08340ba900507423fac0bb91b1081640220bac1cb03823b448e98f9080fb0ae425484972402151442e87cf0a0e07e417782dd00fa22e464840d195b22b5417d8a7280c31a340be86ac8053526c19482870042147c01480610f0a49bc10d86ed0db618cc0ae813f01a2263c1c983c712ee248a068d49b0052018414380210a3e0ca43c2813f0dda49bc31986db02ba086c29b839301a20ec41de91ab094e13dc1ff85712519034629b82870042018406280c702ea12a43b6842d050e008410d851f06521e14481876d069a0d6c115822506220a7c068820d8ece08320bac76d121e0b6a07ec0fd004d018628f89030eda0ca43c3878524de1bb431989c50b4e0a1c010821b069a219c08c8329072601849bf91b128ce090c18588f302ea52ba030c2870042086c1a688670232123c24b83f107da01841de81b080c30f0ca3491d31f1e400c7fb8f5f0e8e15f2014c2870042526c3b6842d0a3e240c194853707ae0d34030821f081a1e1493786ed0db618cc1f483f307ea057427e81db0b4e0e4c2118565005207f474185451fbe3d147f5817700ba10241c88525238a20842808374843f0a1c010834d00c2219ca4d876d0a3e0ca424783e9217d01861438021081a526c3b6842d0a3e240c29b83d7043e07f4937863307e60fd409f89c51fbe3c9c7bd82550b4e0e4c01990051fd6018497f4255931e0e8421a849e843f0a1c010840d0eda10b44818329069a12a41db83b90a8a21743e7821b041a08761ad822b06c5086e194904a82ef21743e7885b205a258c0bb8501265611ca106c50703f307e407b899115ad07e609c832314f629ac4a98a7e83ef0dec0ed90d308020f3c451949d0c7e45bc2ae859101fe03f43a686f9286d05d61bf817483b707c488441a7885e40e20cec5610aba1cea0cbc6370d4d05de695932b16cd054ea5482a1283904468f4815c82130d8c00f93a71465041e35186a50bce0e3a072c38f0a8d036684288e8813f1774a2d408baa3600ba037c32d27f1008601080e5293601bc010809f0166022c43d83290a76041c25984b901b2042438a8bd926922c02084c71517b9041e2a2885d0f9e4a8c58583ab10b6217481687cf25462c345838af9298a2bfa04fc02f293601bc010853b0116093429c825301b212cc2a2885d0f9e148ca9f871921821b3426e867108d24c5c9a683cf0ffe2c02045c09f0166027c0458107097a12cc5f2410781160ca42a2885b10ba40b43e786bb020e141c9518b0d02122c0c13c9233245e0bc458585490271041e42d885d205a1f3c9518b0d16022c0c4e68f8a811704443c381530116149c40d408b8a0e4a842a08b0d02122c0442d810711aa40b437f808a813f00bc29c8253022214ec06c84b30a46027c282842109564a8442e88d1160104460a98111013d054e25e86ce8223151442e87cf254622e41fe8b00813f2fdc0fb8b0a80df01bc010949b01ca00bc32c8329025614e4860866324020d4404f888d0a72430432f827b0ab5027e04f86cd0d9e4e04580929d179101be0109519293601bc01080e58dc62bda037c0b30a76546c07280d90a4601bc25992a1161501be29d951b01ca036403785050842217481787cf0966148ca2f880f01de1b0444092a102110396a8d806f01ca2fec5fb87f9161503961fe80e482132c34584895315f103960728525253a11a4580406f8a76546c03780d906860ca410d86cd0a0a0ca4210885d205e12ac1d5880f0d82054c5ef81b7174101bea8d86cd06860ca410d844f13561c540728111095225c42fe841b021201bc3b286e50ee61a743088311053e007c94e8a6682231494282854110ba1f3c94e933516010396397870b1791038625e8b1e809b141c99140458a46315c0268b1c804b02940518b12804300bc01280e5004214e429d949b04a601140bb811101b2148c25981a7033211a448e92a1064e2c5c42d9089162a146c44886170ca2087c070809d06f6527a088c19d163e2c849c080f187fa2c5a022c021005e14e401280e52936094c29d90c10cbe192490086ff01e2036408885230966200c0cb86370182076c022826d032103c6860864904a61dbc283819d163e2c8458a84bd2702149458b80f10796428a0ced29d186a30dc9c083fd033903960129519004207e429c853b01ca083423b852309660874924953f016a1bfc3248110843b4a84588420d841a240c45e8c10841b03641268b11182a4d2460c41f9804a008429c83510ede14ec45e85b5016a4d5c2ae855f0c9244840a686ff022314ec072825301b2148c25981990a0a108442d92a1162a2c3c08886a883ef209495141a798ae1e5c58e4021804200940d381eb96464a7461c41a78a4e136c0cb4199a5422c820cbcb150f2e30d2010d519004a083401093f5065606740598d7b217e004428f86330f0a1b042f5806f0972151442e87cf265603dc3d78b1882ef09541258b1c804300940108603034602cca8c820d06861cf429d8199284e0bfc0cb81eb02ee02143b181a7220e3fcc96e84b301b1065e0bb87651e3a065a0ccc0250042180c29d819903ee074c0bb8763034250e425c84b3033a036439190851175) (q (ReplayFast.packedGroup 6 0x8b42a0911906c6216c08586990099000614380210a760164009853b050e00841a6802d04f20534194835b228e13bc03e82a90002045a02ed0111fda12047be404984b629e2016c287004205f4016403592d60482016c01310f60a1c010834d0a760534194835b005a012405b8147027e08ac112803500ba262ca1e829d00e61d7c1db892080e71d5ca98405d80260a1c010834d0dce1d4c3ac805d0946083c259817480bb0ca40c183a906220a7ca1e4049805a14ec0a68329002621ec1438021069a01240a4886709d2083c259854510ba017403980c70616090c2f5819f00160f848eb82ac818f534c9d440738b7a1e648d1866d0ebe0edc1d8854680bb1b0402e4049805a14ec0a6832900260a1c010834d018e012403e830b048617ac039819e8093050c1438021069a262c016853b029a0ca41ad801310f61e641438021045a082482e80d110de50041bf8477099610041d080490195034686b8894809312e4a98804d009250f2065ced11f5a3fac0d987e6818f00b414380210a760534194801310f61d6406380cb041e12cc0c440cb869a046406582430bd6067a065c7590ea61b5c373830b03e60c1ca579045293a17048b2816b0809031e00987590dae1b9c1438021069a0ca443d85bd0f3206143d382a12a62450c1dd83b5080101360688ac2805b0a1c010834d0a760534194835b002621ec01680b7018e08ac01a801f0fbe0872016c28700420d3429d814d0652004c43d804d0292219c27484f30a42032c3ae91a3033a4ea4016827d11f5032e009887b041e141c1438021069a1b0437386d7019600b407f873b01f903fe360820f0a0e173407ec7630952150402e885c805b0a1c010853b04860c2c084802d06d61422065c20f20c6500c3b193a100c30274030404d8a7605341948013050e00841a6804d0eca1d7424b909110de52bc185827d2806090a026c53b029a0ca4009804d21221d8c265886f01d252ba026c01310f61cf414380cb22be019c40a91d306fe132c00f87630936066c25c804d014629ca065c0130dce1b040a1853b10f60a1c01083630196435c40c80fd06d620e4a94871d14f903f61a6856503b6132c3b1849b09320fbc1e240cb90de0dfc26583c509361d8a062d2f5055901f6a1594ae80bb148c0aa81b70a0e108442e883f0f9e4a8c02e40618a0e03f4210404d8972141c02685432032149c695404d90ba1f3ca85931716e100d601a80d1253a22e453e40359592013453840138a760a1c010801302a609ac0a64029883623641c781910639004e01780610a76032c0a68153050e008401a8225018e03140148477069a0ca42598e8500fa004c7bd80ff11bd032e29d814d050e00841a68153006a0894194938904ce01843c3822f016a08ac014813f232e1f942dc80ff02da248423b8735076e0e7c06585d10c2e0442030c035005211dc0a3853b09aa51b47428153050e008411280b7069a053419482670622018428f90bf11161ada01ac02f02a600a423b828700420d3429d8035016a4804113866b111a0ca40a64035850e008429d803500b3086c0a6403582a600a41438021069a14ec01a814909e613d402c814d022f09e419482230fc9016602c87870966045c04e80fd0a89045e9d18617019712cc2a2885d205e4bc4259854510be220c42e87cf10b640b430392170c3e2a943448ca280b311dc39a853b09aa51b40bb8f7b1e8a40348438ff300b23eb41cb83a11fbe17948024035834e032c08b827902a600a41438021069a14ec0a68329089212cc479803524c6455414e833f05521194742403584f21e1c0ed86f901fe470c000822306c600d2065c02908ee20549bc886f015612cc06589491e89032e01484770a76053419482870042069ca79811d00e635f44379379015620543c3834d095207dc1db854506c6216c42e8507005a40b43e7830b04864a5432480ca834f00a423b853b09aa51b40d3811704f23d1429d814d065223cca578ed1208a25120d3c02908ee51b429d84d503134de44378f45102a3b44055894480f30624041807882fb086ca4d417788ee14ec26a946d02eb3dec7f584812019054ea4d8329050e50c401040fd90ba1f3c42d902d0a0e4a5498b8b35242e2e42065ca7b10b229fa03ec32900260cfc437405da8e22caa01ac509005b1f3c951922f14f900a6a4d8029050e124c01040298a7600a406f820f01620a6c3c383650a7900a6a4d8329050e008429d8029041e240c28f87870f0a49bc10d836509aa1bb436d8907125600b405b813f04563dec3f28fad126a1cd40d984d6805b083c319815d0b4e14ec3c384d506ca3d1435b83d707e60fd47ef8f270066032c76883bb074640147f592ff00ba44ea014d49b050e0084014807d29360ca41438021006a0ae41438021069a219ca4d802d0052086c07e9201092e07f47f940fd83fa141c03085451cea3fcc42e8177092a125c3e785251fd2400c02e840b081216dc7ff91c50722417c82e91b10d5e208c3798ff710a2400439f8683113e1c42016c02929360a1c010802d00fb02dc06280c700fa086c030c1fd00c2151442f87c1037a25d4358407d898652a40d380fc80c307f42a2885d205e1f3c03080d125464cd453e402d8052526c19482870042086c0168035885e0d344338115023214dc2618153283a069c44491470dba) (ReplayFast.packedGroup 6 0x466e42fb800232c2171c00119b50b6e0008b1a85a3000461142c5800230f2161c00118250af60008c4e8563000462842a98002314a150c00118a90a7e0008b2e853b00045c1429b80022d7a148c00116a10a160008b4084f700045bf427780022daa138c0011701099e0008a8e84af00045424255800229da129c001155d09360008aea848f0004569424380022af2117c00115d108b60008d3a844f00046434225800232fa111c001158d087e0008bc2843b00045e6421b80022ed210cc00117d908360008d0c8407000461841fd800234e20fcc00119bd07de0008d1283e700046c241eb8002360a0e5c00117e1071e0008b84838b0c8c46041bf814a32da0ddc4cd08e106ce03a8067078505461e383c3099a47c202bc6f104f205a40a882ad0626015a0ccc307047d045e3b8877302b903fe2cb92e8811700040458ba481fb30cc1af8c3e81f32e245c892a516c903c60008d111a7636144368bee81c3038430e8ce0811b000404640e184ca096c5c340dfa76e20bc3dd40b3814e1894101402b800200aa045c0010116327a056c00118f249cc597408b990e072463c405184962ce2022c6230c422ce2017c0011a79008600080508023195407c4001800202b4293929b0042526c1a9802f000602b4293846901be02cc00880f0805f02b4293802108d2037c0598327008a0044259891d254212dc42e8b170c2e1f3c98b809d27710086056852729360d4c02280110042037c059808b03322c8425c84b3097a4a74107802f18b902b600880df03d5011600880ad0a4e011494d8b1c808b02b402288e70a4e141408b80112692150c4718b1310ba185c3e7902f28be4c5c395880e815b011400880df18b64d245914045802202b4293804525362c82022c0ad0a4e526c08b801127ea011494d80e0808b045c056949b27ea0114293850700220084950854103662c7c42d8953205a2c3c177811b037501162938507002211dc022929b2a222c7c38180fd162902b628381170022037c07f80df18c202cc25984bd189a02b462f4117822e149c00881bf09724a6c58b41bf8a0e045c293854110ba1f3c42d902d00224a840f98b17162a0d747c541b3a5422c6208bc0df0022141c62184b901ff24bc591401183660042017cd29198a09ac0df4011802223d4017811723fa12cc07f411781be071a008d49b022e0084195904b11ea4fd400884b905aa0b9454e4011895200bc00885690ace1c8447f8762822f23d428381170a4e238208bc0df109e0c7c259802f022e14944bd41178a0e0714a5480ef022d071606f929b16f906ee58788bf14d1028616a8c648043008405081b38a4e141c47040f9976e19345d740a18042037c05980a10eea03e40dd80ff841e0ff406f80fe8143526c0e280210a0e4b1c3e780a110ba06ca0e3cb91253a35220e2c02101be141c45890190a6a15120d9c0df03664fd480c8d488367037c80c8d4682430bb462b411984ca096c5b640dfa936071c29c8001038a048406f81f7049a433405a820f0a0e1a042918543039607cc9a488b910ba00bc4718b170f9e185c08c81b283ef00040e280df005e141c0e581f326922c7c58a951d064e22e425e852510ba422458b95290f9e185c36093170d2604e20f9c00118664a7458e41cb80022c8494e8c36838b14e40e28253005d07160e2824d0376083a0e2c02f01be06ec10781cb038906ce1c29317013a06ca090c121038f240c0174121805e037c01081c70242083c12681cb81f24b1c67887d7114e072c42a88f507fa08620e5c3fd1ab9071e0108121041e09340e2c507258e1f3c42e90192a3a351206fc08b01be4c94126820f024306ec01040df8002022c99280210a0e06ec10780df258e1f3c3eb885d114e071480c8d4507fa04820e2c2e7004107060528b38837f00a436a941c837b091c3e941b984da4fb20dbd3c5223906ce9d184d12a5d04de992935710fa16d42f88539219a02d432f92010b8a09b4237837103d204dc1dc87630eca16842d541a785aa31ba0cbc5f5032d067e0ba85b283370e049ba41378d461a9c32f8136832703d44a7417d82fa33a43848c7083230b8c90041898caa16220c2d27b0cd20c0a0c1c78b0c5505f623b870482ef1434a3841758c6e06420b6d46d04ad05ae295925282ab158414841538a16140a0a3c0211731050e3118d1e824330d49238d26823b3fd47eb83db1e35046631680b4822f4a6409c41098c9e0c2207fcb73253a34aa07ec64d0f7103a64da8b5881a309e499940cb933a06fc0dc8f92818f4b6434e407d838e3efc0e28ecc80e70294434406186463554a8540598a8e19b2026c3eb07e21a72016c62124a9004e268941a80030004143802d00410006017853b029a004c00082870042013429c90cd016a1a0426888c2809b0a1c0108013000201cc38a86e902a6099c19494f300b2013403e827d00c2031c2af819d11fe4e72063c0c7274618fc2b3873b09a21d7a030c061041d031e18585b9069a13cc1e7856b02ba03a42f5824323461d7203ed3a9018e06749ce40738dd2134442b405986520d3413c819311020aa4a15882a809b1e1c000c02f050e0084000802d8926526a000c287004214ec02c8001002621ec00988bd041e148c900828700420d3485c80b50d0217dc37386ff0a7214ec283814d06520d6c259898b045e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d603a919e88e713f404b8148883b122c26f8488870f41e40824357814a22a2194d24f26110c2e00c82ce860f0c2c807830720290c2e185873f0e964032185d0110e824012183c74520150b2e25780f729163e2a140c4eb09e109ae05280a3169904463ba811106b2107c3ba811106b214648d487750222134c1ac41118bfa09ac08886350c5e15b4269876284d7044431c8627029a4fd4249418d86520a5c1234111870e0634a8d81110d3a10740a6418d831a146424a418da4de05341c3818d083e1a720c6c281031a0e1c2f8869b0bce17fc0ae826b04de05341838519234218543ac84f30aa909ae2f885e7050205740c6838724de54ac135835709da1d643a989c306161852140c6d3050213ac3c0418da18606340a641118bce17c41c380bd27f21b4c1808110831b0e1c34f8519234241dc3ac875305fe0bf418082cb031a270a129c25305d20b94161425384a60b841334387870e11cc24784958eea0d6431387e909270b1408280b1087e3baa239c775070e0d643478472891f546c0a642c581ea0b1223ac4ad26e90e1e23a8386891b0f6c7a844758eea11d420f835888eb107c34a8473a1860532238d52b234205321fdc3fb244511be17b806088d3021c03583be88cf0b7c015837119e20d62232d4cb20b61ff222bc071233d0c562948314805b143c016920b11c90b5e22b824b053e0b6c16b827088af0dd410c82d7028d0d661ac833588ae0cd415e445785c200ac16c8370889b488c11242e3870a0b8c0f5444981320c4221fc0a501460a421acc43f08920d620dbc1b70621112601582d5055110fe01580212a360cac21f836b06e20a7ca0587d30f82089c4df834b284d10fe21f82d505b510fe010951b05aa0b4499d87d30f8210fc9a08266887f0cac469427f8df209fc01344358616507a1adc20906960d1c21a82ff06b510d609f9332885b0f341ef423983e24aec04d823920ba417c22644299b124884650442185b62184168441388260b94173822e8827099c17782b0881b093412a854d0485102630492d90ced070605181c082473dbc7e581231e9d10165aa93491a350ffe2d485ad0b5e3e8a1fed01b05be01ca1fac0a504210fae16c82e106e10d96161833585aa0d920e5c1cb04360cf40fc41cb866e0cd40e542c581ee0b121a2c24b06890eae3b5876903e50c6e0528cac85bb0c64408895683130ba41778ce0802306240088ce4847f08fc49e428f85d20bbc16e8c6c80bf017c17482dd18c508fe17682e905b22a8a0c4c01103122eea106c23f1966052c106427ba4a2132428c842f106908fe13d8d19066e08fc68b851312222d4a11fc2ed1a2a08fc106427b85da345410688a105b231ea11fd251080907d628c88ec83b70b6c17082848307060c0be8cd882d71c0c0b5884920a5059e26983ea81f3059c015925106321e2c07c416780ae0d4c0b382cf04ca0c6c93b90290e1e2ca20b3c057066e059c91a8353059e5084295924b0f261bfc3248aff069209e41658353136e09d413294df10120eac180818d827e08fa0b3c31b066e22d43db826506a9015e5bb83f507fa09ec1ff8b43081222845c5925117120c6c19b852b05d229e402b8b6d28fe1f343e7902d1012492c1aa86ff136e0a8a02bc279031a09ec9288b890a260ffc5a188a117160cdc37486fd02ce009c02b81db24961e4c37f8649136e07d4151891483b709ec1ff8b4311422e2c18d8337115a22d43e787b7262a4c5c1aa8b53013a0a8c43581da80af1ba414786ff0ada492c459805688130ffc5a1840585c203f21ffc14b04f50ff613d83fd02962d0a1fec2d916610fd6269827a86970d2c135802087e70c8c92f820486970d2c12b802b05ca051a1f8c0db203a04d21f4ccf10056051a1a5c26d029600820a1cfa51eda12047d94059a12a0162074c0e9069618940a1434b8d863462017c1f7038e00bc9ea81f2868b093c12a42e383fa072410c428f8ec246fc2fc842884a31f3c128831901464d3414782a882ab055417682e7057b00ac161415585c60b8401582b0824316542cd86a6821b1db41968d23069214cc1a592510a3209e42b785670c1a184c39887892766119c16540fd857a0fa415e812102aa309405293f70a221f4c3eb882d021a30fc08280f701fa311c26988bd1866316c29683cd0ed64c741ef843f01623b9a086c155184a4fdc3e9882d0a220294090810d18b21fa430b9255186503f615e8155184a4fdc3e68511024210f407b84af020a134c6f380fc82ab048415e810d18b2146458e80a307e2311c1f98c3f28fe1f4c3e887ed108205dc36087810c2e4a245cd81550e26316a0aac2bd07e630fca3f87d30fda043462c8b1d014614641f88c470fa221040bb86c10f02185c9448b9b0c661e1417f87cd108a04846bd8345180e0ba454881550ae50fce15e810d18b2048429984cf07d50fc615e810d18b2048429984c907d710640ad410d857a052c60a810d07d60af44508c5b0296305419b851312222c721f5c2bd02420fa60a58c14821b0b64603400180020432036c00100d90f8600094148773000458243a180022fba1cfc0011b010e160008d0e8703000425f437580022e921b8c00118090dae0008c7886cb0004634435d8002326a1acc00119390d0e0008c9e867f0004647432980022f5a18ec0011ab10c260008d6a8607) (ReplayFast.packedGroup 6 0x70c045841b083e053412280d5045a02c421f80b901ea02d477582e704c20b8c11dc2b103ed035612280b901ea0c7c21f8257026a1f4c3e091c706020cac90c840d016e0352116c1870475070e20d841f0172119c1ac8513087e070c116828f10621f5c98b428f879a022c122841f07c64edc30b897904e1070e16a836a8117107c045866704ae022c15a824511960ad420f808b026e199c324841b048a067c12581c3238e4344189820f05360c54148422d85aa089a0e1c41f056a022c3338137033e092c14f841f01530b5405c408b856a1a44324841b083e022c33286610152044405c81c3052e0b9420641c3883e106c05c869106b202c421f80f527b23bac36094b904c102a62448245088602e4058843f1e5202a4678828f070a4f5413840a9887e02c41228443017203d418f81351dd61f34130902d03ee161c150822d073e14b439f878c8117106c20f808b028e0b8a045c2b50c92106c20f80b901520b5404540a9868a0d5c1e68111005e070c1d0824501720c8428987750bb20d141ab820f079a14a407a945f0cde1f4c060882d01520ee21abc21f04960a421a2c21d04960a6a185c25904464edc12142b5883e0532129c29704a509860158104809309141f0814d056a098412c804906162d1c08882ef16890c2e18586172702139c5a2430b8a160c9c9c09335168a1f5c45383450ef50ad625b814d07c20124536932b0fa620b415a8ab50a3204441b6832d00de41dc553861706ae2aa215ac3e1096e29b499587d11082053402482b527022acc1858a89089e0b3c1a2817686170f8499587d1108201240a6920f02a60c2c1c644b7829a0f8412d80490a1a51fc3eb88a705da29ec0888a7d068a504a1f0c14d0a660f8412c8261009215d459e44a7a62a48341ab43e187c211a6015825287c314cc1f0857500910f86555825b14e50ad615a814d083e012215ac3e1286a0124122823f051304444ae84d3056a17f422588d909ce19848c190cb135a1d0c1444429869a14cc9e943458d82112a12bc34504ae09641dc42d780560b5a150c1eb05421b1c0f941cd839a07d21f9c2490cbe0a2a0cfc19f043106f621481bd0e063292024c04904c2098c12c8b428093012412f826514d901260248ab084db01ac8b1424785021c1a0dec709085105c620f84a682c311a41e4406d8296014e0de80b9050e0d2c117826d048a058412a80f50a2607bc051934d07e61f5c30b88a702e2014c923824680a709141368255014602e40de8513069607bc1f98617045e014c173806c82e340fc9dc810482c305c405c828704da058424f44ad88e603220b8c0b9050e08bc13684ad02e23e3a256c41b045d06f6117951b04da0a74126834b014606f2117c26d048a12b40a5834b005608bc259826d00560444209422f81720294287822f04aa03d40f7862907e512ce12682e5055112b613684ad0296090a256c4ad02960a4421f81bd864602e407a8161037a0712256c14b0695117e22f82ab01ce4eaa255c4d3123d129e26386a085f340b43f882f90ff502a6054862907c511f623e8eee84ff0d2413f410d821a00aa059c25f01650cee28e833a81ff170c07f40eb893203aa0fac1f500550a6614c802a89474944015448d822e1b7a243cf59091a3b9220ac017090d078616781e1041d104620a84e1082112169248358878b2cf46658cbb02f232b20abd07702ae1e020fdc62524e1040624284fc81c7038c08084d30bd9040626981fb0ec9038e071803d25ea116408041fb878a0f1c20c91b8815b02b41ba40778b9e01dc0fd43e984b6535a1c6c38d14de096c553438d84b2098459c437181ee333219dc6d926bd0ce624b8cd485a303dc668418983120b4216dc0fd05ce0b8467042d195620bb4577423b868e08ec11e813f08690ac636085ff297107de0fb822f85ca02e20fbc0b9063e03d421f81350f9a22440a3822f03ee0a4412a9357052e071c1dc8ae7053507de05c80f5028e08bc088831f087e04d43eb88a70f9a40b4158945524b2185c12181b90bfe19242eb84d10b1e083c3b1829703ee14ac37f853f043d0ac6088824d0bfe163c14b80f0845f09c41c2822f071a0e7c195801a84cf051c1174203817203d421f80b1005650220cfc3e90741051e17380b9817200ac010819f06e20cec19c82a1264a051a0cfc02b05b60ac415485130146099c251830100560b6c10182b105524d343e9882d276e0b4401080b9029a09b40cf84a7028d067e015833d05424804318819e894f0d6c75f44a380560b6c15882a90a260084051814d0036099a158c02100560b6c051814d0eea0caca8d835905a2006c28882678562099a05cc02b029a02e4154832b00420d6400d82672a360b44052851105b60ac6a599294849f14b4060824f0cb624c205cc02b05b600ac25182a10562051c9a6824b03de1f343f880b90405128e0a6802b0562051c29c90c10c92080c06082db04964972158c02b00420ac499282a0856300ac16d934d0fa61f0405182b1255a099a158c02b05b600849a687d7114e1f34816814d0a260c9c3bc8617040614b43c987910c921bfc46284670bb60ac224fc25505ca0b6a24dc1210711125e25a84af1999125640a89230291124e46c908a891f4de443780aa891716bc7ea428f83fa33c4101423f851e08fa244c02b06bb119c1ae82d50561)) (q (ReplayFast.packedGroup 6 0x50ac22f41db83b606e40b142e5825a164a171c37d03e50b5e21780e6859b100c1e7866c858b067c26242c3825a0e1a15ec1e3047d0ade09382b5830a058a158c0ab0162024c12942a981462d0a153cf270ea23ca20f3c1690bf6079a150c3190f1d0a7e6938b63059a330a14ec127209d09c62cc907e811f10bc1384001811e000209ec13d00010a661538000852f41ec000426784ce0002145c9c900010a262558000850310a40004247848e000213dc3f30001037e06f800082e305c400042778e0e0002138d19b00010966375800084af0a24000407780ee000200cc0190001038e071800084ab41f40004253a3320002128c91f000107860f08000849b0a04000424b856e0002124c27b0001059e0b3800082b7056c00041bb837600020a8c151000107560ea800082f705ec000423b88960002116c4470001089e37a8000843f15d4000421d92c2000210dc367000108661878000841315fc0004203a06a0002002c005000107f6996800083f349d400041f7a20a00020f9d11b000107ae841800083b714bc00041cb898200020e1c4cd000106e62638000833f1454000418f89a600020c6c5310001061629980008297052c000416d883200020b1c555000105562a8800082a7153c00041378a960002096c5190001049e28b8000823f000414586090491041e3d4800080b3000428b85bd00b102e6a1c813122e902b608f80ad28ae3ada056c12d024e3d2a035c06b233d02a60568000812f154c00040538072058a009c6e9002500ae1a781848043166c1e440038e464c2a000c0970002000c01080b90152144c90f87d300561f5c453882d00a6055430b8465277a1b0416a833f044e00a421880128057000424440038056000c000835c815300041ac4003820e02a40014107800202a40108359012e041c029829f03de086428980a329c60182083c0970042095c00080b906b20b5c2898769026e02a40a9829f020e000a0aac02f0f59054e00080a90685025e0008334811f025c0479082829b48e498b410f884a12bc087413d886e1c1a056c5530785023603d85d30791022e1a88298803702940518b4a80070dd4000c0010a72000c00d802100da43040e181750115006e00093250041000e000853924920552000c003011a0084036800106b6061c056801a8003000c010808b00060084000951b033e02e417381eb03fa4a9c138408d80560004209400382aa0006000895500064fd4046830903e614ac1d585ef069200ac154831f027a087c25980210bfe05b414e833d03de071412582190f9a053417c8649037104f610e8002811b000c046813d0056008414b849e827b0004104834b0bde4d3401087d30fae0a5c41688a7027a00a4185408d8006023401080010bde01b4015934d0fae229c09e825702a608ea09ec06d064e144c10c85fd005e0f92083c0a30279023600080030bde0234010806d005609540178107093d02360468021048a00042f7802b04ae054e0178106811b0004010823b04ad000e0108003052e11a2001c003004204440e5802b011a447c1aa88090f9e076c128934d074105361c7818f02dd041e2ff81070d4e18dc33f816e80070af40108111060607e4a6887cd205a000c226821a80070a1c12940018042000c01582c5020a053403693d91e9e1dd400080b90d9609dc12582590319000e001829d02a60532001c14d0006054ea8d820280070534029802b0552000c2ec82e7073d000e18e850d014600ac154800303e60eac0a982e5049a05b409ec33d03de092c09e416d82220a5c1d04153800213540a9407180e20f0a0a9c16d03ed000e29c81532492000c0aa42258786079c3a691f082a700ac116800382a600ac0014153a64a546c0454003820a0b1405c80030002191c0178f5c80070d4c29c8485249222f411280030fa221040a982d5067d08be22e91ec820308bc080429b8ede14e427e405187d2014214ac3db03fe0a464dc8b38851f1a9422b83c2850b1434656426789a60f020cdc55d0bee066a130c6c103e9090e8f8839b03cd08be22484fc837b06f44934225a8be087e07a80b8843b01b4010421980da028c0588f0883ef191c16281051ec1071e326896c836f1acc3254147865e06da078c279136e061c20b942b010a45b481940df89a64cb206ac3a7074a5102056c2fd22c1029e7b7847b1f75022e045802b016210fc05c822f01ea0c7c09a8ee10fa604143e080a7028e07dc056811105620352056c219070a07f44df8270814f10fc05c831f01ea04d43e9882d06b20b54113408b887e02e407a831f026a1f343e98891105a051c12b808b043e08741dc93b7015a0862045c24b05220a6c1388ae7026e071a017c41f0836022c01782b500da037c01580b1087e029c13340df856a044420d841f00da00bc04580d5805602c421f80b9014e090c06a920d2815029e05c80811d4252dca6480f51dc100be130841f02aa107c0158111083e106c130808b005e0a1417d822505860c0c06f80a7079a0a54947402f8836107c01780ad82220d6414e829726ae03c2017c111083e106c04580ad005e537c404902f05c21082056d32526ae0b640564227844e0dac9db829e84ab02c412a4261883e106c04580b100da095621f8f08845b0fac1b242238b0200cc8bf41c38cbe200a06ac2550486088c9db824c8117) (ReplayFast.packedGroup 6 0x63c118823501aa13ec156859922f608fa06ac1a3031e0db202cc16d076a035402c8147047a12c42e183470331051e4e3813b84aa13cc03b40d58b22263403bc3bd04a101662bc868100b1001e003839901bd001e03b8007027603540f584f304a104ee0b6812703b6421a03bc1a304da051c003813b000e094403b943c828f05b409383a907360e940a340e5824e05740728604828f076c499413b8372421ca204135830a13f2003c1a3000e05b409385c10736165c0ae83cf0a8e4bf412a4007800e0e9c0dc908706c5001e0d1800702da068c1e4837d06fe47ec93593e504a104ae2cd8836823b06e41234119a6ae0b6463f40b3829600bc1e28319005e046413580b102564c5409a811d183e0a4c059412b8fa61f0406d809702623c9a08ed315262e340425182ed19fd02ce135802f023a0c7c059940b042204d2059c02f0fa61fb41708ccb195a02cc59e411d81fa303c60f825d162d043e16f8180820f11c414b81b68207098c079c0a52472518a053c0a71f95008e0518b8e803700bc011801b0641008e011814b01e601bc17689ca81e7052c079802f020e040c01140f38296008c167811d021e32ec07980fb181a2cec0fa932b0d82120a08ec2ed0045043e0e1802f004606140a5821f02b6040e17680f280470064011814b1985008e011800d1a8d008e0818d4516c600bc12d80a305c230d414b806f0c2e33d405880231e0e0ba45e782691595040e19b851312222d8a079ccbb27023312073c00d0ced037e0c2825081bb0aac46b40d383f209d204cccc7169233940bc8cb88113043c0be400fa5b24b9c398400d801a02d4345938d06a24804007814b031a087c3b7802f01120e540759377013205d431a859b065e034c1df4099831a087c900808901d60e5499281a1001e003405a868b0cbe4e341a8876f005e09ec3f9886f01320f0c0b784948113003405a868b0cc6197c9c683512402003c0a5818d043e4c943b7802f02921f14044815d0fe61ae404c871b051e054c9b984ac811302d4345938d06a24804992818d0ede18d42cd832f012a0c440a382bf21a205bc8c3828e801f00340c6821f003200bc00781b9016a48049c6812b03221a2c13880dd04f605d42cd859d07860ab405a865f007a4bd4073801d011103760c6800d003204ac90080b50d16198c00781b903224e34992876f005e4e1439b80dd0d72049c27e83f7053a19ec1e19373019224ea06ec18d04f64b9c96c87390e6e4daa04cc3f7071100d66668d6316de33fc2318bda801f08740178209001a4b640c6821f0032058c126814b264a02d49c6868b0e72031c2ce90d101b20af2006c00d031a17cc13d86010032052c11f400d801e06e40c6821f264a1dbc9008351001a05240a993830f8a040c93384730192019401a4089831a1dbc1ea82fa801b04fc006405ba03600c617681c0801b00bc353806d264a09bc0068083027500360c6821f240203ac007835102a60a6c01786a700da4c9413781a30342042c37f869d0372064406f81e10952198c32f876f003219e40b483d5001a02249bc809921ae0acc13d94a1058215ec112831100f60ecc3ef8f8f0626016c0188f331e620a5476a403180623cfc88985bb0fc619d43ed887102ca177c1498f2c80b700c40ce805b01ba444c3f187db090e437408e40dd80623e7c165805322fe41a476f81ff1e99016e0a7841d10961ec43e58133052605943ec87dd2136016c7ce8fa1052a3c0202dc67500b605fc004917d0426085c07980dd0b5e45fc72487c6833b05ec0b287d90fba19d484d91eb1f3e016c889848b22f905ee17382e1196905a600780df03e60ecc09dc0df005e06c206fc00f037200bc353806d0d3a063410f93250ede09bca7e80b12402064420389a7223202ac075829c81a7054c080400f805e1a9c03680d321a2006411f802f0d4e01b40c6816306a21a7499280d3001e434412680d92402197c3f984ff043a082410f80190162037c323897d03ce0e5403d8149016e53d409d83fd054d04ee122901b112d037e46b80c582d203140f340d3805e1a9c036818d02c6480410e82090d3a198c10f801908ea07849cd937503220dbc0fb91f1078e4e14853937304fe007408182ad01a6125c0c986c51ec1034e08782ed05c2310200cc02f031e17f400c818d043a22f40bd824b08ea08ea063d39b21424dd200cc23b031e00bc00c8185049607f412692c90bfa0c72061c185049500662fe818f005e030c063801907920c540564073870221348bf4019818600bc0638019066a076c27f811104ae01ec122806d069a219c05b807301a61efc3e7813a818f037c2fe818f005e0cd40ce871b022208ec8c18233018d06762fe8161831e1d8a090c12102c21974789416188f211f2090cef51e4a11ec78a40df830a037a061c3350bfa063c017813f018621bc0c281fd0496048410d859f08ea25940b04121833a0cfc38d40c38bfa063c01781db01860e544bb83c7077e07dc8af826902410cf63e2833c867f21bc19ec1f705690cd60c7802f056a049c058818f0bfa1d8c017819f024e25fc1ca85cb019e01b40398f1902523bc2039c1c105b201ca190c0b11e410c763b1872108e90c5600c91b904750c3e289851119ed07360e68296861704b40ed43098dde03bc1014303831e056a180c18502910bee0a984fc85f3))) (q (q (ReplayFast.packedGroup 6 0x4b9c0d0411d805e047400f81b902e204440f581a1031a00dc01041eb830a0064017811d072606e412684a1001a1ccc0f381db0222053c33b890901ca1f140b9806683cf0614017811d072606e412684a10222003400c856f0abe0664399814f12120cf4033c03707910196032806706010786036805a83bb006431c80bd00de03949558676833f052c00c88d680b7006402d40c7833e031a0eac18f212d074609382cc839f00bc14741cb873a090a0e3c27d05f1033e01780ce838305b415d419b8386066a0abc12d02ad020e00c8082832f00bc0cb418980aa06220dbc16d134d00a60a78028836b049c38041af805e23620d6c16d244906ae0dc8206835301548d740578032015a0d0c1d500a906760dc898e833300bc4894195831e45a20c6c02f0d49060602a8ab08037006c5b0417f803632220bec01b1a7d05ee35a822e82eb015413a408f8396023a0b9c19f214105a60cf846a82cb063c3b0414f84d201520a3c2030432072c1c183970dee013a081c081020504ee3268f5a8273006c6a141118c020152028c7e90dc2014203ec31f050e32b4a6587d7114e1b2408882cf00ee1b0403e847082230b9c65a812d00fa41dc17f82d525ba318a03ec61701ea01f402886c10efe05ec18f818f022218ec1068cad299601dc16a87cd059e318c44888bd0572046c65c80b722d232ac1c5864d082101f627c8cb680a307d46058051022205ea028c1f5181603d459c81c50fa6220c0288cb9041a2ce430b81c7195501460458471016a302c30b86491672014407a81c5264a1f4c106888312d90186096876d085e01f410c40518c2e2eb459c81ef00a2070419182050fde1ed40309317038a0a1465b87871299014602883e9175904de496845304c203f2098c131191a32040bc8b368263052c0988c650296318c0a58179164904c61328319066e4a9481e8c7281ff11ac0dd8433299102be04b900280b301544cd80ff23e2002c4c04055829600640579325005e06141a6821f026208fc13c80550eda04b40b8815b039a01bc1968569020243bc02c4055815e061410f8019264a04dc09c805515ae29ec559850d0c3104e61768aab27022ad209bc0af00320d340c2821f047e0ba4177808119ce2d14666832704423e2c07b80b70fa20c0415c87c902160ce4099413180320db2094c02f1275043e01781db092503fe017849a81cb00bc34e40cb81ee358a057c14b001a032c07280af05da2ada057c0e50196061401780af02b650d400d80ff05da2a0207fc52d0392488c060865b115a06a43e782f31f160bb455a8aab05762a9a072c0cb003200340c2802f015e056c57a8a871566035457940cb85de006400682e9177233a40658cb5049e006a065c185005e02bc0ad8019001a0ba467383270576032c66640d587f6006a057c0af038650d406a8aab01ee09bc5368f4f0146010c78440d585de02bc0e1818f199a003406583231689032e07b850d027227043e640af8386063c18c82ed05d22a1c56b879f12ad02a60cf842f08d9027e08d823e804300bc39c868b0041020e0c2804b0b360e2432087730c16116a013c0850106009a043c4a3042901ce21284af08a1018e03188cf19a9018e25d833880ab2bd41748ce8809f0b5c13b403f8036330201bc3a3006e3fca01ec0150252250a01cc10f19420bb4635403782520052019c125002b3de40b680af1ef600540978f4a802b00547b48f7901963adc1d18f73075e3dc40578f7b01523df401e803703a23db40d58032806f032c75b80151ed23de41d18f73075e3dc40578f7b01523df40d180338ea200e42d6858121b64274439828720ea45fc21e8104802b02a47be8f7901963adc1d18f730b5a0ebc7b880af1ef600547c08751025e3d2c8f982a50346073c86d8f6d065221cc43880631dee41d48708223095e0e4200ac0cb1d6e00fc0548f7d1ef20e8c7b985ad075e3dc42c080af1ef6382c360874b088a00cc7a581bb006e44941bc80731026068c23b847921c204dc0aa8087296e248c7c18015009e499c79790f909fa102c85d8f7e806702a47be80af1ef61d2c7bc80cb1d6e0e8c7b985ad075e3dc406a81a3039e076402a8f6d1ede00cc0ee809e81ab02a47be80af1ef63de40658eb7007e07447b683af1ee2021c00a83a31ee616b48ac8ef7006606d402a40cb815e04c47bd40a99ef20eec05440af812e3de2054cf79076e02e2035c3c900d60efa021c0432a1a02aa038c06500e1027e77b91011e5d01f62cd818509fa0fdc1694077924a05da02cc349013e1182020cb1f18be30d42f18c16800f001c06f401f82da0162003c01f000e010405481a323ea010400f80ca8083068c03b802f0762010203bc18f029602040b6801f034609d40d7807d1d8a03fc057401f834605b400f814b04de50d47e24069859e546c1074041803217a42f980e4803f05b409381db034601040b68185069a01a40a582810292019c40a915f23a60dfc200813b00ee0e3c0ca801e80ef068c13a4069830a01dc0d1804100ca474c115801e80b3049c0ed404180d201040d1805902da07441be8173132d01a60a581a302da01a420089c7050101a603481a300b2481c0d64069800e068c0b68059077e063c06a836d00d2459c8e982ad06ee16644cf8361234903560d1816d00d2458c12a916723a6001c02c83bf0386) (ReplayFast.packedGroup 6 0x26201cc0010071047600081d08223061414e410f80020aa2080c185060503f60c2811e81f3061414440ed800206f2074c00105b5039e000823881cb06140b3401180020042070c00101f1037600080e081b3000407440d58002155a067c001054503260c2856a818f000410540bd8002062a04ec1850919026e00088268127061486f40898002417a03cc00120b901d60008ce480e300046c4406f80022fca036c0011b0d01a60c2879c80cf0004321405b8002328a02cc00118d501560008cca80a700046ae404d80023382023c00101f900d60008b30806700045c4402f80022e1a014c00104e5008e00086728043000410640198002338a00bcd4526922d8a00ac0a300462d8c31e8b44801f0ccc599400d83860702000c11100aa00bc000800d029e06840c681af002a073409f800f0372007c0ed8115004202c4276880d004d003e006814f0002003c247813f025100560cf800f801a053c088818d000201540178187027e046c0898ebf00ea07c437c8027036e05440f2400d830a003c0a58015002e087c006801901ee028c5808b3d16e203545b94019830a0274000813f043e01540d1802f025207840fe80190362028c04283b303b23e3c02990d71ea900661078001021600bca7a82cb00f606c200bc035016200bc0008111006a005c0d98015003206140fe81270002087c088802f00ea422c026856921de39dc27e4019830a00040a58015091e044c0fe8127002e087c89f8141001e04440068055005e06dc1e182b1015619ec8e48e77018e0a748a9831121de0cbc2b482ad03b2033a00bc1850002087c088800d005e011c07280b103fa4ed473b90ef07dd00560c28001029604fc10f801900aa00bc00f81db0572045427680150162005c97a802703b2026c1bb88d6802f061401781b9049a0064000813f03b6007c007801500ce0ae400680170e66127406c821f022201540e583c8802f06e4088802f0aba0e4c0d5897703ed005601781db0372044400681a102e20e4c067400f829601bc058802f00b63c82002c76d05d500060c28005022200cc0cc8001031a068410f8015035e003c0888055001608dca6e81e2802b00149c18016801f07341f381050872449a002c185043e0474007815300660004088818d000a017449f80c7033200341a4847f058d0016002800100660684088818d001a10240c2800500020444019818d0342087c017863500b2005484291cf0785005600a8145002f00cc00080b10251005618081850002087c0888033031a00140d0863500b21db40cc800f02a6047402a936f127e073c0638085062242a40f14005806606840888199031a003402a81af000a11fc00a81cd02dd00560c2803303420004002800d022206340cc847f00aa537400a81e4800b00cc088800f023a015400283a7210e07a2005c1850c35001601981af0002068400781530032015400583d9002e07341f3800511ad005e0c28001022200cc0cc81a100aa00bc322859b07860056042856a800b06143b68341000a0cac35a91f70201002e08e800d0032017439a4001830a00cc0888199031a003c0a9811d00aa00bc0cb806900160e2c0db8017005206bc000801500f20f7424640018222003402a847f00020ecc0f44029823a0444019818d00da002c034802f002900060888055005e0f0c0008026802f002c019811d00d204440c6802f002e171400ac0150902400a00bc185023a002c1c5803300aa065c0888199001e054c0068019022e05740678439050613f401493330e69002e0198111031a047403885c70016005c845400b830a00cc038800f02a60224087800b0ad502260198111031a171c0cc80e6805306140148033034204440c68055005e13dc1e883ed0786009c967828301da4af40f1834d046e0522038c02f1fd101b6006801900d901be0c2821f0222003400c80bd00de44b40ee405d86920c02019c00f00ba0ecc019802f1d9d01b69da922880bb061408e806d059e053c007800d003201540178089012607cc0da868f07a201c40a4834901ba1cd40e981d9074e3e3c0888055034619e400a814300ba207c2c183ff113101c6088802f00e2032206ec093005e05140d840938112053c088800d00aa03741e78093009a19dc2e381b7015503760c2800f02a6087c09090df029e0372090c185011200bc12986390c6e053c10f80190de60376a7e804322ae0614036801902920c1417e834901b90226058808880cf053c088800d25ce019a063c185061a1af2044c02f03c23c82033d3b501c900d60178f20801f061408e8111001a0064017825102b6083c063800f0e6a04ac036814f03c202c40908067030a00bc12880b102b6087c088800d00320dbc7638307006a12bc0448f248257061408e80c7005e058c088812a801f0614063802f02c60474088800f025706840c681710256171c9ba4171822200bc1df897702e5003e0c280c7005e04740ad820f04a2087c088800d003201b40a781e101620d24180817101ca003c8958307006a12bc7934171830a00bc0ad820f001a006491484570241031e0c2802f02b60944088800d0ac215a42b780c7029e191433b80e4818f06142b4802f02c6047408880c7034104760c28111001a006401781b9003e05c412684a103ce04742b0872903d6053c322849101c907ae08e8171003e)) (q (ReplayFast.packedGroup 6 0x4c8c06d80b7018202ec05f807f17723b8c0058813103a042c00482290f421634a74400782960004001800706e207145a24007803640b40a580010006004c65a8017059e330c02681c302da0dec0068ce704120cec67488b7000e485c8298ab318da1bfc4db8b45182e03d40e2401b829600040018013196a330c02687bd10fe006c289850d19ce33340e1816d06f600561048ce90c9a037400a8687011a036a00dc14b0002000c94a8b448027052c00080031986004c0264017829600040018cc3009a007c65a801382f22d12001c0010026052c01f800301ca33149a48b3a8007052c001803f031e32ac9a18cc5025a128c60680f502062aa43018017020a105437087e9017a020c07f81d4802f00fc6559343198a128c60680f5002d000e01f801f19564d0c66284a3049230340c981031552000c05040138002004c00f801b020222f40c7814b01863fcc0168f5f119200947908fdd037e0a3418d402d81ee0b4402a8cad063620a46674025804a063c252839d11b900960c78025077e099c3019468804b1294025804e8037052c00d8955004a0b141d68458804b09240a386c1004a03bc9ec81a7183100960c7808f075e54c200dc18f02960094082801b0236065401b80ac804b052c01280490946113c0168081005e0534052805e805f333c65b80f701e500b60c08aa7111e2ad2012c155031e052c301800300360584145871f0dce045c4d6802501c602e401b8085009d009601e9531022a126401383d30269006e45e8193020a006c01240038c06000a012cc0b181e011c5fe8c1b0856254200dc07d002f029412040138036052c0008013020218ec3f483130c2e129c0b680508027006c00b814b000200940098cb702f22d1a009c14b031e000400b801b004a10f41eb837b045a05b4675819b0c9a00b460c86e900260a6421887e11ffa3f6c2ac858b0f560dca016c22d19d605b41bd818f01ea0b5463783490bde001c55a8603035a1c6c1df806b02ca0214843813b10c60b22012c00d111e4d240a58b388037005c0a582cf0002006c0129349111e2ce2012c025195a05e459e4025831e03dc28684af004a32dc0df89510f9a0d7c6d988c91bcd00960c780868037005c0a5800100360b3c0c7822d02da03946758ccf0c9a49e407b84af18de3d5c7f781050112008c03c82790ae61d3c30480430239006e00b814b00024d2400d93351679006e3eb88a7002e4bc430b87d110821f349a4814b059e00040b68b3d0a261da407b802505e9005e0a582cf0a52063c000801700aa006c07c8020804b0f2c0348072803712bc28689510f9a3a0c1af40178002052c0c780f900420f34288800f0032128c3f480470c2e487c90680d4801f1444052876928c21f343e987d7100220b4453842307be203c1b786c102d1000600080f90002003c00b80b100ce006c132863d004a00b401780d9062e2e42017d35703f6256c59a402d8232347a012c01b04ca18f4012934916b24d5c4de4025879a0294157401b8042009444280570036113c16c8034804b0084019825b062e496c19b833301b24d5c02d401b917a00b400d8319254a0c9200dc88f06324a941708c60802f039400b801b04ca096c02b401b82960b3c05884a3025a063c00d86e10fd202f40128083082a03fc84581d50c0605d4053813f019900963708101031e0694a98401b8162041400d83f5025e3c9a00dc0b11ec63bac257826a802f04042518249020a02c405980f705c20094775400f8002003c00b84a305c230e49ab82d91801005e00b8b6726ae0b645944017802e4d24289813912224d5c199817e802f35249ab86aa801f0cdc00782e1002e24441b485130a1a0c3c4048c371a521f3c37486bf0389005e170801b16ca2c5413294df01c2202411387cf28fe2d6a007c2e109460cdc023845501ca3072000c14b000205f41328319001e005c5b182e1186a022c6a383370f1e0a7c40486ef0f9e0714077837b0375003e000817d19ea09745b14001801e0104038806100da0cdc18c814b01ba00bc15080a31222201c40482e10a1a40b4837804700a650349d986ef0c2e000410280ed03da0012030c3370a2624440174041801e010403685130632052c06e802f05c22214051934d25de52644889023008e00843e986170d8200e40c482f700de1fb49ac8201136e03440c3815f0b66044c2fd85a501890106045802d85c2011a007c14b04ca00b4020876f06a205b4007820900c2022c0e180b7240202d47e28301005205d407583950cd2044446b86f90b660b940db400f805a05b400781c3056e00b2007c041001e00b2034c36f04a5003e1329201016a19240b6800f0196358c7af947f0a1a1f4c32b82dd11061c9c5fb86850d02185c02182e2801f02d4324826506324d2428990310c2e2dbc90080b502da3f1418c814b28fe03dc3e78f5f10120d5400787270052010c171868080830c6495280411b1a4d245c7404182960c6495282650eda00545c782e100820cb403480f70f0e3592034c319038a0fc43e987cf01021f044048af501ae0b641aa8957016e32a41988bf906020ae4078402d86324a940168d1d02f22e3a016c069203610140168179171901a604582e1184e05e458f406182960d44034816d1f8a031c7a140018002018208fc001026d02a60c280a881a7000406940998002) (q (ReplayFast.packedGroup 5 0xf0c08383ed06fa182404e40078002005400582cf096a000c00382e5001208240e1808b2402003407e88d6801b005423886b302ad00260b683b70011001e0008007076e05b400582cf096a0026058802d1e4d001e00480130002174c00582cf001e008400380fb001a306c000801500060cb400582cf096a1db400d8081156e0494008801f0e6a060c80140118046004449c8f41027e3dda00fc0f101a10036000800b059e03ec001800f0a5649e40068c0d18ca00140f680190216017405b8109086a2eba00cc0010e0614ac82181590f620bc4457400d800212d40b581250035001e0008cd11976001c38190568013002405881b08013002c001812d027e0ad40e1928d0eda04b41618105131200240fa400b8016007c0dc80b100320002005c00b037200940248027001a048c0549468804f005404f4025803e002c0128141027e046c08a802701620332013c3bb03ae009c000800303720824005801f0162039c17682df005602645cf81c918c9009600581b9001a0ea4042813d009e03240678122801b06e405c400b8372000c006800b033a00940ef80b88057000417682e705be302c2138c628017002c00681b900060c2c1d18917027a4bd401e400b8016007c0dc800d015a00040dc9101003300b4153400b801a002c014400d801a00a40ba802f0bf6000400f800f0056046c00c402f803e00b40dc82a7000100b6018800080330b7c098400d803e02c2003c26504be2cf2001c00f004200640019343001a001a001c0190042003c5a3801300050066010800f005a0064001c0670162028c9a48003000d006601680a3003100b60008021167a4e045a340198042003c00c80f7199e4d2459e401982da3d7c0218f20801f00041768001005a003c02a9381003100b600082ed00020054007805501ee12ec08783f90fa20bbc0c088410a1a047c21282cf007203a4213800505720a5c0c393fe80430bb4000400f80020bb40e18013004200fc28880a5079a003c01687cd0fa62244416842d06de023c10c80ef0d8200bc02c82d5008e1e1c9ec8018805f046c15c86d1122e02dc03a838b0a5a103a007c0150026070c074803f059e14a401083cd0f0e003c00c402da8c2502ca3180190612011a012c0150352034a00dc2591d9d005e79380971e41005639e80008027070c06f400982f604d2003c021196e2ce402292ee80072d1c22080188003052c0008003009a330c0098cb5000e1f4c3e0888302da002466681c306f6003400a8ce6801310f4000814b0006001c3e88841002e0b3c666817706e21434031858b084a1f4c3f687c10026330c02689a901ba2d140518323255a) (ReplayFast.packedGroup 4 0x14b00020bb4000800305ce0032001c001000604b43b6800b000e002419682cf096a004c0078005002d003e01d80ab003a0f4408892670876024c0e340058006002404580130146000c196800902da001c00582cf0eda003c59e8b4901ee14ac00c927902162c941a4805d000a019405b81ed012a042457d801f22ce04ec59d400d8002002400582cf096a000c0078011001a028c5884011800200540b682cf0386082460d8c0d0e0619347f8809b1fdd00360008015000e003401d807b00160b3c25a8c0f03260fe43e887c90266235c085910f00b90036000800b059e12d400b40098002002c00d400780020bb4000800b059e12d40088015000205b4004800700160b3c001876d001e004c06f800d19a22cf429587030146008419682970c2e0bbc3f58aab1762007c39a80ae804304140c98f5e801b0004004800700160b3c001800f0a1a03ec7c580770f9a1b0481681f508e2306c58886172466028c12f846e80130004004816d06460c6418f8313000e002c001876d16220bbc53682df164a001400f810d012200a49b789b28013005419182910002002c16784b5014a0032003c0010006002c003800900370b3c25a8011805a0036058801680130054096816d002602d490085c50322)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31951 : (runProg 6 (evenMask 217) (s31951,get4 s31951 0) p31951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h14 h28 h40 h64 h72 h76 h78 h79 h80 h86 h100 h103 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s31951 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,(R (R (R Z7816 u40 40) u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1116,Z4652,Z1116,Z1116⟩,⟨Z1973,(R Z5590 u103 103),Z1973,Z1973⟩,⟨(R u100 Z2673 100),Z6272,(R u100 Z2673 100),(R u100 Z2673 100)⟩⟩,⟨⟨(R u12 (R u8 Z158 8) 12),Z3827,(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R u93 Z1293 93),Z5329,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,Z5679,Z2209,Z2209⟩,⟨Z2853,Z6648,Z2853,Z2853⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4340 u86 86) u103 103),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1486 93),(R Z5424 u86 86),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),Z5800,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3000,Z6962,Z3000,Z3000⟩⟩,⟨⟨Z958,Z4508,Z958,Z958⟩,⟨(R u100 Z1752 100),(R Z5500 u86 86),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2525 49),Z5866,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3205 u128 128),(R (R Z7396 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1173,Z4679,Z1173,Z1173⟩,⟨(R (R Z2080 u72 72) u103 103),Z5619,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2748,Z6424,Z2748,Z2748⟩⟩,⟨⟨(R u14 Z255 14),Z3876,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1343,Z5358,Z1343,Z1343⟩,⟨Z2238,Z5702,Z2238,Z2238⟩,⟨Z2889,Z6719,Z2889,Z2889⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z4390 u103 103),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u29 Z1507 29),(R Z5441 u86 86),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,(R Z5817 u103 103),Z2382,Z2382⟩,⟨Z3034,(R (R (R Z7015 u40 40) u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨Z988,Z4535,Z988,Z988⟩,⟨(R u100 Z1850 100),Z5525,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2557 113),Z6012,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3317,Z7600,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1199,Z4703,Z1199,Z1199⟩,⟨Z2144,Z5635,Z2144,Z2144⟩,⟨(R Z2783 u86 86),(R (R Z6492 u64 64) u128 128),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u8 Z310 8),Z4262,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1402,Z5389,Z1402,Z1402⟩,⟨Z2269,(R Z5728 u103 103),Z2269,Z2269⟩,⟨Z2946,(R Z6810 u40 40),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4438 u103 103),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u93 Z1581 93),(R Z5459 u86 86),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5833 u103 103),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3055,(R Z7148 u40 40),Z3055,Z3055⟩⟩,⟨⟨(R u28 Z1004 28),Z4599,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u100 Z1866 100),Z5553,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2604 113),Z6108,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3395,(R Z7662 u40 40),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u8 Z1218 8),Z4730,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2175,Z5652,Z2175,Z2175⟩,⟨Z2817,Z6588,Z2817,Z2817⟩⟩,⟨⟨(R Z429 u13 13),Z4308,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5405,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u45 Z2303 45),Z5747,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2984,Z6905,Z2984,Z2984⟩⟩,⟨⟨Z894,Z4466,Z894,Z894⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5484 u86 86) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),Z5849,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3102 u92 92),Z7275,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z1036 u92 92),(R Z4627 u103 103),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z1947 u40 40),Z5572,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2652 u36 36),Z6196,(R Z2652 u36 36),(R Z2652 u36 36)⟩,⟨Z3498,(R (R Z7758 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R (R Z7829 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1148,Z4660,Z1148,Z1148⟩,⟨Z1990,Z5595,Z1990,Z1990⟩,⟨(R u113 Z2708 113),Z6288,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z194,Z3842,Z194,Z194⟩,⟨(R u28 Z1309 28),Z5341,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2213,(R Z5683 u103 103),Z2213,Z2213⟩,⟨(R (R Z2866 u40 40) u64 64),Z6660,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4350 u86 86),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1492 93),(R Z5428 u86 86),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z5805,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3009,(R (R Z6981 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨Z968,Z4518,Z968,Z968⟩,⟨Z1763,(R Z5504 u86 86),Z1763,Z1763⟩,⟨(R u49 Z2529 49),Z5870,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3209,(R (R Z7500 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z35,Z3671,Z35,Z35⟩,⟨Z1179,Z4686,Z1179,Z1179⟩,⟨(R u45 Z2095 45),Z5623,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2754,Z6440,Z2754,Z2754⟩⟩,⟨⟨(R u14 Z267 14),Z3880,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1355 u92 92),(R Z5365 u103 103),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2242,Z5706,Z2242,Z2242⟩,⟨(R u49 Z2895 49),(R Z6740 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z4404,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨(R u93 Z1527 93),(R (R Z5446 u86 86) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2393 45),(R Z5821 u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3041,(R (R Z7026 u64 64) u128 128),Z3041,Z3041⟩⟩,⟨⟨Z992,Z4541,Z992,Z992⟩,⟨(R u100 Z1854 100),Z5529,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2576 49),(R (R Z6028 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3325,(R Z7607 u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1203,Z4709,Z1203,Z1203⟩,⟨Z2152,Z5640,Z2152,Z2152⟩,⟨Z2787,Z6547,Z2787,Z2787⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4278,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1408 u92 92),(R Z5393 u103 103),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2274,Z5732,Z2274,Z2274⟩,⟨Z2962,(R (R Z6828 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z4446,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z5463 u86 86),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u80 Z2468 80),(R Z5837 u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u28 Z3062 28),(R Z7180 u40 40),(R u28 Z3062 28),(R u28 Z3062 28)⟩⟩,⟨⟨Z1008,Z4604,Z1008,Z1008⟩,⟨(R u100 Z1870 100),(R Z5559 u103 103),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u113 Z2614 113),Z6136,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3434,Z7671,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3767,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1234,(R Z5314 u86 86),Z1234,Z1234⟩,⟨Z2182,Z5658,Z2182,Z2182⟩,⟨Z2828,(R Z6604 u40 40),Z2828,Z2828⟩⟩,⟨⟨(R u65 Z446 65),(R Z4316 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5409,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u109 Z2313 109),Z5751,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2988,Z6912,Z2988,Z2988⟩⟩,⟨⟨Z924,Z4471,Z924,Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5488 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),Z5854,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7319 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z1040 u92 92),(R Z4632 u103 103),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1953,Z5576,Z1953,Z1953⟩,⟨(R u100 Z2660 100),Z6208,(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3527,(R (R (R Z7775 u40 40) u64 64) u128 128),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R (R Z7842 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1158,Z4666,Z1158,Z1158⟩,⟨(R Z2000 u40 40),Z5602,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u113 Z2720 113),Z6368,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1316,Z5348,Z1316,Z1316⟩,⟨Z2222,Z5690,Z2222,Z2222⟩,⟨Z2872,Z6680,Z2872,Z2872⟩⟩,⟨⟨(R u12 Z522 12),(R Z4356 u86 86),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5432 u86 86),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5809,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3023,(R Z7001 u40 40),Z3023,Z3023⟩⟩,⟨⟨Z972,(R Z4523 u103 103),Z972,Z972⟩,⟨(R Z1789 u36 36),(R Z5508 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2549 113),Z5968,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3234 u64 64),(R (R Z7551 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3679,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1186,Z4692,Z1186,Z1186⟩,⟨(R u109 Z2115 109),(R Z5627 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2763,Z6460,Z2763,Z2763⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z3884,(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R Z1359 u92 92),Z5369,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2248,Z5720,Z2248,Z2248⟩,⟨(R u49 Z2908 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z4411,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1553,(R Z5450 u86 86),Z1553,Z1553⟩,⟨(R u109 Z2411 109),(R Z5825 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3046,Z7097,Z3046,Z3046⟩⟩,⟨⟨Z996,Z4547,Z996,Z996⟩,⟨(R u100 Z1858 100),Z5535,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2586 49),(R Z6072 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3333,(R (R Z7629 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u8 Z1209 8),Z4716,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2158,Z5644,Z2158,Z2158⟩,⟨Z2797,Z6560,Z2797,Z2797⟩⟩,⟨⟨(R u8 Z365 8),Z4295,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1412,Z5397,Z1412,Z1412⟩,⟨(R u100 Z2282 100),Z5737,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z2972,(R (R Z6868 u64 64) u128 128),Z2972,Z2972⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4452,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5476 u86 86),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u80 Z2476 80),Z5841,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u28 Z3072 28),(R Z7249 u40 40),(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩,⟨⟨Z1019,Z4614,Z1019,Z1019⟩,⟨(R u109 Z1906 109),(R Z5564 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2626,Z6152,Z2626,Z2626⟩,⟨Z3454,(R (R Z7681 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3793,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1250 u72 72) u86 86),(R (R Z5319 u86 86) u103 103),(R (R Z1250 u72 72) u86 86),(R (R Z1250 u72 72) u86 86)⟩,⟨Z2186,Z5662,Z2186,Z2186⟩,⟨(R Z2836 u103 103),(R Z6620 u40 40),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4326 u86 86),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u29 Z1468 29),Z5414,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R Z5791 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2992,(R Z6924 u40 40),Z2992,Z2992⟩⟩,⟨⟨(R Z931 u86 86),Z4490,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1729,(R Z5492 u86 86),Z1729,Z1729⟩,⟨(R u113 Z2516 113),Z5858,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7361 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4640 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1960,Z5580,Z1960,Z1960⟩,⟨Z2665,Z6228,Z2665,Z2665⟩,⟨Z3536,(R Z7801 u40 40),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1167,Z4672,Z1167,Z1167⟩,⟨(R u100 Z2067 100),Z5606,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2736,Z6404,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1327,Z5354,Z1327,Z1327⟩,⟨Z2231,Z5698,Z2231,Z2231⟩,⟨Z2882,(R (R Z6700 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u79 Z556 79),(R Z4364 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5437 u86 86),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2358 109),Z5813,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3030,(R Z7009 u40 40),Z3030,Z3030⟩⟩,⟨⟨Z983,Z4529,Z983,Z983⟩,⟨(R u100 Z1846 100),Z5516,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2553 113),Z5992,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3259 u128 128),Z7572,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3688,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1195,Z4697,Z1195,Z1195⟩,⟨(R u109 Z2128 109),(R Z5631 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2774,Z6476,Z2774,Z2774⟩⟩,⟨⟨(R u8 Z303 8),Z3958,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1375,(R Z5382 u103 103),Z1375,Z1375⟩,⟨(R u12 Z2255 12),Z5724,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u113 Z2933 113),Z6794,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4422,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1564 29),(R Z5455 u86 86),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u79 Z2424 79) 109),(R Z5829 u103 103),(R u109 (R u79 Z2424 79) 109),(R u109 (R u79 Z2424 79) 109)⟩,⟨Z3050,Z7114,Z3050,Z3050⟩⟩,⟨⟨(R u28 Z1000 28),(R Z4591 u103 103),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R u100 Z1862 100),Z5539,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u49 Z2590 49),Z6088,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3361,(R Z7652 u40 40),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3756,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u8 Z1213 8),Z4723,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2166,Z5648,Z2166,Z2166⟩,⟨Z2805,(R Z6572 u40 40),Z2805,Z2805⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4300,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5401,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u45 Z2298 45),Z5742,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2978,(R Z6893 u40 40),Z2978,Z2978⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4459,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1646 80),(R Z5480 u86 86),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2492 49),Z5845,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3092,(R Z7267 u40 40),Z3092,Z3092⟩⟩,⟨⟨Z1027,Z4619,Z1027,Z1027⟩,⟨Z1931,Z5568,Z1931,Z1931⟩,⟨Z2646,(R (R Z6168 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3488,(R Z7743 u40 40),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3816,Z139,Z139⟩,⟨(R u93 Z1281 93),(R Z5323 u86 86),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2197,Z5675,Z2197,Z2197⟩,⟨Z2840,Z6632,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z475 12),(R Z4334 u86 86),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1477 29),(R Z5419 u86 86),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R Z5795 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2996,Z6947,Z2996,Z2996⟩⟩,⟨⟨Z936,Z4502,Z936,Z936⟩,⟨(R Z1736 u36 36),(R Z5496 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2521 113),Z5862,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3182 u64 64),(R (R (R Z7376 u40 40) u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1107,(R Z4646 u103 103),Z1107,Z1107⟩,⟨Z1968,Z5585,Z1968,Z1968⟩,⟨Z2669,Z6256,Z2669,Z2669⟩,⟨Z3566,(R Z7808 u40 40),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3595,(R (R (R Z7817 u40 40) u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z1118,Z4655,Z1118,Z1118⟩,⟨Z1974,Z5592,Z1974,Z1974⟩,⟨(R u100 Z2674 100),Z6276,(R u100 Z2674 100),(R u100 Z2674 100)⟩⟩,⟨⟨(R u100 Z177 100),Z3829,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u93 Z1299 93),Z5334,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2210,(R Z5680 u103 103),Z2210,Z2210⟩,⟨(R Z2863 u40 40),(R (R Z6651 u64 64) u128 128),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4343 u86 86),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1488 93),(R Z5425 u86 86),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2331 45),Z5801,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3005,(R Z6963 u40 40),Z3005,Z3005⟩⟩,⟨⟨Z959,Z4510,Z959,Z959⟩,⟨(R u100 Z1753 100),(R Z5501 u86 86),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2526 49),Z5867,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3206 u128 128),(R (R Z7397 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1175,Z4680,Z1175,Z1175⟩,⟨Z2083,Z5620,Z2083,Z2083⟩,⟨Z2749,Z6428,Z2749,Z2749⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z3877,(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨Z1350,Z5360,Z1350,Z1350⟩,⟨Z2239,Z5703,Z2239,Z2239⟩,⟨(R Z2890 u128 128),(R Z6723 u40 40),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u12 Z569 12),Z4401,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5442 u86 86),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2383 45),(R Z5818 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3035,Z7017,Z3035,Z3035⟩⟩,⟨⟨Z989,Z4536,Z989,Z989⟩,⟨(R u100 Z1851 100),Z5526,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2558 113),Z6016,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3318,Z7601,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1200,Z4704,Z1200,Z1200⟩,⟨Z2145,Z5637,Z2145,Z2145⟩,⟨(R Z2784 u86 86),Z6536,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R Z326 u15 15),Z4266,(R Z326 u15 15),(R Z326 u15 15)⟩,⟨Z1404,(R Z5390 u103 103),Z1404,Z1404⟩,⟨(R u100 Z2270 100),(R Z5729 u103 103),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z2947,(R (R Z6817 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨(R u80 (R u79 Z757 79) 80),Z4442,(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5460 u86 86),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z5834 u103 103),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u28 Z3056 28),(R (R (R Z7151 u40 40) u64 64) u128 128),(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨Z1005,Z4600,Z1005,Z1005⟩,⟨(R u100 Z1867 100),Z5554,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2605 113),Z6120,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3399,(R Z7663 u40 40),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u8 Z1220 8),Z4731,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2176,Z5654,Z2176,Z2176⟩,⟨Z2818,Z6596,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z434 65),Z4310,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1426 28),Z5406,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u45 Z2304 45),Z5748,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2985,Z6907,Z2985,Z2985⟩⟩,⟨⟨Z906,Z4467,Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5485 u86 86) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),Z5850,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7277 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z1037 u92 92),(R Z4628 u103 103),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z1948 u40 40),Z5573,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2653 u36 36),Z6200,(R Z2653 u36 36),(R Z2653 u36 36)⟩,⟨Z3500,(R (R Z7765 u64 64) u128 128),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R (R Z7831 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1152,Z4662,Z1152,Z1152⟩,⟨Z1996,Z5599,Z1996,Z1996⟩,⟨(R u113 Z2713 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3847,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u28 Z1310 28),Z5343,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2214,(R Z5685 u103 103),Z2214,Z2214⟩,⟨Z2867,Z6668,Z2867,Z2867⟩⟩,⟨⟨Z512,(R Z4351 u86 86),Z512,Z512⟩,⟨(R u93 Z1493 93),(R Z5429 u86 86),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z5806,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3011,(R Z6993 u40 40),Z3011,Z3011⟩⟩,⟨⟨Z969,Z4519,Z969,Z969⟩,⟨Z1765,(R Z5505 u86 86),Z1765,Z1765⟩,⟨(R u49 Z2530 49),Z5871,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3211,Z7506,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3672,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1180,Z4687,Z1180,Z1180⟩,⟨(R u45 Z2096 45),Z5624,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2755,Z6444,Z2755,Z2755⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3881,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R Z1356 u92 92),Z5366,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2243,(R Z5717 u103 103),Z2243,Z2243⟩,⟨(R u49 Z2901 49),(R (R Z6747 u64 64) u128 128),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4406,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1530 93),(R Z5447 u86 86),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2394 45),(R Z5822 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3042,(R (R Z7030 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z993,Z4542,Z993,Z993⟩,⟨(R u100 Z1855 100),Z5531,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u49 Z2577 49),Z6035,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3326,(R (R (R Z7611 u40 40) u64 64) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3724,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u8 Z1204 8),Z4710,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2154,Z5641,Z2154,Z2154⟩,⟨Z2794,Z6548,Z2794,Z2794⟩⟩,⟨⟨(R u8 Z354 8),Z4280,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1409 u92 92),(R Z5394 u103 103),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u100 Z2276 100),Z5734,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z2965,(R (R Z6847 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),Z4448,(R u80 (R u79 Z813 79) 80),(R u80 (R u79 Z813 79) 80)⟩,⟨(R u93 Z1592 93),(R (R Z5473 u86 86) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2470 80),Z5838,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3066,(R (R Z7187 u64 64) u128 128),Z3066,Z3066⟩⟩,⟨⟨(R u28 Z1009 28),Z4608,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1871,(R Z5560 u103 103),Z1871,Z1871⟩,⟨(R u113 Z2615 113),(R Z6140 u40 40),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3439,(R (R Z7672 u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3769,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1236,(R Z5315 u86 86),Z1236,Z1236⟩,⟨Z2183,Z5659,Z2183,Z2183⟩,⟨Z2831,(R Z6608 u40 40),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z447 65),(R Z4318 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u28 Z1431 28),Z5410,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u109 Z2314 109),Z5752,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2989,(R (R Z6916 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z925,Z4472,Z925,Z925⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5489 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),Z5855,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7323,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z1041 u92 92),(R Z4636 u103 103),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1954,Z5577,Z1954,Z1954⟩,⟨(R u100 Z2662 100),Z6216,(R u100 Z2662 100),(R u100 Z2662 100)⟩,⟨Z3528,(R (R Z7781 u64 64) u128 128),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R (R Z7848 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1160,Z4667,Z1160,Z1160⟩,⟨(R Z2001 u40 40),Z5603,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2726 113),Z6380,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3855,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 Z1321 28),Z5349,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2223,Z5693,Z2223,Z2223⟩,⟨Z2873,(R (R Z6688 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u79 Z550 79),(R Z4358 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,(R Z5434 u86 86),Z1500,Z1500⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5810,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3026,Z7002,Z3026,Z3026⟩⟩,⟨⟨Z979,(R Z4524 u103 103),Z979,Z979⟩,⟨(R u100 Z1799 100),(R Z5513 u103 103),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2550 113),Z5976,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3235 u64 64),(R (R Z7556 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1190,Z4694,Z1190,Z1190⟩,⟨(R u109 Z2116 109),(R Z5628 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2768,(R Z6464 u40 40),Z2768,Z2768⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3885,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1360,Z5370,Z1360,Z1360⟩,⟨(R u12 Z2249 12),Z5721,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u113 Z2921 113),Z6766,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4414,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1554 29),(R Z5451 u86 86),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u79 Z2412 79) 109),(R Z5826 u103 103),(R u109 (R u79 Z2412 79) 109),(R u109 (R u79 Z2412 79) 109)⟩,⟨Z3047,Z7102,Z3047,Z3047⟩⟩,⟨⟨(R u28 Z997 28),Z4548,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u100 Z1859 100),Z5536,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2587 49),Z6075,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3335,(R (R Z7632 u64 64) u128 128),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3737,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1210,Z4718,Z1210,Z1210⟩,⟨Z2159,Z5645,Z2159,Z2159⟩,⟨Z2801,Z6564,Z2801,Z2801⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4296,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u28 Z1414 28),Z5398,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u100 Z2285 100),Z5739,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z2973,(R (R Z6873 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4454,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,(R Z5477 u86 86),Z1606,Z1606⟩,⟨(R u80 Z2479 80),Z5842,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3080,Z7254,Z3080,Z3080⟩⟩,⟨⟨Z1021,Z4615,Z1021,Z1021⟩,⟨(R u109 Z1917 109),(R Z5565 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2628,Z6156,Z2628,Z2628⟩,⟨Z3455,(R (R Z7684 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3794,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1251 u72 72) u86 86),(R Z5320 u86 86),(R (R Z1251 u72 72) u86 86),(R (R Z1251 u72 72) u86 86)⟩,⟨Z2187,(R Z5672 u103 103),Z2187,Z2187⟩,⟨(R Z2837 u103 103),(R Z6624 u40 40),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u12 Z463 12),(R Z4327 u86 86),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u29 Z1470 29),Z5415,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R Z5792 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2993,Z6925,Z2993,Z2993⟩⟩,⟨⟨(R Z932 u86 86),Z4492,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R Z1733 u36 36),(R Z5493 u86 86),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2517 113),Z5859,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7369 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4642 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1962,Z5581,Z1962,Z1962⟩,⟨(R u100 Z2666 100),(R (R Z6232 u64 64) u128 128),(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3538,(R (R (R Z7802 u40 40) u64 64) u128 128),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1170,Z4675,Z1170,Z1170⟩,⟨(R u100 Z2068 100),Z5607,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2742,Z6412,Z2742,Z2742⟩⟩,⟨⟨(R Z244 u77 77),Z3873,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1332,(R Z5355 u103 103),Z1332,Z1332⟩,⟨Z2235,Z5699,Z2235,Z2235⟩,⟨Z2885,Z6704,Z2885,Z2885⟩⟩,⟨⟨(R u79 Z557 79),(R Z4366 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1504 29),(R Z5438 u86 86),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2360 109),Z5814,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3031,(R Z7010 u40 40),Z3031,Z3031⟩⟩,⟨⟨Z984,Z4530,Z984,Z984⟩,⟨(R u100 Z1847 100),Z5517,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2554 113),Z5996,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3260 u128 128),(R (R Z7577 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3703,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1196,Z4699,Z1196,Z1196⟩,⟨Z2133,Z5632,Z2133,Z2133⟩,⟨Z2777,Z6480,Z2777,Z2777⟩⟩,⟨⟨(R u8 Z304 8),(R Z4254 u86 86),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1380,Z5383,Z1380,Z1380⟩,⟨(R u12 Z2258 12),(R Z5725 u103 103),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u113 Z2934 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4426,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1566 29),(R (R Z5456 u86 86) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,(R Z5830 u103 103),Z2435,Z2435⟩,⟨Z3051,(R (R Z7117 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z1001,(R Z4592 u103 103),Z1001,Z1001⟩,⟨(R u100 Z1863 100),Z5541,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u49 Z2591 49),Z6092,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3382,(R (R Z7659 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u8 Z1215 8),Z4724,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2171,Z5649,Z2171,Z2171⟩,⟨Z2807,Z6576,Z2807,Z2807⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4302,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u28 Z1420 28),Z5402,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u45 Z2299 45),Z5744,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2979,(R (R Z6900 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4460,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1654 u92 92) u128 128),(R (R Z5481 u86 86) u103 103),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u49 Z2505 49),Z5846,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3099 u128 128),(R Z7268 u40 40),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1028,Z4620,Z1028,Z1028⟩,⟨Z1943,Z5569,Z1943,Z1943⟩,⟨(R Z2649 u36 36),Z6172,(R Z2649 u36 36),(R Z2649 u36 36)⟩,⟨Z3489,(R Z7744 u40 40),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,⟨(R u93 Z1286 93),(R Z5324 u86 86),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,Z5676,Z2198,Z2198⟩,⟨Z2841,Z6636,Z2841,Z2841⟩⟩,⟨⟨(R u14 Z478 14),(R Z4335 u86 86),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5420 u86 86),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2325 109),Z5796,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2997,Z6954,Z2997,Z2997⟩⟩,⟨⟨Z953,Z4503,Z953,Z953⟩,⟨(R u100 Z1749 100),(R Z5497 u86 86),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2522,Z5863,Z2522,Z2522⟩,⟨Z3183,(R (R Z7382 u64 64) u128 128),Z3183,Z3183⟩⟩,⟨⟨Z1108,(R Z4647 u103 103),Z1108,Z1108⟩,⟨Z1969,Z5586,Z1969,Z1969⟩,⟨(R u100 Z2670 100),Z6260,(R u100 Z2670 100),(R u100 Z2670 100)⟩,⟨Z3589,(R (R (R Z7811 u40 40) u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R (R Z7822 u64 64) u128 128),(R u1 Z6 1)⟩,⟨Z1119,Z4656,Z1119,Z1119⟩,⟨Z1975,Z5593,Z1975,Z1975⟩,⟨Z2676,Z6280,Z2676,Z2676⟩⟩,⟨⟨(R u100 Z183 100),Z3830,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1304,Z5335,Z1304,Z1304⟩,⟨Z2211,(R Z5681 u103 103),Z2211,Z2211⟩,⟨(R (R Z2864 u40 40) u64 64),(R (R Z6652 u64 64) u128 128),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4344 u86 86),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1489 93),(R Z5426 u86 86),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2332 45),Z5803,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3006,(R (R Z6970 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨Z960,Z4511,Z960,Z960⟩,⟨Z1755,(R Z5502 u86 86),Z1755,Z1755⟩,⟨(R u49 Z2527 49),Z5868,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3207 u128 128),Z7489,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1177,Z4683,Z1177,Z1177⟩,⟨(R u45 Z2084 45),Z5621,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2750,Z6432,Z2750,Z2750⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z3878,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨Z1353,Z5361,Z1353,Z1353⟩,⟨Z2240,Z5704,Z2240,Z2240⟩,⟨(R Z2891 u128 128),(R (R Z6730 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4402,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u29 Z1509 29),(R Z5443 u86 86),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2384 45),(R Z5819 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3037,Z7020,Z3037,Z3037⟩⟩,⟨⟨Z990,Z4538,Z990,Z990⟩,⟨(R u100 Z1852 100),Z5527,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2574,Z6020,Z2574,Z2574⟩,⟨Z3319,(R (R Z7604 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1201,Z4706,Z1201,Z1201⟩,⟨Z2150,Z5638,Z2150,Z2150⟩,⟨(R Z2785 u86 86),(R Z6540 u40 40),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u79 Z340 79),Z4270,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1406,(R Z5391 u103 103),Z1406,Z1406⟩,⟨Z2271,(R Z5730 u103 103),Z2271,Z2271⟩,⟨Z2958,(R Z6821 u40 40),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),Z4443,(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u93 Z1583 93),(R Z5461 u86 86),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z5835 u103 103),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3060,(R (R Z7157 u64 64) u128 128),Z3060,Z3060⟩⟩,⟨⟨(R u28 Z1006 28),Z4602,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u100 Z1868 100),Z5557,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2612 113),Z6124,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3401,(R (R (R Z7666 u40 40) u64 64) u128 128),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u8 Z1221 8),Z4732,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2178,(R Z5655 u103 103),Z2178,Z2178⟩,⟨Z2820,(R (R Z6599 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨(R u65 Z440 65),Z4312,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5407,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u45 Z2306 45),Z5749,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2986,(R Z6909 u40 40),Z2986,Z2986⟩⟩,⟨⟨Z907,Z4468,Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5486 u86 86) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),Z5851,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7286 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z1038,(R Z4630 u103 103),Z1038,Z1038⟩,⟨Z1949,Z5574,Z1949,Z1949⟩,⟨(R Z2654 u36 36),(R Z6204 u40 40),(R Z2654 u36 36),(R Z2654 u36 36)⟩,⟨Z3505,(R (R Z7767 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R (R Z7832 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1154,Z4663,Z1154,Z1154⟩,⟨(R Z1998 u40 40),(R Z5600 u103 103),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2714 113),Z6356,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z218 u13 13),Z3848,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨(R u28 Z1311 28),(R Z5344 u103 103),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2215,(R Z5686 u103 103),Z2215,Z2215⟩,⟨Z2869,(R (R Z6672 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u12 Z515 12),(R Z4352 u86 86),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1495 93),(R Z5430 u86 86),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5807,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3016,Z6996,Z3016,Z3016⟩⟩,⟨⟨Z970,Z4520,Z970,Z970⟩,⟨Z1783,(R Z5506 u86 86),Z1783,Z1783⟩,⟨(R u49 Z2531 49),Z5872,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3232 u64 64),(R (R Z7511 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1181,Z4688,Z1181,Z1181⟩,⟨Z2107,(R Z5625 u103 103),Z2107,Z2107⟩,⟨Z2757,(R (R Z6448 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3882,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1357 u92 92),Z5367,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2245,Z5718,Z2245,Z2245⟩,⟨(R u49 Z2902 49),Z6750,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u12 Z580 12),Z4408,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1533 93),(R Z5448 u86 86),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2396 45),(R Z5823 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3043,Z7047,Z3043,Z3043⟩⟩,⟨⟨(R u28 Z994 28),Z4543,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u100 Z1856 100),Z5533,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2578 49),Z6039,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3328,(R (R Z7617 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3726,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1205,Z4712,Z1205,Z1205⟩,⟨Z2156,Z5642,Z2156,Z2156⟩,⟨Z2795,Z6552,Z2795,Z2795⟩⟩,⟨⟨(R u8 Z356 8),(R Z4284 u103 103),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1410 u92 92),(R Z5395 u103 103),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u100 Z2279 100),Z5735,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z2969,(R Z6857 u40 40),Z2969,Z2969⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4450,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u93 (R u79 Z1593 79) 93),(R Z5474 u86 86),(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨Z2472,Z5839,Z2472,Z2472⟩,⟨(R u28 Z3067 28),Z7222,(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨Z1016,Z4611,Z1016,Z1016⟩,⟨(R u45 Z1873 45),(R Z5561 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2616 113),Z6144,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3451,Z7676,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3771,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1245,(R Z5316 u86 86),Z1245,Z1245⟩,⟨Z2184,Z5660,Z2184,Z2184⟩,⟨(R Z2834 u103 103),(R Z6612 u40 40),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R Z455 u77 77),(R Z4320 u86 86),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u28 (R u12 Z1432 12) 28),Z5411,(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨(R u109 Z2315 109),(R Z5789 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2990,Z6920,Z2990,Z2990⟩⟩,⟨⟨Z929,Z4480,Z929,Z929⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5490 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),Z5856,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7331 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1042,(R Z4638 u103 103),Z1042,Z1042⟩,⟨Z1956,Z5578,Z1956,Z1956⟩,⟨Z2663,Z6220,Z2663,Z2663⟩,⟨Z3531,(R (R Z7786 u64 64) u128 128),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R (R Z7852 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1164,Z4668,Z1164,Z1164⟩,⟨(R Z2002 u40 40),Z5604,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2731,Z6384,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 Z1322 28),Z5351,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2224,Z5694,Z2224,Z2224⟩,⟨Z2876,Z6692,Z2876,Z2876⟩⟩,⟨⟨(R u79 Z551 79),(R Z4360 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1501 29),(R (R Z5435 u86 86) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),Z5811,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3028,Z7007,Z3028,Z3028⟩⟩,⟨⟨Z980,Z4526,Z980,Z980⟩,⟨(R Z1817 u103 103),Z5514,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),Z5980,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3237,(R (R Z7565 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3682,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1191,Z4695,Z1191,Z1191⟩,⟨(R u109 Z2121 109),(R Z5629 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2771,Z6468,Z2771,Z2771⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z3886,(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R u28 Z1368 28),Z5371,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u12 Z2252 12),Z5722,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u113 Z2927 113),Z6770,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4418,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1555 29),(R Z5452 u86 86),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),(R Z5827 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3048,(R (R Z7106 u64 64) u128 128),Z3048,Z3048⟩⟩,⟨⟨(R u28 Z998 28),Z4551,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u100 Z1860 100),Z5537,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2588 49),Z6076,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3337,(R Z7644 u40 40),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3738,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u8 Z1211 8),Z4720,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2161,Z5646,Z2161,Z2161⟩,⟨Z2802,(R (R Z6567 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4297,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5399,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R Z2291 u76 76),Z5740,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2975,Z6888,Z2975,Z2975⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4455,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5478 u86 86),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2482 u128 128),Z5843,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3081,(R (R Z7256 u64 64) u128 128),Z3081,Z3081⟩⟩,⟨⟨Z1022,Z4616,Z1022,Z1022⟩,⟨(R Z1920 u103 103),Z5566,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2633,Z6160,Z2633,Z2633⟩,⟨Z3456,Z7735,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5321 u86 86),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨Z2188,Z5673,Z2188,Z2188⟩,⟨(R Z2838 u103 103),(R (R (R Z6627 u40 40) u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R Z4328 u86 86),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u29 Z1472 29),Z5416,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2320 109),(R Z5793 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2994,Z6930,Z2994,Z2994⟩⟩,⟨⟨Z933,Z4495,Z933,Z933⟩,⟨(R Z1734 u36 36),(R Z5494 u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2518 113),Z5860,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3158,(R Z7372 u40 40),Z3158,Z3158⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4643 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1966,Z5582,Z1966,Z1966⟩,⟨Z2667,Z6244,Z2667,Z2667⟩,⟨Z3540,(R Z7803 u40 40),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1171,Z4676,Z1171,Z1171⟩,⟨Z2070,(R Z5617 u103 103),Z2070,Z2070⟩,⟨Z2743,Z6416,Z2743,Z2743⟩⟩,⟨⟨Z247,Z3874,Z247,Z247⟩,⟨Z1341,Z5356,Z1341,Z1341⟩,⟨Z2236,Z5700,Z2236,Z2236⟩,⟨(R Z2887 u128 128),(R (R Z6708 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4368 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1505 29),(R Z5439 u86 86),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2361 109),Z5815,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3032,(R Z7011 u40 40),Z3032,Z3032⟩⟩,⟨⟨Z985,Z4531,Z985,Z985⟩,⟨(R u100 Z1848 100),Z5518,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2555 113),Z6004,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R Z3261 u128 128),Z7588,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3704,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1197,Z4700,Z1197,Z1197⟩,⟨Z2136,Z5633,Z2136,Z2136⟩,⟨Z2781,Z6484,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z306 8),(R Z4256 u86 86),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1400,Z5385,Z1400,Z1400⟩,⟨(R u12 Z2261 12),(R Z5726 u103 103),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u113 Z2939 113),Z6806,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4434,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1568 29),(R Z5457 u86 86),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z5831 u103 103),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3052,(R (R Z7136 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z1002,Z4595,Z1002,Z1002⟩,⟨(R u100 Z1864 100),(R Z5551 u103 103),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2602 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3392,(R Z7660 u40 40),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3759,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1216,Z4726,Z1216,Z1216⟩,⟨Z2172,Z5650,Z2172,Z2172⟩,⟨Z2809,Z6580,Z2809,Z2809⟩⟩,⟨⟨(R u1 Z414 1),Z4304,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5403,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u45 Z2300 45),Z5745,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2982,Z6903,Z2982,Z2982⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4462,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1659,(R (R Z5482 u86 86) u103 103),Z1659,Z1659⟩,⟨(R u113 Z2506 113),Z5847,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7269 u40 40),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z1031,(R Z4623 u103 103),Z1031,Z1031⟩,⟨(R Z1945 u40 40),Z5570,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2650,Z6184,Z2650,Z2650⟩,⟨Z3495,(R (R (R Z7747 u40 40) u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3823,(R u12 (R u8 Z146 8) 12),(R u12 (R u8 Z146 8) 12)⟩,⟨(R u93 Z1287 93),(R Z5325 u86 86),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,Z5677,Z2199,Z2199⟩,⟨Z2844,Z6640,Z2844,Z2844⟩⟩,⟨⟨Z495,(R Z4336 u86 86),Z495,Z495⟩,⟨(R u93 Z1484 93),(R Z5422 u86 86),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5797,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z2998,(R (R Z6958 u64 64) u128 128),Z2998,Z2998⟩⟩,⟨⟨Z954,Z4504,Z954,Z954⟩,⟨(R u100 Z1750 100),(R Z5498 u86 86),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2523 49),Z5864,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3201,(R (R Z7387 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z1111,(R Z4648 u103 103),Z1111,Z1111⟩,⟨Z1971,Z5587,Z1971,Z1971⟩,⟨(R u100 Z2671 100),(R Z6264 u40 40),(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3591,(R Z7812 u40 40),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3614,(R (R Z7826 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z1121,Z4659,Z1121,Z1121⟩,⟨Z1976,Z5594,Z1976,Z1976⟩,⟨(R u49 Z2682 49),Z6284,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3831,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1307,Z5337,Z1307,Z1307⟩,⟨Z2212,(R Z5682 u103 103),Z2212,Z2212⟩,⟨(R (R Z2865 u40 40) u64 64),Z6656,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4345 u86 86),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1490 93),(R Z5427 u86 86),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5804,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3007,(R Z6974 u40 40),Z3007,Z3007⟩⟩,⟨⟨Z967,Z4512,Z967,Z967⟩,⟨Z1756,(R Z5503 u86 86),Z1756,Z1756⟩,⟨(R u49 Z2528 49),Z5869,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3208 u128 128),Z7495,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1178,Z4684,Z1178,Z1178⟩,⟨(R u45 Z2090 45),Z5622,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2751,Z6436,Z2751,Z2751⟩⟩,⟨⟨(R u8 Z263 8),Z3879,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R Z1354 u92 92),Z5364,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2241,Z5705,Z2241,Z2241⟩,⟨(R Z2892 u128 128),Z6736,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u12 Z574 12),Z4403,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5445 u86 86),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2385 45),(R Z5820 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3038,(R (R Z7021 u64 64) u128 128),Z3038,Z3038⟩⟩,⟨⟨(R u28 Z991 28),Z4539,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u100 Z1853 100),Z5528,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2575,Z6024,Z2575,Z2575⟩,⟨Z3320,(R Z7606 u40 40),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1202,Z4707,Z1202,Z1202⟩,⟨Z2151,Z5639,Z2151,Z2151⟩,⟨(R Z2786 u86 86),Z6544,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u79 Z343 79),Z4272,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1407 u92 92),(R Z5392 u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u100 Z2273 100),(R Z5731 u103 103),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z2959,Z6823,Z2959,Z2959⟩⟩,⟨⟨(R u80 (R u79 Z759 79) 80),Z4444,(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨(R u93 Z1590 93),(R Z5462 u86 86),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z5836 u103 103),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨(R u28 Z3061 28),(R (R Z7169 u64 64) u128 128),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R u28 Z1007 28),Z4603,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u100 Z1869 100),Z5558,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u113 Z2613 113),Z6132,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3405,Z7667,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1232,(R Z5313 u86 86),Z1232,Z1232⟩,⟨Z2180,Z5657,Z2180,Z2180⟩,⟨Z2822,(R (R Z6600 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z441 65),(R Z4314 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u28 (R u12 Z1429 12) 28),Z5408,(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5750,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2987,Z6910,Z2987,Z2987⟩⟩,⟨⟨Z923,Z4470,Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5487 u86 86) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),Z5852,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3105,(R (R Z7291 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z1039 u92 92),(R Z4631 u103 103),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1950 u40 40),Z5575,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2659,Z6207,Z2659,Z2659⟩,⟨Z3506,(R Z7771 u40 40),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R (R Z7841 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1155,Z4664,Z1155,Z1155⟩,⟨(R Z1999 u40 40),Z5601,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u113 Z2719 113),Z6364,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3850,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1315,Z5347,Z1315,Z1315⟩,⟨Z2219,Z5688,Z2219,Z2219⟩,⟨Z2870,Z6676,Z2870,Z2870⟩⟩,⟨⟨(R u12 Z521 12),(R Z4354 u86 86),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1497 93),(R Z5431 u86 86),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2337 45),Z5808,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3018,(R (R Z7000 u64 64) u128 128),Z3018,Z3018⟩⟩,⟨⟨Z971,(R Z4522 u103 103),Z971,Z971⟩,⟨(R Z1788 u36 36),(R Z5507 u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2532 49),Z5964,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3233 u64 64),(R (R (R Z7545 u40 40) u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1184,Z4691,Z1184,Z1184⟩,⟨(R u109 Z2110 109),(R Z5626 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2762,Z6456,Z2762,Z2762⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3883,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1358,Z5368,Z1358,Z1358⟩,⟨(R u12 Z2246 12),Z5719,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u49 Z2907 49),Z6751,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z4410,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨(R (R Z1552 u78 78) u86 86),(R Z5449 u86 86),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨(R u109 Z2409 109),(R Z5824 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3044,(R (R Z7067 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨Z995,Z4546,Z995,Z995⟩,⟨(R u100 Z1857 100),(R Z5534 u103 103),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2579 49),Z6068,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3331,(R (R Z7622 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z88,Z88⟩,⟨(R u8 Z1207 8),Z4714,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2157,Z5643,Z2157,Z2157⟩,⟨Z2796,Z6556,Z2796,Z2796⟩⟩,⟨⟨(R u8 Z359 8),Z4294,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1411 u92 92),(R Z5396 u103 103),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2280,Z5736,Z2280,Z2280⟩,⟨Z2970,(R (R (R Z6862 u40 40) u64 64) u128 128),Z2970,Z2970⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4451,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),(R Z5475 u86 86),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2474 80),Z5840,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u28 Z3068 28),(R (R Z7237 u64 64) u128 128),(R u28 Z3068 28),(R u28 Z3068 28)⟩⟩,⟨⟨Z1018,Z4612,Z1018,Z1018⟩,⟨(R u109 Z1905 109),(R Z5563 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),Z6148,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3452,(R (R Z7677 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1248 u72 72) u86 86),(R Z5318 u86 86),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨Z2185,Z5661,Z2185,Z2185⟩,⟨Z2835,(R Z6616 u40 40),Z2835,Z2835⟩⟩,⟨⟨Z459,(R Z4325 u86 86),Z459,Z459⟩,⟨(R u28 (R u12 Z1433 12) 28),Z5412,(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨(R u109 Z2316 109),(R Z5790 u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2991,Z6923,Z2991,Z2991⟩⟩,⟨⟨(R Z930 u86 86),Z4488,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1712,(R Z5491 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2515 113),Z5857,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7342 u64 64) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4639 u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1957,Z5579,Z1957,Z1957⟩,⟨(R u100 Z2664 100),Z6224,(R u100 Z2664 100),(R u100 Z2664 100)⟩,⟨Z3533,(R Z7799 u40 40),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1165,Z4671,Z1165,Z1165⟩,⟨Z2003,Z5605,Z2003,Z2003⟩,⟨Z2734,(R (R Z6400 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u28 Z1323 28),Z5352,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2225,Z5696,Z2225,Z2225⟩,⟨Z2879,Z6696,Z2879,Z2879⟩⟩,⟨⟨(R u79 Z555 79),(R Z4362 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1502 29),(R Z5436 u86 86),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z5812,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3029,(R (R Z7008 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨Z982,Z4527,Z982,Z982⟩,⟨(R u100 Z1845 100),Z5515,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2552 113),Z5984,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3258 u128 128),(R Z7570 u40 40),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,Z4696,Z1193,Z1193⟩,⟨(R u109 Z2122 109),(R Z5630 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2772,Z6472,Z2772,Z2772⟩⟩,⟨⟨Z300,Z3938,Z300,Z300⟩,⟨(R u28 Z1369 28),Z5372,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2254,Z5723,Z2254,Z2254⟩,⟨(R u113 Z2928 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4420,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1557 29),(R Z5453 u86 86),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u79 Z2421 79) 109),(R Z5828 u103 103),(R u109 (R u79 Z2421 79) 109),(R u109 (R u79 Z2421 79) 109)⟩,⟨Z3049,(R Z7110 u40 40),Z3049,Z3049⟩⟩,⟨⟨Z999,Z4552,Z999,Z999⟩,⟨(R u100 Z1861 100),Z5538,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u49 Z2589 49),Z6080,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3339,(R (R Z7651 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1212,Z4722,Z1212,Z1212⟩,⟨Z2165,Z5647,Z2165,Z2165⟩,⟨Z2804,(R (R Z6568 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4298,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u28 Z1417 28),Z5400,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u45 Z2297 45),Z5741,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2976,Z6889,Z2976,Z2976⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4458,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1640 80),(R Z5479 u86 86),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2490 49),Z5844,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3086,(R Z7265 u40 40),Z3086,Z3086⟩⟩,⟨⟨Z1025,Z4618,Z1025,Z1025⟩,⟨Z1924,Z5567,Z1924,Z1924⟩,⟨Z2639,Z6164,Z2639,Z2639⟩,⟨Z3458,(R Z7742 u40 40),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,(R Z5322 u86 86),Z1254,Z1254⟩,⟨Z2189,Z5674,Z2189,Z2189⟩,⟨(R Z2839 u103 103),(R (R (R Z6628 u40 40) u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4333 u86 86),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u29 Z1474 29),(R Z5418 u86 86),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R Z5794 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2995,(R (R Z6931 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R Z934 u86 86),Z4499,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R Z1735 u36 36),(R Z5495 u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2519 113),Z5861,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3181 u64 64),(R Z7373 u40 40),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z1091 u86 86),(R Z4644 u103 103),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1967,Z5584,Z1967,Z1967⟩,⟨(R u100 Z2668 100),Z6248,(R u100 Z2668 100),(R u100 Z2668 100)⟩,⟨Z3543,(R (R (R Z7807 u40 40) u64 64) u128 128),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3642,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1172,Z4677,Z1172,Z1172⟩,⟨(R u100 Z2073 100),Z5618,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2747,(R Z6420 u40 40),Z2747,Z2747⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z3875,(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨Z1342,Z5357,Z1342,Z1342⟩,⟨Z2237,Z5701,Z2237,Z2237⟩,⟨(R Z2888 u128 128),(R (R Z6712 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u12 Z567 12),Z4378,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z5440 u86 86),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2363 109),Z5816,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3033,(R Z7012 u40 40),Z3033,Z3033⟩⟩,⟨⟨Z986,Z4532,Z986,Z986⟩,⟨(R u100 Z1849 100),Z5521,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2556 113),Z6008,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3263,(R Z7589 u40 40),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1198,Z4702,Z1198,Z1198⟩,⟨Z2138,Z5634,Z2138,Z2138⟩,⟨(R Z2782 u86 86),Z6488,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u8 Z307 8),Z4260,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1401,Z5388,Z1401,Z1401⟩,⟨(R Z2263 u36 36),(R Z5727 u103 103),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z2942,Z6809,Z2942,Z2942⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),Z4436,(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u93 Z1580 93),(R Z5458 u86 86),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z5832 u103 103),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3054,(R Z7137 u40 40),Z3054,Z3054⟩⟩,⟨⟨(R u28 Z1003 28),Z4596,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u100 Z1865 100),Z5552,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u113 Z2603 113),Z6104,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3393,(R Z7661 u40 40),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u8 Z1217 8),Z4727,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2174,Z5651,Z2174,Z2174⟩,⟨Z2815,Z6584,Z2815,Z2815⟩⟩,⟨⟨(R u1 Z415 1),Z4306,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u28 (R u12 Z1423 12) 28),Z5404,(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨(R u45 Z2302 45),Z5746,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2983,Z6904,Z2983,Z2983⟩⟩,⟨⟨Z883,Z4464,Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5483 u86 86) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),Z5848,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (R Z7271 u40 40) u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z1034,(R Z4624 u103 103),Z1034,Z1034⟩,⟨(R Z1946 u40 40),Z5571,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2651 u36 36),Z6188,(R Z2651 u36 36),(R Z2651 u36 36)⟩,⟨Z3496,(R (R Z7753 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3826,(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u93 Z1292 93),(R Z5326 u86 86),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2203,Z5678,Z2203,Z2203⟩,⟨Z2847,Z6644,Z2847,Z2847⟩⟩,⟨⟨Z505,(R (R Z4338 u86 86) u103 103),Z505,Z505⟩,⟨(R u93 Z1485 93),(R (R Z5423 u86 86) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,Z5799,Z2329,Z2329⟩,⟨Z2999,Z6959,Z2999,Z2999⟩⟩,⟨⟨Z957,Z4506,Z957,Z957⟩,⟨(R u100 Z1751 100),(R Z5499 u86 86),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2524 49),Z5865,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3202,(R (R Z7394 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z1114,Z4651,Z1114,Z1114⟩,⟨Z1972,Z5589,Z1972,Z1972⟩,⟨Z2672,Z6268,Z2672,Z2672⟩,⟨Z3593,(R (R (R Z7814 u40 40) u64 64) u128 128),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31951 ok31951)
