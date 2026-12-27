import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s37525 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424553) (lf 9002983966861419020308) (lf 57349)) (node (lf 125905692598437) (lf 13690830864) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094009373) (lf 9298167918430513791028) (lf 4094009373) (lf 4094009373)) (node (lf 7852564517) (lf 1107986673805738040) (lf 7852564517) (lf 7852564517))) (node (node (lf 92368171745412) (lf 3178857) (lf 8560181053094384680996) (lf 92368171745412)) (node (lf 128104447385737) (lf 10469670940) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 16107044948) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091627) (lf 9076428662987640897544) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44533509398541) (lf 1008898686447255592) (lf 1099005860212703312) (lf 44533509398541)) (node (lf 35737416622121) (lf 810740297540993064) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308438262711230484) (lf 1130537656284774412) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16443662515) (lf 1062924286098538504) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825377289) (lf 1135039058432458864) (lf 3825377289) (lf 3825377289)) (node (lf 135802505339063) (lf 9298077842039919706156) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728715) (lf 137999715532836) (lf 1728715) (lf 1728715)) (node (lf 1024065) (lf 9076861010750892507148) (lf 1024065) (lf 1024065)))) (node (node (node (lf 729663413244969092) (lf 3473717) (lf 747680004737122326) (lf 729663413244969092)) (node (lf 88859811084653856798556166) (lf 86871887822876) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1581121) (lf 117659958689846) (lf 1581121) (lf 1581121)) (node (lf 7986864231) (lf 118757658394704) (lf 7986864231) (lf 7986864231))) (node (node (lf 1155085) (lf 3187075) (lf 1044926379994775590) (lf 1155085)) (node (lf 8633859947400709554314) (lf 9297933719155262193694) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947084) (lf 747682759421771784) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167084) (lf 8559955857719852957704) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7748434236364146507923) (lf 1080959579020197934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 91882494649641645491159056) (lf 7896107275837910876200) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311441649815) (lf 972862741193359374) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513980596) (lf 7969633027961332547596) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1269907) (lf 900806791724777488) (lf 1269907) (lf 1269907)) (node (lf 3825655861) (lf 100067235512366) (lf 3825655861) (lf 3825655861)) (node (lf 8389369885) (lf 137999849750566) (lf 8389369885) (lf 8389369885)) (node (lf 3178761) (lf 7969732108252646506510) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1351813) (lf 3227975) (lf 972859988790345750) (lf 1351813)) (node (lf 8486322021408760414342) (lf 8855211860285916020764) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15302492292) (lf 117660629778496) (lf 15302492292) (lf 15302492292)) (node (lf 9076870068535266164902) (lf 1130537661385048152) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835717) (lf 105557613084688) (lf 118753162035248) (lf 112711552835717)) (node (lf 130303739076749) (lf 109961766567966) (lf 130303739076749) (lf 130303739076749)) (node (lf 122059348295822) (lf 1130534357481406472) (lf 122059348295822) (lf 122059348295822)) (node (lf 16040911023) (lf 8781388844198808289288) (lf 16040911023) (lf 16040911023))) (node (node (lf 98966516703364) (lf 105564055699520) (lf 98966516703364) (lf 98966516703364)) (node (lf 93089501971846011145191444) (lf 123156577386536) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5973401673) (lf 1130512368053829652) (lf 5973401673) (lf 5973401673)) (node (lf 7986913337) (lf 8559964867118130970636) (lf 7986913337) (lf 7986913337))) (node (node (lf 10551960982613777399830) (lf 864785690750451728) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 106115288719529) (lf 8265105211006091182126) (lf 106115288719529) (lf 106115288719529)) (node (lf 14967038111) (lf 1130538757541249062) (lf 14967038111) (lf 14967038111)) (node (lf 3457297) (lf 891790796914212878) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134610055) (lf 3539285) (lf 9076545771971115532324) (lf 10134610055)) (node (lf 31338833158153) (lf 100066027552796) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852103) (lf 1008918473160163404) (lf 48933703852103) (lf 48933703852103)) (node (lf 1080992019110232232) (lf 1130538762238869612) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 96217938911371) (lf 963856087936163868) (lf 9076861034940148318264) (lf 96217938911371)) (node (lf 131403384971431) (lf 7084324435803647606824) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396644407632368042000) (lf 828747552983023628) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 62129722499121) (lf 1098953083654111240) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 100615985488007) (lf 1080976071694614604) (lf 100615985488007) (lf 100615985488007)) (node (lf 1098979476296319124) (lf 8264961094718503436332) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 761939) (lf 137998776008726) (lf 761939) (lf 761939)) (node (lf 7047159865) (lf 1098955282677366796) (lf 7047159865) (lf 7047159865))) (node (node (lf 15033958556) (lf 900819985864507408) (lf 15033958556) (lf 15033958556)) (node (lf 1564843) (lf 9298023803242437673012) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 138005084799024) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 7969732111551181389844) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 90119) (lf 3440941) (lf 9076843000750429503508) (lf 90119)) (node (lf 6641602578041397330052) (lf 688144) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592311) (lf 8265006136212335362102) (lf 4362592311) (lf 4362592311)) (node (lf 15638241445) (lf 972886381565771846) (lf 15638241445) (lf 15638241445))) (node (node (lf 109962438189190) (lf 3342697) (lf 1071946878650286116) (lf 109962438189190)) (node (lf 1044928033423917192) (lf 9298239962830412316700) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107668906121) (lf 138552827412566) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127639725) (lf 6789041405042750504968) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10035389090457605750796) (lf 783720904101576748) (lf 9003056061838852423768) (lf 10035389090457605750796)) (node (lf 62126769446959) (lf 7084369471799921393704) (lf 62126769446959) (lf 62126769446959)) (node (lf 65426780905495) (lf 1130485979371716622) (lf 65426780905495) (lf 65426780905495)) (node (lf 9224480056519836713138) (lf 8560262102494514708488) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1261038683465875464) (lf 16912769148) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 100617327796375) (lf 8855446056262632734764) (lf 100617327796375) (lf 100617327796375)) (node (lf 1663131) (lf 1130512369127571492) (lf 1663131) (lf 1663131)) (node (lf 925761) (lf 666610815545278478) (lf 925761) (lf 925761)))) (node (node (node (lf 2483101701) (lf 3359035) (lf 9076545764274534137878) (lf 2483101701)) (node (lf 96218610196615) (lf 7527028272577902870556) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953567416) (lf 131953610063926) (lf 12953567416) (lf 12953567416)) (node (lf 7986798631) (lf 129752774836304) (lf 7986798631) (lf 7986798631))) (node (node (lf 24740152582149) (lf 3441021) (lf 828753596270444582) (lf 24740152582149)) (node (lf 59926672416805) (lf 810734799982854174) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980237) (lf 828747552714588168) (lf 13758980237) (lf 13758980237)) (node (lf 9298240007367613317292) (lf 6789077433839769534472) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 29139004465171) (lf 1080962877555081268) (lf 29139004465171) (lf 29139004465171)) (node (lf 12282405043) (lf 8265060171711282511912) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 1130534357884059662) (lf 135804116066455) (lf 135804116066455)) (node (lf 13798700558169410289718) (lf 666609713886167052) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10478020865789331144716) (lf 774711497837576208) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 3825655849) (lf 8855301942174068244526) (lf 3825655849) (lf 3825655849)) (node (lf 16980353229) (lf 1130512369261789222) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 9002749776382260445198) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3408201) (lf 9003056025554968707094) (lf 2617319431)) (node (lf 31338833174565) (lf 7895990175650529263644) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736542807803314182) (lf 138551351017536) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047028777) (lf 1071984265065775208) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828891447050372) (lf 138549404860432) (lf 135247849717808) (lf 918828891447050372)) (node (lf 1062944631225090188) (lf 112160789856286) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1071978770662473870) (lf 1130538755527983112) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 62129856946225) (lf 7305658325498614562824) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080563207) (lf 1080969474624847936) (lf 2080563207) (lf 2080563207)) (node (lf 101716973740197) (lf 7084333445201925619756) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973385289) (lf 1130531059751780372) (lf 5973385289) (lf 5973385289)) (node (lf 7986815065) (lf 6789140486433576091660) (lf 7986815065) (lf 7986815065))) (node (node (lf 14966579351) (lf 11543085072) (lf 14966579351) (lf 14966579351)) (node (lf 101717040857256) (lf 123156980039726) (lf 101717040857256) (lf 101717040857256)) (node (lf 6510288977) (lf 138001997414448) (lf 6510288977) (lf 6510288977)) (node (lf 3277079) (lf 1107963581578215438) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355901063) (lf 3473751) (lf 972867685371478052) (lf 13355901063)) (node (lf 57728186064937) (lf 9298023790048298139676) (lf 57728186064937) (lf 57728186064937)) (node (lf 48933166964745) (lf 8855446073854818779212) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726091) (lf 1108019659154571380) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671480967) (lf 10469531676) (lf 1098987168514834502) (lf 10671480967)) (node (lf 131403384938639) (lf 8855211866882985787432) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901350691461164236816) (lf 1130512367516958732) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7583965233) (lf 7969822176946659196936) (lf 7583965233) (lf 7583965233))) (node (node (lf 819742003734659206) (lf 13690830915) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 31339772698647) (lf 8265006130714777223212) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007711) (lf 85222218137622) (lf 1007711) (lf 1007711)) (node (lf 2072827) (lf 8560117989505461846028) (lf 2072827) (lf 2072827))) (node (node (lf 1368227) (lf 963875879145439248) (lf 1368227) (lf 1368227)) (node (lf 1466523) (lf 9298059832039456702516) (lf 1466523) (lf 1466523)) (node (lf 1925351) (lf 1130512370469748792) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 81369229557780) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 738672805482364950) (lf 1204357)) (node (lf 8412526040113556504708) (lf 16107044880) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228309023) (lf 8265060179407863906358) (lf 4228309023) (lf 4228309023)) (node (lf 2007269) (lf 1062958374113345606) (lf 2007269) (lf 2007269))) (node (node (lf 80396297311661228071944203) (lf 3260783) (lf 8781623046772594769956) (lf 80396297311661228071944203)) (node (lf 1400875) (lf 6641584558137745408030) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 10402881584) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091597) (lf 5534689829625983565832) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1543675923) (lf 918828892922937388) (lf 9076861061328427384936) (lf 1543675923)) (node (lf 62125695672361) (lf 8855256902879259574312) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215052822) (lf 1130494775464869902) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7852433461) (lf 9003056017858387312648) (lf 7852433461) (lf 7852433461))) (node (node (lf 1261056277933621256) (lf 774704900767711248) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 7010591510958326464662) (lf 138550008840236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321741) (lf 1044925283906158628) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 6789077437138304417806) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 1098960780235505686) (lf 10000343173)) (node (lf 127004935774343) (lf 9297915703657241051164) (lf 127004935774343) (lf 127004935774343)) (node (lf 15369609417) (lf 7896125303430559924288) (lf 15369609417) (lf 15369609417)) (node (lf 15638257863) (lf 138005084799056) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217805837) (lf 3383707) (lf 1044926379995037734) (lf 42334217805837)) (node (lf 90671650296583557193433100) (lf 7084369466302363254814) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15906480269) (lf 85221278613512) (lf 15906480269) (lf 15906480269)) (node (lf 1648379043718709294) (lf 9076473698983914684424) (lf 1648379043718709294) (lf 1648379043718709294))) (node (node (lf 46732801187861) (lf 12080144436) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308953267) (lf 1080956277062533160) (lf 16308953267) (lf 16308953267)) (node (lf 9076770979996205891734) (lf 738675560972320788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805928259766) (lf 8559955859918876213260) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 85837127663780156267462668) (lf 900812289282998288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 3825639465) (lf 109962840309806) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 1130522264866586662) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 78070694674446) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 9076897045045469675542) (lf 4764852231)) (node (lf 26940786663433) (lf 7379508363183486566428) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503794375) (lf 1135017065582329928) (lf 15503794375) (lf 15503794375)) (node (lf 128108608430249) (lf 1130538761970434152) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1171471) (lf 548880) (lf 1108016358136594480) (lf 1171471)) (node (lf 61026184060967) (lf 8855401012569777553438) (lf 61026184060967) (lf 61026184060967)) (node (lf 62128917192781) (lf 698140415009931276) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211025) (lf 8781397851398063046664) (lf 7584211025) (lf 7584211025))) (node (node (lf 5838921751) (lf 12885450816) (lf 5838921751) (lf 5838921751)) (node (lf 134702322573477) (lf 8855220876281263800364) (lf 134702322573477) (lf 134702322573477)) (node (lf 729161) (lf 1130534358286712852) (lf 729161) (lf 729161)) (node (lf 958553) (lf 8560027917512914272268) (lf 958553) (lf 958553))) (node (node (lf 12953313437) (lf 11677319184) (lf 12953313437) (lf 12953313437)) (node (lf 499763) (lf 7084369478396991160372) (lf 499763) (lf 499763)) (node (lf 123709958095064) (lf 138003205521456) (lf 123709958095064) (lf 123709958095064)) (node (lf 3473689) (lf 6789077440436839301140) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1140924423) (lf 3539291) (lf 1098968476816900132) (lf 1140924423)) (node (lf 101716168335525) (lf 918820091528314908) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874249) (lf 138552156323916) (lf 57729796874249) (lf 57729796874249)) (node (lf 9224444023324234301610) (lf 5534653800828964536328) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9346855575561) (lf 819744752982736926) (lf 9003056051943247773766) (lf 9346855575561)) (node (lf 1071952929991475342) (lf 7379481348182792060968) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 972854493581082636) (lf 14430134419) (lf 14430134419)) (node (lf 132507124990184) (lf 9076626821371245559816) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 963870386419851398) (lf 1335380) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 65424633159703) (lf 900814489111822380) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 1062934734277804054) (lf 1810643) (lf 1810643)) (node (lf 8389566573) (lf 972854491232206860) (lf 8389566573) (lf 8389566573))) (node (node (lf 29140078370853) (lf 12885426192) (lf 29140078370853) (lf 29140078370853)) (node (lf 2056347) (lf 8265060178308352278580) (lf 2056347) (lf 2056347)) (node (lf 1925283) (lf 1130522266074546232) (lf 1925283) (lf 1925283)) (node (lf 3227941) (lf 828743700665794580) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3309873) (lf 7969732112650693017622) (lf 1335431)) (node (lf 30239724199943) (lf 6641539521041959993372) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953575583) (lf 1135007169977679926) (lf 12953575583) (lf 12953575583)) (node (lf 7449944167) (lf 1098987171132375110) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476787339) (lf 3539313) (lf 9076870031144286797860) (lf 11476787339)) (node (lf 11611234443) (lf 8855193846986918133790) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 698139315229851656) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590573) (lf 6789068426640514777096) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161191059) (lf 1135001675037114412) (lf 14161191059) (lf 14161191059)) (node (lf 35737416572945) (lf 8265006128515753967656) (lf 35737416572945) (lf 35737416572945)) (node (lf 122610110881991) (lf 891797947900542990) (lf 122610110881991) (lf 122610110881991)) (node (lf 138554908754148) (lf 6051171644292049518604) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 221203) (lf 10469212176) (lf 221203) (lf 221203)) (node (lf 9076653869361651826838) (lf 7527091332868290822190) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369941) (lf 1071946881670430756) (lf 8389369941) (lf 8389369941)) (node (lf 3326211) (lf 738668407435853838) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 7969822184643240591382) (lf 11074117765)) (node (lf 127005875298439) (lf 7379472334386467536924) (lf 127005875298439) (lf 127005875298439)) (node (lf 15302492360) (lf 963875879145603136) (lf 15302492360) (lf 15302492360)) (node (lf 16040911015) (lf 1130531064315183192) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093899) (lf 94568939094032) (lf 1044936275599491120) (lf 112710479093899)) (node (lf 90673421238059478307602444) (lf 100066161770526) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040681615) (lf 1044920334828765192) (lf 16040681615) (lf 16040681615)) (node (lf 16175194343) (lf 7305649318299359805448) (lf 16175194343) (lf 16175194343))) (node (node (lf 85771907383428) (lf 12215148598) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339638464533) (lf 8855401018067335692328) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348821) (lf 85222083657748) (lf 53332287348821) (lf 53332287348821)) (node (lf 1112522164304265398) (lf 675616913140924428) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 990878240020267148) (lf 11274616848) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 532537) (lf 1008901980485746734) (lf 532537) (lf 532537)) (node (lf 15101321431) (lf 1130533259983028262) (lf 15101321431) (lf 15101321431)) (node (lf 3326223) (lf 1107963581577953294) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9597689991) (lf 3391829) (lf 747687703466000420) (lf 9597689991)) (node (lf 57727112241161) (lf 8264952078723155656732) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503909063) (lf 9298239987019668127816) (lf 15503909063) (lf 15503909063)) (node (lf 132506789159081) (lf 1130537662727225452) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9961448974183116652550) (lf 900805692213452828) (lf 1044936275599687736) (lf 9961448974183116652550)) (node (lf 61026049777679) (lf 9298239963929923944478) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750363153) (lf 1130494775330652172) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129722695761) (lf 972852292208689160) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 84023517546408279781031942) (lf 1135017065582231619) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 134702591025301) (lf 7896017206044386557996) (lf 134702591025301) (lf 134702591025301)) (node (lf 14564376776) (lf 747682760361295894) (lf 14564376776) (lf 14564376776)) (node (lf 7852466233) (lf 828739301008605196) (lf 7852466233) (lf 7852466233))) (node (node (lf 12886196380) (lf 98961684070416) (lf 12886196380) (lf 12886196380)) (node (lf 1007679) (lf 7379562419573154644020) (lf 1007679) (lf 1007679)) (node (lf 843843) (lf 138004547862576) (lf 843843) (lf 843843)) (node (lf 3391773) (lf 6125057704176870785044) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4899282953) (lf 3440993) (lf 7969822192339821985828) (lf 4899282953)) (node (lf 128105521160359) (lf 112160655638556) (lf 128105521160359) (lf 128105521160359)) (node (lf 15638012103) (lf 1080987063388209236) (lf 15638012103) (lf 15638012103)) (node (lf 62129722466349) (lf 7969624018563054534664) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 44531361898505) (lf 10603749406) (lf 1044953867785797712) (lf 44531361898505)) (node (lf 26941189365801) (lf 9297942731852075089960) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308438262711230546) (lf 1130533258238197772) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16175169768) (lf 9002902895471056437256) (lf 16175169768) (lf 16175169768))) (node (node (lf 5972877333) (lf 14362001475) (lf 5972877333) (lf 5972877333)) (node (lf 101717107957911) (lf 918828887621337132) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827027) (lf 1130538756467507222) (lf 1827027) (lf 1827027)) (node (lf 139105000063196) (lf 1107962482066587660) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 88255274378863047984037892) (lf 1080973869248479248) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362575901) (lf 12080283700) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 1130533261190987832) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 8560181044298291658772) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90117) (lf 3457321) (lf 9076770943156391444500) (lf 90117)) (node (lf 99517145063557) (lf 117653516222480) (lf 99517145063557) (lf 99517145063557)) (node (lf 8389107757) (lf 123157382692916) (lf 8389107757) (lf 8389107757)) (node (lf 15906709733) (lf 1130538758749208632) (lf 15906709733) (lf 15906709733))) (node (node (lf 109960357789828) (lf 3211625) (lf 972867685371740196) (lf 109960357789828)) (node (lf 128105521160329) (lf 117658213859356) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638143177) (lf 16912449620) (lf 15638143177) (lf 15638143177)) (node (lf 132507057873101) (lf 5460875831733246869512) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44533509398537) (lf 1008898681950724136) (lf 1108013059601662032) (lf 44533509398537)) (node (lf 26941189333009) (lf 8264952085320225423400) (lf 26941189333009) (lf 26941189333009)) (node (lf 1761367) (lf 1107970729880502284) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 1071931485487497224) (lf 16577880275) (lf 16577880275))) (node (node (lf 5972860937) (lf 1135039055815114819) (lf 5972860937) (lf 5972860937)) (node (lf 101717107859607) (lf 112161729380396) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056403) (lf 828752501791981604) (lf 2056403) (lf 2056403)) (node (lf 8389533793) (lf 6051198666989325418510) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1089541) (lf 3506485) (lf 6789149499130388987926) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 6346436651858344083484) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362543153) (lf 8855446061760190873654) (lf 4362543153) (lf 4362543153)) (node (lf 7449927751) (lf 138003205521488) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740152582155) (lf 3219847) (lf 1071947978161651750) (lf 24740152582155)) (node (lf 1417261) (lf 94568603549726) (lf 1417261) (lf 1417261)) (node (lf 12249124504285601153036) (lf 1130494775062216712) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8855504637150434525356) (lf 9002677715489687502856) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1220629) (lf 11678277678) (lf 1220629) (lf 1220629)) (node (lf 91882494649641645356941328) (lf 8265042157312772997160) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 135804250415255) (lf 1044920335231418382) (lf 135804250415255) (lf 135804250415255)) (node (lf 138554908639412) (lf 9076437672385918910476) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1269899) (lf 918821190502694928) (lf 1269899) (lf 1269899)) (node (lf 3825655861) (lf 864786791604420654) (lf 3825655861) (lf 3825655861)) (node (lf 15101305037) (lf 828753601303609382) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 8560027918612425900046) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3260743) (lf 1062931982679932950) (lf 1105927)) (node (lf 8486322024707295297670) (lf 94568469331996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 123158187999296) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1130538760896692312) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 109955995164688) (lf 127550328799280) (lf 112711552966797)) (node (lf 95119165653132) (lf 8265060166213724373022) (lf 95119165653132) (lf 95119165653132)) (node (lf 130855441318030) (lf 1098963530357309448) (lf 130855441318030) (lf 130855441318030)) (node (lf 1080995317913796782) (lf 9076536749378697986056) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1237015) (lf 105558753960000) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337380) (lf 9298239969427482083368) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 729175) (lf 85222083919892) (lf 729175) (lf 729175)) (node (lf 974953) (lf 8707538819708075819020) (lf 974953) (lf 974953))) (node (node (lf 10551960982613777399822) (lf 918828887084204048) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288703145) (lf 117659421818926) (lf 106115288703145) (lf 106115288703145)) (node (lf 1826975) (lf 101165472088112) (lf 1826975) (lf 1826975)) (node (lf 3490065) (lf 972855590743834638) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 828752495148138532) (lf 11208351879)) (node (lf 57728185999397) (lf 864776895999770652) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874311) (lf 1135019264605585484) (lf 57729796874311) (lf 57729796874311)) (node (lf 1080992018976014504) (lf 1130537662861443182) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 10671480971) (lf 1134996726765027356) (lf 972886377069412422) (lf 10671480971)) (node (lf 131403384971407) (lf 7379472340983537303592) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396716465226405969936) (lf 1130504670935449612) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7584161873) (lf 1107960283043069960) (lf 7584161873) (lf 7584161873))) (node (node (lf 118208171532423) (lf 1080976068271767619) (lf 118208171532423) (lf 118208171532423)) (node (lf 1098977826827436180) (lf 100067101294636) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 761931) (lf 1130504671606538262) (lf 761931) (lf 761931)) (node (lf 1024123) (lf 1107962482066325516) (lf 1024123) (lf 1024123))) (node (node (lf 303139) (lf 918834384642424848) (lf 303139) (lf 303139)) (node (lf 1564827) (lf 105565196386356) (lf 1564827) (lf 1564827)) (node (lf 1925349) (lf 135250333057072) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 747678905225494548) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 9076861015148939018260) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 1080981565829988368) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592303) (lf 105565330604086) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 1130522267014070342) (lf 16443613413) (lf 16443613413))) (node (node (lf 109962438189188) (lf 3244397) (lf 1098968476817162276) (lf 109962438189188)) (node (lf 8560118005452542083208) (lf 131951865233436) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044953874296258696) (lf 131956428636256) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 139104396091621) (lf 639585919246123016) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10035389090457605750792) (lf 864785697394393132) (lf 9076843038133824847960) (lf 10035389090457605750792)) (node (lf 62125695688721) (lf 7527091329569755938856) (lf 62125695688721) (lf 62125695688721)) (node (lf 103366625961301253300994070) (lf 738675560569667598) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2007157) (lf 9002983960264349253640) (lf 2007157) (lf 2007157))) (node (node (lf 1261056275651919880) (lf 16912449603) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 135801968418967) (lf 9298167914032467279916) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956932425629850) (lf 90170356006948) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 794689) (lf 7969660050658608447502) (lf 794689) (lf 794689)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 828744798566744086) (lf 2483134469)) (node (lf 127005338443943) (lf 756690504942682140) (lf 127005338443943) (lf 127005338443943)) (node (lf 581699) (lf 138550679928886) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 130852286480464) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957921293) (lf 3473789) (lf 8560118003799113007142) (lf 24740957921293)) (node (lf 59926672416781) (lf 8264952079822667284510) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871693) (lf 1130504670667014152) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 7305586267904576503816) (lf 1957999) (lf 1957999))) (node (node (lf 3557007381) (lf 1135006073083625524) (lf 3557007381) (lf 3557007381)) (node (lf 12148170899) (lf 112161460944936) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 1098963530759962638) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805995245751) (lf 6789068428839538032652) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478164980977407000588) (lf 783718697226534928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 466999) (lf 9298023799943902789678) (lf 466999) (lf 466999)) (node (lf 14832738461) (lf 91269867634726) (lf 14832738461) (lf 14832738461)) (node (lf 3457291) (lf 9076536752677232869390) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4764803079) (lf 3457353) (lf 9076843001849941131286) (lf 4764803079)) (node (lf 22542605918217) (lf 8264925057125391384604) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821732469624815622) (lf 8855355999663247949896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 1130534363923857512) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 918828892453707914) (lf 138546787147792) (lf 1071984262045827120) (lf 918828892453707914)) (node (lf 129753983254668) (lf 1134993975838146590) (lf 129753983254668) (lf 129753983254668)) (node (lf 53331750395977) (lf 698136016963354636) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211049) (lf 747672310303211528) (lf 7584211049) (lf 7584211049))) (node (node (lf 3691241495) (lf 1135012670153392192) (lf 3691241495) (lf 3691241495)) (node (lf 101716973740181) (lf 7527055302971760164908) (lf 101716973740181) (lf 101716973740181)) (node (lf 729173) (lf 1062934734143586324) (lf 729173) (lf 729173)) (node (lf 7986815033) (lf 7305649320498383061004) (lf 7986815033) (lf 7986815033))) (node (node (lf 12819095695) (lf 864786790262095888) (lf 12819095695) (lf 12819095695)) (node (lf 105565532897448) (lf 9298239972726016966702) (lf 105565532897448) (lf 105565532897448)) (node (lf 12986944728738600517712) (lf 10402529328) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375385) (lf 9076842997451894620174) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13356032135) (lf 3539287) (lf 1044925280483147812) (lf 13356032135)) (node (lf 57727649128457) (lf 105563585773596) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259986953) (lf 9298167931624653324364) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 1130538762775740532) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222791) (lf 774708756708950046) (lf 1107994367903793222) (lf 11745222791)) (node (lf 131404458745999) (lf 94569274638376) (lf 131404458745999) (lf 131404458745999)) (node (lf 1728595) (lf 85221547048972) (lf 1728595) (lf 1728595)) (node (lf 111225344864161882050265136) (lf 8560117987306438590472) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 963857191810515078) (lf 117653516222531) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 65424767508519) (lf 8855301941074556616748) (lf 65424767508519) (lf 65424767508519)) (node (lf 680011) (lf 1130522263792844822) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 8707691942095406694412) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 1008911876090232848) (lf 1400995) (lf 1400995)) (node (lf 2056371) (lf 109963242962996) (lf 2056371) (lf 2056371)) (node (lf 1990887) (lf 101165472284728) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 972858889278455828) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 6789140491931134230550) (lf 1335429)) (node (lf 1368103) (lf 16912449552) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 112162400469046) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 1130533262130511942) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 3285391) (lf 8707908128071660404772) (lf 9597722763)) (node (lf 3154485291) (lf 7527028273677414498334) (lf 3154485291) (lf 3154485291)) (node (lf 1925323) (lf 129752774959212) (lf 1925323) (lf 1925323)) (node (lf 139104396091565) (lf 6051198663690790535176) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 82814444134824463330082835) (lf 918828887084392492) (lf 9076897090125446414440) (lf 82814444134824463330082835)) (node (lf 35737416605713) (lf 9297978760649094119464) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311441748167) (lf 85221681004558) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329169461) (lf 9076842994153359736840) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269787) (lf 810733698323546128) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 8264952088618760306734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389402717) (lf 1130531060825522212) (lf 8389402717) (lf 8389402717)) (node (lf 3195139) (lf 675618014800035854) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 1107967979624464406) (lf 11074084997)) (node (lf 100617059360903) (lf 92369446043676) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758963845) (lf 8265060184905422045248) (lf 13758963845) (lf 13758963845)) (node (lf 15638257831) (lf 135250333057104) (lf 15638257831) (lf 15638257831))) (node (node (lf 81000833945388945089052676) (lf 3178881) (lf 9076861025044543668262) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651620) (lf 8264961087021922041886) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1062970472097464460) (lf 137997836746760) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1648379043718676526) (lf 6125057697579801018376) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 99516339626131) (lf 864791194952532022) (lf 99516339626131) (lf 99516339626131)) (node (lf 16308920467) (lf 1134999473396285480) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061472918) (lf 1130493676355878932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805928128694) (lf 8781316788803793485836) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10537312397) (lf 918826688060915728) (lf 10537312397) (lf 10537312397)) (node (lf 3825639465) (lf 8265060175009817395246) (lf 3825639465) (lf 3825639465)) (node (lf 6510338135) (lf 1044926383417786406) (lf 6510338135) (lf 6510338135)) (node (lf 3211535) (lf 972855590743572494) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617434119) (lf 3178833) (lf 747687701318516772) (lf 2617434119)) (node (lf 57727649128487) (lf 7527082315773431414812) (lf 57727649128487) (lf 57727649128487)) (node (lf 13490512007) (lf 13422461000) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388489) (lf 1071986464089030764) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 25840603766799) (lf 774708756574732316) (lf 891813886658396216) (lf 25840603766799)) (node (lf 61026184060943) (lf 117658348077086) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750395921) (lf 738675560435449868) (lf 53331750395921) (lf 53331750395921)) (node (lf 7584210993) (lf 828737101985349640) (lf 7584210993) (lf 7584210993))) (node (node (lf 30238650327059) (lf 918844280247222339) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702322573461) (lf 95669054717996) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709622509769) (lf 1130537656821645332) (lf 123709622509769) (lf 123709622509769)) (node (lf 958521) (lf 9076536751577721241612) (lf 958521) (lf 958521))) (node (node (lf 15100797085) (lf 864790088797028368) (lf 15100797085) (lf 15100797085)) (node (lf 499755) (lf 8264961099116549947444) (lf 499755) (lf 499755)) (node (lf 843877) (lf 127553751547952) (lf 843877) (lf 843877)) (node (lf 3490073) (lf 675621313334919188) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4899020807) (lf 3318163) (lf 1107975676205858852) (lf 4899020807)) (node (lf 92919941079177) (lf 7896125283639350624284) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333745161) (lf 1008923970718318676) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 630578717843881992) (lf 1941613) (lf 1941613))) (node (node (lf 26939175854093) (lf 1080953531370700830) (lf 9076843028238220197958) (lf 26939175854093)) (node (lf 1071961176664260750) (lf 783718699776720936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309182611) (lf 1044920335097200652) (lf 16309182611) (lf 16309182611)) (node (lf 132507124990184) (lf 891787498379329544) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7896026205551422750854) (lf 688195) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93694038668630720082395158) (lf 8265042159511796252716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810635) (lf 1071941933532561430) (lf 1810635) (lf 1810635)) (node (lf 114852565098911132447113276) (lf 1044912086343876620) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 29140078338053) (lf 918844280247222288) (lf 29140078338053) (lf 29140078338053)) (node (lf 1126004372394033306) (lf 112162266251316) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1990819) (lf 1044936279022436408) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 7969822183543728963604) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204363) (lf 3375413) (lf 8560027923010472411158) (lf 1204363)) (node (lf 56628540203047) (lf 7526983236581629083676) (lf 56628540203047) (lf 56628540203047)) (node (lf 12819292335) (lf 12214501430) (lf 12819292335) (lf 12819292335)) (node (lf 7986815079) (lf 1130537660177088582) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624270987) (lf 3252619) (lf 828753594659766310) (lf 13624270987)) (node (lf 15772000427) (lf 92369580261406) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285802504266) (lf 698140414741495816) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 130307497500845) (lf 7305577260705321746440) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013723795) (lf 1135001672419401772) (lf 12013723795) (lf 12013723795)) (node (lf 62125695639569) (lf 8855301938875533361192) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804653084887) (lf 1130512367651176462) (lf 135804653084887) (lf 135804653084887)) (node (lf 1135041812513980596) (lf 639588116121894924) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 221195) (lf 756691601501437968) (lf 221195) (lf 221195)) (node (lf 9076653868811560468630) (lf 8264961095818015064110) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820701) (lf 1130537657895387172) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 6789140487533087719438) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1155205) (lf 3547567) (lf 9002839852772854530070) (lf 1155205)) (node (lf 6715398561535624495238) (lf 7527046286976412385308) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13691846788) (lf 1080969471202066496) (lf 13691846788) (lf 13691846788)) (node (lf 16577781959) (lf 1062968269717995608) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835723) (lf 94562496643088) (lf 1062950674377408560) (lf 112711552835723)) (node (lf 95119232770189) (lf 8265006123018195828766) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966907023) (lf 1130531058946473992) (lf 14966907023) (lf 14966907023)) (node (lf 132507192058031) (lf 738665111048454152) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 98966516703378) (lf 900825483422752832) (lf 98966516703378) (lf 98966516703378)) (node (lf 64325255864357) (lf 117659019165736) (lf 64325255864357) (lf 64325255864357)) (node (lf 5973401685) (lf 137998641790996) (lf 5973401685) (lf 5973401685)) (node (lf 974965) (lf 6789077436038792790028) (lf 974965) (lf 974965))) (node (node (lf 1302559) (lf 783720896249823248) (lf 1302559) (lf 1302559)) (node (lf 466985) (lf 1080959575597416494) (lf 466985) (lf 466985)) (node (lf 1843423) (lf 1071947981182058534) (lf 1843423) (lf 1843423)) (node (lf 3375377) (lf 828740402130911246) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10134560903) (lf 3424597) (lf 7969741127546529169444) (lf 10134560903)) (node (lf 31339370061861) (lf 9297969746852769595420) (lf 31339370061861) (lf 31339370061861)) (node (lf 14430036103) (lf 131954818023496) (lf 14430036103) (lf 14430036103)) (node (lf 1080992019110461640) (lf 1108015258624950299) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961448981879765196810) (lf 918823944650850332) (lf 1098979471933440056) (lf 9961448981879765196810)) (node (lf 91276186993368266130636814) (lf 131951999451166) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62127843385361) (lf 85221546786828) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695729) (lf 1044909887320358920) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615985488019) (lf 13422362691) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702322458773) (lf 8264952087519248678956) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159866687688) (lf 1130494776001740822) (lf 123159866687688) (lf 123159866687688)) (node (lf 860249) (lf 76971183046668) (lf 860249) (lf 860249))) (node (node (lf 15033680028) (lf 1008905279020367888) (lf 15033680028) (lf 15033680028)) (node (lf 417835) (lf 864790090139303988) (lf 417835) (lf 417835)) (node (lf 843811) (lf 130852286480432) (lf 843811) (lf 843811)) (node (lf 3440925) (lf 738671705970737172) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79791760605864921497911300) (lf 3473761) (lf 8560118002699601379364) (lf 79791760605864921497911300)) (node (lf 128104447402121) (lf 1008892084881096732) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490512009) (lf 1135030259721961556) (lf 13490512009) (lf 13490512009)) (node (lf 68726792233005) (lf 8559919828922833928200) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44533509398543) (lf 774711505823563816) (lf 1062968266563715152) (lf 44533509398543)) (node (lf 35737416622125) (lf 95668786282536) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544200349672429731860) (lf 1071941932861472780) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 7986896947) (lf 9076689871766028861448) (lf 7986896947) (lf 7986896947))) (node (node (lf 3825393673) (lf 15033172003) (lf 3825393673) (lf 3825393673)) (node (lf 135802102669491) (lf 7896125292435443646508) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827019) (lf 747687708499165220) (lf 1827019) (lf 1827019)) (node (lf 1139548161054703836) (lf 8560262104693537964044) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274414891845003001860) (lf 13422362640) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094074925) (lf 8265105214304626065460) (lf 4094074925) (lf 4094074925)) (node (lf 7852597349) (lf 1071957876786708536) (lf 7852597349) (lf 7852597349)) (node (lf 3260711) (lf 972858889278717972) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 286725) (lf 3375405) (lf 8781695095570539806740) (lf 286725)) (node (lf 99517413499013) (lf 123151745450000) (lf 99517413499013) (lf 99517413499013)) (node (lf 8389107741) (lf 131953475846196) (lf 8389107741) (lf 8389107741)) (node (lf 16443580645) (lf 108862053679174) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812293645844612) (lf 3228009) (lf 1044925280483409956) (lf 900812293645844612)) (node (lf 828755251310133384) (lf 9298167905236374257692) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14564270217) (lf 123159664394326) (lf 14564270217) (lf 14564270217)) (node (lf 132507057873069) (lf 5534662808028219293704) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10035244958226898321416) (lf 1134999473396146216) (lf 1108015258624950352) (lf 10035244958226898321416)) (node (lf 62125695688745) (lf 9297969753449839362088) (lf 62125695688745) (lf 62125695688745)) (node (lf 65426915254343) (lf 1130538755796418572) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 1098953083654373384) (lf 16577880243) (lf 16577880243))) (node (node (lf 5973155861) (lf 16107462768) (lf 5973155861) (lf 5973155861)) (node (lf 135802102669479) (lf 11543412780) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728667) (lf 1130504672546062372) (lf 1728667) (lf 1728667)) (node (lf 8389533761) (lf 666610813397794830) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 872488965) (lf 3359031) (lf 7305658333195195957270) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 6641584557038233780252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11806208975238779568176) (lf 9298167919530025418806) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927719) (lf 127553751547984) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957888523) (lf 3391869) (lf 1098969576328527910) (lf 24740957888523)) (node (lf 24741897609229) (lf 8264925058224903012382) (lf 24741897609229) (lf 24741897609229)) (node (lf 12249124504285802504204) (lf 85221278351368) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 9298240007368015970476) (lf 6124994647185017716744) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1946329107) (lf 11677491246) (lf 1946329107) (lf 1946329107)) (node (lf 1466419) (lf 109962437656616) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 1062934733740933134) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 5534689831825006821388) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 963857187447488528) (lf 1286173) (lf 1286173)) (node (lf 4362543159) (lf 7896071250339426730030) (lf 4362543159) (lf 4362543159)) (node (lf 16980386013) (lf 1130504672680280102) (lf 16980386013) (lf 16980386013)) (node (lf 3227913) (lf 8707601871202370748430) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 1107967979624726550) (lf 1006706695)) (node (lf 1384489) (lf 7084333436405832597532) (lf 1384489) (lf 1384489)) (node (lf 12027736550504451858498) (lf 9298239982621621616704) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7584161865) (lf 1062977065811017832) (lf 7584161865) (lf 7584161865))) (node (node (lf 774704907278172292) (lf 123156241842192) (lf 130849266335792) (lf 774704907278172292)) (node (lf 129753983303844) (lf 8855355976573503766558) (lf 129753983303844) (lf 129753983303844)) (node (lf 130856783528078) (lf 1130537656016338952) (lf 130856783528078) (lf 130856783528078)) (node (lf 1974385) (lf 747672308155727880) (lf 1974385) (lf 1974385))) (node (node (lf 2080563219) (lf 963875879145463872) (lf 2080563219) (lf 2080563219)) (node (lf 93091568025198314593337364) (lf 131952670539816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288981) (lf 972862741596012564) (lf 6510288981) (lf 6510288981)) (node (lf 974937) (lf 9076473701182937939980) (lf 974937) (lf 974937))) (node (node (lf 10671546511) (lf 963864884028997648) (lf 10671546511) (lf 10671546511)) (node (lf 864792845495992488) (lf 8855446057362144362542) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1843297) (lf 138001057775664) (lf 1843297) (lf 1843297)) (node (lf 3522833) (lf 1044913185855504398) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 891802890870849572) (lf 13355835527)) (node (lf 57727112224777) (lf 7896071240443822080028) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453641) (lf 13690896460) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449976939) (lf 1108016360619688046) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222795) (lf 1134992876326379548) (lf 1044943972181082182) (lf 11745222795)) (node (lf 105015105872015) (lf 7527046293573482151976) (lf 105015105872015) (lf 105015105872015)) (node (lf 12396716473473078755344) (lf 891797947766325260) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7584161841) (lf 7305739390291907379208) (lf 7584161841) (lf 7584161841))) (node (node (lf 118209782210711) (lf 1135019264605519939) (lf 118209782210711) (lf 118209782210711)) (node (lf 1098979476296204436) (lf 864785692092792876) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 778323) (lf 891797948437413910) (lf 778323) (lf 778323)) (node (lf 1007731) (lf 828739302619283468) (lf 1007731) (lf 1007731))) (node (node (lf 319523) (lf 12214255632) (lf 319523) (lf 319523)) (node (lf 2056383) (lf 900818887158333492) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 138005219033136) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 7969741118750436147220) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3506477) (lf 9076897043945958047764) (lf 1106053)) (node (lf 8412490009117514285188) (lf 14362001424) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592287) (lf 8265042165009354391606) (lf 4362592287) (lf 4362592287)) (node (lf 1941733) (lf 1044943975603830854) (lf 1941733) (lf 1941733))) (node (node (lf 1138699) (lf 3162479) (lf 1107975676206120996) (lf 1138699)) (node (lf 1044936279962468488) (lf 138548935098396) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1663051) (lf 138553498501216) (lf 1663051) (lf 1663051)) (node (lf 132507057823949) (lf 7969633025762309292040) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10035389090457605734408) (lf 900814494413422636) (lf 9076861052532334362712) (lf 10035389090457605734408)) (node (lf 35737416605737) (lf 7896026211044618059816) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151126) (lf 1130493675953225742) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389566549) (lf 9076770936559321677832) (lf 8389566549) (lf 8389566549))) (node (node (lf 1261056277933637652) (lf 711654505045000208) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 105015642742935) (lf 123156845821996) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810525) (lf 137999715794980) (lf 1810525) (lf 1810525)) (node (lf 7584096321) (lf 6051207674188580175886) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 2483200005) (lf 3473723) (lf 82468741185558) (lf 2483200005)) (node (lf 100616656707719) (lf 8264898035527627112476) (lf 100616656707719) (lf 100616656707719)) (node (lf 614467) (lf 7896107289032050409536) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 138004682096720) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 3506557) (lf 8560181054193896308774) (lf 42333143965709)) (node (lf 33538124849165) (lf 9297969747952281223198) (lf 33538124849165) (lf 33538124849165)) (node (lf 15906611405) (lf 891797947497889800) (lf 15906611405) (lf 15906611405)) (node (lf 1648379043718709350) (lf 675614716265152520) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 5704491029) (lf 1135006070465912884) (lf 5704491029) (lf 5704491029)) (node (lf 16308936883) (lf 963862685006069800) (lf 16308936883) (lf 16308936883)) (node (lf 8191327264458147414166) (lf 1107970730014720014) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805189939383) (lf 666609716033650700) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10478164998020038606868) (lf 819747494782369808) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362543157) (lf 105564793733166) (lf 4362543157) (lf 4362543157)) (node (lf 16980353181) (lf 137999850012710) (lf 16980353181) (lf 16980353181)) (node (lf 3195149) (lf 747675606690611214) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1543626759) (lf 3391821) (lf 9076861016248450646038) (lf 1543626759)) (node (lf 57727112241189) (lf 95667980976156) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504384708614) (lf 112163608428616) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789404873) (lf 1130537662458789992) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7527046286980775231620) (lf 286736) (lf 1108013059601662000) (lf 7527046286980775231620)) (node (lf 1433647) (lf 10603888670) (lf 1433647) (lf 1433647)) (node (lf 62127843418185) (lf 698139315498287116) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 7969741112153366380552) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5838725143) (lf 1135012667535679552) (lf 5838725143) (lf 5838725143)) (node (lf 134702591025331) (lf 7895990184446622285868) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510288969) (lf 1130533258775068692) (lf 6510288969) (lf 6510288969)) (node (lf 7986683961) (lf 738667310071709708) (lf 7986683961) (lf 7986683961))) (node (node (lf 105014031999119) (lf 900815587817930768) (lf 105014031999119) (lf 105014031999119)) (node (lf 105565532881064) (lf 131953073193006) (lf 105565532881064) (lf 105565532881064)) (node (lf 15101321433) (lf 16844980272) (lf 15101321433) (lf 15101321433)) (node (lf 3408153) (lf 9076861011850404134926) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 1062939679261065252) (lf 7305658333200028598407)) (node (lf 57728185999369) (lf 900805693018800156) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333810761) (lf 123158993305676) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943819) (lf 5239505895649074839560) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745353871) (lf 783715955963707422) (lf 8560262136579375169606) (lf 11745353871)) (node (lf 855780147877691534) (lf 6715398561528040243240) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839167571) (lf 972854491231772684) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 8707691939896383438856) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 963870386419851410) (lf 123151745450051) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 65424767508503) (lf 9298023798844391161900) (lf 65424767508503) (lf 65424767508503)) (node (lf 104576584825608356753915930) (lf 1044920335768289302) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 9076626823570268815372) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 1080969471201902608) (lf 1466531) (lf 1466531)) (node (lf 1400987) (lf 918833285667848244) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 138001057972280) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 1098959680723877908) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3211569) (lf 7305649325995941199894) (lf 1138823)) (node (lf 30239724216359) (lf 6198817663272125448220) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575607) (lf 1008906378532257846) (lf 12953575607) (lf 12953575607)) (node (lf 1876133) (lf 1071965573368102982) (lf 1876133) (lf 1876133))) (node (node (lf 11476770955) (lf 3342703) (lf 9076843009546522525732) (lf 11476770955)) (node (lf 3020251147) (lf 7895963155152276619294) (lf 3020251147) (lf 3020251147)) (node (lf 1663115) (lf 698134917183275016) (lf 1663115) (lf 1663115)) (node (lf 132507057627309) (lf 6124985639985762959368) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 1080958479508570156) (lf 9076870070726705397868) (lf 10134659219)) (node (lf 62126769446957) (lf 100066832859176) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804250415315) (lf 78073580355598) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664576181) (lf 9076861008551869251592) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 237595) (lf 85767544340496) (lf 237595) (lf 237595)) (node (lf 9076653869361651925142) (lf 98967723868206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 1062939682415673380) (lf 6510321693) (lf 6510321693)) (node (lf 3219847) (lf 9076473702282449567758) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122437) (lf 3408193) (lf 7305739397988488773654) (lf 1122437)) (node (lf 127005875364007) (lf 6420241642551826022428) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369576581) (lf 9298077853035035983936) (lf 15369576581) (lf 15369576581)) (node (lf 16577847527) (lf 138005219033168) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017446539126980612) (lf 3277185) (lf 101160438923312) (lf 81000834017446539126980612)) (node (lf 90673421184014633310388236) (lf 8855256897381701435422) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 16040681671) (lf 972862740790706184) (lf 16040681671) (lf 16040681671)) (node (lf 16175194347) (lf 738665108900970504) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516339626117) (lf 1008906383028650038) (lf 99516339626117) (lf 99516339626117)) (node (lf 8929043885775664726162) (lf 11274977320) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798001593970114710) (lf 747682760227078164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 9002677717688710758412) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14832345229) (lf 963862685005709328) (lf 14832345229) (lf 14832345229)) (node (lf 466997) (lf 8855355985369596788782) (lf 466997) (lf 466997)) (node (lf 6510338079) (lf 1130531060959739942) (lf 6510338079) (lf 6510338079)) (node (lf 3244303) (lf 1044913185855242254) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764917767) (lf 3244369) (lf 6789149506826970382372) (lf 4764917767)) (node (lf 31338833174537) (lf 810733700471226396) (lf 31338833174537) (lf 31338833174537)) (node (lf 127008023060679) (lf 117661166649416) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388457) (lf 1130534364192292972) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 25840603750411) (lf 783715955829489692) (lf 8560181064089500958776) (lf 25840603750411)) (node (lf 25841409253391) (lf 9298167906335885885470) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843418129) (lf 1130493675819008012) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856716849) (lf 891787497708060680) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47832446984211) (lf 109956800512067) (lf 47832446984211) (lf 47832446984211)) (node (lf 101716973625493) (lf 7527082324569524437036) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866687688) (lf 1130538756333289492) (lf 123159866687688) (lf 123159866687688)) (node (lf 7852597337) (lf 747674507178983436) (lf 7852597337) (lf 7852597337))) (node (node (lf 15101075615) (lf 900818886352863248) (lf 15101075615) (lf 15101075615)) (node (lf 516147) (lf 9297978767246163886132) (lf 516147) (lf 516147)) (node (lf 876645) (lf 138004279394352) (lf 876645) (lf 876645)) (node (lf 3522841) (lf 7969669061156398088212) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2751602697) (lf 3375457) (lf 7305739405685070168100) (lf 2751602697)) (node (lf 128104447402149) (lf 8265060165114212745244) (lf 128104447402149) (lf 128104447402149)) (node (lf 12101460473106039095304) (lf 1080981565829988436) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 68727060930637) (lf 6789032397843495747592) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44531361898509) (lf 1134993975838007326) (lf 9076861042636729712710) (lf 44531361898509)) (node (lf 1071961176664227982) (lf 8264925063722461151272) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133055269986450) (lf 1130531059214909452) (lf 133055269986450) (lf 133055269986450)) (node (lf 16175186156) (lf 7969885227341442498568) (lf 16175186156) (lf 16175186156))) (node (node (lf 1543675913) (lf 1080981565829988419) (lf 1543675913) (lf 1543675913)) (node (lf 93696104730989123407855638) (lf 8855337969871575646252) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 1130534358420930582) (lf 2056413) (lf 2056413)) (node (lf 139105000128748) (lf 1062926485121794060) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 55528894341157) (lf 963880277192015888) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575925) (lf 1008905279020630068) (lf 4362575925) (lf 4362575925)) (node (lf 1089999768121016482) (lf 1130531062167699512) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3162407) (lf 9002839851673342902292) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335435) (lf 3391797) (lf 8781388851895389683734) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 8264852999531353325596) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12819292319) (lf 8265105215404137693238) (lf 12819292319) (lf 12819292319)) (node (lf 7047274567) (lf 1107994370387132486) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 3277175) (lf 91264834207782) (lf 13624500363)) (node (lf 11745452171) (lf 7527046288075924013086) (lf 11745452171) (lf 11745452171)) (node (lf 12249052440094493458444) (lf 738675560167014408) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 139104127393965) (lf 666607517010395144) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161207443) (lf 11544059948) (lf 14161207443) (lf 14161207443)) (node (lf 62126769446929) (lf 105564391079976) (lf 62126769446929) (lf 62126769446929)) (node (lf 122610110881943) (lf 85221681266702) (lf 122610110881943) (lf 122610110881943)) (node (lf 138554908754100) (lf 6789041407241773760524) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1286299) (lf 774706000279355408) (lf 1286299) (lf 1286299)) (node (lf 1515577) (lf 8855256906177794457646) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 1107975678689460260) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 7305649321597894688782) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 9076626829067826954262) (lf 11074183301)) (node (lf 8486322024707362447522) (lf 7895981168451274506268) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125358017413252) (lf 1135012667535818816) (lf 125358017413252) (lf 125358017413252)) (node (lf 16577781927) (lf 1130533263338471512) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049477) (lf 95668450738192) (lf 1098979471933243440) (lf 95118293049477)) (node (lf 130303739125925) (lf 105563719991326) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040648847) (lf 1062934733338279944) (lf 16040648847) (lf 16040648847)) (node (lf 16175194287) (lf 7969732104954111623176) (lf 16175194287) (lf 16175194287))) (node (node (lf 98966046916740) (lf 918839888039215168) (lf 98966046916740) (lf 98966046916740)) (node (lf 64325255864341) (lf 8855446054063609479208) (lf 64325255864341) (lf 64325255864341)) (node (lf 5973401685) (lf 1130504671472320532) (lf 5973401685) (lf 5973401685)) (node (lf 7986913385) (lf 675616915288408076) (lf 7986913385) (lf 7986913385))) (node (node (lf 10551816850382935736334) (lf 810742494416699408) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 106115288719541) (lf 1135002771931168814) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101321375) (lf 1130534359494672422) (lf 15101321375) (lf 15101321375)) (node (lf 3408145) (lf 7969822180245194080270) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208302727) (lf 3473749) (lf 8560036937906308562980) (lf 11208302727)) (node (lf 26940786647049) (lf 98966515908636) (lf 26940786647049) (lf 26940786647049)) (node (lf 1035945575462789254) (lf 138551887888456) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1080992019110461608) (lf 1108015261108060268) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9961448981879765196806) (lf 918820090991370268) (lf 1107986671322398776) (lf 9961448981879765196806)) (node (lf 91277957943850287122169870) (lf 138549069316126) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62128917192721) (lf 76974068727820) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194641) (lf 1062924286098276360) (lf 7584194641) (lf 7584194641))) (node (node (lf 118208171532435) (lf 112155823800387) (lf 118208171532435) (lf 118208171532435)) (node (lf 828761849185206420) (lf 98967589650476) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15034163400) (lf 85222217875478) (lf 15034163400) (lf 15034163400)) (node (lf 860217) (lf 972854491231944716) (lf 860217) (lf 860217))) (node (node (lf 123158188507292) (lf 1135006070465789968) (lf 123158188507292) (lf 123158188507292)) (node (lf 94905178124558540946620442) (lf 7896071253637961613364) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 876579) (lf 138004682096688) (lf 876579) (lf 876579)) (node (lf 3473693) (lf 6789140490831622602772) (lf 3473693) (lf 3473693)))) (node (node (node (lf 110512261111943) (lf 3514795) (lf 891802891542118436) (lf 110512261111943)) (node (lf 101716168319113) (lf 1080949679992766492) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906183) (lf 15033172052) (lf 128107668906183) (lf 128107668906183)) (node (lf 110016382146554406048989228) (lf 8707493781512778776584) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 26939175837705) (lf 864783498371137576) (lf 1071975465952673872) (lf 26939175837705)) (node (lf 26941189365777) (lf 6715425583125804515368) (lf 26941189365777) (lf 26941189365777)) (node (lf 102762974726248130400632852) (lf 1130534357749841932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 972852292208951304) (lf 16577896691) (lf 16577896691))) (node (node (lf 5972877321) (lf 15033720928) (lf 5972877321) (lf 5972877321)) (node (lf 105015777091751) (lf 8265060173910305767468) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056415) (lf 1130494776941264932) (lf 2056415) (lf 2056415)) (node (lf 1024113) (lf 8781623033578455236620) (lf 1024113) (lf 1024113))) (node (node (lf 99517413531813) (lf 1008918473160097808) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074909) (lf 117659824472116) (lf 4094074909) (lf 4094074909)) (node (lf 7047258149) (lf 1130534360702631992) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 1044916484390387732) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 548869) (lf 3391789) (lf 9003056024455457079316) (lf 548869)) (node (lf 125906229502117) (lf 138546787287056) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564735) (lf 138550545711156) (lf 1564735) (lf 1564735)) (node (lf 1908965) (lf 138001997496390) (lf 1908965) (lf 1908965))) (node (node (lf 900812293645844612) (lf 3309929) (lf 1062939679261327396) (lf 900812293645844612)) (node (lf 1044936279962468516) (lf 123155772080156) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15638012041) (lf 131955757547606) (lf 15638012041) (lf 15638012041)) (node (lf 139104127639757) (lf 639585917098639368) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10035389073414974177288) (lf 11275624488) (lf 1108019656671526992) (lf 10035389073414974177288)) (node (lf 35737416622097) (lf 98967321215016) (lf 35737416622097) (lf 35737416622097)) (node (lf 48934106488855) (lf 698140415144149006) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 1107960283043332104) (lf 16309182643) (lf 16309182643))) (node (node (lf 5973155849) (lf 16107044931) (lf 5973155849) (lf 5973155849)) (node (lf 135802102669463) (lf 117659287601196) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 891802896575283236) (lf 2056395) (lf 2056395)) (node (lf 925793) (lf 6789068429939049660430) (lf 925793) (lf 925793)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 8560036930209727168534) (lf 1409359877)) (node (lf 100617059377319) (lf 7084306414808068325404) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575609) (lf 123157516910646) (lf 12953575609) (lf 12953575609)) (node (lf 7986798663) (lf 138004279394384) (lf 7986798663) (lf 7986798663))) (node (node (lf 42333143932939) (lf 3416479) (lf 1107976775717486630) (lf 42333143932939)) (node (lf 26941055082509) (lf 95668115193886) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480331) (lf 137997836484616) (lf 15906480331) (lf 15906480331)) (node (lf 9298226494919463764140) (lf 675614714117668872) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3556941843) (lf 864790095440904244) (lf 3556941843) (lf 3556941843)) (node (lf 3691421747) (lf 918826688598081576) (lf 3691421747) (lf 3691421747)) (node (lf 135804116164759) (lf 1071941932995690510) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986667575) (lf 6124985642184786214924) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537050976269) (lf 10603446288) (lf 33537050976269) (lf 33537050976269)) (node (lf 3825655849) (lf 8265006131814288850990) (lf 3825655849) (lf 3825655849)) (node (lf 15101304989) (lf 891803996086911014) (lf 15101304989) (lf 15101304989)) (node (lf 3293449) (lf 8781388847497343172622) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 9076770944255903072278) (lf 1543577607)) (node (lf 26940786663461) (lf 7527055294175667142684) (lf 26940786663461) (lf 26940786663461)) (node (lf 12027664485213765386246) (lf 131954281152576) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7584161833) (lf 1130533264412213352) (lf 7584161833) (lf 7584161833))) (node (node (lf 918820095354028164) (lf 131952334995472) (lf 134148203872304) (lf 918820095354028164)) (node (lf 129753983303820) (lf 9298077834343338311710) (lf 129753983303820) (lf 129753983303820)) (node (lf 130856783495310) (lf 1107970729612066824) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129856946281) (lf 6789149491433807593480) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691175955) (lf 1008911880586788928) (lf 3691175955) (lf 3691175955)) (node (lf 93091568025198314593222676) (lf 138549740404776) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510288981) (lf 1044920335634071572) (lf 6510288981) (lf 6510288981)) (node (lf 974905) (lf 738667307924226060) (lf 974905) (lf 974905))) (node (node (lf 12819095703) (lf 1080958476085461008) (lf 12819095703) (lf 12819095703)) (node (lf 105565532897460) (lf 9298167915131978907694) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510338129) (lf 108862053597232) (lf 6510338129) (lf 6510338129)) (node (lf 3358995) (lf 1098956382189256718) (lf 3358995) (lf 3358995)))) (node (node (node (lf 11208417415) (lf 3424599) (lf 90165322580004) (lf 11208417415)) (node (lf 31339370061833) (lf 8855301932278463594524) (lf 31339370061833) (lf 31339370061833)) (node (lf 57730333745223) (lf 117661435084876) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 1130538762373087342) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911367) (lf 10940022812) (lf 1062958370958999622) (lf 96217938911367)) (node (lf 131404458746023) (lf 8264916056523206393896) (lf 131404458746023) (lf 131404458746023)) (node (lf 12396716473473078722576) (lf 891789700288266252) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129454063665) (lf 828737103596027912) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782145159) (lf 13691543628) (lf 118209782145159) (lf 118209782145159)) (node (lf 1499191) (lf 7896071249239915102252) (lf 1499191) (lf 1499191)) (node (lf 778315) (lf 1130512368188047382) (lf 778315) (lf 778315)) (node (lf 1007723) (lf 7969822179145682452492) (lf 1007723) (lf 1007723))) (node (node (lf 1351843) (lf 105558753935376) (lf 1351843) (lf 1351843)) (node (lf 1466539) (lf 8265042163909842763828) (lf 1466539) (lf 1466539)) (node (lf 1876131) (lf 891813891691561016) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 828743699055116308) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 6125057705276382412822) (lf 1138821)) (node (lf 8412526037914533249156) (lf 15033171984) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309039) (lf 109963377180726) (lf 4228309039) (lf 4228309039)) (node (lf 15906676901) (lf 1130531063107223622) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 3244399) (lf 8560262117887677497380) (lf 1006739467)) (node (lf 1044936279962452104) (lf 6346436652957855711262) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1679563) (lf 138554572243056) (lf 1679563) (lf 1679563)) (node (lf 132507057823917) (lf 9076437670186895654920) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1204243) (lf 900814488306475052) (lf 9076897081329353392216) (lf 1204243)) (node (lf 26941055115281) (lf 8264961092519480180776) (lf 26941055115281) (lf 26941055115281)) (node (lf 103367511405016791359471638) (lf 747682759824424974) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8389566517) (lf 8707908112678497615880) (lf 8389566517) (lf 8389566517))) (node (node (lf 1261056277933637640) (lf 756690501989793808) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 135801968320663) (lf 131952938975276) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 972867689868099620) (lf 6510321749) (lf 6510321749)) (node (lf 1729450434148171840) (lf 675618012652552206) (lf 1729450434148171840) (lf 1729450434148171840)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 972859988790083606) (lf 9463472261)) (node (lf 127005875314855) (lf 8855193845887406506012) (lf 127005875314855) (lf 127005875314855)) (node (lf 680003) (lf 109964048269376) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 134150821412944) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 3539325) (lf 972868784883367974) (lf 42334217707533)) (node (lf 59926403915789) (lf 98966650126366) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738445) (lf 1130512367248523272) (lf 14832738445) (lf 14832738445)) (node (lf 13503521126143666995246) (lf 7969669054559328321544) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5704687637) (lf 12080930868) (lf 5704687637) (lf 5704687637)) (node (lf 12282388627) (lf 1008898681950863400) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571222) (lf 1130538755930636302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805928259798) (lf 7969660049559096819724) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10478164998020038606860) (lf 864783491727163408) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362543157) (lf 8265042160611307880494) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232406172) (lf 972868789379727398) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3244301) (lf 828740400520232974) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3440973) (lf 9076870023447705403414) (lf 2617368583)) (node (lf 31339370061863) (lf 7084360458003596869660) (lf 31339370061863) (lf 31339370061863)) (node (lf 14430052551) (lf 1008916274136907848) (lf 14430052551) (lf 14430052551)) (node (lf 132506789404841) (lf 1108013062084804712) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918828892453707908) (lf 1335312) (lf 1108015258624950320) (lf 918828892453707908)) (node (lf 26941189316623) (lf 8265105202209998159902) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388905489) (lf 1130484879725854732) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856913457) (lf 8560036922513145774088) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691175943) (lf 12886237248) (lf 3691175943) (lf 3691175943)) (node (lf 99517816152213) (lf 8264925065921484406828) (lf 99517816152213) (lf 99517816152213)) (node (lf 794713) (lf 1071941933398343700) (lf 794713) (lf 794713)) (node (lf 958569) (lf 7969732107153134878732) (lf 958569) (lf 958569))) (node (node (lf 8191210140077751713934) (lf 963865983540641808) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 516157) (lf 138550143057966) (lf 516157) (lf 516157)) (node (lf 15101305049) (lf 118757658394672) (lf 15101305049) (lf 15101305049)) (node (lf 3424537) (lf 675621311187435540) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3391835) (lf 1071946878650023972) (lf 1122313)) (node (lf 89464347826477860678565896) (lf 109961632350236) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 48933703852041) (lf 131955086458956) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943787) (lf 5460866824533992112136) (lf 16040943787) (lf 16040943787))) (node (node (lf 783713206178758790) (lf 810737553727979550) (lf 9076770970644182138950) (lf 783713206178758790)) (node (lf 1071961176664260774) (lf 7084333443002902364200) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309215443) (lf 972862741059141644) (lf 16309215443) (lf 16309215443)) (node (lf 132507124990184) (lf 9002839845076273135624) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 963870385950048390) (lf 138546787287107) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 30239992635415) (lf 105564659515436) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827037) (lf 1130531059885998102) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 8560181039900245147660) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 1135012667535654928) (lf 1351717) (lf 1351717)) (node (lf 2056363) (lf 7896125296833490157620) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 972878684984377400) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 7305739396888977145876) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3244337) (lf 738672807629848598) (lf 1204359)) (node (lf 25841275035655) (lf 6346391615862070296604) (lf 25841275035655) (lf 25841275035655)) (node (lf 12953575599) (lf 1080963973643927606) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 1130534361642156102) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3482023) (lf 9076861023945032040484) (lf 13624254603)) (node (lf 11745468587) (lf 8264898036627138740254) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 698136016694919176) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 666607514862911496) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013707411) (lf 1080958476085649452) (lf 9076897092324469669996) (lf 12013707411)) (node (lf 62125695672337) (lf 864783493069537320) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748119) (lf 1130504671069667342) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664461493) (lf 5460875833932270125068) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 253979) (lf 1008892084880637968) (lf 253979) (lf 253979)) (node (lf 9076626847213796245654) (lf 7379517380278345973806) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 1130533259848810532) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 6125057700878335901710) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 828744800177422358) (lf 10000375941)) (node (lf 127005338427527) (lf 6641602571436743295004) (lf 127005338427527) (lf 127005338427527)) (node (lf 15369609349) (lf 112163071557696) (lf 15369609349) (lf 15369609349)) (node (lf 16040911047) (lf 1044953871208480856) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049483) (lf 89620801110032) (lf 972878680487821360) (lf 95118293049483)) (node (lf 90673421238059478307651596) (lf 9297978755151535980574) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13624729743) (lf 1130522262853320712) (lf 13624729743) (lf 13624729743)) (node (lf 132507192090799) (lf 6789140484234552836104) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 810733704834072708) (lf 1135007172595253302) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1482805) (lf 8265105207707556298792) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1130494775867523092) (lf 1777753) (lf 1777753)) (node (lf 135805122822326) (lf 9076464693983683182604) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 121506572181645) (lf 1080956277062172688) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362543145) (lf 112161863598126) (lf 4362543145) (lf 4362543145)) (node (lf 6376054815) (lf 1062940781927301158) (lf 6376054815) (lf 6376054815)) (node (lf 3293455) (lf 1098956382188994574) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4765048839) (lf 3375445) (lf 7305658340891777351716) (lf 4765048839)) (node (lf 57728185999399) (lf 7896017197248293535772) (lf 57728185999399) (lf 57728185999399)) (node (lf 118210990497927) (lf 123158724870216) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108474212521) (lf 1099008061853302892) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 81604190059559036492267526) (lf 864780749122306076) (lf 972878680488017976) (lf 81604190059559036492267526)) (node (lf 34637770711055) (lf 123155906297886) (lf 34637770711055) (lf 34637770711055)) (node (lf 62128917192777) (lf 747682759690207244) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194665) (lf 74772159791112) (lf 7584194665) (lf 7584194665))) (node (node (lf 47832447049751) (lf 1080973869248479299) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702591025317) (lf 810742496564248620) (lf 134702591025317) (lf 134702591025317)) (node (lf 15034163414) (lf 738675561106538518) (lf 15034163414) (lf 15034163414)) (node (lf 7852597305) (lf 747674509326467084) (lf 7852597305) (lf 7852597305))) (node (node (lf 15101075613) (lf 918833285130780688) (lf 15101075613) (lf 15101075613)) (node (lf 516139) (lf 100067638165556) (lf 516139) (lf 516139)) (node (lf 876647) (lf 129752774836272) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 9076473705580984451092) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4899086345) (lf 3408225) (lf 828752496758816804) (lf 4899086345)) (node (lf 101716168335497) (lf 9298077833243826683932) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564270279) (lf 14362001492) (lf 14564270279) (lf 14564270279)) (node (lf 68727060930605) (lf 630578719991365640) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 26939175854089) (lf 10940039198) (lf 9076897071433748742214) (lf 26939175854089)) (node (lf 8781505959233624260750) (lf 8855220874082240544808) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 1062934733606715404) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175186152) (lf 8560181037701221892104) (lf 16175186152) (lf 16175186152))) (node (node (lf 3825393685) (lf 1135024762163740739) (lf 3825393685) (lf 3825393685)) (node (lf 101717107957927) (lf 109962706092076) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810587) (lf 1107970730551590934) (lf 1810587) (lf 1810587)) (node (lf 139105000128732) (lf 1098955282677628940) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 88253503491431971867082756) (lf 1008916274136809488) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575917) (lf 1135006070466052148) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 1062950677531951160) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 891794095449096212) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335443) (lf 3424565) (lf 9076536757075279380502) (lf 1335443)) (node (lf 88859811120685952419553314) (lf 8855148809891132719132) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12819226783) (lf 8855401025763917086774) (lf 12819226783) (lf 12819226783)) (node (lf 7047274535) (lf 1130538759688732742) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 972868784883105830) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 8855211861385427648542) (lf 15772016811) (lf 15772016811)) (node (lf 12249124497688531386380) (lf 1130493675550572552) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9298240007368016167116) (lf 7969660047360073564168) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161436819) (lf 11543273516) (lf 14161436819) (lf 14161436819)) (node (lf 91882494582086001678942224) (lf 900812290088566824) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415303) (lf 137998239399950) (lf 135804250415303) (lf 135804250415303)) (node (lf 134706416615604) (lf 639588118269378572) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1302683) (lf 819741997224149008) (lf 1302683) (lf 1302683)) (node (lf 35737953558581) (lf 9297978763947629002798) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241755165) (lf 91269867372582) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 738668409583337486) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1220741) (lf 3211591) (lf 9076689879462610255894) (lf 1220741)) (node (lf 8486285992611741450374) (lf 8264916049926136627228) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15302459524) (lf 12885590080) (lf 15302459524) (lf 15302459524)) (node (lf 15503777959) (lf 1071975468972752984) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093893) (lf 105564055535632) (lf 1107986671322202160) (lf 112710479093893)) (node (lf 130303739125901) (lf 900806792530427934) (lf 130303739125901) (lf 130303739125901)) (node (lf 130856783528134) (lf 1071941932593037320) (lf 130856783528134) (lf 130856783528134)) (node (lf 16040943791) (lf 8560027915313891016712) (lf 16040943791) (lf 16040943791))) (node (node (lf 810733704834072708) (lf 918839882200670272) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 64324987297813) (lf 9298167911833444024360) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510288983) (lf 891797948303196180) (lf 6510288983) (lf 6510288983)) (node (lf 7986913369) (lf 7969669056758351577100) (lf 7986913369) (lf 7986913369))) (node (node (lf 10551960965571011592206) (lf 819749693805658128) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 101717107974313) (lf 11677630510) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827031) (lf 1130537658029604902) (lf 1827031) (lf 1827031)) (node (lf 3440913) (lf 9076626824669780443150) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355786375) (lf 3490133) (lf 8781397866791225835556) (lf 13355786375)) (node (lf 57727649128485) (lf 8264961085922410414108) (lf 57727649128485) (lf 57727649128485)) (node (lf 1646665) (lf 963882476215369804) (lf 1646665) (lf 1646665)) (node (lf 1049465172316979368) (lf 1108015258960576620) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9961448981879698046982) (lf 85767544659996) (lf 9003074058645175894072) (lf 9961448981879698046982)) (node (lf 96218744414351) (lf 6420241649148895789096) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716473473078755400) (lf 137998104920076) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584194609) (lf 1071931485487235080) (lf 7584194609) (lf 7584194609))) (node (node (lf 118209782145171) (lf 963882476215304259) (lf 118209782145171) (lf 118209782145171)) (node (lf 1098979476296319140) (lf 7527091331768779194412) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 778333) (lf 82471626866710) (lf 778333) (lf 778333)) (node (lf 729145) (lf 1044912086343614476) (lf 729145) (lf 729145))) (node (node (lf 15033958558) (lf 12080021520) (lf 15033958558) (lf 15033958558)) (node (lf 1564851) (lf 8265006135112823734324) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 134150821412912) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 738671708118220820) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110512261111941) (lf 3309923) (lf 7969885242734605287460) (lf 110512261111941)) (node (lf 128105521160357) (lf 1134992876326518812) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502125705) (lf 1135039055815114836) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016824881924623227781164) (lf 9002641686692668473352) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 44531361882121) (lf 1008898681950502947) (lf 1108004263508508752) (lf 44531361882121)) (node (lf 62125695688749) (lf 7084360464600666636328) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308436063486623764) (lf 1098963530625744908) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443662547) (lf 1044909887320621064) (lf 16443662547) (lf 16443662547))) (node (node (lf 5973155863) (lf 15033172035) (lf 5973155863) (lf 5973155863)) (node (lf 105015777091735) (lf 8855355984270085161004) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826971) (lf 90170355744804) (lf 1826971) (lf 1826971)) (node (lf 1024097) (lf 9076842996352382992396) (lf 1024097) (lf 1024097))) (node (node (lf 95119098552453) (lf 1080976068271767568) (lf 95119098552453) (lf 95119098552453)) (node (lf 8389107765) (lf 8855446060660679245876) (lf 8389107765) (lf 8389107765)) (node (lf 7315693605) (lf 1130537659237564472) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 1098959680724140052) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p37525 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ff49369059251f07943148371044549b6318847d08ba147c84681e90e8e41dc13c823f0cc20b3436286bd2112199431086aea4d3421c842907d24da49a4842528d82f6405a945c03f24e54a260f2862b04454a1e8e99058a50b18cc8c5527f8e8e4232934d27724d2423493ec62723b149a69349059009649dc03d87a710e6206493f901724fa0e14941c17b20ed4a0645388770b9549f631981e90482090c13c82cd20ce49f483b527f8c6607a48c5838f20ee090c166906724fb1b7c93dc423064149a6025927724d201ea93cc07b24ef008c93ac60724e7120c21f5271838a3e7a936d0830ebe41dc93690590c664992936d08320fa49b493190670ebe41dc1c3862b03ca012c21581830a863f7c225915d108a07144398f9f0ffa49be1678220a4db41f431581e52106012c846925d108a20f443988a10ffa1e84111807b06e2060c011922b202e3f7c0d980cea4d721149238220a4d31ea4933c831108e474a932d18b24c705f480b5261830e41da92fc1b3006e033a92ec42b0c4e1414225525b801a44a292cc1b324af003492ac0170271494e3a7908aa4a30e1c2918732a49f18d4926c74f249745a48455249801a005c1ac813ca48f21cc3fe52458e864232921c5ef0d85147628e85170b1549068e88007a3522202002c06720b201a483e862b00c23e7c0018001000a001c167921b044206ec3ff8831108e112c281850502da48fe1c3908c8bbb17742eb923d85a2088291dc5ef0e3148e63d491b39062211c8e844478856111a299c47b236514c629885790a6548de37e92358c2217d2919c611236948c601b922f8366477a907c371241d48b63b0875520ee0d64845522b805200947a652298c4e1424225522790e61e9a912c05b010d0e6631d805f08b90e5e1cb83df0731488e01791eaa443181432f521f809a023c005521d8e320cb4354520f83ca483a90dc1e5059e088406b92198ff2485e44d87b4a42b148422e5213802200340b45211801a05aa907c61f00a6088a3e4c8930f914836141920b8912022a8a5c5bf089e14aa0b8c06b229505b60b8801702d91c8e24784c08e3b045409b46a98e46179438e46a58d52178c35252099156202e44b880aa40f1c3c3888c3c8137131c25f809b01dd481614982dca407185410852018cce1b0a8ffc093018947f61c0837b07e547ee20d8390a3f304540b551f78bc2178c36151f5815e29d2444c831111147ce450883d23a107e60f1802b055e07e28f8c115027947be33386a6a3db024c07751eb8126032239bc6fd0e3d1cce39985eb0e6d47a60f4863d0485479e20b9154a3cb168c2204827913e209a8f1c5e50881478616282cb0532031a8efc093018d47760d1819d018d476e0f582990041476602591bea3af0dac11151d5803217d28e9c62b23a310ac22451cf8856015c22551cd86520fca8e5c03f027147260f486390be9471e89387a0a35f11948d751c58b761302503c2770c72017411f49dd940e277438689d8940f1c3c3888a068fdf01ec3f788a30f45205e44d8816a387192c1109127110146ee4508812a35f46bc8dd807aa38346a442951bf885611248dec07b107a46ee45087a0a3731cf471a51b7852e0bb26a9cdff0672354a42dc89f10b546d624291b3806a10fa8d8c5f50ed61c0c2c551af885607943fa883d04461c9c22551ad8906196a8d5c62d0cb911162158444a353228441e51a783c607e28d2c05b010546863b591a0a3470d341f951a18dfe162a8cfc297013203ba067c1150271032e065800f019d46762698108894b065c208814b0381127e24f85630949466e2db8197029a06fc8ccc50d0f371e6c3f351978efa322a3c2cc4319161e1464647798b521de28cac7690eee1de437e860b0be904ee09d80110281464e0f380330c260d5c13e820e8117022c0068088a32300fc21d479580161e543c9518f90f21f3e44f87cea31b181c21c518b83d20e0c13c8240a31317f40fc51878a3e11728c2c09905be03ba8c1c1df0b4e07628c0c33107e545fe1948392a2f707148bd80eea2fb00fc09e517b803605aa8bcc47d0ded06e60ce81b8a2ef04540b7517583ce010401051738c1a12b4220488d91422232693cd291a4e162a8b8d16b110545be30a8041087945b60e28169003603ba8b5c8a30fdd45a637e8734a2cf045c1f95165822a00f41ad813c813f068c04f50d18c32186c868515783fe00823f1d1570fc5458e31e8240a2c307a4121515f823605a28aec11502d1456e24784c4a2b303b41795157916221d28aac29705e5454e0f4863f04851ebe44d87ae9117226c44551518dfa1c628a7c5a5229b1da43bc514b8c7e0902431c8b110c5219e3e18876900f229c403479b8f36219a8a4c81f113e1f6a8a3c81f113e22a28a2c29705dd450e317865aa2830a5c34d82010589198e2f087308cc319842f08662a27f4484456513d8c6a1cc289dc1eb03da0fca89cc297058d44ae204912a8f3b1e743e081088fb320d43e1c8a70fb11e7e3cf87c2a26f07f4161481d914e207289ac53b09da13f2899c349225d44c6194912f852e0fca896c1950b4206b2895c32706e944a6308843ea24f22843fa4811912e2042407c8b1101d449608a8020914b229c452512391621f8a890c79f0fbd447e0ca80ab035e042488ec7d9114e1ef288dc67107da162a88cc493097d) (ReplayFast.packedGroup 6 0x1e9c4188873108e1ff42258151251149c68c181df24db16ec2e852698dfa1cba1a5cebb00c63e7c033901713aa09e4319907d00860064006801702ea3f7c924926925a20d2a934d08b070a49a21a5cd8d1b160f241e5823d0696105c16683f305c2422495a884111361ed406c8139011e06cc7a649d5a4da41dc02d9017250e01647cf848913aa419c07992bc93ab017482c907700b6405c1b480591f3e419c4f082cf076a27344ea832923f549b683b907d1d764a5483b8043001a4adc033806120b23e7c0c08fdf24da03c492f8f4ca4db18ac12a81e524ee01ec93687a7211a21cc29187fd2512033c2ab836703a605b2923c6030cce1bb435145dd86d24a22044d0850bba3aec0448481260e120483b9247242a420c9858082a48f405c83b8481253d48fe0188082811348fc2ee8ebb210a41f40448283010249c49429059248e419a938c5dd1d76421491f8089050602040188fdf241a420c0bc9016811341f483b930520ee022480b842b048a09ec82c906703ca015c31592470106122497d92cb0896211443987fd251208841b382cf24e24572965c50320b2015c08a92cb02dd4bee83b93092105491e315805703ca003c008802f1e9a03cc7cf81c501de05a48e982cd06ce491c4224089a61a4bec044530d80aa10ac122827b20b218ac1b492890ffe20c4423844b0a0e420c244929fa61e020a91fc5dd1d76421494f923e82e307a40b8529f8c62120422e930d242a14a4841908d262a41dc1419221253d4c56318848108ba4c34294908d242a1d34841530da61a4c4e14192a6a61b405c83b928720ee405c2409187261a4c46043930f806205dc7ef530da02e41dc846836d04f60e5c4f0525d80ae4972985c031261306147ef526780ae499c8eb52fb89124a1e0bf9082a47f41f421585dd1d76421497d82832612405c942905900ae18ac983848921060204008802f247e3d34225884111361ed49439213037607147cf9067011e0b3c06b5287870e4a1a984c283260e1224841930382f24c0a90fd21f10814c1e141808aa47f140c282923f02dd487e44d87b501ad1e4e315805703ca10ac04782cf243e1e643cb8793106221cc45188470ffa1ecc225822502ae035a97dd07d20ee4bec982c08b0912420c0c293039fbe4c060188080a5f741dc122827b20b24bec24490830c56015c21583ab0a864a24966844aa5f741dc04183ab076a00c497d89e0a5ff036490b8840a48f491c11252fd8c5e197297dc9d525f30ca41ae52f7a3f6106c1f382eca5eb00bc04052f384420c848ddd1bb0fe94bc6315805723654bbe0178082a5db18cc13d9263890e4a922eed08524c61772975c36904454b1601d92c4a5d341648d99288a5cf0f0c0ec52e58a464b8e1c3816ca5c30e1c1e5525da4ba4b348ebc1e523ad4b7e0bd8187202e485484152dd8366031a96dc7050e614b4e2818732a4c701d493192d31e994b660d981d8a4c7498c83e860700764b5e23c843ea42b18c490a52d58b9e157290ac47d24294b4e07e9066a5a303dc83352c18d2a1bd2931d2c124c54b3e215837124524a24966d24710894b2e1b3926725114b0683380f701fa3e7c7a6863303d236346c592c120ee09e411f824108360b7c964c37707e54b1e301803b08f24b16258843ca57f12bc254858aa533181c94c5263a0b24afc841906701ee03f47cf92631e994b0e2df858aa57f4afc83352c182f6060480b925f1fbd498e315804903ca498c166822124cf499c3ff5263a3da071493152bf81fa4af67a6860709064aee01d843ea57317342ad51878c5e11f48c352b7a51a41da95ac62323a148be01b80f7245e3e7a959c1b3006e031a8d9d1b30ffd49b6024836b04461fd445087a124da01ea958c04b24b94abe38083f28e3b174c8ec462180f6061c0be8183004648ac83b90171fbe06cc1ac871c8bbb421431085dca55b1cec84552ab82ea405a954c1e904814a9e3188479254b181c32f518b807e47c2310c62120ee462c82c92a384a2419a950c3590e3d4a7e39f908aa4d31cec846518b8c66462c80b9269253b05f4841526982ea3f7c932c6072515188613390668bbb421493292690c42420c2ee92878e8a42328ebc62923ad17763188603250e4164024929d0f521e9c4188873112a1ff423c865b0d8a1bb484490670c4a177416886aea53311e432d52878c6207a4943907704f24a5e1c28240a50f4a54310c63108fa1174290851f202e011c93c87a90f4e20c443988950ffa4234301865b0cbe1b14376908920ce188435687470bba41dc13c9058a4db49dc94a5269a10a499483e860324d241dc936905924fe008c91584b1088149fe31591d8a4db012c21581e90c66462c13c901704820e1484692290e8a20f484188a10f4249e2934c04b0ebe420c93b807b0f5220c442392870ebe420c93f926902f6060480b8fdf0a4645da934c38f25194996842908724d249b4841926520b2012494e87a710e61ff494c836700920794318929f211a18a4110929721120b44833529f8e621bf43a8908aa53b01ec01184792537181c21f5299809207943d388730ffa088c10e862521124a5e25e8f9f059e419a932d08724da420c318929724ca41da94bd08724da4a560c39082a5271f0c3f25291853e0fca936c63108fa1174290851f202e423402392790f521e9c4188873112a)) (q (ReplayFast.packedGroup 6 0x416483e80051d76090c9289017252a4912920c61d24814a5602580050c3a09ac97292e1038a10847cf80f7059e1b949455251895641dc0a0905920fa3aec025800508d609ac967908d02ea3f7c92987b58dfa18449504141a0fa3aec025800508d61874215824304d607a42559077252a140c2258845107a21cc45088190f42050480b80670706494412083cb04763f7c31c8421059a1ed484486cf06410506002907d0c3a10ac75d846b00964a54281844b107a22843d084ab20ee07a4121826b02ea3f7c3da803f00f648ac92c81b302820d64845873d211a4a5e31e9296a52b12ac263907689571d740024243800a190c14484ab202e019c121928d8c7e14843d4c47708b9090e0028643051e12ac80b828900ce07a475d826b1b1a362c83e842b0c3a11ac02582430a06112c41e88a10f4249447ef8115007e1ed4067802100f648ac0db80970a39090e025800508d60e0c03381e91b1a362c0b7816d022a046c7ef92510f52071c4188847256a422431c824305c20fca931c2bf07e54946025800508d60e0c033826b1b1a362c013807b01ee3e7c0e2916d22be461417283f2a49b494484644ab800a190c14782890956131c28f9244a45f1cf4845521588ba421e28f851ba42a4232255cebb02ea3f7c0238143000a190c147828904d641f4215861d08d612ac01f84c70a06154c225883d11421e8428d87b500f648ac0d9814102720f0c08c81dd0b8214d23dac03f03d236346c580f701fa3e7c7a68063012648bc01084af09520464961451b807e0014135851b0a2a1ed403d922b036605041e181e08f6b36346c580fd1e9a4afc91744c7800a4914002863d070a4932255c00520fa11ac30e842b04d61564281844b108a21cc44384ab0f6a008c9159191087e12c42fb84c7210d1ed6002907d0c3a10ac2358503089620f445087a103d209ac03d855d01ee03f42dc8f9f1e9a14d40318093006e13c401044ab8ab24b546c68d8b0a3614542c584ab245612a48c844ab800a1874215846b04d61564281844b107a22843d0884510e6221c03d80fd1e9a48bc25587b491131ea4444864aa42b1d0c002508591121ea23dad0870bf2131e36d864a811346442ae85a3098d001693180051d7602249899084800b4a3495190850112001422f87b5202e01a490a90830c0e4a523dac7b5251a0dc4846929d0f6a0d9c4ea80888f6b421483386070f694a6603492148f6b001422f87b521064a5694a924983063f7a25dc4bb0b151ed63da908d0112498c94c8069202e05d47ef924925594a6694681e500921ed4846862904461ffc4188895000a117c84280890c62196c3628d8d1b1611742df851325aa162c25b84b51f3e422416786b28f6b001422f9085011218c495e9017253a4a3402481e5011242148c387b500ca4a6410e52bd80d214a422e47b58ff2226c3da928d00924214044918700d2019480b8f9f01ee0b3c06c808f02ea3d3492c8fdea51b4164044908524c609e49535263a51a498c7ef80310112001422f928d256f017c0415263a4c6420c0c29076a4c74214044928d00be48549315299859e3e7a946d07701123aec9468ebb20ee421496f8088a52b00fc21f528d80d24a3293bc42103b10226044800d000a117c94d9084898f123c2c544c3898615ec2634089a0fa001422f9085011249dc84184691d760a0c941c035010d1ec645087b0911f226c4475277a10a483475d9085000a49947ef92770c664164833825102ea405c30b804b03ca18b484482d104421fe444d87b50c0e117c21f803b1e9a03f494181bb038a3e7c04780d6a507001422f90671d76421430392770c664164316908924ca3f7c1288175202e10fc00886170096079416882210ffe20c44239282a4ef42140028ebb0c0e419c22f927701fa4aec7a65277a0ce3aec94c9085000a117c303865f04f24164315865b0d8a091493b804b087e00ec7a692951f3e0b3c937808f25161fdc90d8421114606ec3d681d9034a463424b80b2a52b004482c862b08560714909816b06ce140c94a9288a53f46ec18f5299a10a49949558fdea52b1ffc418884708994a2e0f292f28113022483e5287811a03623fac1c502d5022604487f51d76001422f9278a50710ac0b58503089949e601a8082a4c741dc002845f253e405a3fad05920ee419c1278057000a117c842806f050a198430386c50cbe18b43179089211a0b448eb87f51142204c21f842300760c8407e8f4c8113498c0449082a4c70014842846925da3aea044d077210a49e4044908d24c618143a0908aa4f3405c8429077000a117c9418ebb04f64c42931d0850c6641dc002845f0cbe09ec75d818125163f7a414c8b110520f72044c00508be148c2ac4005a10a022400280651f3e017c75d8069202e01ac82c8043253a419c0f2825101ee0b3c93c87a710e61ff4937821d0c520d9c84689d58a3e1cca1a5c63125310016044908520fa2754002805d20b201647cf9067059e010c02d90170c560794141842b241a420c283844b108a21cc3fe822506e242343179262800b4214044907d069641643158ebb13aa4a1c83380611f3e010c12880f724de1fd445087a100f649dc0029082a4df0794128926ea50f419c80b8ebb250e05d47ef80fd24b23d32943cebb202e05f48419277069641f482c8043254601ec315842b0f52) (q (ReplayFast.packedGroup 6 0x88288dd11b20fe118c84751ada0ce18ac167824f2313211c9568220a30b4614835824f20b9461612b826920a545ee31c823e916b15bc45a51778b8a156a8b6d0650dce42028b1c5bb0e45454e0dd912b86ce05b288fc88f0d5d446e236846121013d3631f845c9d7718c422e48b58ae61302458c629235d1e4e0798792914f013c90d48a38802447a450c61f1d75227e31a9176913b188c7a6489b8022478a44bc06122d9224e030917a90ff1db488d487d808a4a8a439c04924dd21c602b92ce90df10ac91445dd80ae1772436c1e32311217e30391ac835b06540d641bd832e06f20e1c19703851dce3b1877283ef078c0fb41fb83c607ea0d7c195035d06c60ca81b0835306540d441ab832a06aa41dc39f225507060cb81c0837f065c0df422583ca089210ec1e50439112e215844a84430794110421f83ca087a226c42b08991fae41d87ea8fc320ec3f047d590761f523e2c83b0f8920c643e885e8fa721f43e9479990621e623dcc8310f711e5e4398796908b21cc42247b790e61eda048c8970121214644b88509097225c4254803912e200a3e0c8970f81207e44f881e9003227c40047c7914e1f1a3c8c8a70f212136453884c905722c441541139162044a412c8b11049215644988b4905f224c44e482d913621523d6c8a30f59002e450800a8bbf21fc2ef456d90e215b2415c86d0ad91f1e437856c87bb20bc1ee47ab905a0f723c8c82b07b9044e3e3811281231eac048400b8f22002a3cbc79700151e663cc800aa11b014495a508b80b64bd2841c057251141f623492b0a0ef079c9014a0783d2281a0fcc5ff03f1419e02b91d28ef31da43bc505980c64612090c1a102411c263b58708854307ac150423f83d208fa11ec1e9047908460f38210841f079c107420b83ce082a106c1e7041908ee0f4823a8ce31db433847778ed21dda3bac7690ee90cd60f683348413079c10441cf833e073a3bdc7690ef53f7e0339162907b18ec95e451b80ce4a12255c06b22a5022602880571f2d00160028fdf20fa12ac02b9059011220f402d851b22c6491228dcfdf20fa12ac02b9059107a022413b851b20ed3f7e04480051fbe419c84150178baa1aba7efc83d000a1d843a4875520ee423484585290c760e1c8b4483d8112405c41e805d238641dc0bb8fdf247e470c83b901702fe420c044847f245a015483e529d8d7a1bca8e1d1c3210648b404491c3210620f413b901700aa41f423f808aa387022441e827700ba4c0c80b483da02e416441e808900a6470a94ac03508f6021a929c08f01b1493635e86f6a45b02248e1c4ab000a419e3ff92449d77094c8e147ff88fe147c1cc44ab8112001483e84ab0ffe119c841923321161d5c39e924d20ed1ffe00292cb20ce00143ff92449643199c34f47ffa53a1ffc83b84ab000a41f430e8089257e148c1c3905904a6470c75d47ff8956001483e861d07760eac974851b800a1d84590908289570014044901709563f7c0bc851a8c4306ec0ef44aba0ce022483e80050956119c28dd253210512ae80b907d000a12ac82c8253259e423428d85f70bf64a7484590830dfa48b438f451ba0fa0014129861d0856188441887ff2512054494a44ab895641dc04492bf0a354b1630692c4a263106c89847df8fbe0f7443e882e848309dc02e81e9140e18e417082e704814b2e3ad9082a57f017413b9088a55b20c43ff4b218e96423431e852316413e7e12b8f9ea55712442594241a592090294ec0890bee46d2929d23324a54a5e24784b2a387079416886cf23854a56225884510e6221c372864aa44b00d42429224a4d7199c88c51b38c3a46ca8b1c1e9071e458a003c0070c9549862c08534a49f16fc297524b83d20e1431e823ca493123c25f508983d24a5a75dcebb2111216645388588fb31f64212483d907a420a263c42b098d48f631e838522d148be8d0858b242b047427a5177a4861cba843c6cb0c95088e0f282229f3f079430f92ea81130224833444988560d9c22492889e9b079495a82d924d53aee92780049b1b187491c44498ffe20c42244d8b81e201ea590c38f164111264238448964300143ab924a8c43211c00282438c3a4742044cebb0112090c281862120fa00140be90170a522c8241ec75b00091e9e2ea864a8c430014239826b08561874025844b107a22840c3817d03061e8483b90171fbe04543aa908b06b2188407e8f4d006e06cc09b4243800a3aec04487a7048605f480b806903063f7c8bb838716431d248464b1f81ca00823d3c0051d76022429b86430916090c3d38289000a09ac2398b210a7a2c7a3d3d24902fa405c033838322ed131e283844a84873aec93080888283079491e40898282420c75d8d8d1b16090c22f84c70a321484289901702ea02247ef44c78486117c2ac9082848705048418ebb098e3f7c12185212555090e75d9083048605042638fdf030241dc0ba90170a3601a431d8387079205bc8b4811b06c5131e0a09083210e420c255907702823aec263901700d204540b783870a35131e0028047098e41643d385eb0bc218ec950922f21191e9e002826b242a1e9c03d80f7253a3e7a3d3c0050c3e1e9c43987fd253a4a5290ad22b24b211dc90a52a38c3e49ba94ec0650f5105060a09082a52b49bc7cf528181fa01ea928d28110b1050625590770282) (ReplayFast.packedGroup 6 0x148338847255a210490b862b00a2110c8bb80fb059e0374112912b02964c6a8bbc39925da45da895d12b01b94bde1cc847b090e42043ad9282a5e7187c12991aea5db1d6c835512b837644ac11252d18c5a180c376865ca59b07648c181b8a59703d43a18f52a57b1d6c3af907aa507121423d907ea45b423c83cc75d20f148a62d185d0a3a703740a58224a38717140ed51ad895e110283ac05b0101407645a926ca03318342204f9f86f205ba3acc0531f3d1cd61cc845f048a406424484810ca20a0c39a90550ebe416a39ad0751f363e847ce87590e9a3ea47d586fd203a1cd283ac04f20ea41fc8e19068a0eb46b4914875f20e946b63af9062a0330e64122845f20323e8c82e906b245211ec840511fa30617440ef50198732474c0028399223e091422f804d08f64064829905701f61b9c30e91d1108220b48d684e6a0330e64122845f0eb645dc8b687fd108a419c80c511f8732447c8e9c75b22a712147d0511f800a0e6423d824508be4c6c88f905320ae03ec8a991ad890a153c916511f800a1d6c30f8245223e0d9c0b681bb23a645de2429068a23f117c9519019890a41fa7a5c1b30275001e8e886cd000d22764408555a352419a1ccc00525d23d2c1cc805d113a3e34941805d1e9a3e7402a824504f609dc7d18f9b1f3218743739019110222148d4882d0896141c7d092ef1e32040401a85550876171424b84e8a033192c2fd87611f5248cc7d0489d8732017444e827b0c6608fc330865f0c063e9e35e86f4913b227404549e1a382138a44ec00525d23d2c1cc889d04ee27847d350158c3a1b9c8e888410a9e4b427d3d06302fe41ac831906924661d5c838489d80ba4a0c80d805d1e9a405430e805123a2210441682772032404407d86e722ee139a357c41508510e66357839926063e747cb92e91f1a3d2c045824505062272357c3991e964ba4002808b048a0a0c35791ad1f4e414c4f0c0fb13c13e9e02891c32632418a357c28326064bda1ccc6af25d23e5c7a58fa31f320e640024fa584464b3422543999f1a1b9c1cc8f9d04a6187c7d39067020246a478c88810c9617e49628fa48733017c1cc511b82a2112a7d3c9e11f190e66129861f00a60e649678fab1f4e483c16888a10ff2175488f489da6323e6a357c08b0d5e3d2c974800526360134122911b01f641ac83290530c3a2274951906710e241bc1b391a920e6220431a916920e24ac62fd86e30c95446e4f0931aa03b0d9c95146af80be4a0c02f845d0c2e4b3c7a592e9000a0914357805f010600bc97289e193ea05440a689e113423e0e2e1841d039d1e9e16782208d5f406c807901d009e0b6436682210ff2449c44788810f4e1aba7a5c08b25d23d2c7c6800522364ac49328f83050605dc7cd52b1a5963e8c1cc92331f561cf47d44f4b9e9601747a6911b006a1554979843a9e973d2c045526f806a424e303843ca0271af42614f4b9e964ac488d92e9000a0914141901324de424c07d906324661d4c838526f8506415493281771fb1424e00292e9256209147a5828320260134849907520c600d4303862b059e4864374843d04424a2c24b87f9084220b498e5093a56209147a58283223600149749013009a0da4849862b0bba1ff4422844d24de053490c526fa4ca05dc7ed5093a0ca0b3c374842324dd404e80a9013201e4044028862b01f60b3c37492849e97022c958800525f64ba49768245009a4af4167930704421fe4416881701f600d40418015262a023c7a5909325160c7c21082a30192125c90c931d8376077c2e284e4a62b4c1c07d91aea60f187c3159080a5f7415c231905ca5e7173439152b986520d7a7a5cf5108c63d2a958d11b00be4b3c22e85e1256146be16791aea56300d421e848f257213128e9c0fb2431446e002911b23a64ac47d0930308c23e7288dc03500ba3d34043827b2235474e00291d3256e4c1c88d52eb8c5e197a95bc035256d474e00292e923a64c5407d92eb25e6013497d931d08c2416c31585dd24321ff4422814d08994c760bf907ea3a700d402f8ebb23a6021a97bd075202a415c1b4906501f60b3c4f092f7139946b60289013201e46b48085019a032404c3b0901aa637403c02790152036404412991c2a6330da49515317812e031a98ad06908c24192989c27b26230174042530f8c5e49a2986c1e900414c2e0f4863925520084984c32f024146168c2907b20aa094c83153058c1a4a5a981c05f1d754bae97d92eb08c241a4127905aa5f741d42309078a5e7406423090148923124404f4d899b0e36242c552eda036118c80a52eba0ae41d41279064a5d300d48d252e581f603d47a352e19f461d247d552df892a13128a9d1531f463e747cb86e725ab4ad48335153a2a6139c429912723524b54840906720b94b568b690570112090a8b6c04f059e187c1105153a2da1b9c82e862b2432454c95152d1905a139a967c63708b94b2e7d184631f39424e95e92c521254af6832846320d54ad68e084e6a5633e842368fa2a433013c167822124320372951d06725134b34841528588464a2a937c32123760872922c2cf011e18ac8d7522d81123e8483491c320b548a602891c2a3134624833521b8c1a10f2849c6e70dc2424a901c5790b0213028f1c6ed0cb5474e1438f4d2235470e833862b059e46228d7c0d92432)))) (q (q (ReplayFast.packedGroup 6 0x26fc87a805f08fe4bba4dfcfab005e01344df90e1234a18743159111216612241419310a34b01344df90e1234a483488851a5a19e487c8d2805d00b242cc7e6916d224e220492251a59f5600bc041848500993eae8d28245137e438413b90b3219e3eac82680530506444430f827d212e3e0401582a710da1fb489387a71f9a0884168911522d6220c90f84bd21ea4916882922d8dce118c32551a5a20a3e0402691a5245a00d42428086a45b433c080804300be017402c90f5216649147e651a5a19e013401a8485010e0174859824704a6425c88886090cc2197c31686f49f573e040269225137e4384867824504fa0a0c13b9097222242cc2fe82a70c3e4af43f687f122d6449c40b888322da3f3488286e70202192c18f84631f5526fe026922d09124b2c4df92e9209926fe0a190cf220a46947c08101245a0e74140827b212e0b2c8598397054e0da44df51a5809a48b4244802f234a413493292bea5ab4afc82652cb809a482c91652bf82ee402a95ec02b054e469a941c05306d2088a90fc04d0bf648cc88b49e98c26083a4d0c609041908968b588830c95013601a910d009a089487a89e91342444402d8fa3890e020a4d0d097006a3e8c2fe84670c3a2684867907504ee42cc88291d38dce45de44e864a93d30134886803313d244443b090e104fa41d24f4c033009a0a0483a49a1a19e09144d09097006641d24d0c25f048e096c88890b30a364382112c035009a11ec8d24145848a0202042c1b303b5013602690f500be05147c0802f08f6020a026d04d13423f340a28f81005e44342218531044a0134859805d2626021488882771f45013602690cf0c5627a442392ad0f4e4256122808a93d3487c8824225a09a141c7e6804d219e117c11291110c3a112c42392ad13d242cc12987a693d344141129111209a141c7e690cf0dce03ec50586f30d7a281c84a422588be413428384431f9a0134867910501f6111c42088470986485c956862d13d242cc13d805d0886130c11f9301059a08924f4c04d219e0b3c31591d2934305147c0802f00b20204826910d25062684859827704f645da4d0c45f13d2268484b82450c5642542aa8283110244442fe864b0dc64412941c1451f020164977521f8a0e11842254fab85a23eac87a49a184fa42520a2d04d221a05147e689a100b24afa4fac033059526864d089e988f643d24d0d10d209a26844f484430a0e14c44da84872222433c134825f21c24a0c84b49e9a19e040488249a1a21a091422f904d219e487c859817f21c209f41419097222200ac15385fd0c3e21b48b588830c96229e3739104828b413488690cf011e03cc4d0845f028a06ec4f489f52602091445390b3243f09dc84a48a7a19e229c315861f21ea120488849f5809a433c02f805d21ea42cc283862b059e487c22549e9a57a41324d2c6330c121e4e954823f041e44c410641459342117c86780f3209a443423d90f50a62141c0bf89a521c205e40a2900b13d21e4c859805d04ee4c024f4c0310056425c13e8355139f185410749c5828a002a4d0d0cf01e60344050904d221a2714965904d0aa227d40a689a0938b443496a89c50a8627d24e2d0cf1e320f8420f8419058e15044e289e905f6273a96ad04d221a4b2e298805f257f020c01892bd82f2402a943c61504194a0e8c98755222d08260198208a45b1d74888517b8e9e445a8bbcfa3222142663ad9110a12b05fc87050918066020283fc05901053eae25e91149f471d848704fa18c3e09641104f8d8c56015c16891889ea70ba47a8c63922c13d3e174917a9a1b089c076816c898f10741ca439989e61c140904241866e04ea06ec055098d022606e80891e9e0e642618d0d1a1609021ccc0dd1ea23e341cc8fa102fe3e6a1ccc48507313d4606e808907323d447ef8fab090a3e847a9851b0e9a3e6a7a9c0dd01123d441cc84851f423f7c9704f5181ba022413d82771f461d747cd4f4f88f60e6206ec0dd090e0e62112c051088e21049019217250e4c2a06ec08900ba0e6422f800501ba110c028907f04ee4afc97a8225212a3d4431380f5011e4744420921701b20b3450384c2844b41fc044805d04ee4bd495f8005259603741cc907f01121214028845f0c3a4744420921700ba09dc97a92bf044a3d3c047908f01b242441668a069e9f3d3c3a48f52a12342643a49090a0ff0e64242907ea2d30afc8a9c66b012944ae24b869e844b0894834508f80a2423416992fea0ff41fc95e908ea0ff1d6c91650798886130a80ac63d047d03761cc80dd0a6e4a0a06ec08901ba09dc02e8fa9806a020214fc29f0be91cd62bc8581098903761cc92bd0e69036e06e800901b51cd683c873493c327848e84f9da0d61d748314f978afe16242604f198b86073a04ac09505411cd639a9081091241fa39ac47f0902423a112c7610e92418c95f907281130e6480a9153202a1cd47cc80052256040478c908b1f1a3e5c1cc847b1f3a18ac044845f0a0e112c42392ad0eb63e8c2ee8f9b22ee0c0c112836706e23eac31791690ea23ea28bbc22306ce052c2a783cb152a075459b45dd849e1772895d0150732454c80a8f97000a0e6423d8f9d1f32117c37485c925a940561cc912b202a121482d501587324bdc002912b20a6117c243905d01f6014480a512b8732121c1cc845f25ee) (q (ReplayFast.packedGroup 6 0x13478a826b0d8a03dc0008639008a398472e90e10bc608f40b892a905ce0b8487a8017001a4cbc84b83f306920cd42f2820e8bc743840268f1504d61b1407b80010d7a178a997c61d08d64cba2f1c37706fa000431c804d1e2a011411f8015001a01ac87a846b0c3a178c84b932f805217f444445e39cc239742f1932f267a3e02997c61d009a3c54235802523b1178e10685e305420fca88ac66f0541421e0be910ca0f305ec826408d8bde178c38f4001811a444488a8fab20f2000484b85fd0c32421c99f904d009a3c544439227268908962fe86190d9e089495e4d8b804a01146c54001a22a023488886cb269644349a49227110e41e40008f81222a023488886191f56013478a864b0bee4414020932f268e43d29a5d3490f42449c88a8fab009a3c549a590b300920504867534b811a444488a934b2692489c4439079222a023488886191f56192c2fb85fb0ec2010488b90e106ae09c4107534b8d9a44129a4d33f209a013478a9345a68a010c0248045009642cc7e690f5251a44340e2804d1e2a060c0c3900b21c20e0c8ae5345a0f2013478a80011f0200947d59344a67f41e40268f1500023e040128fab008e4cfc9a2c07b01fa433a99fd33f212e013478a804720f200047c09115011a444430c8fab220a4cbc99390f50bee01049a290e10ec244349a3c477087d4d1699f9097011a44440008f81220a01040268f15222a3eac83c8047264e17ec88b85f70f42449c1ab820f04e2433c0a090b2a687010421f533f811a444488a8fab20f217f40268f1500023e040239105264f009430c80ff0d9a2226444807aa0f302348888519809a000c78a40718a32144c2c54001811a44440268f150002000e2389104800302348888003212e17f488a86191f5601c40009227110e421a038c04d1e2a010c0238049008a01c482690b31f9a41e487a808d22223eac88a81c523da433c37986cf136e27e42278d0c80030004983cfab009a3c5403d927ba4f6433a8d6c0f9220906de0268f1502ea4c9a001d07921ea000c80590cf222a023488891050d9a013478a81030de627e40c184772219000e0268f15007241e487a81e700063f34032809300420454826804700023eac8d6807b0f4a20b408c907921ea023488891151cc2397425d9105036e1b34271849723bd46b699f9104800700e400090cf009a3c540229115011a444430c8fab0d9e0b4c07b807b0f4a489c40b8887063e192c15185fb20ee0d6c88b4001a0f243d40268f151cc239740008023000600a401390972016441499f91ad1f9a44540469111220a1b3430c8fab009a3c5486786f3235e26dc4fc90b308ee09c49835341830e43828d6c615012601948ba8119235a12ea99fc04d26423c5299ec2bb07e54ce60d9811525bb0d5409b5079807641e4049804d1e2a012c88a808d2222186499c802720164b7424b9105219e1b3408189e0a67344140268f15222a023488886191f564764990c103219d001e30c8006811b013478a90cf011a49ee0819104811b013478a927b21ea487c88a927b21ea433c7d5808d1f1a42ca046d11524f643d4311804d1e2a02347d58e611cba018c990909700524762990c04113494c2e01f9128a4f7013478a927b008e0124826930b216549ee9909105009a3c54992927b004600a484b860925ad4c960268f1508de4994886527ba19e445488286d51f56013478a807b0f4a20b401f927b09c54c6e84b89a584ea269293dc497211b181c96544bb896e12ea0a0c62502811ac60d991fe811b433c7d59115009a3c547e6804505a603dc35890e1266e4ce489391a90f6249ec859863304f20364046808f1f02423487a806b02e208fc1be82f3052e4c6c0d98037019a125c88286d5264a01ec271933b905a1e9298dcfcd0d6243840268f15222a433c99c912724f642cc28d931aa6731ac48709337009a3c5486780f7008a3eac3d0807b009a3c5492290f52622402c932910d08de441299bc04d1e2a008c0148027212e402c999c27f0c124bfe1aa820e8d63013478a86b1004e402c93292fea11b4914846527b8c4a21ca359c33b26651ac686791151f560b4c0268f1501ee011496a87a5102e1b4c93d45d78d62175c35952d5809a3c5403d933721ea4414237910d24ca4a6496a5337809a3c542349328a63b189401280f126394cd60c090e0a66718040fd53318c464cbe01280ff23b14cb61948394a65715543d0532983024434932900aa64f07148265325809a3c5423292a721e94c8e318847924414c86988900aa63f189402480f9263b0b6403d92e1a38e08827d5cfab25c244440268f15219e0944133825d2166438484b851b007a4c6e4df904ca62b18c4989c47d0cbd4c460268f1502ea060c826929922194c2e0268f150a364a64983d0e125ff061c88652fb82ea413297bd21f21e94696122804d1e2a398472e8609041e4ba482691a500ce2692974c04d1e2a05ec0ba90e106aa402a970c04d1e2a09ac86752cb88f210f295fc63f047d3eae0268f151f56425c12e90cea48b013478a921f88ca441284ac5c503c13eae0268f15212a43847d591a5a16609448675095809a3c5413390ce9f5709140268f15219e09ac88886090a36083c8268355137f05d4805404d809a42547d589bf048a433c244911104a642cc02e92f4a12b42544dfc04d1f56) (ReplayFast.packedGroup 6 0x46740dbc7c10fd1013602681b700ae015475241b7809a3b240298eaa809b011c024804b2049000e240930280033e94337804d1e2a00040118029212e182421f4001836e000400184bd21ea013478a910508ca0b5c7d58fcc836f00040018fa5097a43d40268f15220a119416b866f036e3eac3d187a122d646a483391d12166174c13a8279219e425c87092bd00521acc0fd8f81222e0ce4805803722513e9616b866f036e3eac001804d1e2a117c23c848321ea44347d287a30f4245ac8d4906723a2111c85985d30a0e07a4031827504f24134867909721c24af401481fb1f020ce4049803b224a402a7d2d10508be0b5c7d5804d1e2a3e947e6d32100f53e963378483221a013478a933726813d3e0308e61822a45d272fc62b0441396e8e6871e8fdf4af407e87ee85af0004001804d05ae3c52337c0030002013478a866f05af012c16b466f8006000416b804d1e2a396c0118027201600947c0866f212e185472f83552131397e33790970c2a4444870875725ad206640c82109cb7013478a911108d6187491c9306937f018c7a947ab8bfa00a43d187a122d6449c43681fb1f420fec14983208cdf013478a91110cde43d4235861d00523eac93d91d88f4f00a407e87ef25a919be00184bd00010c8630f80491f420c8411141b78006000425e81b686430c9c20782dd10221eaa175c61f0bfa1b9c32541b7809a3c5493d90f5036e425c0008003048242cc31582eb009a3c5401480491f5646fa175c003000212f492290f4836f000c000804d1e2a06dc25e92f6836f000400181b705af12f487a41b785ae000c7308e5d036e444430487a705d60c84826866f0692010410691db07e607341bf81688cdf06dc88886090082083a190c04d1e2a0c844df42eb8f4e013478a8321201606dc8888609000218b400182d703ce398472e8011041e0d241ab92fb0036047438485f50cde0fcc17581cd01dd1e9e0268f1506424cd48054449838a05ca190c1b72222000416b8003048242cc01e933306420454315804d1e2a01247d58003038a1fd48ae850306ce3e920dbc00100060904859862b009a3c540248fab036e4ba48268449210608841b382cd112d1126000800304824bc485941b78006396c3d3900b036e41340008003048242cc315804d1e2a01247d58615041e11249094e5b809a396c78a42d7809a3c540018061209a0b5c8888e5b82ea402c3d3c51922f50c860008003048242cc8268fab2632438216bc00300c24134006860925d2083a120c0631e9d02ce2f7871e80071e9c19090b3009a3c547e680451cb6397c01f80b3264a0904886926522224ca484b802905ae000c02691ad1e290b5e2fe80290c3e01143d187a122d6449c43681fb10fa3e84111832707f60b5416b8829100a0ada994c32121661e9c01f9325048244349329111009a3c547e68615234a4d1c21f849721ea117c882906701f2210441686e309c54c963d383212166013478a824b04aa096484b90e126664442120c7a71f9a013478a93292222441407c932504814ca60268f151f9a11cc8d68241848202cc7c087a7007e013478a8fcd008a01ec0be8187005241348709339212d4b5e88b835b213308442208819818604ea120d0990f4246a43d3803f064242cc3039105264a419c96b90f48167206488887a7007e4ca489491170bf60c84859804d1e2a09647e680f1011e0094022843f0876185424b909701661e8c00140b3809a3c5401287ad22d602cc0fd81a504814ca619090b3009a3c5440c911104b23f3422f8d8b0f4246a49a2910d08ee4ca29a2d09910333f340268f1501e200943d3803f064242cc932910d268a43d4315846923b2092c40c53458f4e181c01f92d68f4f013478a900b0f4e4cd29a1c03b095e10f2988c039041921ce19c81f68f4f402c3d3911110e6433a90fc615268521ce19090b3009a3c5412c80271f9a011407b916d0ffa489c001c00300f51e9e0268f15004e0c848598fcd008a21cc84b824b262243d431590cf01ee1e9c3fe9227243e01ea99fc5c909d14ca683390f490e7433c13f8609000218b40268f15004e0c848598fcd008a094407b931121ea18ac439865f210f1ff422f922700f50c860268f150642444499490e10a3641344df832122224ca4870851b210d4cf601e9332a10f41340268f1524ca421a994c04d1e2a0c84888818726514c6e1f988a78e020cd23c9c61500821e4a2f1c06707064aa228cc03d0c260d6c10743218bc643d428c8321009a3c547e690cf01ee229c3ad910d20f311dc4fc49e1807610ea2f1c04d1e2a433c1358fcd01ee229c4f043219f9a433c19090790bc527860268f15008a4cbc84b861d08d6469424b89e122094b562fe92bca34b18540208440a0f3190c37c45e3848a1b140268f1501ee0114888865904ea09e484b90e10052108c96a87a30f4a45ac40b86b30646445c1538f810ab700ec89443218d8a3f3486780010c72178c8889105267e0c84870851b209a013478a80f7008a003403590f50ab6097440cd1a5212d156e0268f1508ca4cdc03d87a10f4a46a4416844709ce140c28385c5221a120c2ad4321809a3c5407b8045084641e40268f1504ce000431c8e611cba08fc16683211032489c96a802300524c6a2f1c0010c72178c99e933f8d7a08fa99ec04d1e2a41e603390788bc7))) (q (ReplayFast.packedGroup 6 0xb1c2c485770966001424c89c280e7394c1f683e300e60bbc520887f04ba010419c487f948209141f683e300e60bbc2bb857f0b12161443f8e5300260fa49cc91bb04be096c65c8ca90c66181c84485f50e124c8c25f4a4180e60b347298a41169600d464a810119612d2e5a5930d271300d464a530d8d920aac18f881522d607e48ddc041006a3272520c3ed07c601cc17782cd1ca6008c9cd9381067217fc8d387f1102e1e5c36f831e8f2f040c07e8cea8cfb0e0c90946659a7e06046f34339807e34c406ac1a1033e06040ba8d831aae0e0c0b440739ca60fb4163939b270203543649399067201cc64e80fd0cca19f48dd8d7a8cfb4e6c9cc80730cca0ce464e80fd07da0b1c72980d50d924e04011867d0f2e45845208279261a360a211c81708460c8a986c1811111290664e828f0706355c0ba8889807e34c23cbc6170c7e18cc6c38d91009617e423588888cfb4e245744665993a09149c8826b047e18cc6c84073a7324e6c03982452722097412f823f0c6632e2039c5ff06724e641f682c71ca64e6c06a86c90cca4e040fc87f1111619f424c8cb106720fb41638e532736035433293810d9217fc0fc87f1111619f424c88170fe603f418f82d11b56078c9c08e5300460fb41638589033a15fc01f8d43097e18fc11f930d1482029c039845f08f208947124073922e06745208b75024a01cc3cb530d9a861bcc13c81811bd50ce69cc83ed058e394c9cd80d50d924e040118cd3192a17fc12e91a70fda449c986833919ae01240a043398d92334c2ff802304ba469c8b58883274233cc13c8338a747061c677433999c2334c1f4803f199a0d7419c8b5ca7431864325846b08e63394677803f251a4e7e666939d82ea3342986c3ed058e4c34574938919ad4e6601a8e5285a70b4c079831e81ab4e046cc80d5169700d465f40d599f6008c12e81f90fe21ebc06a803f1a9d035667d80fd19f616242bb84b31c5612642c481a10afe15dc2c2819f16962a7405a80d51a4e060c0ba8e3f1ae612fc29087f4a71718cc11f5389847e4e1e31986f2a61b0b441288adea3770b443128049063e46ec1104e538342068c8ba938707da0b1c0d083e303464e249c58e53261a0bba729d3810346067c9c19399273a394c16980ef1a494e769c193930342068c24c8e2b05a24c346d55399a70606840d18cfb05a24c3466b5381a7324e0467b5399854e0aac6ca538da71a0b4c1678dbaa71b16242bf85770b0a343c1688d26a7130fb416385890aee375c9c48cdaa70f0fb416385890aee4e1c6eb8cdb27364e262598d7f055e4e4c24c8dcaa70f06840d1917507c60fb4163938727320bb49c681a103464e749c48020a73b335c6658cd3059e0aa49c15389a71a0aac1f682c7271a4e649c3939d11f6179c2c4857f271213029ced3870b1215dc9cf84b327394e560d081a327294e7e122939ea7334e341f682c7270e16242bb84b3273209149ce939f99ae091c1298cd3134233ca9cec1a103460aac9c9849922ea36ac1238004a73312f40d081a327320aac9c9849922ea36ac7028021000a18ac02b85e703f210f43f691f388be47ca9ccc1a10346067c67586e12736334c1548021273224529cdc1a1034645d29ccc6bd01dd4e5e8e3807aa72b079c01053938342068c4888020a7234e44123825d19414e466bd825119394e3e9c7825f04a635ea9c7cd91048e36ca9c6c3ed058e06840d1802119ee079c6ca82a7033a234c9c58911015a22e29c5c5890aee12ca9c4c5890aee4e24259843ca71311ec23c8288a70f06840d1930ca70b18748ec53838342068c4848020a7030aa4669537f829a06fa3c9c63f00d61e4a105c35704154df605881ae8d071a0c34685f4a027113c0769012a6f7209c41b53798b2a43829bbc15d02c600829bac55d0a614dce1178288a6b70d6c9ad5371853a0bca9b7c68b0d0217d29b6c7150e2e17d29b5c30f26d301d408653678bd6178438f53658b2a4d8a1e9d30b03710ae6308930b087e02fc0dc42b585720f4c15a52618b7e49842645363880202ac0d75361844e0bc29afc07109814d762d6914ca43b48741ae535987ee0bec9ac535b8c26084217ac56b09f50bc617a83e105e14d6614982b6a6af1c3c3888c50a6ab1dfc62e53538c7a08f29a8c4f102414d3e031823aa69b05c4261534b907a3d341c943b387f607c41d98346a693125404f53458c1e0832059c777229a182c05986a2a48717ac9215341845208cc1e453398e0613d299bc0710ab1451e307820a8687451c1a141b1901a44840d8533584164cce309860f0ef54ca62a284fc85ff0a4c17f82b6a64b19ec2ce8772a64313b429d850ca633159427e45df8f2e177a983c68f26071a142fa52fb83fa0d722bdc57b09654bde306843ea5e316943bb52e9904e1f9a96bc5a5221949ee31c823ca48b018c1795239849642828dfc7e110c146b6161919d8c1e083a8bdc1fd06bd449622c85f4a22f018c0104eab8bca3aaa888c70d0e1e2f92886c6932299441631a872ea1eb468438f50e1825606b2867d147068942ce1b1909987ce0b1284bc3e1058941362b384a0a04b05441ba4fcd9f9a1272805c13103613f3642887dc9f57184c1054fa58f861f327c0c60d1e2b0b0c14d869e9d5717bc34f4ea5844e0bb2359c3c10cc119be304820a85af02bc06982fd0386) (q (ReplayFast.packedGroup 6 0x5cc30d8c95197e327465886cf054e097c96a846308da04043f88cad196a205c18f82d119423d3428f8743198d186e0d081a308e609ac238846b0f2e38846758e2b000a381436782a725aa1fc440b831f05a236ac0f4928d004235a401f81751a8508966a781751ae507ee0b9888304d61d6c3cb81fb19de33ac373861a83f7068c0d0917502e6220c3cb875b10da089439b81fb1a411cde0b980050dce1d6c6c788830f2e21b4112907902e6220c135875b0f2e49cc012873727364e14112c26b0c8616242bf85770b0a36243d38225009201140238e151b4e34646b282411ea60e0c1474737910605cc3ad92730342068c39b8d2122ea363a690c26b0f4e08940228e3f097a348239bc1731106190c39b86f68f5317bc35347378342068c31b91750e861cdc28f87a883f709ac3d38225008a011c0fd8d73097a341a939c7970d8a09ac677861ba4e64c8c66985fd00524c3491388870c96186430d847719f61cdc28f92cea61b01ec023930ca64709ac93981a10346079c010803d199a05d4986c1fb19a149ce0d081a322ea49ca436c02510d949ce6698ce5247b012c997508f8b1215fc25f48a180ae2282648c08f01e6423a5bac25f25a9220e3ad8cb5192a05cc00483ed0342068c8ba82c3193a0a9c2fe825f25aa08948b58cbf1106199c5ba86c50c96186c30e861f0e9e1d746638cad1942330c654851f24792dd630681a103461a8c65886e716ea245451bc43300411cde1358d031b3a1e9c112804b008a399470e84bd1a5918063738cb0854b199c8e441738c02374c0b982a50ec2370a33ec42903b10a960b986011ba606840cf82a502d20e1c3a48de2854b35743008dd302e61d246f181791a721ed43aa8dde82e718046e982a502e619f401a8ca48cfb099413682591afe370c6cf803d1a72067c33e8a3682e718046e982a502e600d465284711b9507ee0d0819f0a4205aa0b9c2a5006a18046e982a50e6e32440118dcf19b632940b981fb064201ea39bc5fd008235fa0fdc7a322d61d0c6f18023008200fc6bf8d3903f60cdc19f87371bbd395e10282c282e706840cf804b0092011c6e38d9f1aba14840b9838f0706378c3a58dc299231834004432181fe372a152c2a51b9d0ab6122826d04ca370c97f8d7e854b18046e98c9119b600240d081930346372c01081e703d2179c6bf8d9f005617f430f824d1cae49cc32588831102221c8b59127244e469c0fd82ad054a4bdc8da8477194a371c9988d8b064149ce2f3845f087d395e3008dd30dc6372a300c1a10346180472b8020824b04943bb4e579cae373c30080090c0649ca72bcdcb0a6e15fc2bb85d10b9225f25a5c5890afe18b451dc631097d1fce2f486a68c03008c004860319b60fa40208035007e35fc6528d390fe618042418b4b1b9603fc51d8d9f0cb6197c13c8dc306ba395c35486912319395e3a98dde9ca7180c8f14a3b9476371c315846523b12d2e69c8ca5033e185c31986311b3e371c02481751aba2d2c281921306ce420c717c7fd108a11325a5c1a1033e05aa3f9c24504c2092c6e18d9f0a3618cc6ae807302f2373a039c4830cbd00267298073008200d46bf8ca50c02002412282650496374c6cf8607090618cc32f40099ca601cc6eb8cdb0c0201046bf82af006a329401181f90fe21fcc3d792271696374c6e5849901fe11c405a800900f52d2e24185890aee12cc8c64a3ba53228de0ba8d5c8c0300fc69c8035194a060c6e740739ca601cc30049c38afe1302436c26b2709180667b8023008200d401f93811b2a32f46a5825d01fa270c30081831c7605d46b88a371c8a21b43f691270342067c0c0921302d637dc1b38521070638448418db6946f008c0ba8d7125323844025807b08ca38a2300c25d0f4645ac8d381f70bee180419b8e5708721de435449c3806a32f407e80411b2a097401f8d4b004610d44e187a30f4245ac8d491a703ee4b5430083371c8a395c23c84831c2238ec83e871f0dfa39724e1c45f00f6060c0258e3b08ee3842445c19d16f204b451d4339811e03cc05a407387da0b1c729807327120aac2c48577006a12cc65884990202270a092c6050cb501ce0d081a322ea01cc67581030dc2394c011819d033e4e0466985ff04ba04943f8881724ee0c8a092d381234e334a039c12501fa0aac0398e5307da0b1c2c4857709660ce451b84991c4a3814020826b000a078c96a87ed097a3474022888a946f16242bb84b301fa0aac1f682c71385264623884bd1c1919fe0968d3e867316242bb84b3024a03f41558e5307da0b1c19c867f0dc221fe37c8b7e8cff012c0d081a31c4a1b6c135932f22ea001219cc04b01fa126471280410db609ac9978004824b0aac0398e5300460fb41638589033a15dc1f4833903de078c2ff825d257a1fb433f84b310fe10ac02587ef08ca38bc01f83631a860cfc51b8b55014e0494005487f8b1215dc259825d0bfe4af43f887af0fda078c07e82ab00460fb4163887f1117008c0ce89c3132222ec24c80a7007e002c0928d4290ff002402280b5093221fa33fc25d0bfe4af43f888170f5e222c07e82ab00462d2c05a80090fde117c302862d01fa0aac32d86c50cfe1e041914b4b84ba17fc01184991696117c23c87ef009638125a5c497231929060c18e2090ff347425e8e04867303f4155939b07da) (ReplayFast.packedGroup 6 0x33cc24380d5097d0bae1238463113a0baa33fc6bd05dd19962c48443138507de01581a10346079c0198020824b07dc7028ceb02e6139468e80f3024913961f683e30346067c0778311897a0bba0fbcdab19d605cc2c4857f0346067c22180570c5607dc0798d1d01de12fc36086bd059a4e6c002824704421fdc3fe916b108a4b5495e90671c4a17dc22f865a83ef06840d1917519d600ac0b983ed0342068c1618005054e22e40f1c035004104966d58ceb005605cc1f681a107c6068c1768d1d059e22f401080330586001415389ba808f110c847402b808e32c40158e05009604940b9879719d6078c27285890afe12fc2608665084636ac1208311048a07dc0024665805605cc0f184e500120fb40d081a308be03548ba82c28847094493f41258342068c8ba861a808f011c24b817303c600ac27280090b120fb40d0857f034645d41618422808f06840d18047024a45d464e431184ea0902092c047005616242bf84bf07da07bc1618c9502e60a9c00481e30056139430181a103461bb431692470cb610cc39b802081ab180c0924047801205cc0f1802b09ca180c1f681a10346011c22f846522ea0b0c06a8e15024b199c376862d024a1a8206ac5890afe1aac25f404782e61e5c0f1802b09ca06840d1804719ca035412e831081ab06840d180d5062345d466940d580960024301817307da07bc01482c300f61e843d291a9105a1e6467d86ed248e19948338cd6808f011c0b980d504ba0fb40f782c306221e5c015867f272600fc445871d1a7d19fe1f681ef058605cc0f1802b09ca06840d1867f0042243432c87378dd2245233fc3ed03de0b0c0b987970056067401f843314722dc433f871d84ba009402581f6862306840d188fb15ca28dc57140d582e6078c01584e5001216241f681a10afe15dc2c281a327360b0c6c48311272207a406a888900410c4602580250f2e180c998807b1b321e84376924723521cda023c17303c600ac27282a7008e1e848d4831127361c723ccc6d509c51c762c4857f0aee16146c48d8300961c7413c851b2112355c4378d9c8623011c3d091a902e60a9c151800903c600ac272860304ce0c44998939b1b321bb492387378cca1c768338d7a8ccb18b40d081a303d20084219865a8847491c25f4311854e06840d191751b0d011e0b982a703c600ac2728311009601240238da71b0e35949ca851b007a1992188c173054e00943cb81e30056139403d825104ce0c446d38d871bce146c99e8d6502ea34fa188c1730622099c12882a70f2e078c01584e5001206840d184e310a646a48e8862322ea35ec6cc84231b0517566cc8dfb267a353a272ccf31972389470687970096119401281a1034645d46c8825d03ef1c743f7402b83c600ac0fb8cb9034606840f48021007e351c0ba8d6d251a34620fbc0091be607da211c27925a107761f184290aee15fc2e8819d033e0772112d3a319c107de015817303ee1e5c112847913f508960b9802b07da068c0d09175058607dc3cb81e9004200fc1128ceb199a11bc6779299273908960d181a103d2008401f82251a86290494c81751ad108960d181a103d2008401f846f044a12ac95f8279084635140c08dee88470f8c1f4918725320e52112c225059a068c0d081e9004200fc8ba8023033a1b544e482a71b1e34c494c8d57008e044446885d71332233444a80a50f3107de0d181a103d2008401f8023192a32c465f91bb02021b5415392a71932091413c8ca910e6108c3f8402b82e606840d181f7192a32c465081010baa139465f82d10c4a1b548ba8c9d00560a9c18f8815102645ac4469017234d17560b981a1034645d49c841f780123484301817303ee091412882672722368c99e93151a6a060c6d741f78baa07dc66b804902e61e5c0d081a322ea139430d8cfb0d5b01ec8e381408bab07dc6758d2108de33bc9329299273d07de69085d503ee36ac2378daf24ca4a6469a81751ab107de2ea8d2109ca002430181f71c5611bc11244e59a4237cc00442259c7e499494c822483ef01241f681a3034245d4161845f004a05cc3cb819d07c6067c35582d10c4a050417787f70ff245ac41681f70daa4a2c21081dd0b8a1cdc27241f7834606848ba819d000a0a9c0fb8a35270604ac01f8d428bab05cc3cb8d210c6200241f681a1034645d423c82c31be617540248d7b054e2dda2eac1a3034245d4012860300f61e844468e211b5636ec6bd86d50fde17542e986ac9c43009403d87a5105a1e8489387a322d6068c0d09175033a07940a08d99054e07dc487890d1472008401f8d4f0cb604a43628795014e138c7154df38dda0d2a690c1e302e60fb40d081a319e632e46d980fd04a245d41618d9105120a9c4d44d19830638da648c2671be5271666b8dbb1b4e324468748bb87c610a2184c2fb0612271a441c25d04ce360a436c2790cb91ebe30186a30bd2196a092c5770249186e014802519a50ce601e935a83f7012c8de907c83c7002430d81fb08be05cc0d081a30c1a45d40f18c95193a32c4153802b04be4b5423187f1195a1ebc25e8c9706721cde24b843883c70fb40d181a103f645d4161861b08be05cc0cf847304d611c423587971c4233ac91580051c0a078c15392d5097a4b3c3f68d1d0a4222ec4ce808f008a27146b4461b8342068c8ba81fb08be))))) (q (q (q (ReplayFast.packedGroup 6 0x5545498a15014e1e5210ec88b197a03fc012804900f61e848d491270326054c69281a10346187c111917500ca0184708911b1ae1064e4458cbd004a03fc0a98c930326365410e8e4508e209942fe88d51b6e0124993807b0f4e1eaa46ac1531a4a02840318008843b054c69280a1043a22766db8063005508766ca87b1111632f4125821c8f63222c65e80a10f6108764458cbd0092181c01280ff0b1215dc05084b300f61e848d4889d043a10f244ec47920ce3842445c1531a4a0284445415382a632f40688589014215fc260805f0011054e0688589014215fc0a9802b107b01ac26041539b6e035c05081530f6316242bb84b308ca11c47088e450c0e4b2c10ec00d0011054e04780f5008a36dc0a98d71004a362c3d0800b059e375a0a9cdb7008a054c2ec8d8b0f4246a48338e110f62449c111836704391ec630f86291c8a397423c883c8bb31194238846f1c22391494c8e3a843b1e848d481a1033e419c708806902d1054e6db80d784a2375a005c1e50f62449c110821d01ae17640a9800a91170164004488988ca264243fc5f904b2192a439ca0f108b1e2c4f8481580d64afa409c83508491fde40588388fe31fc43fb80f101ea32c23fbcc9501f233aa3f8cc97199603fc68e47b78342067409c4797833a1a860cf81d88bbb17746cf826b1b65177612882591ba5141e31a839a8647017c26042eb8b1215fc26241f9809e26e20fbc4652661078e6b8817b1bed0296027802b001a0fb465281e3192e01940318061195a328464d81f7014a0b1c175850703f209fc65485dd06461fe20fcc02b001a32940f18c9700c607dc1f680a5058e0bac0278cbd192a32740fc87f10647205c1918c95197a0aac2c48577196212cc370849916fd0c8e64a8cbd055616242bb86c5064632c4259914d09321e045c045078056003465281e3192e018c0fb83ed014a0b1c1758cbd192a0aac0328cad1942018464d819f151e268464e81f90fda449c0a5908285d709144d09390814b329405282eb0da632fa175c1f705d6091496842eb8cce07dc31680a50d8a180c01581e3192e018464d806319420194656801907da15dc17592d104fe0b0c350865b08be21c48ca8cc685d7018464d8063194201946568ca906d24a8c22f8664814b07dc01581e3192e01946568063194218ac0308c9b192a32940278043001a15fc1f183e90b0a1edc3cb82a7014a327413f8ca907220da43fb86ed05d632d42968507183d1fde6508ca5197e0b4494247b78b1215fc12292d1097d1e5e0fb802b03c6325c0308c9b00c632840328cad194a013c021857f0b0a1c7465f86ed05d632d4296850714150bae0fb866508be0baa38ec2d1253e0502332c603064318b48f142eb83ee00ac0f18c9700c2326c0318ca100ca32b465288711f1a331c65f862f0dda217a0fbc02b03c6325c0328cad00c63284315806119363254652804f003232e412981f705a232fc658846310e2331c31a82eb0cce48dc66185fb23a50bae65c8cb1194a1b9c64a858907da15dc1638cbd09660aac24c887e83ef325c0318ca519720bac1468c9705d6018c650825300860194656862b04421fe440b81f7197a1fdc8b58b75193a183c006819d033e0c84300c2a325ce0842190cc9700c63284129804300ca32b431582210ff2205c372831e85d7018c650825300860194656862b04421fe440b81f7197a00340528601063d078e64a8ca5009e00ac021808f03c632b40358ca105d64bcc65c42eb994a00ac0f18cad00d601a41f180d107da0bb465082cf05d61e5c64d8c95001a1994052860306421c741614797993632841f183e919520e44127836915d91c7698a933d196a05e464c432193420c82332c2eb194a00ac0f18cad00d6328416783e301a20fb41768c95001a0b1c65e89a105560c869c88ade85d7329401581e3195a01ac65082cf07c603441f682ed192a013c17582c7197a0aac4dd42eb85d603442c4857f06421bb4262432183c632b4015845305d6180c0f18cad0c62196a175c2450056078c6568ca500d6328464a808f009e010c65c861f235d07de15586db063d078e0688664814b0a8c0524125833a067c0ed40a5854e4d1464e404f814a013c0928797192905ce0d0819d004e186c96e8ccc824b0294027810101fa32c206ac62b08990296027802b00b2029466581011a39029607980fb19d5013e0158cdb009e344c07a8dca809f01641908ca4805700ac02781e903c5013e1f683e30346067c02780a505de03ba052c04f01aa0fb40fb82c3024a05cc0d1819f09ca03bc67280a50d7a04044e382eb0dce3832052c5890afe15dc2c28ce5054e3622027c3ed03ee0b0c092802b02e61c7402780a5054e040445c81e281b3348c1678db2814b35ec1678d0a809f04940b9871d02020f8c1f682ed01aa07dc16180090b1206742bf88131212235415380a51b0e35ec685804f098a03643db87fd1be635ec9c7916d1b21204e01581e38342068c0f1471d805606840d181e3024a0f8c1f682ed02e6335c66580fb059e22f206ac5890afe110c260844307da07dc1618125005605cc00480d5211e0bac38e4737931e26cc05889a88e3b04040d081a3006a008438e82a711711c7608081a3033e364437380ef0d7a231a175c0090056180c5a586ed090e196a06ac4430b1215fc66b8cd305d6) (ReplayFast.packedGroup 6 0x1ede0be8d5c8f5b003401d802a8f4f18ac8c446ad8cce19f637686c28c4b04bc09689928bbb04ac0d4445783ce00e401041f98962477205ac1e3016903360ce81a30199078e0048173833a068c01d84b1018d033601180291afe12c416080cc816b051401580b503c6018c0b981f908ae335c6d38dbb266236aa22bc1450056078c0318173016a07e422b80610c4a00940138cdb19ca33442ee8cfb199a22840bd85fb19c21ed467f46258c3e00ac021804f028a01ec3d091271f42189416891d91b8d18960158043028a187c027807b0f42449c11183672352018470a8d7310e2112c9698e6488af00ac021804f1ba633cc6d98e49004a1ab20b9c02b03c6018c05a804f08ae05cc6e98e0d19e636cc300c025084505ce05a81e308ae00ac021800d009e05140b987fd244e01ec01280270f6e33320b9c145016a078c0b984570012199c015806100c6010c00c804f0aee180430e91d923a20094420860d19b633ac2ee882d0dce18d48ca912b09c518060a280b503c6115c00486670056018403180430032013c2c4857f0aee16146e38ce51b4e35943d3920f1b12387430786350c0217d222bc8891c4a11ac70241738012199c01581e300c2018c05a8043009e115c0b9802b0032002430685f488af1b140a2863508ae38346728da71aca381470e802508e24e5c9074457828a1774012862508ae36cc6b688711c9d189630b846b247a01ec3d092272352221c32585fb0c4a35646b488b11aed18964378d9d1cd205ec700835726cd17766798cd119ae340c235887082e700ac0f18061001a17740128cd102f605cc67045dd828a013c0158043016a078c03180610c0217746e98457084636ca300ce0d19ca369c6b28e05004a11c403d87a1224e483c70e874f0dfa38622eec61d08d6013c0a291d883f307e4235845788ca38920fcce0d08e238120f1cf97016b00ac037814500d602d414481f881b318940a0822105b2344a05ac06f005601ac22b828d001a013c2ee80b508be4bdc00440b580ca01a40358043028a02d46798d6d1a4636cc06c81e2816b0514006804300d601a4032800b0b1215fc05a84c4801734746b48ceb1b5619f4012808f059e002a05ac0190012199c30786370bea0194034806b0086051437380b51a1e341c665861f004a01ec3d09227224e221c907864b1a5a17ec37e8d2a816b01ac021800d028a19f43d187a10f5a449c8b68cd7004a023c004860f001a06740cf8601016a125c229916e8cfb01ec6c581728bbb00ac032806b00d200640a280091b3e344c6e98cdb1aba372c30f802508e24c7c6c58ddb0f42489c3338637224e221c9078de3246e4ac46ef44578056013c0a284571ba6372c238867c88af00ac032806b009e051422b80d90bba19f622989b08bbb11c46d582cf1a39115e1f1802b00ca0fb403582ed009e26aa0a2c009048a07740a285dd08ae1764015806b055b09140ee814508ae176401585dd00c60ab222bc4571ba609946bf445784d609746c842ad828a16242bf82ad099105160ee8145048a02946528cb90bb2097c64e42ad83ba09142ee863908ae178c156826b04ba35b46c8860f0bb200ac006820f06aa05d46a342ad83ba09146ae8dd304ca35fc30785d90056003415681751a71115e22b826d04d6370a22bcc911ba507760ee819d07c6067c33e41dd83ba18bc43e82450c0620f42ec802b001a083c2bf858525d61e5c1de873308ae01cc296487d848a20f42ec92d1005601a42c4857f00c21322436c9c51b3d07765a5883d048a1764015800d1342180c10781e707d2161443e81dd06ae1c24436487d848a180c2c4857f25a2197c23e84be90db4c0c32e45d98072176241ec603028a09142c4857f107a21b46528c9d04b632a4968887d11064c5425f4883998e1d1465a486d828a20f4122886d1afe220c30192d110fa367484793150e8a363a436c24504c209746e192d110da21f61f683e324964914844486d9bc621b439d8dde90db378c319860310da4884376908f08fa1d146e7483da722367c6bf824b19491ec6319886c8f5700fc3db45d98c1e0b041064145828a0c8e006802f005505160a2821d8b1215fc02c83228013002471441e5806204e20f1c0251b16023c005c00b0f41064e4de80b113ad05561f6819d0346031c06580390589029e0d081a303d201ac0104009814e002467b83ed02a70b1406bc19d034600ec06240a78342068c8ba81530b1215fc2608dd700b232f406b8db702a63844053800919ee040c128932b008601ec01392591a95054e0348d7100ca349402f8cbd0086029c06b8db707da0f8c0a98dd705da0b3c1288af108ee05f471d41539a4a03e46b880a701ae36dc0048cf7007209140a98e4502f637dc6eb82cf10fa1b9c3fc87fd102e489c18f807b0546009c83b83551a95054e6b88d251b6e0fb41f183e908f209fc6eb82ed1bee0e441678369172d029e0a98cbd08e211bc2ec8e451c7635c493280a682a74e6c22f800919ee00e41f4805f1c22118c2308e451c760a04304926524b6083c906836081af16242bf939b00c620f2053c1751a95002605081531a4a1ec444e888b197a035c0c9888b197a03fc0a98d25014208747228009004a012403d87a12352449c3d181e50b1215dc05084b3033a067c03280611c2235c40f1842b0c56420c225827f02ae)) (q (ReplayFast.packedGroup 6 0x1a541654d8999ca14b23fbc7b70fee4d626c3c69326b90dbe89180d306de15a40e14d83856e19cc33c877918d935fe5dc8215182935ee3c48c8a9aef1a443bc4d7387f207ea6b8cb3f042a2f1a6b2caf501a62a5a6aec44f09850bde261817105ed35662e186bd01da456a6abc1ed19ed15ee2b7857a9a9f0f7c1ae4d4b8eda0a6c1f9436f832e448c407836f1051351e5c68a8f150d33be0618cee8f3b1e743f44d1381d2344a6a2c41303852c7e0758b1e9a870684195912e9a07039c6814d3f874e085469ccfaf269e426a649c0d30826324a69ac80b0fb92ece52581fb176534c610a8a2c9a5b47b400691ea9a5702f40104d25a1761dc485e4d2380ce08fa690c71906c1347609981350041346633382c49a27038c0104d0f82a20632685c29107e5341e1f383ed053d340e070802099ff30740a68ab299f70d7c1b0803d041919c6249867099ef0cac0104cf3a25e44ec19685f486df0b6c1b781bc99df16ac0dc4ceb86320c4c5734ce58b0212fa670c2ef19ae0bca06bc5770b12035c259429fa2760a7c1f949a18072268266dc0632111335e03192a899a70cb41f94cd182ae06f2666c32d06c5332e1f9913b19870a6c2fa4cbf965207ec5164cbd8076110265ac319060e2bd2654c7030be9329602e823a99430a5c00491330585327606181e0993302641504c97858a32561a483f2947319ec51c4c938b6e070a648c0c3058d2e0606982ea96ff07bc1434b75883a0fca5b8cc8d16971e046214af182ae2b8e2db81c0951f16849b14a41938a1bc251cc0af056d28de35a86b90be9131e19484c6946b16fc2624a0b840e275e14b82c4939b02bc9b549c7889e14c24e2c6b70d7617d21e9c5ab07a50b5e20982d6903300dc40c45d58b76175243fc61f10fd158e2b182f49387163c994400788c6001a4dec61d24590ae630882b886130c1c18447f58b6e4dfa039c60700e5066e1fe90e0833301843fa411b82363e7a089c199022502460cd8090936b100443e49b38b76456a4d8c5bb24510c8e20283229337168c94b420b8c26082a4c8c4032649263e01f9346921b094c8b6486f80aa21ba3d1c5c30f4504463078110814b184405248d580824a1a44ec5ad0eed222e243926e911301ac7a64883808241da43ec59f26f921c62cf87d926f921b68b792c5058520f62cc812d080a06b23f7c22723f51ede1fb831308490ae621c85ab05711e9e2cd936283f7167c0fd47a3883e03b40e746ada18205f4816466584561aec8a2462382ca3e0a30dd1990381176e0e181b70215175626285730ba1174e2db814d038115fe18b88a289cb106c75244e185de0bcc0499116895b42641af43238b4206ba190c4d502110bae0a581bc85b3167c05681090f761ef4891884d209a070a167c06323d107e60fc84c4844b00fc97b421d8d3a1de20fdc0ad035d07e68f68065097d078e1ae813323b505ce0fe828e822300e41608210816b129c256858a814b00fc220408f8c0e14ca005cf991f5a092c74340098016023c1918009014a07e401540a5816a0c8c0528145001215fc2c2805f00ba01f402c805b0a5a04440fc804e82230f8c1f682ed033e26ac4cd89b5029a35746ac82cf1a0d02d6191821d0105029605280b500be11fc08840b582e6029600580b500124b140524173816a16242bf80d902234bbc01540b5890a02d206cc0590981033602b87a6816b002c047c00902e60292023c695018d002e00480b50016117c3018321211e1eb4053804700ca1392023c0090f5a029c05a863107da0f8c17686ad05d5002e0f1800b028a0334023802b009e010c00480b519ca009403d87a1224e3e5c0318da70282036470a400b828a1eb406680470056013c005808f001202d430192ca8017010c70280a700d201946b4800b02f637aa047c4970056013c06687ad001202d41f683e30222023c053806505da27346f9938c811f00ac021804f008e033405a814500123394332802500f61e94416808e8223125c0158043009e011c06680b5028a11e42418ce51c12009403d87a5105a1ba499f408f8f323852023c0b5008e009401381e30c363334932933d0449011e023808f001202d430186670dda0444258869e82231eb40478009033a068c063869d0189023e2218009016a00ac04780d98cce1bb431680d8811f012c0a2804f00f61e8489387a3005610ac06680b50b1215fc2bb858503f60b6403391d90ba6176c3118cfb1a4e35cc3f7808f0f2a04440bd85d485b3110c436938d1cbd07ee027802b00c6108c8ec86231b7503662c4857f0f6e1b0a066c0b5028a002406c8dc705b2372c0fd80cd10e2376c43e802b107a138243ec00903f64b12438c00903f6372c06c8dc705b2051499892c519b520f63178e52819b00940668cda83f702d424181fa89c3378c27080f91a26018c0308d9f10e23572270d27d1bc507ee6e5800901b2371c16c804b016a180c0a285771b9e078c015804f19b60064012933100f607ec6ed87a51bc6199c376862d105a46542e4869f092e13823dbc0eb09810b662328dca81b31edc22f883d00ca344c3d680a71b3e012405a8145001219946ed80d905b21fe490b92c7009e494c66d47b7907a019468987ad014e367c02480b5028a00243db8dcf08fa19946ed931d19b6033498f8dca8f6f20f403487b6907b02d400492c70055) (q (ReplayFast.packedGroup 6 0x76c5e48e3f042a462482990a119e609946e3800d1c5133ce6798c269c7f46640068e3e94770ea48ac812503c60ef43b48a3b269e08ec0068067233246bc2d6889d237b0d641a69263037146be78c81daa33308749ae877506ae478251dc3a922b204940f1916d077a1da451d86892312466415f91af0b5a22748ddc359037146be0ed8bc900ea46bc6e3800d1c52309a8d7cdd3184d371e83a8dc7010146660f18769024a44ec78d821d0d6e0fcc161832d069a22743bb856f0ae612fc2fa863b0c6246646b280751db61d0c771519983b6031c8ef8015039e116408d4e3f9c7e309a8c4c349157528ee0f1876922b20ea4092913b1e3608748b686b726ba1dd48a68d9d0e2a0d5c2b7857305360b2c8f0802f0bea28ec03a8edb230f3ad41268ec4a2db0ea40f186931e361dd46ce871503d60a6c2fa86b90d261bd28b5c12d2269456621383a8a26711048d2803b058536766ce877487530ea488dc417085142960a187a29c4b08146ef4d65840a38921d4c3a903c62bd421484150832076c5878d6526ba1a4c8709076a0474c040189254875338641d44f538c721b0a1d4c429082a078c0ed935d0d26309c5e486b7042a2b5c1d383a921353c6e38b86990ee934e600a823a8753078c10984ab047a49ec9a9934f0476329431980670de21adc69c80d307511bc634986f085b3135416c4bc5815a06aa35bc30306362f120f1c1e30d6e105c20f81de9c1310140fd4deb84ce09ac12890aa9b4f3c6c3f34d2b880a44b2552c45109851ade6f58c4303c6109c0f1841907c20f7c35b81e3082a34ac109823d269e08ec652863300ce105420c8aa517362c3c55980d31b4d2a965a08aa51b4e034c56b4aa5954a446c57a4da7860634e2695c1e308320f841ef86b703c6105461381e308320f7c5a08d2b1ea62a941d380750296408c6d38ec68ce34c1c33885f49a5708545e44cf380ea374a35bc1fd0109078e35b81e303bd1e16276861a83c7078c14b8d990f0a1ade0f18c8d214a10a41e18cf3033a1adc31e8639046e18cc5a091970de219cc14b83c31c12479c0f480e500ea34ac6648743197534ae6a18d2b19411ade1e183bd03d20a5c67086b7232d33ce0ed81d103c6429421483c3077a081c31c8df2840f067c14b85e319ae4aa467081cf040e33cc2be8667192d33ce67991c8a14b078c8a286bd0d37465c6464207801a005410382c505861a6c0634e3786520e42710c2971c41078e6f581e31c6e310c847c3c3077a329411d80671c762f245a08c2715ae0c0c03a814b1d4d3ec603b8551031d3c6e3e7818e9c6f37ac62181e307860ef471b8f1b1682309c5e48fa980ea0c0c10a8dd300b640840a58ad69f2f0c0c10a8dd3214a1d3c3a890a1241a427a78dc3bd0786309c5a08f1b17913d3630286f89e3701d47cb8dd29c6f078c1de8c2703c63c6c1e18e369e370f0c5a04edd816e34aa71fc0751c5138de03a8bc91c533ea46e9c303042a3b12604c8af0ee52aee15e83f2928f3b843b88edc808f011c16141e39bd610a44a38c09157607f46e98329045a0d740f0813503c5374e21481df1bd610a46048abb03fa374c78d4abb9e9a2aec0ef8e370652251c11f863d1c520e5255dcba716320c0c11e823b269e18cc033908f01a63c6455d4c099bd610a47d88c0903be0ca41c889471c7d3ec62148fb103fa0a140ef8dd39ba637ac4a381e11f2e078e0fe81e29f6337ac2148ba7163208547a9c3031ea538166898f1883c7381489b83e703c53c6e14786331c6e4582743ce871e3603fc7d8512f978232ac1348cbaa2570eec84c511b80ea0e9c0a58ea8a11f3a1c8478fae9783329c6e2826d1ba90ea657a8b9b075242fc3939261178138de0318e36a22f3a1c73980f51dad4386185830316793d3602e8f4ca13301d47694d399d0e34e4847c26d1f690cae195908980b605a283ecec51f5a03c47aa50799b8a368412a8ca6a0ef2a5c826c14b07563ebc44b902aa02f467c8f682c69f43113c7cfc5bf097d3e5e02d8dc69ea70e9c84d4f519f5e3e3c0bf8fb29e9b4c0497a8081040a0d74752c3e70585374e0fe8031005e374a6c4c5bf1b1139a61f98587013d39962d0883d025a392272fc63d00c608fa72ec0590102395e00780ee9ca70c8c88e81049c9346fc89a434f869e0fca722c8250fad369e02d8da7010138fe0b08e2982b638a40f04da7840a369a71dc23b269e38de0338f189c53067c71491db00420fcc05b85871c57071404f4e29840a04d41ae4e05817a3812712c02f0585382670480809c4303b41764e1d80c2467a256c2070959386620c84289c2b21643e64e1180b641d4008816e9c1b08d41774e09a5ea395a35bca0b0d6e1aec4e28cf38ed633ca702c1b3016e33dc1ae408586ba021489b4e019eba3b640788fb29bf700540634df780ba3d426f9c0ed23cd37be01883649bd710845b84de7a42641d26f1c2971b31282e3478a0a9b33107c6cc4ddf817a0b0a6edc7e901a6204416d4dd782960dd26e9d1371b9f0f9c1ae4dc780b23c626d5d27b1b55370e03392609b77003411d4db7818636ce2d592969b5f480c2964dab89564d3c2614da780620d725e3cbc715aa2e04612432b865604541ae4da386560d7a6b8cd711849367e1f383629b3b0d5c1624d998d7a45626cac0d1037936460fe82ca9b1f19cc3ba4d8b83fa) (ReplayFast.packedGroup 6 0x1db49484e218656337a35fc6bf0d8217d20adc16102b6008269fc3e71a6303b43d187f700ce0bb2669d11b040d2e265c48f6d0eae3dfa5c4c7410e7a3da25a5c76b19a528b65168ae7062e2cf2516c30f06362e223fbc2f305da18e4954409981324452195d2f5005e00540624207840e077c5a58d3f033a078c3b4832b0fee0ca420e8a2d07e531ce88b8e8701e203e47ad4a4b8a9631ca516c5ad26ba22748a991ba8fef2f249169217040e2d2c69f85ad06560e749ae889d0ce60d640dc80a10fee310a103cb4b0ed20cac0f18427024a081c2d6935d113a0d641a6928b0371081e0f1832b073a0f0c5a58207246a2e341e19199024a109c1de8769145a16a43bc87770d0e0d341f982a122a6003c00a80990476020483e8e73184e02ac6984a2da332032c6528e731496408c5168b2f1aff04b47944ca5815647d2525ce73194a408c7aa8f29042a35fc0968a5e840f292c5a78af5177201d409687a71f4a081a5a5cb4b191936ce32c86f6969734fc6d981d11695376e98092f5037136ce0f1832b1a7e077c1e19199084e0ef45a08b8d1792423c6138075042a3ea46e9930125ea06e47aa85ab015e31b269fc32b03b607841e183bd1a7e309c5e484191c7648d47cb8b409a7f078c19581db03c20f0c1de919906b234fc5e44d7b950e04b463e4d3f83c2309c63e8419150e2d040968e3b042a3f8a696c72720493496278858a901f448c40781bd05b6050c109839099f71f9c630c7cf03192f1e26284c3092644925bfcad526220d7256ac35d0c260d82195c1e30656492c56a935d0ce6310c5e48b8d08160ee43db8835100e4d640578c6d1aee35ea5bac1c9245d2b561958b709473124c3534935891e131435a91ae915719cc94b48a586522dd23c2ca3919190cae92581d115ae078c5e4832b23c610a40698415209a309a195d24b03a22f24195889d0e2a078c6bb8b8d08522b5c20a829305fa474c9ae80d31ae21f943f488070f82204416d821301a60bf43398785209a24d4608936f015e193c5bf82b48f0b0bf469f80af020a01d483b8b0e87a7448c3fa43398b6e14f43c2432b8d36492c0e88ad7067248b41958d2d07a610a41ef8407082a0d7c1b0803d17920a4c0698d710fd2204416e86ab0dee196497b43d3a4960744195922d067234b40cb81e307a60c941948bc90526474c6b88bc70fca1d8c201879087a70d7c3078cfa867348b4925832b03a20ce46ed8ad50852349420a83ab15650ce617e8bc88657492c0e88ad7249607445e481e307a619cc916829305fa474c38580d3115602840578db3085210546b887e50fd2229440882db042631842d581b9067204d414382850cb20cac2ae808300b23d42630cc6118d6166420187729b67492c0e8870b17920f4c339922d0d5e034c14982fd23a635c45e387e50fd2100c45288110ee60b6c2cc8e209157034c14982fd23a6323420182b7100a202c89188ab0386157c3b94ac3850e0a3c02e916087a7492c1e980a103a248b40578ddb1b662b0a6edcbc901a648b41498d2d249607448e98429082a35c43f4881105ba1aac37a4d719702309a696cbc903c60bf45c64bc795aa2f1c6b88dda87a7492c5e481d108520f7c20a8c8d03c62e342018ad703c61c2c69691d3171a0a4c17e924b01a60dbc3dd8805020a0ac403a81ef16821be41ae865903660f4a696cb8d05260bf451c8ad5184a034c1d58f591a5a3eba51cca3918d934fe6088ac31652034c69f528ba2a60fca943c1b702094a162d486910ef5177e1af83df0851086e69a82b68433086c10c85dea4ff01840b4527d877601d40c8527385260ac2937c63322c1498e02c8080a3ff00ec8ff52618b82073a92acd7b1885494e247922ea49748ac0f05245a3da00348ff4f758cf23dd291ec59b025a152c28052398fb61f3c0c552098776063a51cc4031322482451c523580ea2d02916c1e3171948ae70c81daa42f103c613436f86de309a286c72709da14ec0ab850ca3f718f439851e386160bf45c451dd84c64282604c7e11811394e0558e52a3a7104c56b51c7950e02ac5c651bd9d8e3acc1318ecea35f131435c9234a35703fc7445199a3320bf41818ae6a3332bd41878b4e840f2ee42a5819083c7081c0f18d7aa30f216427e4207840e310a0f1c1e31b0e081c0f0516d894215ac27e51598e4e4386276861b8b6e186a84bd11d021938fe7d281909b3b166c6ce4e29a3da00348ef4e219afe2cba6fdd2f5005e37ea6f9cdf320d648e476d4df3a30e096413290529b8f166c1fc8d9d825a06b211cd36d004208e40b08e369987017c261435187ce0d441624cb5883a077a5d3c0f11da52c8e65a8b1906062e9a51dc35b058206e2103c207010b0f0c21481fd07860f7c1f0841901091ade34983a9a12e10a2103c1e30752081c35b49018ed2325c162857706ae1dea103c417024a33cc0ed8417077a37cc7108639040d1ade35b81e3165e087459485970752152c1de8b0f15ea24041ce8427024a33cc0ed8a2d025a02b40d587dd0fb61f043e78191031a01dc0a1815116462cdc2e081cf01a228ec59e90e1064128ee3498cc3229a28ec2b886370c6a14d2661c6930de2193451dcf1b0eea367438a8cc28d6f078c1d49159024a33cc78d916d077a28ec93d91ab0d6d33ce3b485ad113a46f49ae46b78d6e309c09281e30ed2)))) (q (q (ReplayFast.packedGroup 6 0x31ea687c5431a1d44968a4819a9ea30fcc0f7832506830ff409583410335360e01b813699bb03041614cbf8e0e13c419a4c798d260bdc3ba4c69844e106c8a24c2389e61c225ffc76b06660fca5c9c01b0022031a59ec01b018d28b6380871e86430c2c19040df81be076a481c44f091523fe0978a7a915b1a5437c40df81be078243ec1e703d20a1a14ac419079210a206fcb4101be04cc60140df950e037c8dd8295076a0ff410e8c6d184e07ec193812b0fb6207c1a2871118f91ece09888ac8bbb07fc06082ca852b04cc14a8c028aff00bc06344038bc21b0a14aca8723761064214839d02560ff46469125229244b206fc0df171907ce32c86f881bf037c0f041298746309a06fc0df150d044e37e873081bf076c5c980df2236044c3d18acf070641f2089d11b0d7a2b3c13c86f681bf10045c98417080604cc8f180df062e28b48dd842917fe31a4611839d10fa0c9c3ed812b103e0d143888c7881bf04cc60184031726478c06580df0156337420085dd07ae360a06fc1bb01561004166890311fe2cf45948cbf0b3e19e426a87d70fba15fc3e0880b10a23d4415a82b7094201140f983db052a15ac06f87a30f66050c3ca8129022517760ca8417237610a41ce8c270f4603b419381430bba209441483730522084c17651e3882e02ac20081330b521ddc3858b41180646ec2148c27073a0c9c09588ad035146ee20a915297272e4c0ed51998e220d1270cc6310be932962d48691252d2e4e5c981e0977304ec7964bb385fe34d443e4b93971a2e4c5434b9b8dfa4d9c3984b93880646646bb80cb0266100470c839d194a2bd45c98bb307821f6c0958b9b103e0c9c1a2871117713296652813305fa46bc8dd812d17e946ee0998ca505fa04ac8d7c13b1e5146665438403179202ac09982fd18060a4c6c15197a42e2f226c1c401191604ac0d487dd1016360a8a9c3c10851334e208882522460dcc0de821301a20bb2630c6bd26c1100e20181da96c331843ed440388060782171c4090f6d026617180988807100c64645dd8fae1772201c40316812d6e3e98822947f19cc37c44039c320e741e08403026628fc5b08b5b07fa38ec095832719a5100e0998c03150e100c54787db103e449661383270e1e04ac1a24e698c1e39a283bc2c5007240c6304820e8f7f20043df502384ca42e2734c033041d34fe30482ca901f104c407483b9a7e20ea71dc5a1033535ee3198cd69a7f4dec2124d3187fa166c09881ac95e310445784cd38fb6207c387834498130a5c5d3c41f1a61273e02089ce86831f6c40f834082af055c2db837525d207025bfc0ad064522b68a4834486a722b4890819a8657004400b8080864716842028c0906450bde16382c5007227a214ec01d0026031a11cc039006e0d7211bcc270e4e3212103cf651dce03c47dd41e39eb22e9c7d741358cb20a3a099c1e3040e0cac6698d3f03be04cc09a819d0ed2107c89d889d26ba16b438a871701da170c35f90770d4619a42624135913a1c5c38a935d1aee06743b4841f227616b49b789c50456193c11b82f10372488c8f58203051104ce1958d3f113a1c5c9ae819d0ed2081c66981df083e16b40f182f7065238ec09986a301da1e8c2e1862324a504ce1958d3f113a1c540ce8769040e334c0ef841f03c635dc38b82f71cb60a742d6813306b240c40dc4133840e0cac3b48d3f113a067438b8cd303be107c38a82f71cb60a741948e3b03c644ec2d68b7f037204d4099823885ef334c92a8cd3065634fc1e581e3040e077c44e819d0ed2107c89d85ad01da1e8c35e82f703720d4c09a81331cd201a426142f78d7a2dfc1f383df05ed34fe0f08cd386561da410384172046334c1de83c3024a44ec6bd81d11a7d445e76b86e31db534fe19585ad113a0d640dc871703c6081c0508715145a309c5a08ad70d7e01d4208814b128e034469f4d7b83c6408c66983c3065628b488b87770b52032c5a080751af5445e103841719a604941958769069a0fcc1e183bd222e05c416f82e1098535ee8e38d7aa22f081c20b832b0ed2049489d81db0e2a1c5c07686bf05e1445601f835ca11f00c41424b7f83662dfa83bc7a30b86123c264858b0a4a48ba811c207082e10a41e183bd20fa41da6bdce73204635ec794507d81da351a83bc32b0ed204946bb820703c6076c2d6889d06b20d340dc83f3053a40c601d80c8989f15442a58c4ea04b1af48ad4f5189aa02bc0864e21889e36be2df8dae8657409419583bd16e10cae1958b70959f03b483b478582a2052c567432b991a40941e19235232e40941e1832b03a21e1483e820703c62e346138ad7029638847a8813518fa1c347709075206141f6103902507860cac0e8878503c62e341ac8f511c4141de35e82f09c43309c56b8411029634fc0688d478d7a251a69fc105036e06f24a3d34d05e11e161e190768ee31f3c3f3432ba04a109c1e1820703b634fc64690250786109c09281db20ee078c5c68403238e48d471083f30522351c3ee880b056e19cc3b88785128e0cac7b04785a32e081c3858d590f0938867108ca6a0ef48b41878b409cd30084681829d1cd141361878b18a04b334c5b842379f5204d40998d0326e20bc411b80209f5307ac0f482ee9f4b4ba41b94f9786ba2b541064f51814202bc0dc85ab18d93a1e11582f09c77) (q (ReplayFast.packedGroup 6 0x4aee30392baa72b16d42d98ad2a6d34da421f53938afa13029c8c61108814e3e2da89a6a71b10342e9538980ce47e26a2c0d31a894e1663980f701e603ec73b53838afa161c26253818b7e14b2736c103020239b2264c57909914dfe034845ca6fb005400680c4a6e318fc2fa5361807610f2746d3712181380670093611d1a03f47904cbd896232f29bdc265049642c256fcadf26e2040c74646718bea0a6c338537195be3f0a9b4c5e108b94d8607980f71cf13f7e7ef8f8326a54d6e1ef835ea69b49ec11f841d02c23c629a3c11902714d16123825d1d954ca60f39328a67f16b43bd5331886217d2850cdf3192a375465382591b412f068508bc0a65f15f42c384be96db10145b6532b8c624dd2452c19f114944be2ca88a2a14344bc133826b1be937ae6f590a0a65307ac16253278c1e1a9a992c03b09654c8e50084cb13f54c7e339800899cb339429a531d81fa3d9a1b2d16f08724644308836484ab3b5c12a909ca477182c91d86a6a6231814304835ea61b040473c5303840600fc1b252f394d630dc05689f0a5db16542c8858f14e123f673a8ed302023b9a47dc8fb062623f2945c56f25154bae834909f04963b626f5cdeb25d6094c1348ec6a5d737ac767824f1dd5416e09c8f968f5317943d44ecd8d161a442204d579aae0d841af81e71a393af682d8ecd048e3af282dc25d04a2416a965c1e72595285e0568a16917b242445e82fb11712426189830712110f4e1e988748fe717843f952e9806a10f2973c5930b2a164453b52dd801e003407752d58b2616542c78a7ea59707a414250f9a1c643e42358efca58f183421c4cbd8c1a32f295fc3df06c546f63f181c0943702bc0558a1aa0bb417496392bf049a09948de52c7a0ba09b412b91bca57f3adc12c9054a0bb417495f824904c246f295fd0ab04963baa82ed07b20ba095475f52bd8c221c62850d2bd213642841368ec4a57b4af476d82571da54af612c825521714ac622e85eb09e94a7e304860523c20b2c16280371b3d4a46386832293830bf45d2430d861a270293fc19d19ef44ec67b83f295bf03dc07d8efc93832b7c4e0927f15c12b7e5a48aef061e272a186cadf06194a362f585e10e3136de34a8db6a51715cc25f527f85f20bf44d74d218b2616442c78c62899316042644ad59fce3b640c08fea93770d8437e89ab95aa34824d4d02f1db205d47f5430d935226ec18689aa95bf0c4c183831915bd1ab63568ed69fcf42dc76981831fcd47ae01c828e93530bec18089a893830c0c17c89c085ab104c0cb82d4976702c433c8bb2a3a7104c2e951c78a86465e0a68cfb0ba50dce38887b285ab448c4128829037a0b541b9512d8146283a867c5092021369e1f9837705d933fe0a68da68f0b1e1467f40df8822037a805c3ab031d1c6e309871a901320248968c0090131c3c4044f0187820f0c19a4e579dde1d3c7754ddf80b2395c0414ca98c1e0842645c79f24fd27a60ff8dde91331b5c78044099cee3dc40c18f2c873f10241cf47c58e2604c475147bb93d2083c30787748f3f006c00b80ee8dd732a42c542d98826034c16c469ba5da41a2323c7050669055e208815682170ff408544e185be0e6a085c59b2015028e86781df219e322c05191970f3e1a6c10e8c6d09aa4d74339889d0b5a1da40ce8ad716820c6c4be8133180601d41d8810b052e105c1f98d8f064a028405e810d0f761f1444c8cd3184e0cbc27086470dd5334e0a58cd282172d0403a84d515ae0c6c5e491d301a6176c08585670abe1ef48d8c84d09351e7e8cb8c8b01461a6c5a08b8d0266300c1d88075113a1c2c2d681f107f60c6c3cf80a10372048c1a388211046200c3e9826f0eb606428cbc1db219f49540e890cf1916028c5a0831b0266300c54383fd0d36087463684d503f602b43ee87c126d1433e92a81d10266300c0518b41171a322c8e3879f83e20c6c03a83b10f3d3eae056909703f5375e033915e9b1f06e428c82c29ae3093477f48ff81a6176a406c12b11fd20263868bf490033eac8a387748f7f4c04018801702791e7e3df82b510122034400879f04de1b8c9b547bf8dae1b7413787bf26d533763858d8e8dd71aac37540a3848a028a5adc3f5068925ee01e82c2904f05943d14805807647aa3c8d0cf01511d9e277858a8ecb13bc29543758c7646c21b7c4cf02190bfe097913481bf1f9c41380de843315440c841f58822309a094c29307f61e42093c6951921037e19383a11bad02a61ff877281471a6c66e81df01be4d7444e85ad0ed2028c10e8689237602a4305819d082e0a5c89d83f30e0217d411586bf228902a60999197184e300c19383b519162f2456b8c6d01a6052c6b887e90fce1f043e7882706420dd405081b902461d140c640a3913a1c2c09991bb0146105c214839d171a300c56b8c2707f60c9c0a58c7d0a9604bc0c68b5b0689028e8dd935d0ce622743858c27232e04cc5c68c0312f625fc6458bc915ae04a418b83fb05260c9c0cb80d317020dbc3f287e9100a206c3c8881105fe0acc1a287650ece0b6c05480a303ea049c10c449389261a8a925c3a1068948d605e81b899bb037c0e89254907707fc66e439f873e20ea916c6110e3d488e16186670c1e1a7a3d9c3fd0f6634c290bc01d003203ba8fac3a106e9478e3889134a29313547f4512d8e22) (ReplayFast.packedGroup 6 0x489c211861f043e09140f384490c2a4eec11080490bf217ec0668de11c363964238928108ee4b146804221844211c432586e70d9d08863b6858707e215f42ba8e071c620dd48dc41418092108c122822108e211ac6e6890d028238b470384bd1a3d0886211821f04421c863a78de1089318543b5876906ae1c82110c0490846187c10f82450282088471686e7020611241ab83551cc635442fd80270d93192c84293a8889301240a0890d1a52185430f822306ce1db42c383f10afa15d40f386c91cce0dd470b871b250233f40888e5510fe22048d491cf02a235d403084488e371e848d492d3239d1b2602481410ed61da439e86c88893012408880931caa45d443f8115110e3544913802700f50886211890d2776091430f80490446087c3b587690c6a1fe46c692810442223c224873d1a123444088871b1a0134463b587690e363962684c6150eda1da41ab81fd1cb2340425886a6911f108c10f804924821fe2110c04925020d9c6978e351a0a1b9c081807b004e35541aa8111000221fc44091a9239e140c0a882211af11fe69dd86350c6e1dac3b48e1f0e7a386c36dc3570e351b2638d8e6288931b6c43f442381ba087c13f8055197636d40248dd5048a1dac713810308921b2472584bd1c1e4a8c2118367004a009c89e8cf51a92394404983711e9e35ba364c2d102821b543fc888f0bad11262c3857d2706130431b93ba86230a8c9dd80491baa18dc725831119ea0b047238e270d92040c38e4311a77618dc72582a30092375407e871d0daa389a110c061022a112210fd3bb043e18ec31a932e843f087c11083110e8e3942110c22127752e5e3b6876b1c311d660128027199d1d5e3ab8e308d8f1d5c66246518e96387a2aad3bb0c2a1db42c383f10afa15d40f383750c6e1d2c73386c700011116318828c86234eec10f8df50443194490f421f80aa190c146405580aa037622f921e819b17ec71840558502015406680dd1c1d033602a8281019a09cc2aa8db481bb0a04139827d00aa2e5c6ea4055819a46a4893827d04e609141f283eb0eb208841c880550c3e2434188821f00a64a0c0a08d171bfa37c406e84bd1bd1087e3b5857d0b06358c684821f1af234446b3852d00ae1ce40a086351ae9087e6b5836b24ba087a188c90d0c3e0c446b18d09088a35e41b59083043f087c6b382d1097a35d2222c7ff20ce359a188c61f2506483c70187ff20ce37a202ac273044203348d48d5b088a4ef46d4805523a10886110861727750886122827304fa03343ac91270ed60c446b0890d0442088c16683671c16349c31d85290e71349e8d48245224e0504111836704420b3448685870ed615f42ba858323ae1ce431a88971a4d475e281844b112e346a705c36704fa382c44b8d169c170914066912723ae225c6974d61862209cc06691a9088a47446d4444584e609f46d28d111c850c4618884451a2318ec9dd444586220914139827d019a1d64893844500ae382c6b0926705a2344470b5267848a087c1b388969ac30fbc1f28d60888b09cc18880cd23520fbc1f284451ac30bbc688c635277511166d480511a2211144494311848a09cc13e80cd0eb246a489383111ac2382c6d480511a21382e48680571a3535866b082451c160b349338057043e0dac70f526787d60f941c98da9038a05b4222c5030889382e1f583e50726225a6b0cde900ae3692188c27304fa09140668759224e0c449dc890d1a5e1d2c68b431187d60f94139827d07260fbc18888968eb3449c6d08dc50eb235843a58de50ec237443ff85231b924eb439940cd84fa0a040668dd51b8a1d5c6f0876124663742367c6cd1b9218dc6ee40cd910209f41398281048a1b3c6fa8db51c16383c933828104e6091413e88810d9e36d47058e0f019a0a047288e0b1c1e09cc6da82450ed60b4472592a306ce44f29ddc76d0ed6079c30a85f49c170a04139827d172f36d46fa876d07de161c3b583f10afa0f942ba83eb03ce185423d83750bea39441c9863706d60bbc72582d1172d1b3e3b6858707e215f42ba81e70d9e18541ba8e0a8d9f4eec36753bd8c3a187c6d453bb8eda1dac0f386150bea18d470553b99b4a390e3a58dc09c17382c3b087491c05382e7058df11c0648cc39e8dfe9c171d5c705874b1c85382e919874b1cd51b3e3678de90eae1d8470d92331c151b3e367875d1bf91b3e30e86cf0c9617ec7c68da51b7e1d849198db0a76f0aa48d353b58c5a18e4144444d80aa142422653b3825a2d846ce53b1829612941d08cfaa75f1b5438e53ad86ce420a9d5c367224e420a940c02504a24a029d4c04904a201ea8e7c62b239d312e0bd904093ff092476549f98af217424f9c9f313f2132c4ff49f389b2134c62544d789ae13744f953a787c210a29d2c1ab10ce172a928c58f0b66494489a538b8b4e06e2949cd2b252607020d6c3fd03594de6031938a9fbf397c7ef450d8b6e14325e2c59f17892db61fc8b6c99a3104466847b18c0a1ec2611c3fd26f10cce1998c22a6bf0fb40048673058d02ce2d280b2a69716fc9af48b180ae22c2438c40110e101a6034934aa163097c12390b097ff06845ff52eb9d7a4baa9d1c41117414e862528b14895b1814256537f8a424dfa9cfc35f26160d729cec01b02714e66134826704b63afa5b6c40116d94e5e76b824b2139))) (q (ReplayFast.packedGroup 6 0x5063aa8e591bc21a5406cc6e7166231d4129890d1b51021e06686cd2776015430a88d50afa160c6948087090e12147238e0f1c72176467a8dd5020203648c9887f1c9a35248d284f70d2a050411086351ca214ac2828a02844336d46ea83ef07ca0bbc72586d505a22eea0a0c76d0ed6342206cc0cd010e121c6ea84851c7234a470793bb0c2a03743b6876b1bea03646848db481b3093c92e8f8d1ca218d47254087819a34a402a80410b0e15f406c8086819b1b3430a80550892033443f814104420c449dd861701ba01547098e0f1a8217643168633004e33a46e48e17196e36a2110c14100aa1854066887f139e0d5c22486cd2776185c46a82a301ba1db43b581e70462384c70d8d410bb217ec0138ce9136e372413586e70d9208846d488852392205c70b831f05a605d41668d1b1ace0e0c9a7423183ce185436380cd0ffa4eec02a89cf0282079c30a86c70c8635444db857d0aea1db42c383f106ea03341ab84490d9a185c06e80491a0a01ec91388870d9e11dc90f414180aa273c0668357089232bc6628231028232ea066c4492776185402a876d0b0e0fc42be83e50aea0fac0f38423195e32ac11886c706ea18dc65d8ca3072633241b580cc884711249dd84230c6618fc31e8e0f0ca237a2211c9b70892015446a82a32776108c1888e0f1b9237a46d4862d04ce01249d78e16884726dc22486cd2776185c06e80550c862f0427185d9084633a46e48de91b52009468f874b05a2387c31a8e168847190c4db93bb0c2e015446a82a30c2a03743b6858707e215f42ba81e706ea18dc2118ce30eb215546e28dfd196e36922aace4300921d2c6f2871d1ccd138e02a88d505464eec7098dd91bf236e431b855500921c7472a444988861db43b586151a124eec22484e3194e1b6c36a8cbb0c5a3302271c4490d9a037402a89b709c61b9c36a871b1caa36f451f85d90c021fe238dd3bb01ba01543168e471b6a17643008cf489c726dc22486cd2776185c02a89cf01ba37642ec8cdf004a138c6ea8d5123b1138e31686d11bb9112636693bb01ba0154224871b136e1c846ec8dd51b4217643168cdf1bba07dc83c9067267a210469d882d0306138c6e8849719f91c8606e93bb08921c6c4db86cd0c2e0154390862d0c6a391c6da85d904a21d648ec4721936e012c9dd861701ba33646da8dbd0e42099c8e88da510824cf44168d370f32060c24b8db119fb120c8b74cd9936e1b349dd805501ba09447c68e551c96176431787f91cce0094458471b8886344465d444981ba112438d8ca7194633041298f8c8e37190c22193bb0c821b3402a89cf01ba012c6a887210e3626dc03d80250ff217646808dd8936f1b3402a810301fe37642ec8cde8e371e849d5871a8ff3337c7c68cfc8e431b3402a8db91b7a17640fb8cd88893190c9dd8055139e18d42248d510e4236846e087f90e963692390d3bb0c6a1b3468289b71bca1d2c3908dc4936f012c06e8103136e4ea2682c6430c2a015401387590bb200046a6874b10fe37e24dbc0dd1b191d6630a8055004a1d6443f8ce288934eec31a8055139e33243a58cab06ae1122366d3bb0c2e185406e80550b0e15f40f38673136e34146978cbb194e1b642fc86cd195e12fc31c8ca304a645da366cca719760fbc1f286c70c6e328c3798cc105de094c3664d2f9a52015402085870afa498c2604d059a5e4eea12bc25724b9338e67a8d050e96338a51fcddd04a236f24dbc9b700de4eec51f83111a22122c90f4d2f8462344251fc9b700de4eec321921f08a2122a4dbd3bb1a5e18e490f84770906185c02a89cf01ba356c36c85f91aa2192c44091a9136e040c6e490671b4126de6ad86d9277601544e7921f090634bc31c8d51147e26da6adc055147e4eec6978639243e120c6ea8db50dc209445a24d5180de0fbc1f883e5178209ac8504a3fa43e120c51f4d2fa43e11dc99746c984b2187c08186e70d9132de1688d1e82831cf43aa8cc9028232da694c0550066017c0404d278eaa1d846ff4d1f84a203f402492e12751345e2c3939280a301441214d118c5a4cba684d1c9265d34067c68e54921b14146e0488f8efa2d1a43fc03d25fd21be3a1873b1c991b361688af6862308c40f386150d8e36d402a88d51baa094418844498e7a3312066ccc119460fbc1f282ef194e094c066423183ce18245cb40cd85a22bb202ac0550892033413881e70462184c3638de902f6359c0c091651a8108c602a8449019a09c41f7858703ce010430a93bb0d8e08bc1188de902f6359c0c08d41019e04548ae925f22fa38ac6ab46c78eda1dac9b8405588920334138827500aa1db43b581e7197632ac657863f0bea184c3634449819a110c3b685870ed615f430a91c9097d108e37386cd1bb9087e31e872e819b087c21180cd08921d3c6df41418ed605023fec57d03ce18542ba876d0b0e0fc41ba8dc108921cf46df47f99b5a11246df85fb08d6012c9dd8041000e26f40818dbd1102221c31a91a9244e3704437807b1ab6009c69b835523e1033602a821f019a108c22487498e9e331236dc6e71965050631d851f0e5d03362118141019a11ac02491b2819b050489388810846187c10f82450ed61da406686db0d9f4eec30a876d0b0e0fc42be857503ce08842fd8e1b1c820dd43a48e6a819b050489388810ffa) (q (ReplayFast.packedGroup 6 0xda645b836919fa40aa1b4c37106d2426a45bd0bf06d240ca3fcc2a7082a24e2154c2a708321fe420b88ed11d60aa44778415003e00640b488c905fa22da464c419082a23c41d081e9084e426c2f6902b217a0dc408990be8ff30a9c20b891d082a24e420c8019003e05a40a587619246006400e80ef0ff2233a154c92f0e2225c2153c2a705520c8e3bf897c8553367c3b48988854f24743b08d9f002600746b181d7018a0a9c33988c9119e24bc0f388e701560c8c1548cd491931da449588c911c602ac0958cce8ec31d844838d9f03d2004c00c891d0102233c1878cb6855707a40f382ab1baa36041268da0855707a40f38cd90556364a6d2c1e903ce3d54739824b1e8d367e0f581ed1af20fca6cdc2531d7d33e61228cf89b2f24346c6ced30496426a1a9c5a106a61dca6c2c01300323e8a6bcc013003200740ce80c5005535d60f581ed26524c7c1f94d6f8d3a4ca26b5c4192275011e00981eb03ce007402393289acf1a7c994491586260c7448a4d638026007c0eb81369243231c06989209ac306ec0ec4d5b8e160d126aac0751d45236e009801d25ae35dc06448d391a602bc46d429d80260074062821d0539354e0ce87692275086603b82189aa30c9c8fa4bc188360a5c179819d07e60cbc1988edd178131ce63993851cda3a2c07e8f1e9a9f02bc0568a429a9b3534756903703023f4a6a6cd4d1d3a05ec7f84d4d82ee05d47734d4985e60a9417647f7802a1fda4fbc13313ed35061798fa91a05005600a800d018d34f62df844f0e4534ee5b08d2a9a6f14ec8ac4c918d3a3242699c7630b321f1a17ac59f025a06ac3ee87db10a2216c17a849c9a5f18148a84d298e2213f2693c5b51a89347e055821b26c9340689a8d010ba5346e227938097830a5c176913917820b0a688c297016e03949a44d098a960ee49d94cfb99f60702682c44f0981189e2cd81310c4d0ce60a683389a03216c3f3436d8c5e1c142fa436986da0da48534cfda0660dac8104cf980260064040424388c6137c8e0824299eb18d48a68667232906be33386370be90416082911d035d33a62da91bd0b95338e01d8cbd08820e36308877a80a3118c95a8050839b019c0e6838d22b9138e01984e28d6300dc3584cdf83b6071429a433f806a10ea19ed015072a08ea19dc76d0ed2180c34f42af80aa0abc6c28d9b067a34ca157cd5306760cfc69e42a780aa0a9c6c08cdf055e376266cc05504be094c6be4cc580aa097c1358c9e99831dac3b492bc8557097c1238db485530cfc66740dd8c3a0372153c055054e0aac6cb42a785520a9c67c42ab85563352651c24704ba328a65bc0551b4236041258ca698eb17843974be9a6ae44445f441ab825a06aa59bc2c7058a024c8ab42b583e20ad2110c3b507722bfa0a0c22102812cb659b8b2f0a7e2cb259bc5470a7a2cda5e0c60f05492ece008921096731e2c61b484f90b6213a501c415140528fe1de917e9457105c8a24a2588023672501c3bd265923fe8c288ff04b6097c12390aa91ff23fc12491dc93e700149a29396937b0974123825f1d9d26de1f780550585243682a906304a23ada47fd09b049a42e2450cf57049a3dca415c4ed025a158c4154867827a06e240bcf5f049a3d52282c5470a091ff618781f11e8d1fe606982fd1f1d1f8e0968bc48f3310045d9479380aa0fbc1624761878610a23acc1811fa91d5e2ca87188e9b0ca47cb44d793e6134426b474b9b3a04b471f47218b96214443d471d9d7a26a238dc12f27611c662e5886718451b6e3f185ca8dab04ac0c646cf882623fa366c42707e51b266a784288d8f1a449ae466b8b36478a328c6930ee9189e69891bf09f918060a583a11f2117fe34989d68b0f22d40dc457d877a1aba0abc32707461c9c0ab457586520ef420a83908aab448c0df4505825a4e9227bc5a524d9138e140820e889b16e42964449882e46da211c5ff276d100e2d285b90ba10fc6313844c872707f46cf913686eb0ca497d431f9c1202b47e643118fb6216c27d42d386fa4b2212bc6670cd60bca118c5e10bd21a8a110c12f025628aa0a0cb01025a2892022c04501f211c403d40dd8bfa192a06cc5fd04be26f2066c66708061a7a043c04100aa029c3c94055819a021c71193bb00aa273c06e8ded06ae38c43aa873f01b103763a6876101b338d43178e26819b036404380cd1c4d0366241921e819b03340438ded0eae18543b587690e3103360438055139e0d5c71880d92776033431e91b881b34eec066863301b1033604393bb00aa23540668e270c5a120c8b792c10cc10336066808700aa38d44e783570e7a38c206cc0871c4d033602a89cf06ae4eec31a862f0c76021c06e8dcd1c0e38c46d68e271c5a17ec4504087819a18543b6876b0a66342430a80cd0a664cbc8d28615019a46d404386cd00aa235406c8e3d1ba236c434a86e704a62d1206cc57d0c2a033429991b50b064eec31a852b234a021c366805511aa036411882210a3221fc69340d98afa18540668533236a160c9dd86350a56469404386cd00aa235406e876b03ce05048c98257146e0362118c57d0c2a033429991b50b0614ac8d280870d9a015446a876b0ed213dc38c823084af37246e28da104ae3792110cd411a7635346aa82211a6d08c670d8e591bc239ac6df82218d2a1b9c28282531671) (ReplayFast.packedGroup 6 0x2c5cb4671801619c23fdc00b26611bae00586ea8f1b002c68e415b8016056a35fc00b0d7d1ca600589348d07002c46d45f5801628da2f8c00b1c09179e0058b1e86ff002c68943238016340a171c00b260d0b5e00589c48557002c52042a980164dda153c00b26dd0a760058682841b002c9b641eb801648da0f4c00b2329014e00585f48043002c01040478ff2083200cc053251d004e95787768017004c00588ce80270c8c1bf81d706fe0a9c00980190556011c009892306060c144634019802607a41bf88ed0032091497a82e3085210541d3893883d30dfc00981e903d632dc21382a883d733e400941e7849e096c759401f8b4e49b200ec17903063a9a009c2d7120e1e340f581e70026002c00f82c30e52075c14e4013920e1e34009837f03ae011a009c9070f1a1fec00985f10bce030c6b34013920e1fec3c68013003a031c25893288ff723b43fd42d7920e1e3416b83238646262216bc00b003e0b5c462492787f21f646e348bf8a9640023fdc7fb12921df44a5437f86fe253a394c729117d243620f860085c707a40f3890d05c63632490c20113ad0bc611480eb05e124762d4877a92331bdc33386f8922b0cbc9a849118c1218c4240865e86db01ac1b640dd88d603721bbc6050c061dea0b7c011001a05ba090c38306ee0482485c9cf059524267f981751dd123ee20d83e7066235223fcc055157519ae20887f88357166c0d54131826219aa46bc24111ad0db602a89a483db07b41b648f7806241d2479c415147d1ade1f086b689c7182427148f180aa35f2477c055193d23ae02a8d9291cf01546c048e38836369a46dc5bf178d235e31c934c8ce328dc338439f87ea0e7a469c3ab1a5923261d58d0e9173067467948b780aa4622256c6030959217e02a8c948d6f0fbc68346a18f0e2d12314c3310e11049e14b81268c031da41f945ed8c524862171c1e903ce0b26486824704ba3b1a154cd75054d007e349932880171da4005801f1ae904fe05688c8803f002c09f81e7003a0aa44758427082e105435b88ed1ade1a8405188e301424acc45c82c9003e0c2c46488f6803f007c00c8169185223cc171860112510b2620b89228553002c09f81eb03ce0aa434982c926ba0a72005c2a70026007400580c91aee17b2350c019003a072c07745ed827e0aa2005c13f001623b465282a98552028a171c92111e50b5e3c3898485530b8c4a741e38b6a0b5a0a4c3fd03f5002e0098019029202040a482a70bda002c2d681e28017052415385ed001606e40f1c8b71b4a241a005c149054e17b409f81e903ce0aa40f081df1aa6072c4838da5001603c47628eb50492078a2f6c8fb06320c3c48542a9854e04fc0f082a7027e32d46a9413f8032169409f8d530bda4b5c46d81b903a60aa420d921710bd0aa609f85ed1aee4b5c0e988db0d420aa20f1c01902924c040f1485f82924c0463946a1803e00640b4893911ee24744b3814b062602bc79c45f38aa6271a2f6c8e7055304fc0eb894e827f17b414e86a1027e0aa42f9894911ae23bc7ad88d30dc6217c7af48ef815602b4485821d1279234e2f381eb03ce3d743a2875b1ec63d7c97e82c30f1917ce14e88ec827f0a7447692d7053a234c47788b70d42179c009801f0be6235c493871f027e250409887111e69234e96b86a1053a16943b48d77116e234c47689411216235c0f381ed06ba0e742f681e903d617cc20085bb0ba214dc0ec88a5276604b449987311e4e0dc479b48d38026007c09c48b7916e234a477c5a50bce17cc348871f0ef51a8647392d708420a743b486a122760524210801300320764040841f083a072c48483b903c70f2c0f142a983d6079c47682c3055123b60f581e705860a9a475c19f0ed235aa473c7891309238e26984dd12c1232669380d30f3922f6764824d1ded0aae12281e91456105c9948d7525a20aaa45cc1ed03ce0d7245bc0ab015a244243ec4ed0c4d20de2da84a4905f153c62742fb85f610923fcc14b1a6d1e360a488ce8e531e2446346fb8a964eca171c78d130905263fc82a702921ca437d882f06b221f40ec82e30f02227448c42e3854e21f40ec839d06b2048c45b82e3106e1f3c4b888f70a96052c0c648b78f02227449b487d9172247449c83f703a6048c1ce82e3106a1f0c47380ab035120be6bc882f0ed244ec37d8013003a21f42d681b9116e032245cc78b026522de3c48d77130921f615381d9083e22f4009801d018a239c4b8891d015635fa417c9890f021bea3fdc7810f1226023b0c65b05111ca60a487f9054e0f1a0a4c1490df70a9c4a7467f8e9e3cc20a4c7f9077e09140a4891d0cfe004c00f801d0f1625f449781d3018a239c09b80ab10f919fe15381eb117a36641544149854e052445e82a9083619fa0a4c2a703b205246a9837f8f0226220a4c39d00320074203837f0702106c48e87b701de20cc41a912302923ee447b80d31245052620d89230032007420d80ef080e0d9c0f4892f11ee065c9c680d30ec234547d68149025218a411186fb0ff620bc394487d82563ca233fc1e903d619fa3fcd2cb1b0a21f218ac5ad03710aa6154891511720c5446342a9917e252418b890a854f1fe415482a7082e105420c85ed0032007c2f98731123a23dc49188c902d207a41b483c3116e241a464c2fd119d22de10a814b2041)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f646424849829633a23ecc77f19111f1e069841300ea0c0c2ed47218d7a28aa377c1fd226e06cc364461194064e24479454585c6115a06fc0df094913e632886931e361c542fa86710c9a1bba27bc297192110be10e842d88724b1c30887748857184421c40a5885613e43e384f71aee25a405287750a8a25cc21789310e2a17d2215c4f709f235dc4b486f5014b02942158595085a19cc34987208a8b10ac2a289728f8f1f1c27bc4f708551f1e27c868b1e9a1f1a27cc4f913151f5632986f88f8f1a2c3ba4721923e02c44da88e10fb910be052842f12d519a63f08d3089f719a48a643a3864e0e8c1b9431f889e123c7cf40a5863e13ec052854b12d915060e284c28a1717040ce848f1a7a162c27fc43309e20dfa05fc5c10552073a05cc0b9017e008227dc54f014911d625d8534814b0c7c4bf88e909f21e2c3c3898b12a2261c44e81d11aee23e44b485b511a2134c052847489f31dfc21544758b2210b423a831489ef1e1c4c344a38b5a338c18a849d807e0294220860d267d126e0c88e1509f511d60508721093910ae18f897e87b304bc27f431f89ee254418f83d9085e10ac4bc895b03aa23e446885b7029a1504285886910d6212c3f58475037e324c26784db01a224944b489870b76409218fc8d111820c7c29b87d5094613e424d895d08ea212442c87c71195126e27c84a311820c7c29b849b08ea2124426894d085a02b42cf849c8937128c460831f0a6e126c3ec885d03ae1f1c49d88e48fb313e4251831f0a6e250227cc4a30faa230418f853707b2254c4aa849b11b2256224dc597063e14dc217842d229e4bc4339870b0935128e3ea83d9094613e44a987d912ad13e626784db12c5128e1ec87d51186230436288df0946133c4b281d725ae237448987c7237e2892251c7d5063e14dc1ec842f085a254c4ac884f0b2e453c97880af0ce61c2c27c84a291bf0f6418f87d51186230429b890511b3237c0eb88d8920b0f6418f87d51186230429b84cf11be232e0eb88dc9187230c4ae47d592e60c7c29b891711be245c3e388610fc21f5442e884b063e14dc1ec88cb12b211d409684db1a6228940d5927d130624b448d80a11b162412465c8610fc221744258917063e14dc1ec8d77043a289448788cb08e91f1e2cd831f0a6e1f1a49dc42f12bd245e47481d71181232e48b84db121d230627b8950863f0c7c27b89b1127e230427b83d90aa224ea460c4f707b224ec46584cf1181232e27b88c109ee0f64465893a863f259c1ec81d7063e2344267895a863f23444b385b9092e250c4a288e9131610b418f4967936225a24a2c94511ca167c4b244ff8e2213fa27bc4f712d225bc1ec89670f02262a4b7c789130d0ae615c889c92cf168c3488ca50ab61dea4a0c84b08e923d68c889e12715232e21590e3256e01dc77e44f792e613dc474896707b215244ad44f78b4e13dc93645b1881616c223ac42b00ee11d227bc53707b210ac216895b12e6234403b84cf0b2e259c3c0847511d2262c42484f726b9230e2678954871b10e4963838c909f0f644ab895925ae243a24dc49b09f3213c27c47d9899a135446145b187f20eb43ec819a89ef19cc8d8439f82a20e7a1ecc3d9128216c446584f711ea074c47248cb8b6225041ec88cb09ee23d2465c5b1128216f44b78943119525be2de85b1128616f42d889410ba2168c4b2897112dd250e2d285d08b6314dc2d8894292d71c4431345b18b6225cc4b3c42f0b3604b41888dc692870f6447c81d311d125063c085b091c3214425148df8b4210bc09683111079215e8df8d9c8f8f10bc4b045b192a20f640ea88f88adb218c42b43d987b216944a145618e1648f21ecc97512820f64217856d0b6225ac47085990ac116c63b185b111be16843e345b18b6e065c217842d0a7a34cc4b3456d8ec6169c0eb85d10b6225cc4bc89510b320534206856c92eb25cc4a085b90ba2169c2c683d911d210bc2b0c12d0ac220f22b6c197085e10b42b687eb03810f664a083d912ee16e42e885a30b4e25bc4b288e5119625c6096858d085e2f142b0c7db10b6152c27d43d9928249b42db858d12de14f42b083d910c91f1e0cb842f085a16dc2a187c712cf21942b049458b42167446e4943a4da25062a9853712ce21644a285b70ac221ac3f5938d1282250c4b94961825a13ea4a1c95125e21c2c91e81d711d125062a9896710b2251429b85b70ac221ac3f5938d07b225044b789430b4225360eb88de9283065c217842d1a66166c4a681d711c90f662db856110d61fac0cb894107b2174a4a2c537085e25ac4a2897712bf1c342cc84f8928b25842cb859b12be23840eb89451aee1e244ba49678aa6259c2db897892cf219429b856112f1258629b842f09f213ec385812d113a23822b0c42f08560534285450180ea0ec40c844ff89fe1584280494f836625ec09e494b96e21e2c5b8877f18910aee15d885e88af0a5c19782c508ae44e23cec0ad1a8a034c185879c9293066c7228d50928310b421787c6927b1a1c029493980ca3aea49bd35b1c6d24d63178387022524ce01a8487253524be01b8b3d027124ae128825d20c124a64fb8be69247315c3c18c5c920f16ec92448ed91da04ac0978a6c91db29440968be4835f182c33480528017002c0d748db801633d2467c00b1781231e0058b36918b) (ReplayFast.packedGroup 6 0x41dc163424f92fa0954133824e924717144918c5a97cb3bf47b880fd21812cf659e816893ff00144ff8ee7049642a24ffc26113fd2f7601a9074978f209c6044bc180c601641464bb5852e46b489c4ad595aa3f9c0c381851d2d10d601d843516cd21a620c8f1902ba0cd44344ba58c46076a5cbced902fe3a9a5cac1c503b52e0607681da96f73e4c79e80f320592dc60d0916696cf3c541654b5b895647a42984b59802a4bba5a6cba101be2e5258fc075163d08ee255934f24f608ec9a98dc28db716d436d8d26966f331465d4b1f9be626f46cd8eb2849f093c7654af79a7a123c1124abb83663532539cffb1dfa05d48204a6d80ea3b5c76582531dfd29961618a5110fd295e3cf92dd02792946163860f0585292e2c18cbf07e5027e010891b013d29266a58052948313742698bb4947f02f496e8c72947b0d0c4fb869326ba42521a1c5c5129502a61a180a8946f0c9c095924a8e2f04bc2a387170b9528b60e38e2093ef1e2c3c38c4693d300d424549d98b7e19c44d6c5f508b249221b5c36b1359271e01791e0938b18ec317848a9383113c6c449bb863a0c1c18c8af6934b04b463244fb89f607a24cad21f0595262e2b884ef0eee255c8a649898c12196a486c2971219261e01c91de921703042ee890a930b00d490d44b5896a01c24c1c1a11a49124624880bb004118963128995025627624c0c48b12ff181c220497d9dce42a412890b48a1716ac285497b80c245724bcd2030a6925de7bc8f0701e23f224bac3b907560ed45e84973a40e2f843868bda92e30eac584496f86520e6a248c491004125b6396872b23a9089611284b292d326ac4dd84ef0a69259e38684fc869f01541a742a982c60aa48ed809e92cb13642698c4c90cf15c4278886692c713bc2974491a3b612424afc29713d1257605e895b80620c524acc4ef0e11246e05b891a92af1a6438f49518b1e25424aac32f0c01254e14b82c292a31644632494d85a608d41718792928b2b6c3c18adc92831dfc509493f8efe2b72434d1db07e51e9e50987831421069e3d381b7075e1ca488685770ca21a4c3b484190852069c14b85ff12020fcc3098a2c834f28341d788692376069c59d83031785069e5068425075e06dc43491bb150615f409d841908520e742e283f50aae08747f58141127e02b40d38c5f00ea1d2a49fc425036e0ebc434857d237604ec2e2855707ea3fac0a08a0d043a3d7400a92f500ea3b62434c5c5036e0ebc212821d141a2a0c49f893110d124fe63b8c2107462ff2498c3c324551e9e2e287a690d3319c59d80ad18ee3084096854700ea06ac1d38e3e8f4f076c212c3af0f4e06dc4988869036e1e9c2d6910d141a109459d830f170d0bbe169868505ae0bba212c1b70f4e0ebc6bb81d7084a46ec642854f15a63084208814b19d216446334869836e0ebc3d38869126335dc0eb8a0d190a134c633491f884e0f0c98d48e9802e003409e4869875e075c64283af03ae155c2a790c0909f349c069928690270a5c6c747a7875e075c64287298f0e321a38bd18f0a0116c67b890c101e63f0a212c1d1075d0fd62a78a4a875f06dc48f85a512624b5c1d786910d8e1dec06b85bb252e47fc39443af8f4e076448f85bb036e169449885d125ae28341d7884f159e03b435e84c30dee11f444443af923e06dc2d2914d036e247c4988a0d25ae1e9c2dd85a50ba2204c38b867307720fd4474855910d216c42128bef18be0ebc539486981da1af48bc84c2884b0fd443485b1084a21c441a8a49100e4d6238bc91f126206dc2dd85a50ba21ddc8a685590e2e1c5415385f51277193437b48138b7616942e8853725ae23a46188b6714ca26d420087dd0fb61f04405885b06de30b461c881307b22f72409c777229a1c5c38a8673054e17d415b8aa5052603b45d245b196f628f45ac8b4d0b3e16c23d3c4a3036d0ebe1d787a706e61f0c1ea88129263321c3c48c40925b005c22e4925a34248b248fc91f19091ca624791a10e51247e3c58c40923702f401043f587f20fd452b4917825e0632489c711025e270a487c70324291a2634c868900a52416388812f16b5213e4278b4d060e2d9a09fc4d3027d23e62c5870709e923ce01d91de91d323a405780ad147923a65bd80ab14e523963c180a291c30ee421248c383fa1b220dbc1b71911203e35e86f504f309e437b479581164172342c76b230102960528794836f1e0442588c318821a140db880f11ca237635e89b122f2241a46cc6951f4d203e342884b036e07545068a83080a16840ca876311ca23845698b8717862a3c055841301a60a4c17e87d71052448c19288d911ba10541e0880e91cb212c34285591361238634a86f9090626c22edc0770bb5237e97b899a8d0b319c0db884b1506237c5068e090fc222bc20285a10d7a1bd433987730e1a31da13cc6730012180c88d829723ce28ac34282790c66335c029876b05a5237e6338a0d1c1202b43eb912303aa2b4c46c84050b4246ec5e188dd81a62cec03a8303020923666108bc308222e02468c5990e2602a2460c8c11335152614982fd056d0bd605684cf0a920bd2465c41f033e1a5414b8a0b22722d2c3c980c105ae350c6a0436f80ee0dba461c84b03ae31020dbc77d190d041e0db810691834b7497b486988162f0a42ec3c302e5213e18989c09097)) (q (ReplayFast.packedGroup 6 0x205e02c901703a2271a3f6c06d009a1f7e02c92788e331dfc6038c2b151a2f3c38c8c23064e103c0ca83fd0ad21f7a2fbc0ad02563cb2026c06d147a46ec4df85c5009a10a4915828d112e0f8420c86ef14ae10d432c89891a9910d644b84bd055215742779380809b01b451e91bb137e0134083862d04fe23dc32c86c2820f4694144404d80da013c25c85bf086a09fc02686ed0caa17d43c982cb09de4d0c2c5404d886a09fc3168a3d00da46ec4df8245097a0a8c28184d70cb600142fb8cb50c0618140509231058a1dd444b83e726a2013406ac94509c6041c5e5404d809a0dfc01191a70fda46a406a84e38f0e1dfc03b8c5881ab3bcc06a8eca886b01b451e91bb137e013c25e85c50512080421a86f90bea109c44b87f90e0a4dd221ac5c524860aa625e913d112e4dd2126c793192e10a2036ca3d0b8a16fc036922b09c62e941e4824d0c5a4b4494f865f089e21e42608b93092a005401d8020849b138c2e28a3d00da48ac1ce85bf086a01bc0458a0710d2113c26081db17ba109c2468623039e0a5429b82a9028627d4019867315da13e445084d31656063c3e687c3049a0c0c0808bbf0356291a126c24d25ca03d440b424d9f323ed41268fac9143001445092ed1656063c3e6884d09421dfc0568a3095db262435080051143228445c825f01e63f1245cd09d049a430a21ac4e30b8a28f4036922b009e31cc00a81db084e30b414a84350d721be417182bf169510d663988b9186210d245cc5c509ae153c323c55d1d19138e2e28a3d00da48ac271864711721bb413f803b23c12b0e29089118a9e3a3245cca3d237601b42718647002a1be443488b891ef0a6c68c464789c628f403685c52456191c316827f240218b42c382c48c8f21a400a91bb0c8e22e61608be690d300542df857f005e125468280828c8f2e4c00a8931237648ac02787930c8e076c213924310d20cd401c8d4b1ea60a22323c02f167916c6290854f0b61161e14d86c289c728f403685c5245631cc0ed8427006a0aa2036ca3d0b8a161c35c84e30c8e1bb443c80bd117206cc0368653088101b632f86090c0a0ea485983c9185a30e422d806d070a4dd245cc08b25ea122402d8e2090f332d463982cb0cbe27d448884891b5d213e20a86848c8f161c37c868f0c8e0afc899464789c6161c51e81d11b0e24fc639806f011630c45ee81b91bb614dc09188e911ee15f432384d316ce1b362da88b88c8f16d469086db0b962dec43c814b0f9e49f457644e38b0e138c05e86470cb2195421e46478b0e138c32382c10df1191e51e81d10b0e361c27191bb0d7216fc0278ac307861be417182bf0ed613bc32386cd09de213c520c6a90665213e2df891b2112116c29a464795860f0c14484ab22c2109c00b80670c8d1b3638286cc89c728f42c3884f0dda31cc1658d9109c5213e0e88d87127e16d48dd86b90df20b8c639806f148207f413e842907be213c3928b4d09a617244b28c310372048c45c8b678fce1f3c0c5814b18252d365a680d31f761d747e24b4d8b6a2d32520cc731bee01bc2da82c3050e0f9c1ce83c3109e1c9443f84d30b92259461881b9024606443e591231173349c2528b9890ff16d4690854f0db62d32427c6a912b1161e51e81d10b0e18b4361866726ba33e22c3d24323ee28f40278d030b0e213c3b4889d26ba0b0415282bf11721a8443f88fe9173105472d487f8792109c45c484f9a06161c0508a3d03a22d0c4a28a41109d161e92191f7147a161c44e85ad1b1e0f8421488b90e3d161e8fb8a3d019a2d9c16383e1053610a4361887f08b2161a67accf51289340e92191f7147a07446818d0719f325144c48d2119f2151c687c6db1795341e44e935d05820a9414383c30e3d340e6399243237647dc6fb8d03113a341c0fe871e9a0f0c5444e92a1050d340e8fb80cd16ce0b1c13e93a694830c0c5208cf4820f349c069810697971dfc3c38bca99fb113c29a484f9686251403a8cf5109e290267cc77f0f0e31fa67ac5b50f0e1dfc3e38bca99e74d9c3ba4b438f0e1dfc5a14545846615149cd83f2919f112411988ce92fb0a5c4be4ce388924d04248404f8012013c0aac67302a9335e2df8417052e292c2c58cd901d612e42f38cd7145533662df91e708921b046eb92db0a69335e5ff8cd68a8b0cc411a854499af457c8fd853499ab08cc2244cc598ca2fe40a48a80997f1c445654a4986f6292232ed3670cb914162ca8504886b338c21a42a99e32057405f8495055132d63018d3e994b3eec0798f64993f03dc7e349f5a11627d483a4bdd97ba3882648c1c5192110d68d2843520324782648d2dd112e387403091cd202e47b48d64663902a0904031809a84db205472f937484d31794331425b8c4636ec05f424f992a093c1348c910c66197c304800504c2096c76b426984d209b476b4c959f7642d407b8ee69923430c77f80f71f89262626e84d318dd1116222898926e932166db81da98bf13bc398464787e6191c29a4989859e0a343178988989f31c40a48c069873059c616462989de18a2222c4ab088930c622788b4985b188c0ed8c09923606cc48ac15f1229111622289888c531cac3144989851a26241424bef94ba2fcc05681ab14b92f9e14493b522c1271e13e89c705952cf613e91e0930f484c00a8b3c92fb44e44c382c484ab) (q (ReplayFast.packedGroup 6 0x1714271855d0a9e3b620aec23d24f64e1a083c7870efe323a06ac69503e501960328a3d009a171406a810703b633bc0618a5707864e9c89b4107889e0c7c2df91bb03a224c444b813b09fe14d489e924307321a542ee837e81ab019451e804d0b8a041c06a92c0820f01940268a3d237617140838c8b1bbe11141e181db14ae33ba083c04d043a138c0328a3d237617140e880e91262248c26c854f0b8a157496a8719052220ec0418efc81ab46ec21a406580ca171402681db0b5633bc0618af680cb171451e804d1a7a16fc8dd821d083207440e7893102ba058c2a7849110761774148869512464b5426c8718809b0194083804d03da019451e81b50afa08ec2e2810703b6093c6c385af127e348432b84d30b6a16bc2a787c701aa052c5d0424f8d42262467a935d0b5a227451d89f283db022c72e8d5c836b06d403285c5020e076c027804d0b7e113c0f68d870b5e35747d086f70dea026c88c928b265e4b7433185810ca60164030919d08ea27cc4b684d30cad07b603285c5020e076c350898919ea4d7444e869903da4b74931919d10ce018c32e8b1e83db01346ae81b580ca1714083804d0b7e06d40f692dd0dee1bd430190310cbe219c318862f00c24dd20f6d2dd0116135c33086a10cc609b43dd8b1e836b019451e804d04fa022c26b86a10986093c40a81ed079101962e2810703b628f403283c3274e1bba032c04d00ca36cc51e91bb0b8a041c0ed804f036a322c2df8cf90ed216b444e898b173611d20dac065009a3572032c107147a46ec2e281db00ca361c4b28d210a9e1fb206ac6db274633a2032ca3d237625942e2810703b6013c136876926ba227406a8c8b25ba1e7c6ef88a7088a109c48f87f9057e019206ac5c5009a041c0ed80d512ba06d2136c9451a42248c2a68d0e81ab171451e804d2376259408381db18e6028406a935d0d320b04261845909561d820daccc30105041e0278a3d009a170420c8429020e06d40e285b104da17dc2be82a9269e141c2d7865709a619f232bc0751826374c5db426d8b6206d40e28107147a1064214804f009a1714045826d0cae259433ec6f50d2622dc4f985ae8caf17140da81c50b62041c51e84190852013c02682950dee1bd430185312656197a283c05925ea424498082cb0a0e1bda2fbc41908520a5437b86f526f2180c32685310d9a0b8a2d8ca3d03a2171449891bb036a071408385c1009a36cc4b285b125ce153c38c82911b6621b437a45b1a21a19442b8855d173614ba283c64d0912120417185070ec916be3bf8b4685531da432886f11e361c541a6864d199506d6083804d036a09f637b86f50986180c22784590cbd06d651e84190b82073c0838429009a1bdc2618659050614844b2891080cb0b0c8ed806500c64dd4144862f196a196a083ca3d009a26240e88419020e16bc78c80e904fa424404586a1055200144e08489036909f651e81d1020e106402685af1e32038c2bf80e908521714498827d05860f9c2d8807f06fe04ec9a845b1947a17144988083006226243c38a8b18de17dc60245af8b8a2e5451a84950afe26242d884c28a631cac3968a4885a3317c29842059516320461483a31809041e51e804d1312106421481d10b5e071408382a90d4227cc10289ce83db1acc536410781d228f402689890832170402785c512620b448dd844f1f42270488c928b265e1604976853708ea0b3c5cd81070eee195c0f68d0b0e310b468dd89890b8a15742a78b5b21fa430485786d305a22f322d7c9890b82073c56184c2840b08141a4835526a20dfa2c3c78715b5141e398811319990aa62df8fdf102a3392066c0130d1101b6333862d0cf90136027806d097228f42e2804d0482033402c92f50102424496e803111ee0b2c161841903a20f9c5ca82a907361cac39682e30d850aa60e892d10b7e171414a836305521ae434982e30b5e4682154c989000a1a840dad0b111710336026804f00da12e425e85bf147a17140668507055206d435c84292456225c1ef83e1083228fc6c3858725a20ea41639031246225a2283c4b90b7e141c35c88170df21a4c2c34817882a090496886530f2617d4648872b0d9b0cc41cd4507882a09048fb913307ce0fbc14d8c910a0e1b0a0dac39d009a03341e482a909f201340668a3d00da12e402782a90d7212f42df85c5112e34842c3864325a2194c3c985f509de162c9c085af0a6e07440da82cb03de1fb42698b2b127e1b3403a87e90fce200c3e7826f031e0c0c0a58b988fdb24fc2da86db0b9621d48918725894a2e822c3c6f90d1e0b8c220876b09de4b74434858a855301b412091a5131227cc35040cd80da28f42e280cd0852105421a40cd80da12f4026804f147a171406686b905521c9417185868e4b10543b5872b19224dd22c3d2a50df10aa603685c50869033603684bd009a013c51e85c524860aa42c38769019a1e4a2c3c42719224dd4396858723f90136027806d097212f42df8a3d0b8a46ec02680590fda01fc40b86b90cb21be434982e30ed613bc2c588690f3e05a48cf91ed0a6a44dc392893f10fe134c43cc77f18e121a60e885ae90cf467c8f682c2902f01648dd84bd0b7e490c89e8817085248ac44b83e108321bbc29a91ed10cd205e8dd9243227a12f42df827d0786205c47b80cd0d864d9c4c5889d19bd) (ReplayFast.packedGroup 6 0x4d8c27187db0ce6216c3ba870b247a3192011c0910612008c026865d0c12029407181e30f9204260e8858681c704fc2c384190f32100489780d10a9e188c93087c7028632041d593b2814b1e1c5c74091817a008e09a84a30612008c08482fd009a032c05784d31eb5008e18481350212013424684cb0bee171c2e4802309462662011c44f0b7e233414987690a0606540d280b1136a100406587d70fba1f6c890912310b607044d3819f08322824096856306e62794127840f07564ecc0a1814f028e073c06880e901c61bbc0488cf707e6008c19280a507ba20fc2238ce686e7067c2df86230dde22941f989df064a0ed41b941c1889e104c0e181c101a2050c2618c3111b6135a246c309026a0424366899903a2269c209935d0d1619cc18481d1271e269c44e85ad033a1da42a785cb19d221dc0a5884d13ca127418a80a122d212842d8848d03691b3605889b50fba1f6c3e1885110b621dc2a785cb0ace159425086730eea1c2c504812d1385042602689c909a6153c36d8aa3083207440658a430cae1b340848b631eb60c0c2148aeb07862d741d18b848213188c0688109060646ec57546cd8f7a1f0c2a6c1ab170904d643c804d0612171409a87a70c121c644a2878310761b342a681d1151520ee149879909c619ec6474783972215345c7471983c62e443c18b8e826b0c2441d804d12821d8449f84d305fa0a4c421813506df07443904135815e134c0d28401136a1f743e0880b06de4dac08682b10a9e4d542d7806f03de1c641e181349087188c0e880d111461c8241dc04d1282078c3b048178f0e31ba409c57d18251fb654581d115b51f263c38a8a8f8f1e1c61447bb8f0e301210dc9b50162086a3b2c77f18551d863bf8b908e571dfc60347218efe2a32378c4010e95151e2a3871a8ddf026488c8c988dab165453c46cd83a22a32359c0af142d19e633a8679154119f60b289150be119962a38c808cc70ed436a465d89a6019232bcd4f133202c44e4460985fa0c2c5c745f792ca4c8a04fd1db013d0aa61dc8904808f183c023427d84fa0aa20b1d24302c517b61fe8a3687b3152c1ec45b1882a473206ec26501b90e261c48dd68a9b1b1447241a7809a069a23dc47b256d151602c92f48a0f0a5c272436d814e0db227fc53f24a1138e2008d1e89bb027415044d78b7e25e2255c4d3108912461068776888b10442224449936a2dba222c54f109110d60968bda861317141a184a303c10afe2c887bd0f82213443d84a10ace172a154c2a917520c5c5a442a986160bf45b5427d863a0c241898b5084f3084401e803906290816017895a836b16fc87a4163a3ee002a066c0350511013651e8205052e01340b180cd237615f463c8940819b08140b18a3d0b8a049420b8429052e1af46f18a2b03b6033467085eb036a0f2212dc2970a890556004815526bd093e50489df13320e8c4f2420582c601342e2825b009a093c51e81630afa1714042812508320744102842912820874349865104760d641658dfb04db2744504899913ca26e409682151d2a3f8c12e8fd8849f058c02685c5049e096e0ed8d871281093e2e28a3d02c601342e081d112821a4c328898b19e6093c2ae825b237605945d292210a5a12f4378425b809a171451e816303a204ec2a7862512821a4c328824f0aba3fac4c585c103760a545cd8245200614ac29784ab112e3f942f68f8a849f106421481d1024a07cc1e48165174a17dc40b86f8840b4d3c102424d806600c46e78d64847722dc1ab8774842f00d422042058c4634e412d4163809a02f63c38a1080cb28442688a00809b013403288d9147a01340278417223602f4032829702c606d41e4894d147a01343908064836b105c14b8a0b049a0b5c13c41638d0a2d2c1e440bd947a013488d84170b8a019405e81db0e420336332829704e208a44a989d712362ffc17140bd809a378c032ca3d009a446c14b85c500ca02f406681db02b333bc0618a64819b01345e380bd80ca28f4026911b082e0a5c2e2883b017a03b40ed8cef0186254c02a8b710bcd02f61e182971076450420b91e70892338c31c827117fe23dc0294065947a013403280eb019a03b4072804f0b8a02f4083410f966e329a05ec1db2236105c14b87690b5a2274300881303b602f448d927f065e0f22066c04d00ca03b451e804f223617148dd83c303b6257c0838297082e292c07687690b5a180425d8cd680cb28f4026844923ce18e40328bc7009e105c14b85c503b6041c3b4935d0b5a0332032ca3d009a013c88d8417052e13941e18a4b00ca113c0878cd91a2e0fca087ca3d009a446c1e1829709ca07443c3820480cb28f40268449223609c44eb829710d90136026810f0b8a3214032804d147a043c0b186950df2194c4ec84ef089e06d43c9819f083232442419380821f06d4087804d00ca058c2199262821f013410e806516862f2c181816308be06d451e85030b8a0c7c227824100ea3b5c6e98ec51daa137410b91cf10861f2408781db19de30a42be8a56821f06ec20c81c51d4e056408784330be1058e03281b50116013410e81630d2a4b0435c86f90b5e090432f860913e613649aa4163809a01940458162836b013469e80650116019402681b50d2a16fc39192a70df107b67d980f91db106d6032804d02c708745a18bcb0606)))) (q (q (ReplayFast.packedGroup 6 0x95e01180bf0f0e08ec0d385b30b2202f426985cb10ee21643e48457190106e605f81b905de19740118107084a4d7444e860b0d4608ec9ca85910b9621d489185870ba61fd4203841301a2095c09f42ef817e041c0dc802304764e542c884250cba27dc2e588752246161c3b485d30fea129420980d10f8e233c09f41b9817e161c01180bf047606e44fb802309a21ca411d8a8b029a0bbc3e3866b19010bbe20a857d08521eec1ce8c2304db04ac5b0423b8a7e1ca20dcd3950e52161c2c8814d0b9633a443b83cf0f861f240fd80bc832b1e340dc418f82a2053455840e385f249ca05fc18f01c6008c25180be81c7008c0c780bf0b22038c2d9853f032a0f743e188770956172a0cac53f0b66008c2c885c50cae032c0ca855719e233b411d8a431332134c2e5887b0f8227344988a32847714fc2d9859107661f5c3ed87c310b621dc2e584d3105628220cac5b30a7e16440ca899914ba134c2e5887710b2112454041958a7e16cc2c881950fb61f0c42d88770b96134c4ef84491411038e2c88a830a9e28340718c76817f17143b0894b0fb214fc11d85b303a2164439089b50f8621dc05f85ca847717144a587610fb24e5449f814d0a7e16444a084d3015e172c674887b08221f043b2936b03d346ec2d741c18e260bfa073c41d033e0a5c073418f85e6069c0f4854f0ca21c2c349935d031e29ac61f84ed025a189c27f8be3099613e4617418f804617140f485570a9e1944385869326ba067c2c884192456063c2be8085038208ec1ac8297059605746fd92eb04da28cc0718b34831f16440c784d313be282443e8998831f16cc2e588770f860f44662818f17dd07a62c880230b8a252c0db894103a216cc29f84d30b9621d443b88250f861c840f4857d05dd0bce179869326ba470a179c023272a16442e2894b127e1dfc644853f05e61dfc49f8c89029a14fc2aa42f3882e0a5c35e82f31282034426983d30b9515562c88135082602fc674454d877a4be22a3c0752411135e0a8814d133d12861da89d288af13b44b044498e220bfa1e8c9df18462662073c0e70d0a1a3c17182d71c19096e5b8813c81cf0a5c20e819d22720b143c980b704b60fcc17680e708ad0ece4da854c85df07ec70483cf07a2234c61541e99c12313a0c7c12f09fd051e8f38a2b12fa08d434440db8e4e2ae2032c151029a2ae2011c02300ca2ce2048c075074e063a011c02300ca205a011c02300ca1dfc2518c708047024401184d700ca1b5453c854f159216d406d8c13075610440a589a519f5036e01180650efe15f46388bf303c6066c09591bb170631943ed8b2b0e22207c1d94091804601940268b830a9e446c1ce809103a229e46328401214a4eca048c02300ca1dfc63887691402153c0268b830b8a076c564935d0b6a19cc345809112a2172a048d11b009e105c43a88772246201c2528c130afa46ec1778bf316560a441fd830f03e20aca032c09109a601942508090817f134c4a04091812202fc4fb409183d2013405f81bb017a041c05280af0f0e16443f68c810cca024205fc02303d2036c2e281e1202603b420f819f129621cc2a7889d26ba16b43058681028e125405f82050c8d036e0f4802320261af4076804d0d8a107c0dd82cd0b8a074456780cb0852195c2a7855d1efa3c842eb88950f72036c2248e008a0b0e8448b44d7a02617da250c4d303d2008c8099322888f0eac1fd8327025e466215fc03d051107a62e281df004607a402685910b8a24fc0ed911b26ba22741ce86730e162a8c4d384d3015e153c15f89cd153646ec1e18ab9155e0c9c1fd8acd025e0d14410882310a220c48b644458786446a0f4c5c503d2077a1b9c6bb1d0d09fe2e2878283d307a401184d30b6a16442e2827f03b6446c9ae8673088a02bc22384d70786153c2e5887510ee448c4268859094a128460d837317ad135e05784d30b6a16442a785cb057e21d44e691232741111e05785c503b64d74339911b09a616d42c891bb077a153c2e582bf10ee27344268859160e2cd41b984a0888b446c26985b5009a16442a785cb10ea448c2528b6323760ef45758b5d0e2e2e1213fc1e909a601342c8876104fe11143b2427f89a616d42c891bb0b5e27343e0887b0a9e172a0f4c5c503be02f401184d7004617144a081db223616b49ae889d0d021c2c991844703d20a9c2778505041a09fa282d11b009a27242da83c10afa277c4dc8a090b7e1af42278d5d025e14d406883b30286155440d44d78b2216d402685c51282076c88d889d0e1627242a785cb10ea21dc891881d094a27941e0857d1372277c1d9812f1411132654f867b15b1127620d91cc891b2634058899c889309dc04544478d7624ea207c05504b50f762248a6a84430eec11043738ad6244a184c5b50a8d09fe1e4824f8cb249320f1d11b082e0a5c32885ff0d26070417b827f0df107063498900832b066c4da8b5c829f0ef488d41478ed216fc0da91a10b1612442fa84590991008e0118bb70b22008c1848135009a27442a78b5309a602bc0a38a4d03a24d7455386730b6a0afc2e589cd10ea2bec89191bb0e49051e0718bbe827f1e1c5e641358efe2f3a011c9510045038e26980ad012304b428281ab0ace15943ee87db10a2216c2508cdd09f9008e026802317060a4c50082fd026a02442518a788123) (q (ReplayFast.packedGroup 6 0x4bc28087cd10b2244a0f4c0bf026b038c2e28d5903b5038e0718343017d038e07180be825319f454140e39aee04a40718134825336dc0f440e38d8e07a40718d77237607443b0893f0eca0bf40cb84131a4e034c19387e502523454645814b1abd038e0f481d103d21b1c2d58d770ec216bc49f83fb05fa0a4c0f88d270fca201c07185cb05650ac69be92ee83d335dc36383370b8a1c841fe8135184604ac3ee880b06de069c3b082fd052602ac0f482b10ce607c42d786f90cb2153c09d855d1fd50dbe61187db0f9e04ac6bb853f0b66140426c85af26aa196406a86f906de1d82363c0bf1aee250235dc05b02d516ce29f85b30ead0b7632a82dc8cdf19bc37c4253a022403c129901a8d67193437c44358d0e10d2351c72718151a1e095812f14c519f63938a608cf7106c4a342f787ce0bda1eec59907b9199626a879c8cbb166c8b546478d1a1f520e0c5990381182620e867c8c0327dc92a458f881a163a17dc1a105f5176e0cf890c8a63253c09d44758b7e11d21c0c3810a6113ee2b984fa80271dac00945939aee10b20dac48f0369163e2098bac8b0f1cd40b192028aeb195c500456b8b5a4d74340849085f31acc50d8a9c83931af47d04091815a0be2026c0bf0a9e15ac6bb85c5129607242b58d77066e0134222857d0b5e1d940488940839315ac6bb81c9127d02460a588370ee202422b5c0bf0b8a07240ed81df066e013420b8429020e1de444e83590a3712c418a44ab88ca43b20f6cadf03da3a3222cc31315d10b461018dee839302fc19b804d039217144658d771296111488d81d1073a0b4220fc05d010108560cf8b748393041c05f8337009a1e8c0cf87690b521ddc10a85030392494a1e9c203211e373a10ac2150b1e0cdc02682151ab2008a1b4c51b0ded0b464a087610e4208342a783d30b5d085605f8729020e0cdc02680ed0b521da42e08337009a107c0cf9261091e12aa04cc2d10a5902163ac8eae809b15ac2be804d0aea02642b584590826174c3f387cf0fd220440a6853f0a0605b410a87330eca104c2e2894101a602442d783c3010a1d8414982fd05b6084c1b4421581320134281816d0aea11640a6853f0b8a155c2b380bf042a02f417e902e88b324fc05f8d770b0d013602684590b1f159c3ec44598e520136026860885bb1a3437c420d8efe320a026c575013208342ba80231aee25040118d77009a164c2c78c82809b16d46a287e910220134069802308261d842a7827f0c021aac18f935484ff0bf4902420d809a008c20985b5041a1e9c6a280d304fe1fa414982fd10220b74355831f124613642ed420d804617140ed85ab082616d410a80bd229a227417e8d4501a61a1c10687e910224814355848f08b23e7a304c0990b0e008c6bb8099127d180626c86da868735dc1a145ff812600822fbc21f1c6d15d62fb813e867b0cf42ba4099813204fc04c85f7817e35dc09a4285a4de0a122e4c0ad01562d5204cc0990f7602642b3872a8b2b1c3452a425784ae36721b0c3c306c1138e39389e486df0a4c17e84e2813302642b580bf06de35dc0e887c88ad715ac1a145558e4e30aa10ac21d1aee029204cc099017d07a617e85548133026410e87791aee19cc05e815d814a18242aa4099928217140ae81a71096041c3b082fd033e17144a5841903d213649aa8d3d063e1ad435c80990b9107a69b287dd0f8202ac2ca88a3021a034403b8d3d26a905760ae876126ca1f6c3e7853f0b8a252c3bf8c83025a232493e81e90ec90576083853f0a061a542e2894b010a15f40ae85af0aae1d941818215213d138e33984e28b97028445545c996961fea2e3cb870e4e2d8a2c8cc670e4e304a2b5c9f70acf35dc05f45638d8e02fa2aac29309c5119e77f90f908ce3bca2a4c115239500764d4801d1f9e05f474b45258c6a014a286c39b0c0a14c227fc12d0b36392210dc4010435132e5e48c27042a2d0206fc4a501be4ec43f2873f099513e63a2907289a7052c1d586fa87eb150c1fa44d1802e003482d44cb903a17b2255c58b0a4a1c8a170c3f305c20e6a22bc53d276509e62d6933304f104c6286879b19a1042e08591bf02611126276853b12d50f76276896686bf0efc1af43d19272131215ac30f1a6a0ad21a8c68f0df10d363868772866b1c5415342ffa58e463437c4147a5e2453c30585a50ed2105c14b911b02aa180400981d7069a1a2435f8a2b028e08ac19a801117262ed217bc35105ed0bee14b841b12a90bce07688fa84db09b40cd42ef85de066a11dc23b14a604bc538423b825604b45f640bf92a202fc11d83d1017e2ce405f8ac90046319c17d82f317e50bee05f82ff047628040118c67159205342d687770e1614fc0ab8c1323762cac2a387cd10b20bea1e8c1d116710bfe05f887885f70bfc632423b847602fc17d83d11671095e12b87d687a314fc05f80230b8a29e42ab89a50afa1ccc60981510e4e0f421e9c0750de10f46823900302de033a17dc23b017e2ce405f82fa876719cc2a442fb8a7e29e45f98a01184604ac3ed87cf119249f460991bb16550be64f180ab16bd0bce632866b10250bbe09583b516c108ee01180bf18cd06e61fb840b05f502fe3c581b9017e27da0dcc1b903a208ea12bc863264108ee01180bf0476095c2c88729014a1f242d989b50f8621dc2e584d30179) (ReplayFast.packedGroup 6 0x14ec2a7c44f013114ee29d82fd0a9d0da63d181e122361af41b48ace8ecb04ac3b2479d873a48aa3b2c4970cd2032c05688a7235d041624b86690832032c36383fd114e209c31181e101a216a48dd8801020a038e38b87fd01c61c6238bc2fd0e2d0416082850d80ea171220cc6690d8e0ff409588a70a1a10641da878b02762024354854b1ffe3fb4081874a8833078445386930ca248ac67984188a1b078433486c707fa07ec3ed881f114e170428687b9101217b2286c3fd03f61f6c40f910d0ca248ac2b8870b17360e742f6879b05ea1bec3dd814319f910666f18419033e188c0b291bb01d21be417b823f0a1919a645585cb114e1d943ce83d98cd221841ec48ab83a221ca453c133034d228e3c48a108d2f1a5c49e4375877e0dd2450d0371dce05f486b425984b242b4125908084b3099412c90568cdb19b4259489590fa118c784487f800a4dec6b88eca90fb119c255846d08c23bda255c47108de12aa233c46721f211cc23490e490f70ee44b8487986c60ca41e5487788b6114c2ac4875829a3102436c727162921a603892b090cf487c88a92f7087644a448e456d8ada4c82431cc05025e29f2426c6a31881212e3c48c2e90934b1c4ca484587f234220aec12302b90ce6209833890872e3c3be8b90836310040d882b6907f13547d54163891e16ec0b144c590b219720b1d16302c6131241dd1ff1335021641d8085030e0614748483b9d5240e40c18fd08cf3195c0558a788cef19e454e8677158d13262648ac48f5b06843d685e687db05340a88ab4805700ac9cd815282632c2c59381311525054e1f680090ce6054a38dc7870a961c6a3c8c3a1064e1c4c3c8471786061c5a367c30b0d9d20de0a686f09063181c30686f890574a34910482584ee107a406ca250fb6216c91e402380462032265c0230995202601188089043008c49442438046090a028c02300a11e160118784902f008c89641f5804607d2409c0231645200e0118c1c8ffb008c5a747ed804631aa3ecc02315091f4601189fc8f1f008c3c744e9804613a2273c02309cd1f260118a5e8f8f008c5e947bd804630423ddc02318191ee60118c248f4f008c613479d804628123cdc02318291e2e0118c7a8f0f008c63e4783804628723bfc02315651de60118aaa8ee3008c619476d80462fc23b2c02313b51d860118bf48eb3008c5fd475780462f7a395c02318011ca60118b8a8e4b008c5be472180462c0a38cc02315e91c5e0118ae68de3008c54b46db80462c3a36ac02316311b360118b3e8d8f008c54346a1804629d233ec02314b118060118a7a8b97008c4cb45c580462d022dac023165d16ce0118b2889bf008c26f45af80462b5a2d5c02318d916a60118c8c8aff008c5e4456780462e322a7c023175d14ee0118b728133026435c8d88846f08dc12f8265194d08de65d825d1ba902960528c690a9e14ea0ffc78115190296283809303fe067411b853f1242029211bd1bb042708dc109456381da07622a7c6bd18d107fe2838093052e07fc29f82c50072031a29fc6730d1e002405241ff98d2141c1138297012600545c991df0afe231c0ff8b210c060a2229dc297244644e21f0c3e1072914e62db814d0a7a0ce4680874119f504162cf80ad0209146e3018b20860b1dac3b6805286030c1418089ec89c3138451180af1451138605580ad15c912de25b807089b31364554870d155913663878cbe881f008c67543dd9da642d407f8f58872303e47d7436f80462da482689ea8687008c62b4323992a03ec0818e8886130c24599870f16010c26386871116090bc68ed891b05850b6e2d680a38046028a15ac781180d0ace05e86bd01d60bc44a342798e9e442a137cb470f022c7211bc7810efa311a109cc490f12323a106c5bb0b15081607c8eb68147443405141e98046300a099c023026506d60118236834f008c507415d8a760f7209fc023014504d60118c42818301f414440bb8f26067c20d829722720fcc06080bb065e0c8c66a80208213123c961410793720c745a240bf89c21a1205ec19d0179029614b841b0d0a0b5c05240bd9a221af4052c29708361a148a28235081e0b8c1624081876a0862026c7111831008e026808100461eea040c567009a1cac011c0230b8a1804011813f0f920424011813f0f9204d408380bf0b521ddc385821d014a0fec3bc8081223646ec1ce87c7064e20dc3f2881d068a048c28d4081866e008c08380bf043a04fc3e48279033a16a43bb80a50ef21a5c05e86a100ea0c3c0f88eb5040a020402c81b5011104fe0118107017e16a43bb870b017a308c0ae87db0d42207c2f691bb0f8d04d60118107017e02f409f81350f9204240118107017a02fc09a87c9043a029417e829307f61de43398d2701a6104c3f287e90fce201c40e88110f9e0acc15b82db03e2028410986a1062a048c2da8023020e02fc2d487770e16087405283fb076a153c1a293b1031a0c943e38143082a0f041c8415d80461de410e8673014a02ac15a9364826b008c3bc821d0ce60572011c0230ac607a2011c5c50046252a071c0ab0ff9008e1068343036e038c01183090269038e1a181a70ec208344a080e30b5e0c3c0f8854f025e01d41d885010fa2200c137864324990d0e10683430b5e07a4184c1d1237624fc18487648687083427685391282))) (q (ReplayFast.packedGroup 6 0xd0a034c78900d2316c6bb86ee80d327ec10d8a6f077201a45d88c4d0f02317422b8b7707ee02bc0dc883910160ecc9ae421b93f631341fc8d730f8620d410d840b088d086e5d88069884219f43c08c5d00d20ee433f8c4d18a61da410d840d0376198c1fb842113f6076418980af0f6e067444e935d106620d430586732246201c40e82b705220f6c35e82a917d6127438a8c0f0d06052c6ca467f8f0231743c48d7718b519f64258c5a84371bbc1a18ac10cc627ec18985a503a629bc3c48c5b07724534339821b1aee313210dc87107ae086a331cb7708421cc422bc457068509e633187510e7609e2331c66322261d1488446638e861d6c88746218c421cec3a790088c43401c3a1900c898b075c47643d58a7a04b491c8d9c80d301a461786ef18aa18845378069185e0f541a185a507f21ddc629870b0b3639246ce43d5825a314a034c62114de31542a1834300d22fac09583fd076a07ec560814d238e198c69d83d50f9a317440e8d5b25e107ee0ea834280d30d0c03481d5158101a64fd862114de31542a18343029a1314592808b077601d42a387cb0f9a448c3e18ae315e21fd420383cf181e03440fd8329077a3134754806922c513160a685b7068611145d88c930fca1f0c33e8c5d25e21c2c2628c528cfb11145d8841307862a3c9498b770246230a310c3430c42075c61746218dde31541a181d3158210341dc938d224620cc4fd87b716ee115e96b84568b9315c44fc448d9326353c52941938b92064a17cc2f9091a268a2d4cd4f14e202ac5bc456989f63cba265c14d02962c321d3c3b1074e2f421b4c369076e0ec43ab43698daa0eb4390402380460da433e44578f12316a223c30711c1103e90f939e867b0ca420a833c873f1b1c3d381a7026604fc36280910eca07a21b7c14302ca115c0db42db8f2a30120dac105036d0246048887301220b6c09a829503be06d43d342db8b5202440f082db026a0c4c2b34295826607a20dac105075e06d41cf41f5813a0fca085c40f06dd02c66a780b10e4902462d488a7095607d40488d870ca24434385858d02160a543c183fb0ef10a566c381a70d8e44342c686510e1635dc1fd82950ed90fee89285ec821712ac0488d87221a1634328870b1aee07d40d3877f0f7a1f1c3e4879b029204ac3ed885b226a04144014091812207d42d781d10d8d02460d281db0956069c1fd87c71aee0244082880302161e6a1fdc5670956069c1fd8d770eda26d43ed87cf06d22324082875887f710042558d77034a02c40658421064e0e8409581a90fb6207c1a2870b0eea04ec79482fd0f1e22cc44685d71e66491c33f41f5895618840fa85a884ff1f9c3e7927c83eb07d40f1841722360e743d381a70ace04cc0f4871b064e0fec2b481971036111c3c341f584fe1aac0d3813303ea1e9c41381e9099606f419383a11f4909fe0d3827f0d57052c3d3427f8f4e104413f8827037909fe1d58411026635dc3f287e90fce1f0c40887cf1f6216ac2bf882703d20d0c0a48db30d8e1aac6c3827f0acd209e0d380d30afd065e208819710520a4466944ab827e2842233c46710fa12ac44a8ef490431df456e48018e2229fa3e8c77d145d1eee2f28c748f2b1c3c3888c7e8d430c1414f4687876a0eec390467991e2239c12888ee8c13301454c81f1153d172e4ac833302d508362d1848f041915d6097853d0a01039e07381e0816315d43e880b10b9515d605780ab0d41150615186790ae913ee27d818302f239c227dcf2502fa39ba23ac769042509a613484c2886b152c6294269839609a21f7c4350d0e293a1aecc050256218a17ac3c306b909a62a0826907de041448385c1033e075478c81d3251612fc6c4858108ea182431784fb04261bd42a986730e621e543c08c83142631c417a8a8c8f2b1e5453489ef186a0bd461e4795a5e630fc9488a6a8e6330bc377c78118b9182637b85c1020a36242a987a30dde0754217c42f04250b3e144828f070a0b3a285ca110f1227c21bdc6d30dca4012134d32f0a16067c1f981050b8207543ca85cf098612fc0e2858108ea1c14134837b0c1109a60cf83f3020a1e5426181c50b9e170425f858108ea1c142a981d303aa142c13488a50c131cc431782b58dee084a134c105120e0ad41348438856b04ec38285c12232041448386090e5a014c109880113be1eec15a8bd88f7704ec3dd82210caa1bda3ddc6a90f76436c15a8972900304ec1da87b9100201dc3dd80351dcd2006354813b11da2fa47fa47bb899e01dc11d80351d311ee6354813b0c4a27747fa4795898607146c44669848a1e52285c105120e16942e085d1229a154c96344198eee45340098956820b106408284a3020a07444a54419820a074420c850b0ed2252a20cc10503a20ae44a54105914e07a41da8419020a1b1c09588a70276209c0f086690ede20243548ff507823fb42e283030afd10663638419020a1e9c3b2ce3b0fb6207c38785ec8ec340c437c453b8d1a26b414e4419914e07a21b4c12d0ec104163348105027e35dc2d441058b5619a4082813e858f0f9c19782c5058e00e41bf4105914e04140f442958d261d8414a82f503e62082082c6c70832041424b8669019602b41b4812b114e2ee21b4c66907fa07ec3ed87cf02561704267836903c21d94081922b073a06240c881430a6e) (q (ReplayFast.packedGroup 6 0x2122180c30306010fde376851a876f038c24843ad8a4e243a1d2d2f1114d0b8620d82e081530ffc0544391860a1baa1b6c78118e10c8e1db83ad074a2bf2141c28326290a7e2cc85a10c010a6e85a90bb0db242e206fc12b0822052c14d855f01bd0a6e1da83fb04da1cfc4a441b583f6154c21c4185852e105c1f941378342083203bc07700d1021e33b84c880831854020921f010e11dc09b81a682ff13cc35f4085810a0a7a09bd1e524d9029e1918c9507223b4a043c041243e11dc04382710c2a14cc035836d014e04dc0bf84e50646497c56a417f826e029c050921f08ee021c13886150a6622840bf84b71da505fe08190b702fa40aa09bc0a7243e11dc30a853302fe06d409b81ed030a061c92f8e9c82ff029c90f84770c2a14cc0da81ed030a05fc0c3838124be0a6c1eec0fb1d0906d60da80a7810e09c430a853318e6029c0e6c1cd07b90d3e56a8409039b0fdc47e40a78082029c90f86150a6611dc0438271069e0734204c4af020603f420444af895e061424644af9d3a040473741cd8082029c30a8533010e09c490f8477069e048c0e681370206040473c817f0a1d0d3e56a829b039b07140e691f120b20d3a0dac0410c2a12bc2204085836a0212257c06b0082024c0108055014e487c23b808704e2185429984af099a06d425d8084896f015402080a7243e11dc04382710c2a14cc03583231cea024c0108441095e12ec25b829e8977047425d450f8082487c23b86150a66021c035836d0a1e39bc73881c5089e47e2287c4cd1d2213960e291ed12063432266c0930c2a4acc25bc6b103fa2062250c541170512369868be4868718c425b845c8327064c2464207840e0d0c8d58f1c87033a5c74e80fb1d050d1e1dc84a08683295c63942c586320b12192c0571c5d0b1e7c381791f210b1618d83031751086610c8a6a853f0214484817902fa3a6214dcb97030e05ec8174137826e061c625429994e60a640bc81831d590a667fd8fd302fa3a7214ac78910ea2af2125c4cd00d108660968c3e841f161c35f873483c73b7c12590a2836b05dc0bf817b1d3d06b61da8c048353163c8cb41379dfa05fc75640e38b4a229a058c60d2369020614a83fd0256069405881a90fb61f3c06583b50d8a04cc0f0813b1e56020479a870f0e221d440488501078216d2040c1a5026604ec14a812b019602c40f083b51e56109c6678f29009e0ff40d487db0f9e0204034881f0d8a1c2c3549367068e0d143b781ef064a02441e080e3249a194c14f86fd1e6e1d1428085c4824b0c3c39440bb834a02ec0a481da817704cc8dd8687034a10540ed812524561a546bb829507fa04ac05d85a11c7604dc3ed82990f9e02040348647121606d42e2815b00ea06b205dc2951aee06940ed80bb026646ec343922b0d9a01d434a8d7707fa0b1c1b7878a836b16840a481330d2a067c20a829523761a1c09b829b00a61acc0998687052a38ec3ed87cf0256086403441ad8bca067c1e0820f059602840d487db0f9e064429b8543036e17041c08962829305243498673052a06b403a91bb0b66078c5bf86cc835b0524349829502560d040d687db0f9e0b140c885430369052614a812b068206b43ed87cf02920b140c8810507e90d062c685a10b3e1392163c415020a3c64163834089cb44343f643418b860f043c9819f082a04ac78c86f926f20e6c3dd862f261e19c43288703036e1bd42a184b90322162c3e6858d0f8606b2162c1a50f3905268dd8075033e105414a83fd025604cc0d286870b66167c0a487db103e04dc14c81e3068e07bc16580c78076031a0f1c7110b6904de3c98f51058902ee0cf8415052a04ac09981a5052e078c272884f0d0e02ec0708793058a04dc1f981ef00ea0c941a085a10d99038614b868f0a7e03846a44137852e44e43c982c512fa37ec5c9803911c604dc74c40bb8d2a02ea272cb8109c9131617e8e52894b04ac0968b56893b1c343878bf8891720c4220445789c6283214ec68d08ae0a72233cee5206a05d47f743db8e660f6c42683130b8d115e1828766888f066c0958e3e886b20bc2ae86a9027620240119000881b3db408090dc8817284c3c089f087ef040c07e8f6487b743740818ef087670eec43d434381f203d473a42a9994a085607d81011e3901e603c806883f7122c2338068839f20c421f4161894602563b786c50122107404a8017001a05842f84095891e4a142d6819f114e02542e08924812b229c942808d26ce1dbc362809124d24a1420e85ad033e1da410a81fb039e162c8d084f50232047c18a8cef07e60e6c16f809483f715e40fd80b903664c220fdc6910af502fe38080be837314442b2850e80d301a461781fb037229bc15489fb18a604b45128bc516ee087462642a9837229bc0fd8c5d107a314a0fdc34303f60aa40ea92f10e161f6c42d81b914de48f455f42a9868607ec978870b0fb6216c3eb9123037229bc1548c53086a04b42cd84fd0aca12942be8c0e85530aa45f5429186160b620fdcc5318ba06e4537854b025a10140fd87db0f9e2b044fd84d324fa0a4460743a383fa177a154c343037229bc3ed881f0552303c1d18c0f037229bc2f6870b0e1e4bc462842a986860cdc26287db0f9e10d44fd8501052346ec592421b9726360a0c6c18d0aca461c3e641b9837201a461741b983ae) (ReplayFast.packedGroup 6 0x67c016876f026a44c40708212826b030c6f18159080a1dbc074831b018600b460283b106de1e8a085c2f70ef5041e08385da81d303a458e40e78216030c01681350daa0c740734135863204d20acc0c302b2378c10d40e1883a1dac070415982b20c3c18c8b6482b303a458b41078d320bca074c31315d6041c6f180c281cf039c25540e181c21e4a061c0c30632204c18682c525ae0c1c3c08af88187204c18682c501864b5c13740c390260c340e98499058a4b5c1818bab080a01d41dd84590063152c3a5402f944e0c6c533402d82b20f2c1d9803110260b14016802f1bce397414183af0e6608547df80fb21b900be01680311026056407480c307b60b1c0e992f5005e114c23043db8aa628b2074c02d00620c34409815901d2498c2a29091058e0b2c2a9844f13d201b4134402d80620b1440983b3079605642a3802d112e0a0c1d78733042a4372163c3b307960ebc399821508190a0e2dd85530a9d030e78c850f1c2100c6018907d174e0a5c141403183b2460c01882831a8e1af40758ddb07660f2c0ac81cd07b60c7c4024031858e00c40ec829723060ecc1e58159099603ac6ed81cd1dce030c9188ff11a9a060c0b6855321ad00c61d983cb006200b2163c13f20fa077a10ac86d06321a8a06cc1b3010900b601683b3039900b6016821501b20b1a0bfc5e7041a05fc48342c7936200b206cc02d02b208542418cbd0df203641624215993a042a06cc15911ba0a0c10e82128063056424280fb01b215140188fbc81b304040188f66805b0ecc0ac802d0a6e00c42a381cd246202140e2816d00b7484c4bf8902806303ec080805b042a498c0188f2b02f23cec0e28de680b7151497a805b24b20b1a016c0fb0202056401684851f7a15147b3402d820605642a381cd1dd248c474c848308ee469465e8eeb1dca3adc776802d04be03648b8842282b3022c0ac807707660f2c0e68ee7097601a4637883126c1056627c8283058a0a5c1d9808b01862e9c0ec40c382b2030c0e644f981160ecc27c83cb258a073227cc4f91f4e0c3227cc3b3011613e41e286951216151c2bc80771dce15447724579897a4a9c379455188c64a6c77544f9915a4b04316865f079612b21d3c3a716120e8457f44cb83be151c7dd80f31eca022c0ec81b31fe2422c81b817921ae12242a990d90e661d0c86e43dd87ba3ab2234c06f08d2229c26580a704ce1b6c1d0872089971544234c4cb01ee040c23480f709f1132e03b806f0a8e075407b81030995159606582970fed132e2a9816d1f26019403a84cb1529151e1e583b3014d13e60378adf02061d443a28fc71f92271408944699f8611a42398fc1254e3f1226fc7170e320c3c3fe44cf8206327a19ac335074912665138303148900ce01780331d4911862dd8723262e471222fc7050e5d116622f830706322bca162c9bb0589112e16d831d12e50c963938c2885070a0c18c831b061e2daa141c283062e0c74570428388b22c6a10dc21b063a0c64598421b98760c6c58b41f798e6069a03dc00720d213e403d8eb5000e41a40c3906303063f6c10d906b0eaa07da10dc07b1d6a001c834818720c605f4808821b126a41c210dc0070ea241a203dc07b000e121c34d41f78f6a41c20f5c07b090e3e720bbc1d3114d01ee003906900f641942308004811f18ac192407b800a001c834846d011e41aa028c5c90899012e0d9821a800f05dc83580050dc615e475a8547000a05dc83580071f3203e40288586800f151c2c3817720d615e40038df3048a09042b28cdb21a23ad42a380050096133c1418840800f151c2c3807b1e8e07ac82985791d6a15942a3800502ee41ac30e804b197a41b42fc84e5000e2204225906e80f707ac82985791d6a1594002854702ee41ac07f802508ee419430e804b03ee01ec83787a10897090417489bf23520b3c1c1844b219e41ca0f5c5791d6a00142a3817720d6187c024857b1e8e03fc012807b0f4a489c23b882d110e419426f84e503ee12642fd88b120de41b483890730cce07aa2bdc5470af6161e23b90648af715e40bb8eb5009241ac30f8547197a41b42fc84e523e622022bcc4850a8d159683181770eba41aa2a8c8a70791151e0bb906b0a8e3ad423880048a8f05dc835800508c6419491987ff20e21cf4839417782ee24cc75a417782ee0012141c82d00ea136a0bbc17720ca120c2324177a53240442a3805f2532404423e85510c0a0a0c8318177247e3f6a2a8d0710ffe1cec83945479d6a05d49328fda8a831e2461b453b970614ce2d5878918de1e0496b8c708a4f3c44880846521e1149677f84991cf508160028089040a3e6a28dd245118114462a185468a1f154c227901c89d33974261847f0ba913768d084dd0025100e2a9840289cf4a2426744b78dfa14920f5c63503d50c0625b84af15310b1627382c5135e0c044e542c5858a0c2c57744e796360b14508445f9746279c1818b1680f7117c03d44e588be192a26fc45f09d1136e22f84e68897117c22544cf88be4742266c45f09bd01a626780688993154403444bb89b601a2237c46f00d111ae235806888d311a4034446588ca01a2231c46300d11186230806888e711cc034447188e201a2236c46d00d112de3248068895f191403444a18cae128219ec3bd06790e8e1e183a2892316fc29d440993c2))))) (q (q (q (ReplayFast.packedGroup 6 0x73420541e7804608240f3808b0f7e09240e08553075e12240e881d31bce0f1414d88ff04dd079e0118209049207440e081d312be099c2a9847f091225d41e383af02da1aa4143820105360aa409e873303be0ccc320867103cd0aa601182490d52074c0e8816d03820ebc1e38975053604f439981df06660b5c0f3429b80460f1c4ba938b05821be4154902b05360fb2154c6a9089640ec86d90df0dc20fb2133c95f010609240e082b30425093e65e91a513ad092627b84a28413007c01141e983be079e399816d03ce40f485f818f063a0fb20f3c16d109a0c94032831d2055077e27184d7207907460e882970836008c2d3819d0831074620d81d10382084a0edc4f9041228020e8c6bd228907060eb8022837f181c32d41b3829a150c81741a7836601ec0d38d9683670b2413381e6834f09241308ec4830f3f747f081871d25065e47f8e691bd5062632a8350827f20c49744133891e16fc14e40919d7600348494023834e02440998189004614b40488133004604fc03d91470cdd06260488189061e17120c4c0230acd05de40a9379098502460bb91bb0121028e8ce8760804705dc04891bb0045016e15480a2804704fc0bb80910046076c1628133017a15fc2e2830300b616bc41388090d523edc72e8ee0812306cc2d78177027e1b140488133036607a40ed87a7064e0ffc02d824f0296065c3e58189025e1e1a0cbc14b0ec605dc16a857f082e065a0d9c17703a20e7a0bbc1df027e1b140118177012100ce019818481ef208456d40d989aa1b3a02dc1d700b601d418f8369114e06cc0e88bb301b21c8459685b523e204bc7f540d980b6074416281b703ae01d41b486f10b6e1b34453872101b203dc0df87e510b207042da41b381b20c7c1b681b302f90da618f805b03a246ec0b6836903660db21b4c05b03a246ec0b680d9063e05f61d3806f0d5a03f479e40d9863e075c02d8075058a06dc03781d1028605ec3c2883702fa0f0406c931d216d0c7e0eb805b0aad093e1da83ab0f8d07de14780a7039a2f04160929d23d9026603780fd02062aec79e405b80b6075c16288a710121aa42678fb701f2431a02dc1d70a1a02640eb805b0aba093c1b4409983ae04cc02d855d00de074496e8a570132122c40b4099a37633bc18f8883137e0a2432c881680b7075c03a85c52376075c0fb809900ee01bc0e883dd00b60db21eec07703ae04cc0e8897b1a3613c48be43a781fe040c7ae817d1e710db60378299020600720fbc06f03ee07b40d9818383060bae17580f701f23fa2175cf8902063e1204cc2eb03a20da403b85bf089e0c7c35e8c8b01310da60eb813e85d734f403b42c787ba3a9a162c1d7102e35dc25142a392be08a4010429f8c1a085a129c401107d092e978914d0d121bf44b14209849612aa102c1a3034200820f5c36d186d0786303914282c3069c0ea8405134e27942698a08829316dc990410788220baa082c1751e7d02ee0a584c92015015e02b84e68103154c9364023902e02043b781070d8e0a7c20288a7004604ec0a48d2b034e1f8445786a91012041421a8fed0ee618a405d86730df21bd432c865305ae137a0a4c1770101041e0e881608103069c0b081d10d8e041c04080bb0e5102060b081d10d8e35dc0a48080820f05840e886c70546041c6bb8080820f058409981d10276008c39586a910123fb41da810707820b1a0b0c1e103be05844a541778ede252a085c2a119324b7a082c8090aae0fd416240af9be602564de8252805b074401681d3074e02544a540a39eb242d407a8fae805b05dc08280a303a20f340e981a70a7601d401683691da614ec0e9876d03a2042c0f882a3034e0f34016820903d5028e0e883cd03a6069c29d807506d2252c0f485ad0146159c99a81f1015e081475b85451e9114ee0e985c4874f074c40b410583a60412191c323074d14b62b385c503e207a20b5c015172605aa292c5a3255513e625d806918dd132e3be8a108897112c4ee44ab98de01a450844a590f20f3224ccea108c63a6a22cc7891579108e38583a4881b200452d41f583ea162a1fec23122990c961928c8687b721b459d436f825a04bc50c434394fe04ac18ccbf7025a296a183c4a514850bde09d823b258e0cfc21c85e1060e0bdc17f835c85ef092c44c82f702ea11ac36b90fb21ce4dfc8214307867e2784963918d04760c1c03b8624860f149478742f7830611cc237918d1ff90ad6034840a81c70c1c2d1918d0afa0c1c2e782f701c615bc2b881d902ca188c29684bd05690c1e2be80e312950bde2d388a685e7452c1c38d1a858f1aa4011813b10123fd2162c6a9004604ec80042838cf2328c65b425ba63e035a10dc6fd2459085614b841b2262096a0acc0090dbe1b746e541358b76168c40790250d7a49b446e80eb0f5a20ec37b92490d1a23141a141258aa626c2085c53b0ee1041e36280910fb21b3405d812481d308b406040e781ce3b8c07d8f0681cf03dc07c90c881c30474844403180620c4c18c8aea80632c741878b6e805b03a418c830f005a2dba017c5751c2a0702016c0e90632039c06181d3005a378c017402d81d201d418d831901ce0564061819f005a03840838793226200c462285a50216176a018d2d717c20ec41fe8030820f030c6f180e101d20c6c18c80c3005a041c62240e18186) (ReplayFast.packedGroup 6 0x148428b816702be01e40a9819d031e0ae40e08165000a102c03481eb017204220b2c15303820ae4137415380f248942ac85210242059c0af82fb02a6059490f82ad03b215340a042ad8a42059c0af82fb02a6059490f800506d20594290921f097607642a6835d05ee1be40938067094e0ab428e43698c4a15340ec407980f20da217dd1910a92462c01f878d01720bea1b4c0771371001677f800510fe098c1c1841e82a70e7c0a98ff908ca3ff217dd2f705f5081e0f384be82a70e7c1cc84711fed04860a9812102de11ba090c12103a2489428b8369040e10640ea824f242644a220cc2b90ed207640cf80b50429081e91281d106d2054c10392130535081e0ea81c508160f2c1d9820686d3487c21d8439071a003490985e1255207541e58418855f129c9634153a43e0da42ad89e10952497c2ac9225055e054c28e42af87d60d8c1e482af13be01dc033446f853610ea084c109044e1dac248847488db1da413744678e863bfa230cd77221a032a226c4251505112e07e874f087b3bfc76d81011cf510d635e92dc883f3b9c77284631dd510660f5826f081601a44ff44038a123bca1bbc15106ed0b6e35482db1d450fd63548221005a3aa4777814d09b10f7624186f8856b0ad40f543c5891e049c0388227041a00ec21f85e50bc224b427a43a7890a0cfa1cfc4991d3900d601a84c9073e43bc23190fe873f02649198035073e118c3a79106873f026401a92330e9e43da04cc03501323bec23890ea806b43cc01a8f1308ca440a01ac39f006a4bda1cfc03520fe3f2c88180010dba433437c80fb14210e6623584631d390db61e6896f07950da609389e086a31e04641434b8ed2162a0dfc62d037d0cce2c28583245d0cbe418843c864737cc49589bd1d850c7e945809e861f2dac0558a668607182c8a841938b521c440c940fd86060c3c7bb80fd1e090c3e08181011cfd0c0e7b090c701fe3b82125c03f22e5008e125802285f7149401140818102008a028c051004504d609a802285cf100c01142e589d2008a16bc46100450b5628780228593146c011417f82fe008a092c125004504de09b80228567407401141b5836a008a155c5c900450aa68e28022841b083401142a59076008a0b1c16300450a8e4a18022828f051c011429b91be008a143c8f5004509d6483802284e7458c01142678be6008a127d2f1004509269c58022846b26cc01142338baa008a115d229004508a64d88022844f266c0114215a29e008a104d2d7004502ce059802283ef16e401141e98aa6008a0f3c5bb0045077e2de802283a7074c01141d583aa008a0ebc5d1004507462e78022831f169c01141518b4a008a093c5a3004504862e68022822f008c31c85a3054a19b402941138c6206fa05bc023091e168c08980b70242393c8818e5108de045c88541218046123c2d1847308e238cc87f8e35022f01c49b440b79e0e3c4c23680b68227008c24785a30022044c7838f13198e3324236820d10d23c32089c023091e168c0898e4f22063944106846f10d2442a089c023091e168c23984711c6643fc71a8869041902de011848f0b46331c66493371e190266231846b1e0d020e01181d7077a1892033c7690d521d2465d401f8046169c0ce82970382007c041811300ce376c04c938b19de48d405b891b022e106c3428235065e0bec35083f30b0604841108cab1bda049c44484651bd1049e109853f0fa9045e95485e10881027e93680228133008c04181c103a60a5c96c82c3007a2ed2033c8e9003e019c0e0808304660f1402e8cef1a9a0c8c0358467001a0264231846521263baa04cc023003e017467780670382020c11983c503a64e2c04f84a30131044e0118083003e07040e985a702264e2c6779235083e045c1198067078a027c2a9843a822f008c08b8c092552178431981b4822f05c40358c088227044c14b85308227020c00f81c1033a004400b84f1022e045408980230b7218f431f853482270a5c954841b0d0a085435084750d1e1e4a041c01f052e0674113815123f61dac38283f305ce0b9404189d50985020e011801f0452089c0e9811302a247ec0c7915d09de257c226808300820bc2041c01f044e020c0a891fb024e226a0c7c023052e4e2c48d839917fe14a417382e509850546011808325ae007c114895f02a21aa4199891b027a4e2a089c0230106007c11381c103a6044c0c7895304ea09c4139816d075e25d40fb81de831f007c04181130452246c01192d71482054611582e313ae09d449082aa8227089c399409fa5b20212041c023003e08ac114822712be070414b81d3033a25d41e3818f010616042c183f305ca027c278811d09e61ce40a840838046074c0e0801f044e08ac114895f0b4e020c08987770425020e01183c712ea020c0b6915d0b724e2c67781d10a56010423d834b051d0746011855313c1020e01185a7033a05442dc852f0aa6020c23a81bf0b160a3c24791a4831f007c14b83df07d6063c5b88d110545063e011938b19de093a0a8c1e9075d007e011801f0046079c12481d10382074c4ba83c7041233bc04c86a9081601dc7738eef00d214cc4b9409980460f1c4ba8553075e05b4133809902a205340c78781156d026675480992055099e354816d13ba135c81d4209804607440e083c712ea079c12481d325b2)) (q (ReplayFast.packedGroup 6 0x3dba04ac245079a065a049c487011501ae4bb80f51e4603e47404027824e08a4013819f034606740d081450ce64a5c01d802110ee09cc014c05903b1009e1228229008200a413a806b01264b44058921f10fe096417d84631d7e26f40134093845209140358559005209cc020848f03ce049c94b803b0a8a016495d921f0ab6001482e887f079a0c6410689830a2a0dfc1b692d9257d01ae01482730452049c035929700b2120c235406b845200a4049824500d6273c46a88b7043a1a54213821280d701041148245005209d496884850506083421881e724d6049c0408273091e125c4f98df304b21ba42668853235201ac35c85f5072213cc191819907e20252035c0411be601ac4f9409384ea09cc122804101264b440588dea812701040938245252e15142418dea805308a412288770082123c0938029252a11dc14182f6805308a4020824506560a0c1068477005101ae3748b1f142101060f38127048a024c035802b03ae0914049806b252a18fc03d8041102a123c0938477018e01c4174410f80b2084a063c237021e001c13588ea80f701cc11440418082024a030c061273201ec13082631db501860308eb700f609ac83d409384e6090413a406180c23bac12f8ed280c30974811404d8e1e01341e0830906362772026c1c104461c4402681d51595013606f804c80b3024c0e080c70962123c0ea81c103ce0a9401d815703f207540e082a50076055c8f6806300c2016425e879302d200ec1149275024e079c37c803b23ee056444f8081087d05660ea83e307d2161429a839b02b2059c1928d6d193600946b4416983820a9401d815702d605a492180150df105ae01d92bb0df247dc21f4169841a07540e082a50076055c3cf8127010213d20abc7ad0f26179c0c2811f041900560f38015090608aa00ac1d50382079c0658015172638a42068155028e467c4be911b0c060cec1fb8eab0d3e061451591191e020b4c0b841399f020b2a098d2dd1301041611982e51f421e7c96e819902720212066c1e900a1012e02583c718dd02a688b86e90dca3bfa025c1eb05fe033402586f70df202a41228a0100ea041463981d50bb22b240b483bb163e319c0538639029a178c16341058dee091412091a5163d02a663881eb00961be437b80cd05fe2cac05491a5051e0f0c1e08bf3137e304c0ea8ac91402037c0ab8169089902a63398289051a07bc1ce83c307822fcc60981c10e1e0c9c20180a8809707ac0ea8a0105fe196406681eb009603442068131020a06dc564814d0fea1f9c3e78511165500761a7801d084e0114030889306f215f41c386a10d52172a082c1e901020aac1a78573003a0bcc0e48896803b007414c8101020904c60f5804b03820bfc09881e9027615f44bd8398826307ac025840d0382034417f8659026206dc0f581c1019a495c564854323f205340be8eae826306dc09181eb0a6e04ec564857d0fea09fc098404b85fe196406681eb009605ac11dcc73038224ba0b5c1eb019a31cc17f8169038205ac19781b704762b242be814d058e01d423483db2065012e0f582ff019a05a463987330afa0704025823b065f0bac1c0416998e607040f4892f002a2e4c0f68183070205e411d82c70afa05a2066c2ff019a0cbc244848105650cbe0f581c10df219cc6388a7918ca100c202883d227e0d32066c2ff03d60cbc93180cd09120e0a066c1eb065e03349314383890207541c1432f85fe0a7c0f940cd8dee075421a4091911245bc1978091019910360e080cb101e38a21e3c77d18e1060e0c181ec86cf0d9c36886e321950d9e86186cb21890ba6444827305d209d2132c31b09aa02b484b8bc48447103438785948423167c22341818ce6085206ec1e900ed012608c91ca808b07540b6403989de1562014c4f10ab1009e90f8df2804b11c40128027203e099402480dd1f2a03e4022933b09b5009e03780390e9e4142012c643004a00a40138f45203e3f5c30a91a510320d542394049910a20b4238804909b5037613285fd01ba139481f8619097a413a024c103206500e6758861303020d5c3548049007204441088001041240cc36c81031421012675884711e8a009407f8049038204ec3128fd680930f1c1e68367048a09c481480490c3e088a0c0d03d03023f5c1ad8f4b02763d140e080ff068d11ce81e875d209511be1f5846488d71be410a821288cb33041b14223a10e088a21dc1d109690afe03f82be883f02d422044199e621d3c79a431186223e22201c5a10b3a29e2082c4fb02090c4674180ff1e2d04162b481051cf1096612c831087db4a6c1e8c52707a211ac2318f0487a33be423890e8876335dc41542d7a3be0b5a1cfc78115b90e661558d1a870710d418f436989c21cda07ac97701ea03fc747434398e6102a19ac33504290c6618c846508e2383a18cccbb08c632ba188c8bd1d710bee232825885ef21a4106417582ea100a156c4ed025a06ac2cd831082df123c0f383d104e9059e1f68c1f02962b420b2c16f02da074c067415f8b1215dc94d93252319054e09d8da32395048618c8337025e0d0a084c2970586015489c8673082e328488d40838a86020c4ee900081731ee44ef83b1137101e637c86f7123220c431c8305016a1a9a034c41f00d2434c23890d480d311ac23290d8800b487c91281210ab2) (q (ReplayFast.packedGroup 6 0x28c1a480468423042c0ff86f70cbe1a3c37a41ff8d7208440ff86f6836b07ec0da855884231ae42f08aa525ba11020ffc63109864b74849410b8136042c0b7c6b90bd61bdc37a864d0fe612440b7410b813607bc08581ff004e096c46a82110d6a20c44dc802703ce123c09381c1060a014c10691a10e0e01241b18309028203f402c832e842308a40e081e722b6492437b847d059107fe04d81ff0422086637b81030de9084604d81ff0d6a20c421c86a707b907fe04f81ff03ee1be4418843908f2110421a88b483ff08cc37b831f25ba4232085c10b004e026c137410b8136042c37b86f903ef18348f7410b83ce01cc88f410383ce1ea43018053262649aa04dc1ef1aee042c04d820702a2082419a93351aee070410a824f08520104230813b054e1bf420a836902823cdc11e8e6f1e523cb47938f2b02060daa04dc10b03ce35dc10485eb0bc21ae410381c10dee093c21486310e3e0f7c268809a8217079c6bb820903ee07c42f585e10bd2042c0ff8207894607620ffc151229a19cc3b4824f084e00248d1871e83e308240a881e7066a0f3410a824f084e19cc34081f083ef08240a881e70d6a1ae41db83cd042a093c213867303e30a9c00484dc83df022c242847b1cba0aca0f1c1e91c41077627a834a8343068450841cf807617fa03ec3e50851008603f807d004107262db814d0a8604b42cd8539079e05249d9874104ad070e3b584f3041906e60dc825104ba417a0dccec1048e3b420d8c2bb134103d61fc80f4835f14a497141a783fe29aa062d1a5053e0b2a01cc275041a06fc01c85f4806f00dc9ce80c4834732046238dc71515061e67f87f4813b027423d8213013a1f7c0f381510e460e3204ec50b00ee13240c38efd0426054423a8559085e068c77f874305723c1c0ec8515013a08520d1c1bf1e063b5c36981a1971e0c4c62341878a1601dc3cb821308ea076c10e848f041a061c0cbc5590451061e0a8847503ee075c9a580710a2a3e7c0df80990e860ae48ff843c81c73c1c75683711d95027630681df033e162c05a849280af015c3be8b11180a11145ce405797aa061c589403580ae1d7c3a9839d01c60eec1d583b5006a02740e0819717ae46ec583419783aa15f455c8c1b13ca2984615911b0852166441e812d1742101c3eb87db01a6448c42d93190385061e2228b9e81c7038c0c383ab1851061e071877d006a06161dd83ab076a2c5461589e517ae075410a82c5088a2ae43398a6118362e84096859b061606145b1821d05b2304a0c2c293015606c2071c0e30069015e02b87530e8e0eec1d583b5030e07040ea8197030a15f452e4185a3762a6c2db814d030a2cd20cbc57d17f9061e6108bd7162a11140ea8ba115720ce460d415d988a299c7328c3a8293215c32e40e3873a1aba04ec2e70b2500d61da83ab07720eec3af87530eba0e746058be3163a015c0a4809d006a057407181e9032e4422071c1f701c6075c28f8197030e0f420cbc3030df1061e16881ce82bb07dc32c8d2f01c6075c28f852302ba0a0413d893682bb4c0c1f64035873a1d743a383b90756302c1da8be307762c7402b875f02920ca401a8659081d04ce8c692bb02664a5a01ad10b1c9e39440e881e9006a12d437b4149842602760a883290102219a02bc3b90756302c1da8be306520eec58e8753073a310402b809d0fde2eb443587eb10ca216461f865d14d6074c8e98abc813b015c43587eb10ca21641dc83ab18160ed45f183bb163a1d7c3a98747073a05242f585ef076e02720a4c149157a31040ae8213042a0e943058c3f0cba29ac0ce84ed02860ca48cd91d321c203445d6840703ce141c35f86a122b608c20aec149157a31041948c3f09da057419a919b23a603441b98bac82bb30fc624815d1355052662081d314d6197461f409d842631240c3840a80af0ee462083ab18160ed45f183bb163a1d7c3a987470eba0e7402b8213188e1da40a88215074a1c5461f8149033e077c4528197245e02740d7815b045e0f4a0a4c459052a05220cbc41d0bee131a02bcc4118160ca458e839d032e1fbc5d6805702f6053455e81d3083a131c5358f191c6e034410f822f13e217bc37e83b722f631242628b6e80af310458e81b9011e196482590490dfa49a410f861700ae409a0cbcc41028630fc990855f0b6e2af40e98a6b043227c432e818710c231243f08d7704124d8c5e28b82830f31040a18187187e4c842db8abd03a63994535418790ca21ac3e187eb030e29ac0e98abd0ba61fd42c780d118c1061e6958a8f02460dd45b741858ada19720bec45915b505de3c492f282e331bc1088c04827f1eec1c8408f811e04fc047844303ce05ae3ef8722811f110c047816b024e079c924848f0dda4aec259416ba31a023a0abc24f036d023e221855903f501860479082808305ac0d3804100c218cc12282410d7a36ac11f88d7001a1abc0ec84a302ae0884053840a82af01840ab844082d7069c02080610c6609140bb86f50c060774182816b262605c404f8233031e03b416f85630052203c2d8813b069e18940c389c903e2277a0b5c1770986081c6bd816b2236158a0b5c603017a128c51c416993ba3a8a0b3c3b3079601a20acca11141a115c26b86d1209d001e0f1800682af0ca498841459aee06da07ac4051889031e7bf8f410a12) (ReplayFast.packedGroup 6 0x6fa012c0250452003428a81e905364aec92d80990e760fb2012c4f109de00940f48127091e09d40f384c1039e12cc982829b09221afc96e81d50139009613a848f03ce130409381fb0c5a181c0e7802480330064114402580a649ac2594019996632c41068019075a3c1c247812703ce14741998f05004a4a6439e8efe804b047424781e70332130200cc48f03ce3ab400c80311e0e011c2608ef30a120ebc21281d500520092023c01900623c1c114855908fa119a018ccb31962083400c80310c761c0c39740318e06441413a4019996632c410680190a2a08a200cccb31962123c093801900e208a200ccf07196632c410684ef03ce123c09389831d5a009c7cf84c11de60fc442392ad00323b2c03181cf260a045a012c229196632c4106848f004e049c98280250a0601c428a84ef1f3e3bcc08b8ecb01c60182012cead0452009474e8127260a123c6598cb1041a079c2ac84770866130413a8ef302fe00c43cf81c303aa44141d781751e0d00c6658933909ea3c1c8d0850902ad00960939305091e32cc658820d00920464112898f038207a477983af2672142478340038002000c569814b1841000e032800182da1ccc8199045000628340008eb10062150c823848320961b9c01240318992156482340018e6605b481980030002079c018915b04e618dc02f845d08fe08aa018c73302da40cc0018001024e283402c9305236a150c823400182da1ccc81990450002412c3738a110dee1af4418802d800a085c24591a5001a2f9a001d045020203ec01840018e6605b4822800100d2076c016804700fe000c81981c102020b5c7a240698cb2023c048903e805b28440b687330dd240ca000c73302da4114002802d1422056436e92d1000100b604980050e6605b40168047064a0f6c26a80270b21011e75880f901fe00c67ca80591e8900b639990451d5a01d41ed401f83ce005623b872280270cac35d4007831e067409f4005800a001c0138d7704de070409a4007800a1af400380130cf64552009c005000e203c6f180e501d6004c0ec8005052e203c10486bd031e02f400f83cb095a1e347128d570dea28ec0364013a49a0012003c0050d7a1bdc00a80050d7a001c261847d0c62197c1bb8218800f005400280ed000e081c07580e5005a004c205402d800e1e5c00280ed03b2081c07580e50d7a0f2c1e6841b06521e3400e81b106c648ec37a401383b2004c11083b306521e3400e82390e99004e018920b213209ba003c005005a446c127820b002a483435e86f50d021dbc30180ed081a1eb420b81d1008e014c19a801320b2001435e8015038204ec0038421059a1b142eb878f10aa2242003c0690372001a034c14106d23cca023c0050d7a1bd432692c6805b001435e86f5002a05bc081401d831e065200ac01503ce0a8c00286bd0456075c18f82330ae615dc0c7924d01da158c014880f082e1bd43d4923b0c061adc32f8ce11f4212042be81b70276007404180b8802b079c1518005002a447c407816e802b001435e80ed04650016023801503be0014151826f081601d406182ab005a3b6489584c90a860f2c17983ae805b00540ef80050456222c00a81df000a08ac14f86f8800b001424280690dee1ae403d8069008e01cc37b86f9061a00b40138deb1be607c430791ee80f701a437b88d7002901ce034800503d20054023819f0412102c13780c300ea1be4042807300f63b6c895841d06521d0c3fc8ee3070a2c7a042c485000901ee01a83cd0d52395a039c03507961ccc77587431de101a62418004805b00d40238015005a09bc4dc8209066a0f340e68d77019500160238005231a009c1d8928504dd001690f8559011600d4023800500f6059c03483cd00e60e14396833504de009c15a887e80e70054045804702ce188c01a806903be14d4039858104823e7a03dc005002a077c90f8559008e067c40a851f0a2601cc334826f08da05441c680b50df101ce1e5841d06d901b690e86a8808f075400ac1e702160054093848f0d2a4a5c0fc86f90d7201ea020c483045100560858041002a011c2418558808f07a420440158082042c00a815503fe07bc37c82e30d1e1dac0238559087606d2023c10b008e1be434781ff05c6010400a81c1013607bc0f481b7197a11040068435176608fc6398155134e26e40a680af057a213c50981611331010600a809b03de079c0eb804103f61be440a84bd258e32f48b991a504960b546398bb3036e150c38e89b88083011c155810b002a07040ff809b03de01b420486530ce2025425e844f036e0104354813b04aa0f9c9d387090792020c0d7818303da0b1c0bc832e8083026c0f7810b03fe011c00a8409012a113c0db86530ce20aac2be832d047a01cc399816d0e12039c02085190109039e1ab854325d5025609882b280e712f4227873307b626e4073823b03063a3a023c04724e207fc039404783b2026c0f7804704de1be46f5809508162c7c2ec83550491011e0ec92710a6e07fc04d81ef047a348c11f800d234a4e4414381e9036e09bc023839d094a048c0d48acd134e2b24276859700ea126a023c40b00ea4ae41fa401583ce005488f80470ded028e1cf8abc808f120c10840158422042c37b815509061bd408586f70382079c0eb831f046600542b9845325ba467c08282c3084e)))) (q (q (ReplayFast.packedGroup 6 0xd0a00ec1e70056010437b80911232005c049802d00d2001400d8065001601e400383bf0d72016c339800903a20c5444e82a7003a0df426e40078056010400286b9000e00840078097055211fc14793270ad632a2010c02b0082001401091eb0191001e339800903a200ac0208005000e00848d2828e800f079c24a9349017a001c1f0407980d2074c049801725ba122a035c005077e04f41244069802e01a41d3800a80d3006c00280b903ce005c016801b012600ac04886730012010437b8919001607440328005097a12e48d2883123964dcc14782cf0d4e0cd41e08925075e01a401580410c4a1882034c02b0082032c07e81930e9e031a016c1e70036005c01580910ce6002402086f7001607440328005041246ec0db802d03b23e0c20e84b9017a016c4db858b09ea4ce437f839507360efc13b804b0816069c07e80ad013a0d444b9405b805632f4048402d803600ac0488041000a00b448d82c101d100b60028189003600ac02089190dee0244032824900b600b400e84b70c6a117c0fe835e80b7092409181d300ca08240db8005003646ec049800b0a6e08b402d839d00d1016e12481d3000a006c8dd82090126002c03c8a5700d6016c2054079805601040028173049a07f4178406b805612141a08346805b00ac0208005072e0efc00e82490222030448d401d8056010400282bf0279006e04980170056010437b800500360624016401b802e00ac04880410dee07dc04980170056010437b80910d1600b200bc017005611dc0054017812600ac0488691011e19cc00480411232002c0328005090a32f4051801b002e0a8403c8289051a220c42f83c3003a01aa03cc1e700560244348800505ba023c33980090082246437b807909e64722051c1e70056024465e800b090a0314020800508661a44032814505ba023c33980090dee246429b80d505120a3c03c91c909d61bfc391837f137e0f0420580a301fa053406140d583ce32f4015800508661a44441872306fe035413889bf1406102c01a81cc81ab00ac0208005051a0d541e192cc8127024c01540c58056024400282dd0ce6002402089190dee002c0e881e70c6a123c1c840c38b1e1cec30d406b83b2107439981cb081601ac05fc3af0aaa1e0442640bd83ce0fac47c40698352028a005c1e70056019405e873300d2075c02080910dee02d4005860b04f102f60f381d7031e00ac020800501221bdc05a84bd01733e0c8dd81d8816b00ac02089e922e501a60f3806903ae063c151802b0456010400280910dee1ea48dd911f1f0612f447980c503f501a60f3802b045601042f286f70d7a00b2032c02b089e0332031c48d1db100e61a88c3e8057079c0158065231a4a6c95d8127001a018c01c845d091e4a5c12d829c8073079c015918d2536018c0328069060a08ac12d8038805700ac059c1e7067e11ec0b5402b8dee079c05986f905fe00ac11540b3855e1be2015c1e70ab2074490f800525ee4b1c006802b276a0a72057c15107f902a60bf827280c3106c030409d8a7a0ab204dc0050c11026600287d0812b0014180409380824932048c1f30009023e06a8004810b07a468d408383d2452a03dc005168901ce10e814680db001433040698caa0012032c64f0009018e34a85dd0009018637e80be809b05cc002402f866e04ec354802f0242013453b822300c22a22026c3d90099018626a8ffe809b0cdc01781210d5204ec6318c7f14fe0ed42cf8061166601341fd8ff507823062026c3370242318c09d9149066e0c2c026911b1779018603a8264805f0cdc354813b005e01842d0812b00c61c3c02580ad0cea3cd403283fb2376305a032cb311bf63552031c3ff0e1e0d4a030c02f0efa29f2017c06300c204bc01788d1115246ec3e787d10a961402017c04b0e2604bc19b86a90276018c030867523761f442a58075005e400416d81b703d2022a031c0610e2604bc1ff83370d5204ec0a4804b036e02b479a91bb1bf61f1403b81e9117d01860ea80610b321c4c09783ff0f220e84193804b0f660d1433a8823143e1f4c0a5854b0a0901863be8c2880bf0c1c312831706b9010e54580d91499010632c8004804b00946328025008200d429b854103aa2e0c53c8ac9080207243a580dd18cd009602086730196353c26a8043004a290c18b8f5a808f0fbc20c404380821e24352804300ea30fc0598a81170a2cd43cc8445177d010e5408b85062e094a020c0cb18de353c020807703b6261473b404198de1a945458d4f1902167c0f48537025a06ac3ed885b006213b464340319a5213f42118c04804b06ac3ee8851093d00660188019092e00940158009195a32e402186dd0485009613a848f03ce1304093802500821ad49358227229a043a012c2750d721b042f58025091e079c2608127008e074c0e0879f03ba084a023c48f03ce1304018802504ea1b0444986390c6a1ae42f581970866049c02381d90426142c1bf81cb0ed2087413e8137023e0e6c77180a90649011e0ea879f09ea472c2c5806707d601542324041804a065c0188431086609d424781e70982049c3fd8305234208340bf87070d8600146bb80410962112c20581c100920d84312816880831be4018c0250082065a012c019004a04940188009195a19cc231815f197100c60928275024e083418c862d0266) (q (ReplayFast.packedGroup 6 0x13c00b80bd00b60cdc056807701ca26d43ee87db0f821f3c04880cf0176006c2be8056809f01dc0d284af0efa1284027821500c631c2027c4c9019603ec0128f7a805706940ec401f834a004400f804f00b5007608e801d00562dba02dc151042a009404f404f8376007c017c2e7049e0854219825b091e0544017401f803e04940db81c901261df4641401f809602b40d280cb00fe03944da87e1115e007c04e89910e1a024a00fc0b51ee9004600f8011015201240258011034a06ec056805b009e01940db81e9089e027415980b51c523dc42a58c8280cb16dc0e4806501a62ef2027c05b0b3e00440d281bb082e013c0db814d0a860bbc603810922360ef41e180590ac9013e0278417052e113c03d81e305da345c1c483f280f70a5c4be805901aa2944047405b80220694062877d0fae1f6c89187cf00b601ec0db807d029e0014023407d834a06ec051807d020e0424068898703c501ee0a68af1020201ec05280a280b7448c04b81b70392474c02d4097a24607a422782b301a2025c20981bd02860332054c01f015102f607f811a815300440d2916f009a2d64089404d80ee040c2158f050e761d3c78380ed1dfd004621681510152027c0f480bf042a01cc33980bd1786319c008804c817b072406187e90f822efc05e8c65012602b406340c3a3a62efa05fcc3f03920eba054c1a5037649da024c1a51ac1007e05481a503760764013821d009246ec00f83c30efa01f602380df01450126447807a803f08a40ec821d00fa10a445d820d07be012405f849d0d52030c100801f236a03f200fc029022209cc00f83c4818707649d3911b07520b0c01480e8817f07f417a40a9834a06ec0ec8027043a2d1c8dd8c2b01be301c0fe844507860ea436493a701d2495c8f6913680e305442478433005f02fc0174067800e003e086810504e9001e0f480b125ee12c401f800f001a019c003807080cf487c237807700cd01c6058848f024e07a403880770031001e0cf80c3000e03ba01dc48f252e09cc9a5803b10ee0812028c44f00a20b540e2927080c70394200802b01d500be2188769041a03e434b845109ea02a43cf400b80c6002a002c005005e002a02fc00500bd010e00580050085047e3f1800a804b0014012800a80630014018411d800a068202bc00500ad046e00281708233079c20f4117800a068a08ac00502b903d600280f48227001409c410f800a05f2086c0050225042e002830f0015041600281be81fb03f4005402383ce008a07bc00501ed040e00281da815f001405741018a22002a07fc005035903ee00287ae81f3001410740f3865e002a078c4bb001501de03b800a81db00140f040eb907e002a043c005010d03a6002816281cf1b3c00540e5800a210a053c0a70015038e0e6800a81bb001410940d983da002a06ac1e724d5013e027800a81a7199400540cf939a002a064cd730015031e190800a818b382400540c38fe2002a060c0050f6102fe0f391a0815702ac00540bd81a6002a05cc0f3001502b6056800a816b135400540a3800a30a2050c005188d02760028c8e812f00145e64093800a3202048c10d0015023e002869e80ff0014352407580ea002a03cc0f9001501ae07f800a80d3001461d4065800a31fa02dc005177501360028c86808f00146024045800a2daa020c005171d00f60028a8a805b001450f402b862e002a010c31b0015007618e800a80370bf40054017800a31ba00ac00518890046148800b9412004400a8a01038226642cf801713be066c3ed885b0016284c2b0824e802f00542be8005002a002c50981d5134e093c3858011140228444f281850822052c0e089990b3e28242a5812d031a33ea00ac9f1000a228a008c0050a1607044cc800b1426087412789c90e162034504400b800a132a003c1e7091e049c4c185e70f5a083403884ef04ea10dc35f40058126079c003802b000a063c04081d71126002c002802b03a6063c04080071766122a005c1e7002a00aa002c00b0022005c00280a1036e001c0ec81c5028600ac20581a7015a00e40f5812d011e006c5b683d500de03c418840058016005c0db8007002207640e28143000a497c20581a70a8600e409681ab0fb61f3c175818a8037152400340058016005c0db8007002200ac02080050036059408a80cf03ca04ec01e83bf051601341c78b890041006e0058017036e004400d870b003a00860d38b6d029200e200ec00b00364a3400b92690d52001c00881d9038a00141ba840b017e3c8c7bc80fb1ec5006e0058011000a006c1c9802b0082069c00e812d08310076015804106a2011a00dc00b0022001c0a18035034e2db437d8038802f001c00881d9038a0b5401540118056024400881e90102113c05a4011800e0044002400b800e00ac00282e7001600468dd8044801708246bb84a10022002c0ec8797019600d40f38007038e00ac173876902a201047b487431eda1ccc1d6838b03ea056a008c02b000e0b9c00588931aee0824065802b000a01fc006800f000e0104639828f1cc2080c31283471e55002e0158091000e07640e3802b05ce1e5c10487690d023b34007800d0542046c1f94007802e001c008848a800f005c015804112321bdc048800b00ca001400d802d00d201e4003805b003a01fc035401d803a016c03c80690382) (ReplayFast.packedGroup 5 0x2b4a005c1d5000f000408781d30016001c535400b8002043c00381d30f1200f2003c00d00160ebc06e80070f1230fc224814908462f8a006c00b075e03741fc8401042a093c5b7870b0d3a30fc00f84ff023d002e00381a50016005c07884af001e2d6400681771ee5003e003801700ee12bc078800b231a3bfa006c01700560434082826880170374173800b001e001c25780f1003a430a005c21d01b9001e008800d001606940348015025a1c3401a8115000e0ebc00bc1e900a1004600587810139003600580f50f9a1f0c6ce80388017028400581510772004402380930b3621146e3854b08921c4422381430fb60ebc03b87cf10b607a400680228023002c10e83a5042a005c38587150b3e032434487db0f9e216c049800d877221142a5812d09fa19740a1800709d60ebc0f484552701002e0a881a5006a002c034810b008a166c2a5812d035610043a587db00ee216c01884ed01020eba005c035034a0fe40498117003a010449387dd01560f5c4058181056d001e2648010800b1d3c7844001800e06ec00d800d034e002c0db814d000a009c02b91bb02520002002c00d0036001c0d38035000a00bc014805707860064012806f00b2038a014c01b000e00340d3800b000a00bc0db814d02021f2c8918af10afa2982012c01b000e00340d38005005e00d41e1801900de029a00cc01b000e00340d3800b000a00bc222804b036e16dc021400b8016006c0dd81e90032049c0078067252e00a42ad8273007621dc23d851f009d0066005801b000e00340d38005005e07a400c83c30116013200cc1e906c9003600d81bb03b205440058215049e0034040806708550036024800b042a14dc00d8035000e11342db801900ee03c40c380e701a22934039800d004900662db800b042a006c00381bb00322a040128a790cd601cc0218a6100ea46ec51940498036001c01e400b8036001c005854b1501002e00d8d610092027c0a88229000a00bc1558035000e06ec02d800b00c60f0c1de8dfb1bce02140db814d030e06cc05c8f3e80c708a404f8151009600d486b80b50079016e01a807500ae0f0c86b807900d63ef40148f6680af0264518400b801600a406c404980ee132411481030036358401a809f21ae3bf40a8808b000a0f0c017cc070efa011a00dc1c101ba006c15c401f8a82005a00dc1c1037603740c78081033a4d7412780710945006610e802e802301dc0c840078022007c003400d84e608d4967800d26fa0a6a003c01b034a08a42ac822900ee012400c810d08b6147c003822701ae0f142ad804f90de02da024c127056202c494b401b809201dc2648103034a))) (q (ReplayFast.packedGroup 4 0x1d454887110892189c1368a9509d6050c0f4924f04364002009c00500123a5c22380470dd23a72008c001000e00140e08009005a285403a80211d2d003e0008acd0016001400480071d323fc403580791e5601647c3400b8002001c0e0836e800b001409d81c1000d001600381c10016001400383bd001b07540014005800e0754005800524ae47e488d833d00050016007835b000e0754005925723f2004c01b8005001a02bc00192690c210016007835b0016001400882288027001c222800910ba46ec14240118012120c147400f800e07540058005049e0e8c92b803723f200340939297007e054c3d58431268e015408c400d8002002417c808700fe3d0c73e817b1ed500162ac80048017002c006930a80170004005400580ee13240048007006a3ba41e1835900da0014785400d8a9200fc9a3808480130004004800b849e002c07b40098012003437e92bc801b02cc173800700121ccc20a800f043500260058007001a000c20a800922a6004a004c001000e002c0068003082a280c04686a926ce1da41628215027619cc305805306620e541cd83c12326209402e80c1047e0024019806105c2022404d836700be0dea006c00d0166099c00580b301c2020a006c007082a0034354800f877a10a2006c2e70165000e001800101b6) (q (ReplayFast.packedGroup 2 0x5e000800703aa027c0a880f6802b000400381d5002a2b32006c00f001a001a005c3c30015005600a8001000e075400281c1001203cc0968a20802b016400340138002001c0ea800900ee01b404a8efe802300d4071400f800e0754003857d000200d4566854b000a001c005800f078200442cd801300ee) (ReplayFast.packedGroup 1 0x2400080150021000600a8017000200340f4810300ce089a000c001000e07545668017001e00140f48002800b001c0ea8005001201dc009800b1d39)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37525 : (runProg 6 (evenMask 217) (s37525,get4 s37525 0) p37525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h63 h64 h72 h76 h80 h88 h94 h98 h103 h104 h106 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37525 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3510,Z7275,(R u1 Z3 1)⟩,⟨Z922,(R (R (R Z4875 u63 63) u72 72) u127 127),Z922,Z922⟩,⟨(R u29 Z1508 29),Z5645,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2531 49),Z6526,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3793,Z7533,(R (R Z188 u72 72) u76 76)⟩,⟨Z1031,(R (R (R Z5177 u63 63) u106 106) u127 127),Z1031,Z1031⟩,⟨Z1854,(R (R (R Z5849 u63 63) u106 106) u127 127),Z1854,Z1854⟩,⟨Z2762,Z6729,Z2762,Z2762⟩⟩,⟨⟨Z369,Z4294,(R Z7805 u104 104),Z369⟩,⟨Z1206,(R Z5345 u106 106),Z1206,Z1206⟩,⟨(R Z2162 u34 34),Z6092,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u113 Z2928 113),(R Z6858 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4714,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1393,Z5479,Z1393,Z1393⟩,⟨(R u109 Z2322 109),(R Z6356 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z7029,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3568,(R Z7320 u88 88),(R (R u65 Z34 65) u97 97)⟩,⟨Z959,(R (R Z5072 u63 63) u127 127),Z959,Z959⟩,⟨Z1606,(R (R Z5697 u63 63) u127 127),Z1606,Z1606⟩,⟨(R u49 Z2586 49),(R Z6602 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z247,Z3866,(R Z7572 u88 88),Z247⟩,⟨Z1091,Z5220,Z1091,Z1091⟩,⟨Z1948,Z5978,Z1948,Z1948⟩,⟨Z2782,Z6758,Z2782,Z2782⟩⟩,⟨⟨Z455,Z4406,Z455,Z455⟩,⟨Z1226,Z5376,Z1226,Z1226⟩,⟨Z2224,Z6142,Z2224,Z2224⟩,⟨(R Z2997 u106 106),Z6894,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4774 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1416 12),(R (R Z5531 u63 63) u127 127),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2339 45),(R Z6404 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3351,Z7088,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3645,(R Z7370 u104 104),(R u98 (R u65 Z71 65) 98)⟩,⟨Z986,Z5098,Z986,Z986⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R Z5742 u63 63) u127 127),(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨Z2626,Z6644,Z2626,Z2626⟩⟩,⟨⟨Z292,(R Z4007 u72 72),(R (R Z7660 u88 88) u104 104),Z292⟩,⟨Z1140,(R (R Z5276 u63 63) u127 127),Z1140,Z1140⟩,⟨(R (R u103 Z2025 103) u104 104),Z6016,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2832 103),Z6802,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4526 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1328,(R (R Z5411 u63 63) u127 127),Z1328,Z1328⟩,⟨(R u12 Z2251 12),Z6200,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u60 Z3056 60),Z6926,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4802 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1444,Z5572,Z1444,Z1444⟩,⟨(R u109 Z2421 109),Z6444,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3395,(R Z7137 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3715,Z7499,(R u65 Z125 65)⟩,⟨Z1003,(R (R Z5137 u63 63) u127 127),Z1003,Z1003⟩,⟨Z1823,(R Z5797 u106 106),Z1823,Z1823⟩,⟨(R Z2679 u124 124),Z6684,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z340,Z4167,Z7725,Z340⟩,⟨Z1187,Z5316,Z1187,Z1187⟩,⟨(R Z2052 u39 39),Z6058,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2856,(R Z6826 u88 88),Z2856,Z2856⟩⟩,⟨⟨Z555,Z4606,Z555,Z555⟩,⟨(R Z1356 u94 94),Z5449,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u45 Z2298 45),(R Z6248 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z3072 60),(R Z6979 u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4839 u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1490 93),Z5606,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),(R Z6484 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3458,Z7208,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3530,Z7281,(R u1 Z8 1)⟩,⟨Z930,(R (R (R (R Z4888 u63 63) u72 72) u106 106) u127 127),Z930,Z930⟩,⟨(R u29 Z1554 29),Z5658,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2552 113),Z6574,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3800,(R Z7542 u104 104),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1038 u88 88),Z5188,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1864,(R (R Z5862 u63 63) u127 127),Z1864,Z1864⟩,⟨Z2769,Z6737,Z2769,Z2769⟩⟩,⟨⟨(R Z377 u16 16),Z4314,Z7820,(R Z377 u16 16)⟩,⟨Z1210,Z5352,Z1210,Z1210⟩,⟨Z2209,Z6108,Z2209,Z2209⟩,⟨Z2942,Z6863,Z2942,Z2942⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4730 u63 63) u127 127),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1400,Z5499,Z1400,Z1400⟩,⟨(R u109 Z2326 109),Z6368,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z7045 u104 104),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3589,Z7330,(R u1 Z38 1)⟩,⟨Z968,Z5079,Z968,Z968⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R Z5704 u63 63) u127 127),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨(R u49 Z2590 49),(R Z6610 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z259,Z3876,(R Z7580 u104 104),Z259⟩,⟨Z1108,(R Z5240 u106 106),Z1108,Z1108⟩,⟨(R u98 Z1957 98),Z5986,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2786,Z6768,Z2786,Z2786⟩⟩,⟨⟨Z465,Z4454,Z465,Z465⟩,⟨(R u93 Z1281 93),Z5385,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2235,Z6156,Z2235,Z2235⟩,⟨(R Z3025 u63 63),(R Z6905 u88 88),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4784 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u60 Z1422 60),Z5538,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2363 109),Z6416,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3359,Z7092,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3653,Z7385,(R u1 Z91 1)⟩,⟨Z991,Z5109,Z991,Z991⟩,⟨(R Z1788 u39 39),(R (R Z5752 u63 63) u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u60 Z2648 60),Z6658,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4042 u72 72),(R (R Z7665 u88 88) u104 104),(R Z296 u72 72)⟩,⟨(R Z1146 u94 94),(R (R Z5284 u63 63) u127 127),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u103 Z2029 103),Z6024,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2844,Z6809,Z2844,Z2844⟩⟩,⟨⟨(R u12 Z517 12),Z4538,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1335,Z5420,Z1335,Z1335⟩,⟨(R u12 Z2257 12),Z6212,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u60 Z3060 60),Z6948,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4812 u63 63) u72 72) u127 127),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5580 u63 63) u127 127),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u64 Z2452 64),(R Z6460 u88 88),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3427,(R Z7150 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3721,(R Z7505 u88 88),(R u65 Z129 65)⟩,⟨Z1007,Z5146,Z1007,Z1007⟩,⟨Z1827,Z5807,Z1827,Z1827⟩,⟨(R u113 Z2713 113),Z6702,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4187 u63 63) u127 127),(R Z7773 u104 104),(R u103 Z344 103)⟩,⟨Z1193,Z5323,Z1193,Z1193⟩,⟨Z2056,Z6068,Z2056,Z2056⟩,⟨(R u64 Z2860 64),Z6832,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4619 u63 63) u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1368,Z5459,Z1368,Z1368⟩,⟨(R u45 Z2304 45),(R Z6262 u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6986,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4853 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1494 93),Z5615,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2511 113),Z6500,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3464,(R (R Z7230 u88 88) u104 104),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R Z7308 u88 88),(R u65 Z21 65)⟩,⟨Z934,(R (R (R Z4900 u63 63) u72 72) u127 127),Z934,Z934⟩,⟨(R u29 Z1565 29),Z5675,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6582,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨Z218,Z3822,Z7548,Z218⟩,⟨Z1042,Z5195,Z1042,Z1042⟩,⟨(R u109 Z1906 109),(R Z5907 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2774,Z6748,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z408 1),Z4334,Z7835,(R u1 Z408 1)⟩,⟨Z1214,Z5359,Z1214,Z1214⟩,⟨Z2214,Z6120,Z2214,Z2214⟩,⟨(R u60 Z2962 60),Z6871,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4753 u72 72),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1407,(R (R Z5508 u63 63) u127 127),Z1407,Z1407⟩,⟨(R u45 Z2331 45),Z6378,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3317,Z7057,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R Z7340 u88 88),(R u65 Z63 65)⟩,⟨Z972,Z5086,Z972,Z972⟩,⟨(R u98 Z1750 98),Z5719,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u113 Z2604 113),(R Z6620 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z267,Z3881,(R Z7606 u104 104),Z267⟩,⟨Z1116,Z5247,Z1116,Z1116⟩,⟨(R u98 Z1969 98),(R Z5998 u104 104),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R (R Z2811 u39 39) u63 63),Z6777,(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩,⟨⟨Z478,(R (R Z4467 u63 63) u127 127),Z478,Z478⟩,⟨(R u93 Z1293 93),(R Z5399 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2239,Z6178,Z2239,Z2239⟩,⟨(R (R Z3047 u124 124) u127 127),Z6911,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z696,(R Z4789 u72 72),Z696,Z696⟩,⟨(R u12 Z1427 12),(R (R Z5550 u63 63) u127 127),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨Z2382,Z6424,Z2382,Z2382⟩,⟨Z3382,(R (R Z7110 u88 88) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,Z7395,(R u1 Z101 1)⟩,⟨Z995,Z5117,Z995,Z995⟩,⟨(R u103 Z1797 103),(R Z5772 u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2664,Z6668,Z2664,Z2664⟩⟩,⟨⟨Z300,(R (R (R Z4047 u63 63) u72 72) u127 127),(R Z7683 u88 88),Z300⟩,⟨Z1155,Z5299,Z1155,Z1155⟩,⟨Z2044,Z6038,Z2044,Z2044⟩,⟨(R u64 Z2848 64),Z6814,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4551 u63 63) u127 127),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1342,Z5427,Z1342,Z1342⟩,⟨(R u60 (R u12 Z2262 12) 60),Z6220,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6953,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R u80 Z806 80),(R (R (R Z4825 u63 63) u72 72) u127 127),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1469 29),Z5587,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z6468 u88 88),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3436,Z7177,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3741,(R Z7509 u88 88),(R u12 Z146 12)⟩,⟨Z1017,(R Z5158 u106 106),Z1017,Z1017⟩,⟨Z1837,(R (R Z5816 u63 63) u127 127),Z1837,Z1837⟩,⟨Z2731,Z6715,Z2731,Z2731⟩⟩,⟨⟨Z354,Z4206,Z7784,Z354⟩,⟨(R Z1197 u88 88),Z5330,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2122 109),Z6075,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6837,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R Z4670 u63 63) u106 106) u127 127),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1380,(R Z5466 u106 106),Z1380,Z1380⟩,⟨(R u109 Z2314 109),Z6274,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3169 64),(R Z7009 u104 104),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z894,(R (R (R Z4858 u63 63) u72 72) u127 127),Z894,Z894⟩,⟨(R u93 Z1498 93),Z5620,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2517 113),Z6508,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3491,(R Z7240 u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3550,Z7313,(R u65 Z26 65)⟩,⟨Z953,Z5060,Z953,Z953⟩,⟨(R u93 Z1582 93),(R Z5691 u106 106),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2576 49),Z6590,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3832,Z7562,(R u65 Z232 65)⟩,⟨(R u93 Z1076 93),Z5204,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1940,Z5962,Z1940,Z1940⟩,⟨Z2778,Z6753,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z441 65),Z4362,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1218,Z5368,Z1218,Z1218⟩,⟨Z2220,Z6134,Z2220,Z2220⟩,⟨(R (R Z2993 u106 106) u124 124),Z6887,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R (R Z4767 u63 63) u72 72) u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1411,Z5523,Z1411,Z1411⟩,⟨(R u45 Z2335 45),Z6386,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3327,(R Z7083 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,Z7346,(R u65 Z67 65)⟩,⟨Z982,Z5092,Z982,Z982⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u106 106),(R Z5732 u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106),(R (R u98 (R Z1759 u97 97) 98) u106 106)⟩,⟨(R u113 Z2614 113),Z6632,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z282,(R Z3990 u72 72),(R Z7637 u88 88),Z282⟩,⟨Z1121,(R (R Z5257 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u103 Z2019 103),Z6006,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2819 103),Z6797,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4510 u63 63) u127 127),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1321,Z5404,Z1321,Z1321⟩,⟨Z2243,(R Z6186 u88 88),Z2243,Z2243⟩,⟨(R Z3051 u127 127),(R Z6920 u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z4798 u63 63) u72 72) u127 127),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5567 u106 106),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2409 109),Z6432,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3390,(R Z7116 u88 88),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3708,(R Z7493 u104 104),(R u65 Z115 65)⟩,⟨Z999,Z5122,Z999,Z999⟩,⟨(R u103 Z1808 103),Z5784,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2673,Z6680,Z2673,Z2673⟩⟩,⟨⟨(R Z323 u39 39),Z4151,(R Z7706 u104 104),(R Z323 u39 39)⟩,⟨Z1167,Z5308,Z1167,Z1167⟩,⟨Z2048,Z6052,Z2048,Z2048⟩,⟨Z2852,(R Z6822 u88 88),Z2852,Z2852⟩⟩,⟨⟨Z538,Z4583,Z538,Z538⟩,⟨Z1349,Z5437,Z1349,Z1349⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6242,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3068 60),(R Z6971 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4831 u72 72) u106 106),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1476 29),Z5598,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2497 49),(R Z6476 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3452,Z7202,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3760,Z7515,(R u12 Z161 12)⟩,⟨Z1024,(R (R Z5164 u63 63) u127 127),Z1024,Z1024⟩,⟨(R u98 Z1847 98),(R Z5843 u106 106),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2750,Z6724,Z2750,Z2750⟩⟩,⟨⟨Z360,(R (R Z4251 u63 63) u127 127),(R Z7797 u104 104),Z360⟩,⟨Z1202,Z5338,Z1202,Z1202⟩,⟨(R Z2157 u34 34),Z6084,(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6853,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4691 u63 63) u127 127),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1389,(R Z5474 u106 106),Z1389,Z1389⟩,⟨(R u109 Z2318 109),Z6288,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7014 u104 104),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z906,(R Z4864 u72 72),Z906,Z906⟩,⟨(R u29 Z1503 29),(R (R (R Z5637 u63 63) u106 106) u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2523 49),Z6516,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3501,Z7259,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3512,Z7276,(R u1 Z4 1)⟩,⟨Z923,(R (R Z4883 u72 72) u106 106),Z923,Z923⟩,⟨(R u29 Z1509 29),(R (R Z5646 u63 63) u127 127),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2549 113),Z6528,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3794,(R Z7539 u104 104),(R (R Z189 u72 72) u76 76)⟩,⟨Z1035,(R (R Z5182 u63 63) u127 127),Z1035,Z1035⟩,⟨(R u98 Z1858 98),(R (R (R Z5852 u63 63) u106 106) u127 127),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2763,Z6731,Z2763,Z2763⟩⟩,⟨⟨Z372,Z4295,(R Z7806 u104 104),Z372⟩,⟨Z1207,Z5347,Z1207,Z1207⟩,⟨Z2189,Z6094,Z2189,Z2189⟩,⟨(R u113 Z2933 113),(R Z6859 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z580 12),Z4715,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1394,(R (R Z5480 u63 63) u127 127),Z1394,Z1394⟩,⟨(R u109 Z2323 109),Z6358,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3278 64),Z7039,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨Z35,Z3569,Z7321,Z35⟩,⟨Z960,Z5073,Z960,Z960⟩,⟨(R u64 Z1624 64),Z5698,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2587 49),(R Z6604 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z250,Z3868,(R Z7574 u88 88),Z250⟩,⟨Z1095,(R (R Z5221 u63 63) u127 127),Z1095,Z1095⟩,⟨(R Z1949 u34 34),Z5980,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2783,Z6761,Z2783,Z2783⟩⟩,⟨⟨Z459,(R (R Z4418 u63 63) u127 127),Z459,Z459⟩,⟨Z1227,Z5377,Z1227,Z1227⟩,⟨Z2225,Z6146,Z2225,Z2225⟩,⟨(R (R Z2998 u106 106) u124 124),Z6899,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4775 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1417 60),(R Z5535 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2357 109),Z6406,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3352,Z7089,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3647,(R Z7372 u104 104),Z88⟩,⟨Z988,(R (R Z5101 u63 63) u127 127),Z988,Z988⟩,⟨Z1765,(R (R Z5746 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2628,Z6648,Z2628,Z2628⟩⟩,⟨⟨Z293,(R Z4011 u72 72),(R (R Z7661 u88 88) u104 104),Z293⟩,⟨(R (R Z1142 u88 88) u94 94),Z5280,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6018,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2835 u127 127),Z6804,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z512,(R Z4527 u106 106),Z512,Z512⟩,⟨Z1329,Z5413,Z1329,Z1329⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6202 u104 104),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6927,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4804 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1450,(R (R Z5576 u63 63) u127 127),Z1450,Z1450⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6450 u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3397,(R Z7145 u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R Z7501 u88 88),(R u65 Z126 65)⟩,⟨Z1004,(R Z5141 u106 106),Z1004,Z1004⟩,⟨Z1824,(R Z5800 u106 106),Z1824,Z1824⟩,⟨(R Z2680 u124 124),Z6692,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u103 Z341 103),Z4182,(R Z7769 u104 104),(R u103 Z341 103)⟩,⟨Z1190,Z5317,Z1190,Z1190⟩,⟨(R Z2053 u39 39),Z6060,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u64 Z2857 64),(R Z6827 u88 88),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z556,Z4607,Z556,Z556⟩,⟨(R Z1358 u94 94),(R (R Z5453 u63 63) u127 127),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2299 45),Z6252,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6980 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4840 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1491 93),(R (R Z5607 u63 63) u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2507 113),(R Z6486 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3460,(R Z7215 u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,Z7285,(R u1 Z18 1)⟩,⟨Z931,(R Z4890 u72 72),Z931,Z931⟩,⟨(R u29 Z1555 29),(R (R Z5662 u63 63) u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2553 113),Z6576,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3813,(R Z7543 u104 104),(R (R Z193 u72 72) u76 76)⟩,⟨Z1039,(R (R Z5189 u63 63) u127 127),Z1039,Z1039⟩,⟨(R Z1869 u104 104),(R (R Z5865 u63 63) u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2771,(R Z6740 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R Z378 u16 16),Z4326,Z7821,(R Z378 u16 16)⟩,⟨Z1211,Z5354,Z1211,Z1211⟩,⟨Z2211,Z6114,Z2211,Z2211⟩,⟨Z2946,Z6866,Z2946,Z2946⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4731 u63 63) u127 127),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1402,Z5501,Z1402,Z1402⟩,⟨(R u109 Z2328 109),(R Z6370 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7046,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R Z7332 u88 88),(R u1 Z41 1)⟩,⟨Z969,(R Z5081 u106 106),Z969,Z969⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5707 u63 63) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2591 49),(R Z6614 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z261,Z3877,Z7582,Z261⟩,⟨Z1111,Z5242,Z1111,Z1111⟩,⟨Z1960,Z5988,Z1960,Z1960⟩,⟨Z2787,Z6770,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z471 12),Z4462,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1286 93),(R (R Z5389 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2236,Z6158,Z2236,Z2236⟩,⟨Z3041,Z6906,Z3041,Z3041⟩⟩,⟨⟨(R Z693 u16 16),(R Z4785 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z5540,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2364 109),(R Z6418 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3366,Z7093,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3656,Z7386,(R u1 Z92 1)⟩,⟨Z992,Z5110,Z992,Z992⟩,⟨Z1789,Z5757,Z1789,Z1789⟩,⟨Z2651,Z6660,Z2651,Z2651⟩⟩,⟨⟨(R Z297 u72 72),(R Z4043 u72 72),(R Z7674 u88 88),(R Z297 u72 72)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5296 u106 106),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2041,Z6030,Z2041,Z2041⟩,⟨(R u64 Z2845 64),(R Z6810 u104 104),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u12 Z518 12),Z4546,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1336,Z5422,Z1336,Z1336⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6214,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u60 Z3061 60),Z6950,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4815 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5582,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R Z2457 u16 16),(R (R Z6462 u88 88) u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3432,Z7161,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3724,(R Z7506 u88 88),(R u65 Z130 65)⟩,⟨Z1008,(R (R Z5147 u63 63) u127 127),Z1008,Z1008⟩,⟨Z1828,Z5809,Z1828,Z1828⟩,⟨(R u113 Z2714 113),Z6704,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z345 103),Z4194,(R Z7774 u104 104),(R u103 Z345 103)⟩,⟨Z1194,(R (R Z5326 u63 63) u127 127),Z1194,Z1194⟩,⟨Z2083,(R Z6070 u104 104),Z2083,Z2083⟩,⟨Z2863,Z6833,Z2863,Z2863⟩⟩,⟨⟨(R Z560 u76 76),(R Z4651 u106 106),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1369,Z5460,Z1369,Z1369⟩,⟨(R u45 Z2306 45),Z6268,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6987,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4854 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1495 93),(R (R Z5616 u63 63) u127 127),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2512 113),(R Z6502 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3467,(R Z7231 u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,Z7309,(R u65 Z22 65)⟩,⟨Z936,(R (R (R Z4903 u63 63) u72 72) u127 127),Z936,Z936⟩,⟨(R u29 Z1567 29),(R (R Z5679 u63 63) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2557 113),Z6584,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3823,Z7552,(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),Z5199,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5935,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2775,Z6750,Z2775,Z2775⟩⟩,⟨⟨Z429,Z4335,Z7840,Z429⟩,⟨Z1215,Z5361,Z1215,Z1215⟩,⟨Z2217,(R Z6122 u88 88),Z2217,Z2217⟩,⟨Z2965,Z6872,Z2965,Z2965⟩⟩,⟨⟨Z618,(R Z4755 u72 72),Z618,Z618⟩,⟨Z1408,Z5516,Z1408,Z1408⟩,⟨(R u45 Z2332 45),Z6380,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3319,(R Z7060 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R Z7341 u88 88),(R u65 Z64 65)⟩,⟨Z979,(R (R Z5087 u63 63) u127 127),Z979,Z979⟩,⟨(R u98 Z1751 98),Z5720,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2605 113),(R Z6622 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z269,Z3887,Z7625,Z269⟩,⟨Z1117,Z5253,Z1117,Z1117⟩,⟨(R Z1974 u104 104),(R Z6000 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2812 u39 39) u63 63),Z6793,(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨Z491,Z4470,Z491,Z491⟩,⟨(R u93 Z1299 93),(R Z5401 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2240,Z6180,Z2240,Z2240⟩,⟨(R (R Z3048 u124 124) u127 127),Z6913,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4790 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u60 Z1428 60),Z5554,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2383 45),Z6426,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3384,(R Z7111 u88 88),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3689,(R Z7489 u88 88),(R u1 Z102 1)⟩,⟨Z996,Z5118,Z996,Z996⟩,⟨(R u103 Z1798 103),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2666,Z6674,Z2666,Z2666⟩⟩,⟨⟨Z308,Z4130,(R Z7697 u104 104),Z308⟩,⟨Z1158,(R (R Z5302 u63 63) u127 127),Z1158,Z1158⟩,⟨Z2045,Z6046,Z2045,Z2045⟩,⟨(R u64 Z2849 64),(R Z6818 u88 88),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z524,Z4555,Z524,Z524⟩,⟨Z1343,(R (R Z5430 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2273,Z6224,Z2273,Z2273⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6957,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4827 u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1470 29),Z5593,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2490 49),(R Z6470 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3437,(R Z7180 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3756,(R Z7510 u88 88),(R u12 Z150 12)⟩,⟨Z1018,Z5159,Z1018,Z1018⟩,⟨Z1838,(R Z5838 u106 106),Z1838,Z1838⟩,⟨Z2734,(R Z6719 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z356,Z4238,Z7785,Z356⟩,⟨(R Z1198 u88 88),(R Z5333 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2128 109),Z6078,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6848 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z564,(R (R (R Z4671 u63 63) u106 106) u127 127),Z564,Z564⟩,⟨Z1381,Z5468,Z1381,Z1381⟩,⟨(R u109 Z2315 109),Z6278,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3183,(R Z7010 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z900,(R Z4859 u72 72),Z900,Z900⟩,⟨(R (R u93 Z1499 93) u94 94),(R (R Z5624 u63 63) u127 127),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u113 Z2519 113),Z6510,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3495,Z7241,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3563,Z7314,(R u65 Z28 65)⟩,⟨Z954,Z5064,Z954,Z954⟩,⟨(R u93 Z1590 93),(R (R (R Z5692 u63 63) u106 106) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2577 49),Z6592,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R Z7567 u88 88),(R u65 Z233 65)⟩,⟨(R u93 Z1077 93),(R (R Z5207 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1945 u34 34),Z5966,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2779,Z6755,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z446 65),Z4363,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1220,Z5369,Z1220,Z1220⟩,⟨Z2221,Z6136,Z2221,Z2221⟩,⟨(R Z2994 u124 124),(R Z6889 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4768 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1412,Z5527,Z1412,Z1412⟩,⟨(R u45 Z2336 45),Z6392,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3333,Z7084,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3620,Z7350,(R u98 (R u65 Z68 65) 98)⟩,⟨Z983,Z5093,Z983,Z983⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u106 106),(R Z5734 u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106),(R (R u98 (R Z1760 u97 97) 98) u106 106)⟩,⟨(R u113 Z2615 113),Z6634,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z283,(R Z3991 u72 72),(R Z7638 u88 88),Z283⟩,⟨Z1127,Z5263,Z1127,Z1127⟩,⟨(R u103 Z2021 103),Z6008,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2820,(R Z6798 u104 104),Z2820,Z2820⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4515,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1322,(R (R Z5407 u63 63) u127 127),Z1322,Z1322⟩,⟨(R u60 Z2245 60),(R Z6188 u88 88),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6921,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z724,(R Z4799 u72 72),Z724,Z724⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5568 u106 106),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6434,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3392,(R Z7120 u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3710,Z7494,(R u65 Z116 65)⟩,⟨Z1000,Z5125,Z1000,Z1000⟩,⟨(R u103 Z1809 103),(R (R Z5785 u63 63) u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2675 u124 124),Z6681,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z324 u39 39),Z4154,(R Z7709 u104 104),(R Z324 u39 39)⟩,⟨Z1169,(R (R Z5309 u63 63) u127 127),Z1169,Z1169⟩,⟨Z2049,(R Z6054 u88 88),Z2049,Z2049⟩,⟨Z2853,(R Z6823 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z550,(R (R Z4587 u63 63) u127 127),Z550,Z550⟩,⟨Z1353,Z5438,Z1353,Z1353⟩,⟨(R (R Z2293 u76 76) u124 124),Z6244,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R (R Z6974 u88 88) u104 104),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4833 u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1477 29),(R Z5601 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2498 49),(R Z6478 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3454,(R Z7203 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z164,Z3761,Z7516,Z164⟩,⟨Z1025,(R Z5173 u106 106),Z1025,Z1025⟩,⟨(R u98 Z1848 98),(R Z5845 u106 106),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2754,Z6725,Z2754,Z2754⟩⟩,⟨⟨Z363,Z4254,(R Z7798 u104 104),Z363⟩,⟨Z1203,(R (R Z5339 u63 63) u127 127),Z1203,Z1203⟩,⟨(R Z2158 u34 34),Z6086,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u49 Z2908 49),Z6854,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4705 u63 63) u127 127),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1390,Z5475,Z1390,Z1390⟩,⟨(R u109 Z2319 109),Z6350,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3209 u94 94),Z7016,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z907,(R (R (R Z4867 u63 63) u72 72) u127 127),Z907,Z907⟩,⟨(R u29 Z1505 29),Z5638,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2524 49),Z6518,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3503,(R Z7265 u104 104),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3527,Z7279,(R u1 Z6 1)⟩,⟨Z926,(R (R Z4884 u72 72) u106 106),Z926,Z926⟩,⟨(R u29 Z1510 29),(R (R Z5649 u63 63) u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2550 113),(R Z6570 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3795,(R Z7540 u104 104),(R Z190 u72 72)⟩,⟨(R Z1036 u88 88),Z5185,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u98 Z1859 98),(R (R Z5856 u63 63) u127 127),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2764,Z6732,Z2764,Z2764⟩⟩,⟨⟨(R Z374 u16 16),Z4307,(R Z7810 u104 104),(R Z374 u16 16)⟩,⟨Z1208,Z5350,Z1208,Z1208⟩,⟨Z2197,Z6096,Z2197,Z2197⟩,⟨(R u113 Z2934 113),(R Z6860 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4718 u63 63) u127 127),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1395,(R (R (R Z5493 u63 63) u106 106) u127 127),Z1395,Z1395⟩,⟨(R u109 Z2324 109),Z6360,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3279 64),(R Z7041 u88 88),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,Z7323,(R u1 Z36 1)⟩,⟨Z962,Z5075,Z962,Z962⟩,⟨(R Z1627 u16 16),Z5700,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2588 49),(R Z6606 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z255,Z3874,(R Z7575 u88 88),Z255⟩,⟨Z1101,Z5230,Z1101,Z1101⟩,⟨(R Z1950 u34 34),(R Z5982 u88 88),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2784,Z6766,Z2784,Z2784⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4419 u63 63) u127 127),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1254,(R (R Z5381 u63 63) u127 127),Z1254,Z1254⟩,⟨Z2230,Z6150,Z2230,Z2230⟩,⟨Z2999,Z6901,Z2999,Z2999⟩⟩,⟨⟨Z671,(R Z4778 u72 72),Z671,Z671⟩,⟨(R u12 Z1419 12),Z5536,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2358 109),Z6408,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3353,Z7090,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,(R Z7375 u104 104),(R u1 Z89 1)⟩,⟨Z989,Z5104,Z989,Z989⟩,⟨(R Z1786 u39 39),Z5748,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u60 Z2645 60),Z6654,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4030 u72 72),(R (R Z7663 u88 88) u104 104),(R Z294 u72 72)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5281,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R (R u103 Z2027 103) u104 104),Z6020,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2840,(R Z6806 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z513 12),Z4531,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1330,(R (R Z5414 u63 63) u127 127),Z1330,Z1330⟩,⟨(R u60 Z2254 60),Z6206,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6930,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4807 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1460 u76 76),Z5577,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2435,(R Z6452 u88 88),Z2435,Z2435⟩,⟨Z3399,(R Z7146 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R Z7503 u88 88),(R u65 Z127 65)⟩,⟨Z1005,Z5142,Z1005,Z1005⟩,⟨Z1825,(R (R (R Z5801 u63 63) u106 106) u127 127),Z1825,Z1825⟩,⟨(R u49 Z2682 49),Z6694,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4183,(R Z7770 u104 104),(R u103 Z342 103)⟩,⟨Z1191,Z5318,Z1191,Z1191⟩,⟨(R Z2054 u39 39),Z6066,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u64 Z2858 64),Z6830,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z557,Z4615,Z557,Z557⟩,⟨(R Z1359 u94 94),(R Z5457 u106 106),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 Z2302 45),Z6258,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6984 u104 104),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4848 u63 63) u72 72) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1492 93),(R Z5610 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),(R Z6488 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3462,Z7220,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3533,Z7290,(R u65 Z19 65)⟩,⟨Z932,(R (R (R Z4893 u63 63) u72 72) u127 127),Z932,Z932⟩,⟨(R u29 Z1556 29),Z5667,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6578,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨Z194,Z3818,(R Z7544 u104 104),Z194⟩,⟨(R Z1040 u88 88),(R (R Z5192 u63 63) u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1871,(R (R Z5868 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2772,Z6741,Z2772,Z2772⟩⟩,⟨⟨(R Z379 u16 16),Z4330,Z7825,(R Z379 u16 16)⟩,⟨Z1212,Z5357,Z1212,Z1212⟩,⟨Z2212,Z6116,Z2212,Z2212⟩,⟨(R u60 Z2958 60),Z6867,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4751 u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1403,(R (R Z5502 u63 63) u127 127),Z1403,Z1403⟩,⟨Z2329,(R Z6372 u104 104),Z2329,Z2329⟩,⟨(R u64 Z3284 64),Z7054,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3594,(R (R Z7335 u88 88) u104 104),(R u1 Z43 1)⟩,⟨Z970,Z5083,Z970,Z970⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5711,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),(R Z6616 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z262,Z3878,Z7599,Z262⟩,⟨Z1112,Z5245,Z1112,Z1112⟩,⟨(R u98 Z1967 98),Z5994,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R (R Z2808 u39 39) u63 63),(R Z6771 u104 104),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨(R u12 Z472 12),Z4463,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1287 93),(R Z5397 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2237,Z6162,Z2237,Z2237⟩,⟨Z3045,(R Z6909 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R Z694 u16 16),(R Z4787 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u12 Z1425 12),(R (R Z5541 u63 63) u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2365 109),(R Z6420 u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3373,(R Z7095 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3672,Z7390,(R u1 Z99 1)⟩,⟨Z993,(R (R Z5114 u63 63) u127 127),Z993,Z993⟩,⟨(R Z1791 u39 39),(R (R Z5760 u63 63) u127 127),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2660,Z6664,Z2660,Z2660⟩⟩,⟨⟨Z298,(R (R (R Z4045 u63 63) u72 72) u127 127),(R Z7676 u88 88),Z298⟩,⟨Z1148,(R (R (R Z5297 u63 63) u106 106) u127 127),Z1148,Z1148⟩,⟨Z2042,Z6034,Z2042,Z2042⟩,⟨Z2846,Z6811,Z2846,Z2846⟩⟩,⟨⟨(R u12 Z519 12),Z4547,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1337,Z5425,Z1337,Z1337⟩,⟨(R u12 Z2260 12),Z6216,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u60 Z3062 60),(R Z6951 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z767,(R Z4816 u72 72),Z767,Z767⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z5583 u63 63) u127 127),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u80 Z2468 80),(R (R Z6464 u88 88) u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3433,Z7165,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z139,Z3733,(R Z7507 u88 88),Z139⟩,⟨Z1009,(R Z5150 u106 106),Z1009,Z1009⟩,⟨Z1835,(R (R Z5810 u63 63) u127 127),Z1835,Z1835⟩,⟨(R u113 Z2719 113),Z6713,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4198,Z7776,(R u103 Z346 103)⟩,⟨(R Z1195 u88 88),Z5328,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2084 45),Z6073,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2867,Z6834,Z2867,Z2867⟩⟩,⟨⟨(R Z561 u76 76),(R Z4655 u106 106),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1370,Z5462,Z1370,Z1370⟩,⟨(R u45 Z2312 45),Z6270,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6990,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4855 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1496 93),(R Z5618 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),(R Z6504 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,(R Z7235 u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3546,Z7311,(R u65 Z24 65)⟩,⟨Z941,Z5057,Z941,Z941⟩,⟨(R u93 Z1580 93),(R Z5688 u106 106),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6586,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3825,Z7555,(R u65 Z226 65)⟩,⟨(R u29 Z1050 29),Z5202,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5954,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2776,Z6751,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z434 65),Z4354,Z7844,(R u65 Z434 65)⟩,⟨Z1216,(R (R Z5362 u63 63) u127 127),Z1216,Z1216⟩,⟨Z2218,(R Z6123 u88 88),Z2218,Z2218⟩,⟨Z2979,Z6876,Z2979,Z2979⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4761 u72 72) u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1409,(R (R Z5520 u63 63) u127 127),Z1409,Z1409⟩,⟨(R u45 Z2333 45),Z6382,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3320,Z7066,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3615,Z7344,(R u98 (R u65 Z65 65) 98)⟩,⟨Z980,Z5088,Z980,Z980⟩,⟨(R u98 Z1754 98),Z5723,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2612 113),(R Z6624 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z270,Z3890,(R (R Z7635 u88 88) u104 104),Z270⟩,⟨Z1118,Z5254,Z1118,Z1118⟩,⟨(R u103 Z2015 103),Z6002,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2816 103),(R Z6794 u88 88),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z502,Z4494,Z502,Z502⟩,⟨Z1304,(R (R (R Z5402 u63 63) u106 106) u127 127),Z1304,Z1304⟩,⟨Z2241,Z6182,Z2241,Z2241⟩,⟨(R Z3049 u124 124),Z6914,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4793 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5555,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2386 45),Z6428,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3385,(R Z7112 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3691,Z7490,(R u1 Z103 1)⟩,⟨Z997,(R Z5120 u106 106),Z997,Z997⟩,⟨Z1799,(R (R Z5778 u63 63) u127 127),Z1799,Z1799⟩,⟨Z2667,Z6676,Z2667,Z2667⟩⟩,⟨⟨Z314,Z4134,Z7699,Z314⟩,⟨Z1160,Z5305,Z1160,Z1160⟩,⟨Z2046,Z6048,Z2046,Z2046⟩,⟨Z2850,(R Z6820 u88 88),Z2850,Z2850⟩⟩,⟨⟨Z528,(R Z4563 u106 106),Z528,Z528⟩,⟨Z1347,Z5434,Z1347,Z1347⟩,⟨(R (R Z2290 u76 76) u106 106),Z6228,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u60 Z3066 60),(R Z6959 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4828 u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1473 29),Z5596,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2491 49),(R Z6472 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3439,Z7181,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3758,Z7513,(R u12 Z158 12)⟩,⟨Z1019,Z5160,Z1019,Z1019⟩,⟨(R Z1840 u34 34),(R Z5839 u106 106),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨Z2748,Z6720,Z2748,Z2748⟩⟩,⟨⟨Z357,Z4247,Z7789,Z357⟩,⟨(R Z1199 u88 88),Z5335,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6080,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z6849,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z567 12),Z4679,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1383,Z5469,Z1383,Z1383⟩,⟨(R u109 Z2316 109),Z6280,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7011 u104 104),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨Z901,(R Z4862 u72 72),Z901,Z901⟩,⟨(R u29 Z1501 29),(R Z5633 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6512,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3498,Z7245,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3564,Z7316,(R u65 Z29 65)⟩,⟨Z957,Z5068,Z957,Z957⟩,⟨(R u93 Z1591 93),Z5693,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2578 49),Z6594,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3855,(R (R Z7570 u88 88) u104 104),(R u65 Z239 65)⟩,⟨(R u93 Z1082 93),Z5213,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1946 u34 34),Z5974,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2780,(R Z6756 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4366 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1221,(R (R Z5372 u63 63) u127 127),Z1221,Z1221⟩,⟨Z2222,(R Z6138 u104 104),Z2222,Z2222⟩,⟨(R (R Z2995 u106 106) u124 124),Z6890,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4769 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1413,Z5528,Z1413,Z1413⟩,⟨(R u45 Z2337 45),Z6394,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3335,Z7086,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,Z7351,(R u65 Z69 65)⟩,⟨Z984,Z5096,Z984,Z984⟩,⟨(R u98 (R Z1761 u97 97) 98),(R Z5736 u106 106),(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2616 113),Z6636,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z290,(R Z3994 u72 72),(R Z7640 u88 88),Z290⟩,⟨Z1128,(R (R Z5267 u63 63) u127 127),Z1128,Z1128⟩,⟨(R u103 Z2022 103),Z6010,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2823 103),Z6799,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4518,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1323,Z5408,Z1323,Z1323⟩,⟨(R u12 Z2246 12),Z6192,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u60 Z3054 60),(R Z6924 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4800 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1440,(R Z5570 u106 106),Z1440,Z1440⟩,⟨(R u109 Z2412 109),Z6436,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3393,Z7121,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3712,Z7495,(R u65 Z117 65)⟩,⟨Z1001,(R (R Z5126 u63 63) u127 127),Z1001,Z1001⟩,⟨(R Z1815 u97 97),(R (R Z5788 u63 63) u127 127),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2676 u124 124),Z6682,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z325 u39 39),Z4155,(R Z7710 u104 104),(R Z325 u39 39)⟩,⟨Z1172,(R (R Z5312 u63 63) u127 127),Z1172,Z1172⟩,⟨Z2050,(R Z6055 u88 88),Z2050,Z2050⟩,⟨(R u64 Z2854 64),(R Z6824 u88 88),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z551,(R Z4595 u106 106),Z551,Z551⟩,⟨(R Z1354 u94 94),(R (R Z5442 u63 63) u127 127),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6246 u88 88),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z6975 u88 88),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4836 u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1483 29),Z5602,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2501 49),(R Z6480 u88 88),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3455,Z7204,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z177,Z3763,(R Z7531 u104 104),Z177⟩,⟨Z1029,(R Z5174 u106 106),Z1029,Z1029⟩,⟨Z1852,(R (R (R Z5846 u63 63) u106 106) u127 127),Z1852,Z1852⟩,⟨Z2757,Z6726,Z2757,Z2757⟩⟩,⟨⟨Z365,Z4270,(R Z7799 u104 104),Z365⟩,⟨Z1204,Z5340,Z1204,Z1204⟩,⟨Z2159,Z6088,Z2159,Z2159⟩,⟨(R u113 Z2921 113),(R Z6856 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4706 u63 63) u127 127),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1391,Z5476,Z1391,Z1391⟩,⟨(R u109 Z2320 109),Z6352,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z7018,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z920,(R Z4871 u72 72),Z920,Z920⟩,⟨(R u29 Z1506 29),(R (R Z5642 u63 63) u127 127),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2526 49),Z6520,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3505,(R Z7266 u104 104),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3528,Z7280,(R u1 Z7 1)⟩,⟨Z927,(R (R Z4887 u72 72) u106 106),Z927,Z927⟩,⟨Z1553,(R (R Z5652 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u113 (R u98 Z2551 98) 113),(R Z6572 u104 104),(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3799,(R Z7541 u104 104),(R Z191 u76 76)⟩,⟨(R Z1037 u88 88),(R (R Z5186 u63 63) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u98 Z1860 98),(R (R Z5859 u63 63) u127 127),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2768,(R Z6736 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4310 u63 63) u127 127),(R Z7815 u104 104),(R Z375 u16 16)⟩,⟨Z1209,(R (R Z5351 u63 63) u127 127),Z1209,Z1209⟩,⟨Z2198,Z6106,Z2198,Z2198⟩,⟨(R u113 Z2939 113),(R Z6861 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4719 u63 63) u127 127),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1396,(R (R Z5498 u63 63) u127 127),Z1396,Z1396⟩,⟨(R u109 Z2325 109),Z6366,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z7042,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,Z7326,(R u1 Z37 1)⟩,⟨Z967,Z5077,Z967,Z967⟩,⟨(R u80 Z1638 80),(R (R Z5701 u63 63) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2589 49),(R Z6608 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z256,Z3875,(R Z7576 u88 88),Z256⟩,⟨Z1107,(R (R Z5234 u63 63) u127 127),Z1107,Z1107⟩,⟨(R u98 Z1956 98),(R Z5984 u88 88),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2785,(R Z6767 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u12 Z462 12),Z4426,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1255 29),(R Z5383 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2231,Z6154,Z2231,Z2231⟩,⟨(R u60 Z3009 60),Z6904,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z688,(R (R (R Z4783 u63 63) u72 72) u127 127),Z688,Z688⟩,⟨(R u12 Z1421 12),Z5537,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2359 109),Z6414,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3357,Z7091,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,Z7381,(R u1 Z90 1)⟩,⟨Z990,Z5106,Z990,Z990⟩,⟨(R Z1787 u39 39),(R (R Z5749 u63 63) u127 127),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u60 Z2646 60),Z6656,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4034 u72 72),(R (R Z7664 u88 88) u104 104),(R Z295 u72 72)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5283,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R (R u103 Z2028 103) u104 104),Z6022,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2841,Z6807,Z2841,Z2841⟩⟩,⟨⟨(R u12 Z515 12),Z4534,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1333,(R (R Z5417 u63 63) u127 127),Z1333,Z1333⟩,⟨(R u12 Z2255 12),Z6210,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z6947 u88 88),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4809 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5579,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u64 Z2443 64),(R Z6458 u88 88),(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3401,(R Z7149 u104 104),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3719,(R (R Z7504 u88 88) u104 104),(R u65 Z128 65)⟩,⟨Z1006,Z5144,Z1006,Z1006⟩,⟨Z1826,(R (R Z5806 u63 63) u127 127),Z1826,Z1826⟩,⟨(R u113 Z2708 113),Z6696,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z343,(R (R Z4186 u63 63) u127 127),(R Z7771 u104 104),Z343⟩,⟨Z1192,Z5322,Z1192,Z1192⟩,⟨(R Z2055 u39 39),Z6067,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2859,(R Z6831 u104 104),Z2859,Z2859⟩⟩,⟨⟨Z558,(R (R Z4618 u63 63) u127 127),Z558,Z558⟩,⟨Z1360,Z5458,Z1360,Z1360⟩,⟨(R u45 Z2303 45),Z6260,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6985,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4852 u72 72) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1493 93),Z5612,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),Z6498,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3463,(R Z7227 u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,Z7307,(R u65 Z20 65)⟩,⟨Z933,(R (R (R Z4897 u63 63) u72 72) u127 127),Z933,Z933⟩,⟨(R u29 Z1564 29),(R (R Z5671 u63 63) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2555 113),Z6580,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3821,Z7546,(R u1 Z195 1)⟩,⟨(R Z1041 u88 88),Z5193,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5871 u63 63) u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2773,Z6746,Z2773,Z2773⟩⟩,⟨⟨Z406,Z4331,Z7830,Z406⟩,⟨Z1213,Z5358,Z1213,Z1213⟩,⟨Z2213,Z6118,Z2213,Z2213⟩,⟨(R u60 Z2959 60),Z6869,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4752 u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1406,(R (R Z5505 u63 63) u127 127),Z1406,Z1406⟩,⟨(R u45 Z2330 45),Z6374,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R Z3288 u63 63) 64),(R Z7056 u88 88),(R u64 (R Z3288 u63 63) 64),(R u64 (R Z3288 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R Z7336 u88 88),(R u65 Z62 65)⟩,⟨Z971,Z5084,Z971,Z971⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5716 u63 63) u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),(R Z6618 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z263,Z3879,(R Z7605 u104 104),Z263⟩,⟨Z1114,(R (R Z5246 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u98 Z1968 98),Z5996,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2810 u39 39),Z6772,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4466 u63 63) u127 127),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1292 93),(R Z5398 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2238,Z6164,Z2238,Z2238⟩,⟨(R (R Z3046 u124 124) u127 127),Z6910,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4788 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u60 Z1426 60),Z5546,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R Z2381 u106 106),Z6422,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3375,(R Z7107 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3674,Z7393,(R u1 Z100 1)⟩,⟨Z994,Z5116,Z994,Z994⟩,⟨(R u103 Z1796 103),(R Z5769 u106 106),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2661,Z6666,Z2661,Z2661⟩⟩,⟨⟨(R Z299 u72 72),(R (R (R Z4046 u63 63) u72 72) u127 127),(R Z7680 u88 88),(R Z299 u72 72)⟩,⟨Z1154,Z5298,Z1154,Z1154⟩,⟨Z2043,Z6036,Z2043,Z2043⟩,⟨Z2847,Z6812,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z520 12),(R (R Z4550 u63 63) u127 127),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨Z1341,Z5426,Z1341,Z1341⟩,⟨(R u60 (R u12 Z2261 12) 60),Z6218,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6952,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨Z776,(R Z4820 u72 72),Z776,Z776⟩,⟨(R u29 Z1468 29),(R (R Z5586 u63 63) u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u80 Z2474 80),(R Z6466 u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3434,(R Z7176 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3735,(R Z7508 u88 88),Z141⟩,⟨Z1015,(R (R Z5156 u63 63) u127 127),Z1015,Z1015⟩,⟨Z1836,(R (R Z5813 u63 63) u127 127),Z1836,Z1836⟩,⟨(R u113 Z2720 113),Z6714,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z347 u72 72),Z4202,Z7780,(R Z347 u72 72)⟩,⟨(R Z1196 u88 88),Z5329,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2121 109),Z6074,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2887 u104 104) u128 128),Z6836,(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4667 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1374,(R (R Z5463 u63 63) u127 127),Z1374,Z1374⟩,⟨(R u109 Z2313 109),Z6272,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,Z7003,Z3158,Z3158⟩⟩,⟨⟨Z883,(R Z4857 u72 72),Z883,Z883⟩,⟨(R u93 Z1497 93),Z5619,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),Z6506,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,Z7239,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3547,(R Z7312 u104 104),(R u65 Z25 65)⟩,⟨Z942,Z5058,Z942,Z942⟩,⟨(R u93 Z1581 93),(R Z5689 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2575,Z6588,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z227 65),Z3830,Z7559,(R u65 Z227 65)⟩,⟨(R u93 Z1070 93),Z5203,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1924,Z5958,Z1924,Z1924⟩,⟨Z2777,(R Z6752 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z440 65),Z4355,Z7846,(R u65 Z440 65)⟩,⟨Z1217,(R Z5366 u106 106),Z1217,Z1217⟩,⟨Z2219,Z6128,Z2219,Z2219⟩,⟨Z2990,Z6884,Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4763 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1410,Z5522,Z1410,Z1410⟩,⟨(R u45 Z2334 45),Z6384,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3325,Z7082,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R Z7345 u104 104),(R u65 Z66 65)⟩,⟨Z981,Z5089,Z981,Z981⟩,⟨(R u98 Z1757 98),(R (R Z5724 u63 63) u127 127),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u113 Z2613 113),Z6630,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z281,(R Z3982 u72 72),(R Z7636 u88 88),Z281⟩,⟨Z1119,Z5256,Z1119,Z1119⟩,⟨(R u103 Z2016 103),Z6004,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2817,Z6795,Z2817,Z2817⟩⟩,⟨⟨(R Z506 u76 76),Z4506,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1307,Z5403,Z1307,Z1307⟩,⟨Z2242,Z6184,Z2242,Z2242⟩,⟨(R (R Z3050 u124 124) u127 127),Z6915,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z715,(R Z4795 u72 72),Z715,Z715⟩,⟨(R u12 Z1430 12),(R (R Z5558 u63 63) u127 127),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2395 45),Z6430,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3388,(R Z7115 u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3707,Z7492,(R u1 Z104 1)⟩,⟨Z998,Z5121,Z998,Z998⟩,⟨Z1800,(R (R Z5782 u63 63) u127 127),Z1800,Z1800⟩,⟨Z2670,Z6678,Z2670,Z2670⟩⟩,⟨⟨Z321,Z4146,(R Z7705 u104 104),Z321⟩,⟨Z1165,(R (R Z5306 u63 63) u127 127),Z1165,Z1165⟩,⟨Z2047,Z6050,Z2047,Z2047⟩,⟨(R u64 Z2851 64),(R (R Z6821 u88 88) u104 104),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z531,Z4575,Z531,Z531⟩,⟨Z1348,(R Z5436 u106 106),Z1348,Z1348⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6238,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u60 Z3067 60),(R Z6963 u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4829 u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1474 29),(R (R Z5597 u63 63) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2495 49),(R Z6474 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3451,Z7186,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3759,(R Z7514 u104 104),(R u12 Z159 12)⟩,⟨Z1023,Z5163,Z1023,Z1023⟩,⟨(R u98 Z1846 98),(R (R (R Z5842 u63 63) u106 106) u127 127),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2749,(R Z6723 u104 104),Z2749,Z2749⟩⟩,⟨⟨Z359,(R (R Z4250 u63 63) u127 127),Z7794,Z359⟩,⟨Z1200,Z5336,Z1200,Z1200⟩,⟨Z2152,Z6082,Z2152,Z2152⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z6850,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z568 12),Z4687,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1388,(R (R Z5472 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u109 Z2317 109),Z6286,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7013 u104 104),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨Z904,(R Z4863 u72 72),Z904,Z904⟩,⟨(R u29 Z1502 29),(R Z5636 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,Z6514,Z2522,Z2522⟩,⟨Z3500,(R Z7257 u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3566,Z7318,(R u65 Z31 65)⟩,⟨Z958,Z5069,Z958,Z958⟩,⟨(R u93 Z1593 93),Z5694,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2579 49),Z6596,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,Z3861,(R Z7571 u88 88),Z244⟩,⟨(R u93 Z1083 93),Z5218,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1947 u34 34),Z5976,(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2781,Z6757,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4367 u63 63) u127 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1224,(R Z5375 u106 106),Z1224,Z1224⟩,⟨Z2223,(R Z6140 u104 104),Z2223,Z2223⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6893 u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4772 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1414,Z5530,Z1414,Z1414⟩,⟨(R u45 Z2338 45),(R Z6402 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3337,(R Z7087 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3644,Z7368,(R u98 (R u65 Z70 65) 98)⟩,⟨Z985,Z5097,Z985,Z985⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R (R Z5737 u63 63) u106 106) u127 127),(R (R u98 (R Z1762 u97 97) 98) u106 106),(R (R u98 (R Z1762 u97 97) 98) u106 106)⟩,⟨(R u113 Z2617 113),Z6638,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z291,(R Z4006 u72 72),(R Z7641 u88 88),Z291⟩,⟨Z1131,(R Z5270 u106 106),Z1131,Z1131⟩,⟨(R (R u103 Z2024 103) u104 104),Z6014,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u103 Z2829 103),Z6800,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z510 u106 106),Z4519,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1327,Z5410,Z1327,Z1327⟩,⟨(R u12 Z2249 12),Z6198,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z3055 60),Z6925,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4801 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1441,(R (R (R Z5571 u63 63) u106 106) u127 127),Z1441,Z1441⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6440,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3394,Z7126,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3713,Z7497,(R u65 Z118 65)⟩,⟨Z1002,Z5133,Z1002,Z1002⟩,⟨Z1818,(R Z5796 u106 106),Z1818,Z1818⟩,⟨(R Z2678 u124 124),Z6683,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z326 u39 39),(R Z4163 u106 106),Z7724,(R Z326 u39 39)⟩,⟨Z1186,Z5313,Z1186,Z1186⟩,⟨(R Z2051 u39 39),(R Z6056 u88 88),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u64 Z2855 64),(R Z6825 u88 88),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z554,Z4599,Z554,Z554⟩,⟨(R Z1355 u94 94),Z5445,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u45 Z2297 45),(R Z6247 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u60 Z3071 60) 64),(R Z6976 u88 88),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R (R Z4837 u63 63) u72 72) u127 127),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1489 93),Z5603,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),(R Z6482 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3456,(R Z7207 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z183,Z3773,Z7532,Z183⟩,⟨Z1030,(R Z5176 u106 106),Z1030,Z1030⟩,⟨Z1853,(R Z5848 u106 106),Z1853,Z1853⟩,⟨Z2760,Z6728,Z2760,Z2760⟩⟩,⟨⟨Z366,Z4293,(R Z7801 u104 104),Z366⟩,⟨Z1205,Z5341,Z1205,Z1205⟩,⟨(R Z2160 u34 34),Z6090,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨(R u113 Z2927 113),(R Z6857 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4707 u63 63) u127 127),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1392,Z5477,Z1392,Z1392⟩,⟨(R u109 Z2321 109),(R Z6354 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7025,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨Z921,(R Z4872 u72 72),Z921,Z921⟩,⟨(R u29 Z1507 29),Z5643,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2529 49),Z6524,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3506,(R Z7269 u104 104),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37525 ok37525)
