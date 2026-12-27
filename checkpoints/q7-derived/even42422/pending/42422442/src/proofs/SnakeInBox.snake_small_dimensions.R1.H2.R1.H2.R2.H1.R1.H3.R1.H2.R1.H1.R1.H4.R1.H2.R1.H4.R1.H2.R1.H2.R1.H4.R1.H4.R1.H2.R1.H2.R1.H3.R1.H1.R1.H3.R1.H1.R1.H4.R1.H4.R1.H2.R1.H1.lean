import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s38892 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072701) (lf 9002803818478277361676) (lf 57349)) (node (lf 11745452171) (lf 954863187500105782) (lf 129755526299716) (lf 11745452171)) (node (lf 46734412161093) (lf 8855355985369596788782) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925315) (lf 1130494776001740822) (lf 1925315) (lf 1925315))) (node (node (lf 1197998185629450251) (lf 3506477) (lf 1071957875914293304) (lf 1197998185629450251)) (node (lf 62126769446959) (lf 112161125810252) (lf 62126769446959) (lf 62126769446959)) (node (lf 936859236700815496) (lf 9150485880549023481910) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132506789388489) (lf 1130531062167699512) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 117110136348821) (lf 3539291) (lf 8707908119275567382548) (lf 117110136348821)) (node (lf 93696104730989123407757334) (lf 8855247889082935050268) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 131955422757064) (lf 9298276015816687157320) (lf 131955422757064) (lf 131955422757064)) (node (lf 1080995317913796782) (lf 639588122027458568) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1368227) (lf 1080953531236483100) (lf 8781587019075087368230) (lf 1368227)) (node (lf 1400987) (lf 819749698637578284) (lf 1400987) (lf 1400987)) (node (lf 5973401685) (lf 1130484879725854732) (lf 5973401685) (lf 5973401685)) (node (lf 139104664461525) (lf 9002902895471056437256) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1597587) (lf 3293443) (lf 108861046964236) (lf 1597587)) (node (lf 97318390292621) (lf 954868685058244672) (lf 135253218738246) (lf 97318390292621)) (node (lf 8412670172895966150788) (lf 1116988373556199470) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 1130538756467507222) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217805837) (lf 3359035) (lf 1098992667818098768) (lf 42334217805837)) (node (lf 16174817457) (lf 1117010366271782998) (lf 16174817457) (lf 16174817457)) (node (lf 59928820162629) (lf 9150666024534118629430) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 1130537660042870852) (lf 16040943787) (lf 16040943787))) (node (node (lf 118209782145159) (lf 3244397) (lf 7231952421693516349462) (lf 118209782145159)) (node (lf 9076653869361651925142) (lf 7822320292945868685340) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135158293) (lf 1135019264740130892) (lf 64327135158293) (lf 64327135158293)) (node (lf 13577312604388730732592) (lf 78074453098504) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 125906229436549) (lf 918841537910636588) (lf 107763951239216) (lf 125906229436549)) (node (lf 12953559221) (lf 7896125292435443646508) (lf 12953559221) (lf 12953559221)) (node (lf 1827027) (lf 1130533258238197772) (lf 1827027) (lf 1827027)) (node (lf 69826975162423) (lf 135249057988616) (lf 69826975162423) (lf 69826975162423)))) (node (node (node (lf 10000375941) (lf 3391763) (lf 1062930885450235924) (lf 10000375941)) (node (lf 8707709976289488486540) (lf 918844288233209928) (lf 15972810840) (lf 8707709976289488486540)) (node (lf 57729259987013) (lf 8855337974269622157364) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 936839992360697894) (lf 7449927751) (lf 7449927751))) (node (node (lf 95667109314694) (lf 3342661) (lf 6789077440436839301140) (lf 95667109314694)) (node (lf 64324987297813) (lf 1135043456478969976) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912724033677) (lf 7896161332227578953792) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 114359611883600) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5973155849) (lf 3187075) (lf 114359276273686) (lf 5973155849)) (node (lf 12416639157) (lf 8855401011470265925660) (lf 12416639157) (lf 12416639157)) (node (lf 121510330671253) (lf 1117024657439916144) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085497268139327664) (lf 7674521149379438624776) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11879637157) (lf 918841538044854318) (lf 134152230699056) (lf 11879637157)) (node (lf 516151) (lf 1080958477025542188) (lf 516151) (lf 516151)) (node (lf 8389369885) (lf 107762542559300) (lf 8389369885) (lf 8389369885)) (node (lf 2039929) (lf 6051198665889813790732) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13355786375) (lf 3490079) (lf 11141234726) (lf 13355786375)) (node (lf 96218744414351) (lf 109962102554696) (lf 96218744414351) (lf 96218744414351)) (node (lf 57729796874249) (lf 963869284760207412) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 96767425839152) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 3391829) (lf 7231952420594004721684) (lf 12013707411)) (node (lf 134702859460757) (lf 9150359765465805717532) (lf 134702859460757) (lf 134702859460757)) (node (lf 183625824469062) (lf 7896125307828606435400) (lf 183625824469062) (lf 183625824469062)) (node (lf 9298226494919463764140) (lf 2056280) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12684861589) (lf 774704900767768604) (lf 108862657576996) (lf 12684861589)) (node (lf 1007679) (lf 8855220876281263800364) (lf 1007679) (lf 1007679)) (node (lf 12618104419557713788950) (lf 891797947497889800) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 66528305913909) (lf 96766150443016) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12416589961) (lf 918833285130903604) (lf 127555697705016) (lf 12416589961)) (node (lf 1441187618913452080) (lf 7379562416274619760686) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 942181) (lf 2056334) (lf 942181) (lf 942181)) (node (lf 136905775456441) (lf 9076473701182937939980) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 1138821) (lf 114852565098911132447113276) (lf 8707691942095406694412) (lf 1138821)) (node (lf 1417261) (lf 963877534855512118) (lf 936857580050448454) (lf 1417261)) (node (lf 97926681079912863791333380) (lf 8855392014166615818286) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8929278100447367282850) (lf 1130504671606538262) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476787339) (lf 3457327) (lf 891820487888912452) (lf 11476787339)) (node (lf 7583703085) (lf 1080980469741125716) (lf 7583703085) (lf 7583703085)) (node (lf 1044949476249731208) (lf 7896125297933001785398) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638241481) (lf 1130538758749208632) (lf 15638241481) (lf 15638241481))) (node (node (lf 954862087049461892) (lf 3195235) (lf 135249863294996) (lf 954862087049461892)) (node (lf 105015777091751) (lf 7379517370382741323804) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704933395) (lf 8855392030659290234956) (lf 5704933395) (lf 5704933395)) (node (lf 1974385) (lf 7674476113383164837896) (lf 1974385) (lf 1974385))) (node (node (lf 10773348927599370608674) (lf 1116978477548462108) (lf 130853024677926) (lf 10773348927599370608674)) (node (lf 1548349) (lf 7896071249239915102252) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 1130493675819008012) (lf 8120901717) (lf 8120901717)) (node (lf 9298276040563618513076) (lf 8707800026287440527368) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1062926485121859596) (lf 1409359877)) (node (lf 103915728511141) (lf 1080969474624847936) (lf 1107999865461997648) (lf 103915728511141)) (node (lf 98531217821732469624815622) (lf 8855256909476329340980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 1130500274499485732) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049477) (lf 3277117) (lf 129751902421080) (lf 95118293049477)) (node (lf 7717969971) (lf 117658683949142) (lf 7717969971) (lf 7717969971)) (node (lf 100344827939109294114947140) (lf 1116992771602710582) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478797) (lf 936857584546742342) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 963870385950048390) (lf 3482023) (lf 8560117995003019984918) (lf 963870385950048390)) (node (lf 1515577) (lf 9298059818845317169180) (lf 1515577) (lf 1515577)) (node (lf 64327403610133) (lf 9298239993616737894484) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192074449) (lf 9530572808) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10847144912193109418018) (lf 963864884029186092) (lf 9076689893756261417008) (lf 10847144912193109418018)) (node (lf 12685058221) (lf 918828890439909420) (lf 12685058221) (lf 12685058221)) (node (lf 1728715) (lf 10403020812) (lf 1728715) (lf 1728715)) (node (lf 136905775538359) (lf 747675612864626700) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 13221666949) (lf 3490073) (lf 828744804338171926) (lf 13221666949)) (node (lf 26941189349415) (lf 963880277192015939) (lf 129757942218856) (lf 26941189349415)) (node (lf 44535120453641) (lf 7822338320538517733428) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 1130533259983028262) (lf 6912794663) (lf 6912794663))) (node (node (lf 3288440841) (lf 3342663) (lf 82473304375316) (lf 3288440841)) (node (lf 101716973740197) (lf 138549404876924) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898132676) (lf 954868682575216704) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823917) (lf 1071971070926241872) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1261056277933637640) (lf 3416479) (lf 127553416003606) (lf 1261056277933637640)) (node (lf 16711622839) (lf 9150666010240467468316) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269653364884) (lf 96767426125872) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662547) (lf 7305649318299359805448) (lf 16443662547) (lf 16443662547))) (node (node (lf 12416589991) (lf 963865983540813870) (lf 107764488110136) (lf 12416589991)) (node (lf 1040447) (lf 7379508373079091216430) (lf 1040447) (lf 1040447)) (node (lf 1810589) (lf 114359612325968) (lf 1810589) (lf 1810589)) (node (lf 66528440295513) (lf 7674512144379207122956) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 11208417415) (lf 3227941) (lf 936845489046421552) (lf 11208417415)) (node (lf 131404458745999) (lf 954875276826345539) (lf 131404458745999) (lf 131404458745999)) (node (lf 99135754527527676485861384) (lf 9298276004821570879540) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282196226605860044900) (lf 1130533260654116912) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 14161436819) (lf 3359063) (lf 101165002326036) (lf 14161436819)) (node (lf 9002857885867424759956) (lf 6715398554930970476572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7583965261) (lf 918844283602698312) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574767) (lf 16846225512) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 19193643030) (lf 819744752848519196) (lf 130852890460196) (lf 19193643030)) (node (lf 11585104751533025017898) (lf 7379508371979579588652) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 118211661586583) (lf 137997836812296) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028083) (lf 8560117987306438590472) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 828759099600830600) (lf 963869282075697204) (lf 135252279214136) (lf 828759099600830600)) (node (lf 12953559217) (lf 8855301942174068244526) (lf 12953559217) (lf 12953559217)) (node (lf 942187) (lf 1130494775867523092) (lf 942187) (lf 942187)) (node (lf 136905708437688) (lf 738667310608580620) (lf 136905708437688) (lf 136905708437688))))) (node (node (node (node (lf 1138823) (lf 1139548160517701820) (lf 8560172032700990390284) (lf 1138823)) (node (lf 59926672416805) (lf 1116999922186387510) (lf 9076734941847163109446) (lf 59926672416805)) (node (lf 125907840344261) (lf 8855401021365870575662) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 1130517865746268182) (lf 7047258181) (lf 7047258181))) (node (node (lf 1946263563) (lf 3391797) (lf 936857583674327110) (lf 1946263563)) (node (lf 106114751783085) (lf 1135023665269669972) (lf 106114751783085) (lf 106114751783085)) (node (lf 5167996939) (lf 918834387998048310) (lf 5167996939) (lf 5167996939)) (node (lf 16712016073) (lf 1130512371275055172) (lf 16712016073) (lf 16712016073))) (node (node (lf 3691175955) (lf 3178857) (lf 91269531746326) (lf 3691175955)) (node (lf 135802102669479) (lf 8855256896282189807644) (lf 135802102669479) (lf 135802102669479)) (node (lf 16309215443) (lf 9150548943038434689100) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 666610819303374856) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12148121765) (lf 107212853723164) (lf 7674674293757002055728) (lf 12148121765)) (node (lf 8389140541) (lf 7527172396562072010796) (lf 8389140541) (lf 8389140541)) (node (lf 761931) (lf 1130504670935449612) (lf 761931) (lf 761931)) (node (lf 9298276040562678857908) (lf 1107960283043397640) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 4630618117) (lf 3391755) (lf 129751768203276) (lf 4630618117)) (node (lf 130304812916909) (lf 1116998268757762112) (lf 129756331606096) (lf 130304812916909)) (node (lf 1035945575462789314) (lf 7896071253637961613364) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547813) (lf 1130533259848810532) (lf 16443547813) (lf 16443547813))) (node (node (lf 774704907278172292) (lf 3440961) (lf 1108013061212389480) (lf 774704907278172292)) (node (lf 12282388627) (lf 1117024657037197379) (lf 12282388627) (lf 12282388627)) (node (lf 100344827939109294114897932) (lf 7896107289032050409536) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792429645) (lf 1130531063107223622) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 3825393685) (lf 3277173) (lf 107762206408726) (lf 3825393685)) (node (lf 66524816023607) (lf 8855355975473992138780) (lf 66524816023607) (lf 66524816023607)) (node (lf 102762089264516544363790356) (lf 1135023662786642004) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856689) (lf 666607517547266056) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11745419399) (lf 1135001675037114412) (lf 1044931877553242160) (lf 11745419399)) (node (lf 16980091053) (lf 9298113870836938735660) (lf 16980091053) (lf 16980091053)) (node (lf 1663131) (lf 85222218645526) (lf 1663131) (lf 1663131)) (node (lf 135805995245751) (lf 936826797214531596) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2617319431) (lf 3440925) (lf 1044917586452348950) (lf 2617319431)) (node (lf 11142328850567662002218) (lf 1080973874818842696) (lf 130857722298476) (lf 11142328850567662002218)) (node (lf 48933703852101) (lf 918833288486420532) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638257831) (lf 16845684774) (lf 15638257831) (lf 15638257831))) (node (node (lf 149536802701320) (lf 3457357) (lf 6789194534027151147028) (lf 149536802701320)) (node (lf 134702322573461) (lf 6641602571436743295004) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854109071898083468) (lf 963875881829974080) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 13959913552) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1269899) (lf 3539325) (lf 135249997512726) (lf 1269899)) (node (lf 16711688377) (lf 1116978477951549468) (lf 16711688377) (lf 16711688377)) (node (lf 1761367) (lf 698140414741495816) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 7305658325498614562824) (lf 16309182643) (lf 16309182643))) (node (node (lf 15637880999) (lf 1135002774548742190) (lf 936849883469054008) (lf 15637880999)) (node (lf 105565935550638) (lf 9150395804158429397038) (lf 105565935550638) (lf 105565935550638)) (node (lf 16980353229) (lf 138004279705704) (lf 16980353229) (lf 16980353229)) (node (lf 66528306077753) (lf 9076464693983683182604) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 73735) (lf 3162407) (lf 1107982274886811696) (lf 73735)) (node (lf 8781505959783715651726) (lf 1080976071694614604) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 128107132035271) (lf 7896071254737473241142) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282196226605860028488) (lf 1130538758212337712) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 3557007381) (lf 3490135) (lf 108861583835156) (lf 3557007381)) (node (lf 1499191) (lf 8855220867485170778140) (lf 1499191) (lf 1499191)) (node (lf 925777) (lf 954873080621727816) (lf 925777) (lf 925777)) (node (lf 7449960495) (lf 16846258284) (lf 7449960495) (lf 7449960495))) (node (node (lf 19193643030) (lf 900805692213452828) (lf 792724799788285990) (lf 19193643030)) (node (lf 1548443) (lf 9150395803058917769260) (lf 1548443) (lf 1548443)) (node (lf 135804653068439) (lf 1130534357481406472) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664576181) (lf 882780299661443080) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1044936280432230536) (lf 98966986276916) (lf 108864805060676) (lf 1044936280432230536)) (node (lf 581699) (lf 7527172397661583638574) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 882790749048438804) (lf 1990885) (lf 1990885)) (node (lf 2056315) (lf 7305658327697637818380) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1204363) (lf 14093884496544902529086) (lf 8560181039900245147660) (lf 1204363)) (node (lf 90673421184014633310388236) (lf 900825489529700416) (lf 127556637229126) (lf 90673421184014633310388236)) (node (lf 8412670172896167502018) (lf 9150666020136072118318) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693605) (lf 1130531059885998102) (lf 7315693605) (lf 7315693605))) (node (node (lf 5167489029) (lf 3408183) (lf 13288718406) (lf 5167489029)) (node (lf 132504104607919) (lf 1080981565829988387) (lf 132504104607919) (lf 132504104607919)) (node (lf 1053954476615417994) (lf 8855401025763917086774) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960235) (lf 1130531062973005892) (lf 16040960235) (lf 16040960235))) (node (node (lf 5838921751) (lf 3309929) (lf 792716003695263766) (lf 5838921751)) (node (lf 135802505322647) (lf 7527136358968959959068) (lf 135802505322647) (lf 135802505322647)) (node (lf 1744981) (lf 9298239989218691383372) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 828740405889007624) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 15369412773) (lf 864785697394393132) (lf 101166881374256) (lf 15369412773)) (node (lf 4094009373) (lf 9150485875051465343020) (lf 4094009373) (lf 4094009373)) (node (lf 1810643) (lf 85221547114508) (lf 1810643) (lf 1810643)) (node (lf 69827109511223) (lf 9003074032256896827400) (lf 69827109511223) (lf 69827109511223)))) (node (node (node (lf 9463472261) (lf 3457297) (lf 792714907807514644) (lf 9463472261)) (node (lf 130304812884109) (lf 105561572532288) (lf 135253889826896) (lf 130304812884109)) (node (lf 1035945575395639430) (lf 864790092957876276) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 1130504672680280102) (lf 7986815079) (lf 7986815079))) (node (node (lf 7527046286980775231620) (lf 3547567) (lf 16375726196) (lf 7527046286980775231620)) (node (lf 1482805) (lf 1135039060579942512) (lf 1482805) (lf 1482805)) (node (lf 130305886871749) (lf 900825487046672448) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 1130537660177088582) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5973155863) (lf 3342711) (lf 936831191771381782) (lf 5973155863)) (node (lf 8120639541) (lf 8855392004271011168284) (lf 8120639541) (lf 8120639541)) (node (lf 134704470319301) (lf 9298276023513268551766) (lf 134704470319301) (lf 134704470319301)) (node (lf 1085498367919587504) (lf 6124994647185017716744) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 15503515783) (lf 864786796906020910) (lf 127555160834096) (lf 15503515783)) (node (lf 4362592303) (lf 9298122878036193493036) (lf 4362592303) (lf 4362592303)) (node (lf 8389369941) (lf 137999850520614) (lf 8389369941) (lf 8389369941)) (node (lf 1117028513516011702) (lf 1071934786035892236) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 4765048839) (lf 3359007) (lf 792723703900536868) (lf 4765048839)) (node (lf 105015240155303) (lf 1117002671837872200) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933166948361) (lf 9298113875234985246772) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 891809493645049904) (lf 16577781959) (lf 16577781959))) (node (node (lf 1225023082331209736) (lf 3408207) (lf 8707655917696434176020) (lf 1225023082331209736)) (node (lf 101716973625493) (lf 7527046286976412385308) (lf 101716973625493) (lf 101716973625493)) (node (lf 1504262754050588742) (lf 9298276011418640646208) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 9298240007368016167116) (lf 138004682096728) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1279072875734867988) (lf 3441023) (lf 96768029491236) (lf 1279072875734867988)) (node (lf 499755) (lf 7379481350381815316524) (lf 499755) (lf 499755)) (node (lf 65426781003847) (lf 792718755695558664) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329415253) (lf 6789194527430081380360) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 15637815461) (lf 819754099167117364) (lf 114361557975096) (lf 15637815461)) (node (lf 11806208975238779568176) (lf 7896026214343152943150) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827025) (lf 138005085012084) (lf 1827025) (lf 1827025)) (node (lf 13872496543863466033208) (lf 6789077436038792790028) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 13490004103) (lf 3326247) (lf 936849887092932664) (lf 13490004103)) (node (lf 35737416622125) (lf 1117004865827602499) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912455598217) (lf 7527172402059630149686) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835915977) (lf 1130511270958104632) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 99516339626131) (lf 3359067) (lf 9002947938064399990804) (lf 99516339626131)) (node (lf 65424633159703) (lf 7379508363183486566428) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432137) (lf 963880279876485192) (lf 14027432137) (lf 14027432137)) (node (lf 132507192090799) (lf 16846274670) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 319523) (lf 954852741669879836) (lf 107763280150566) (lf 319523)) (node (lf 1564827) (lf 7527091331768779194412) (lf 1564827) (lf 1564827)) (node (lf 1108007568553951382) (lf 16845438984) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104933028021) (lf 7674737322161552801800) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7181017131) (lf 900819985864613942) (lf 1044942872669519940) (lf 7181017131)) (node (lf 1630403) (lf 9150485876150976970798) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 137998642118676) (lf 1990887) (lf 1990887)) (node (lf 1007723) (lf 6789194529629104635916) (lf 1007723) (lf 1007723)))))) (node (node (node (node (node (lf 548871) (lf 14020088513050675347516) (lf 9076590794773249785868) (lf 548871)) (node (lf 15772016811) (lf 954863182198366262) (lf 130855037943876) (lf 15772016811)) (node (lf 55531042086981) (lf 9150503890549486485550) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925283) (lf 792718756635082774) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 3522861) (lf 1098979473678565432) (lf 9597722763)) (node (lf 7583703087) (lf 112158642372675) (lf 7583703087) (lf 7583703087)) (node (lf 8560226109437932765320) (lf 9298059833138968330294) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145189) (lf 1130533261190987832) (lf 16175145189) (lf 16175145189))) (node (node (lf 810733704834072708) (lf 3318163) (lf 127553281785876) (lf 810733704834072708)) (node (lf 101717107957927) (lf 9150395794262824747036) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728595) (lf 1117002667207360584) (lf 1728595) (lf 1728595)) (node (lf 131957436268718) (lf 5460866824533992112136) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 1400995) (lf 1080949679992627228) (lf 114360350015526) (lf 1400995)) (node (lf 2056363) (lf 7379562415175108132908) (lf 2056363) (lf 2056363)) (node (lf 5973401673) (lf 698140415009931276) (lf 5973401673) (lf 5973401673)) (node (lf 139104664461493) (lf 108860778528776) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 936825694213242892) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 954868679756505152) (lf 1044949469739286608) (lf 130304007577771)) (node (lf 1630279) (lf 1135002772065714222) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 10403102742) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293049483) (lf 3391803) (lf 1107999867072856144) (lf 95118293049483)) (node (lf 1080969475564880044) (lf 1117010363385823299) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 44535388872717) (lf 9298239977124063477814) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 1130538759554515012) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100065692762246) (lf 3285391) (lf 7305739397988488773654) (lf 100065692762246)) (node (lf 9076626847213796245654) (lf 7896107269240841109532) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51133264076869) (lf 8855401042256591503444) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507192107241) (lf 1062927586512699400) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8412526040113556504708) (lf 954857689941966892) (lf 7674737344151785357360) (lf 8412526040113556504708)) (node (lf 12953559213) (lf 8855355984270085161004) (lf 12953559213) (lf 12953559213)) (node (lf 1827019) (lf 1130534357749841932) (lf 1827019) (lf 1827019)) (node (lf 69826975031351) (lf 666610819571810316) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11074117765) (lf 3375385) (lf 1071938084704993300) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 954873077803057219) (lf 16375513176) (lf 8707709974640019669132)) (node (lf 40136939708425) (lf 9150485879449511854132) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 1130517866820010022) (lf 7449927719) (lf 7449927719))) (node (node (lf 11678113930) (lf 3162439) (lf 7674521155976508391444) (lf 11678113930)) (node (lf 93089501971846011145191444) (lf 1135043453861691459) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130306155323533) (lf 8855392024062220468288) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 138002668650576) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1261038683465875464) (lf 3219847) (lf 1107967979624792086) (lf 1261038683465875464)) (node (lf 136901614297269) (lf 9150548916650155622428) (lf 136901614297269) (lf 136901614297269)) (node (lf 134704470204565) (lf 1135039055949430896) (lf 134704470204565) (lf 134704470204565)) (node (lf 1990771) (lf 675614716802023432) (lf 1990771) (lf 1990771))) (node (node (lf 12416508069) (lf 954858789453594670) (lf 135251742343216) (lf 12416508069)) (node (lf 8523341879) (lf 9298276000423524368428) (lf 8523341879) (lf 8523341879)) (node (lf 1810645) (lf 138001863786564) (lf 1810645) (lf 1810645)) (node (lf 66528440393833) (lf 6493920523659648335884) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 10134610055) (lf 3522847) (lf 828759097989333040) (lf 10134610055)) (node (lf 105015105872015) (lf 109959619084355) (lf 105015105872015) (lf 105015105872015)) (node (lf 57730333745161) (lf 9150666023434607001652) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243913) (lf 138000521166896) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14161191059) (lf 3424597) (lf 828743701202665492) (lf 14161191059)) (node (lf 134702322458773) (lf 9297933718055750565916) (lf 134702322458773) (lf 134702322458773)) (node (lf 183625824419910) (lf 8855355999663247949896) (lf 183625824419910) (lf 183625824419910)) (node (lf 9298240007367613317292) (lf 1130533264412213352) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12684861581) (lf 774708756574732316) (lf 114360215797796) (lf 12684861581)) (node (lf 417835) (lf 9150368781461153497132) (lf 417835) (lf 417835)) (node (lf 12618104419557713690646) (lf 1130512367248523272) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 68727329169461) (lf 7231952413996934955016) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15637881009) (lf 918841538447507508) (lf 129754720993336) (lf 15637881009)) (node (lf 12953575609) (lf 7527136368864564609070) (lf 12953575609) (lf 12953575609)) (node (lf 827459) (lf 698140415546802196) (lf 827459) (lf 827459)) (node (lf 136905641238713) (lf 82472767504396) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1204357) (lf 1139548161054703836) (lf 101164465455116) (lf 1204357)) (node (lf 26941055131685) (lf 1080963977066709046) (lf 8560226107782356140102) (lf 26941055131685)) (node (lf 97926681115941660810297348) (lf 9150539919346505515054) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 882790749182656534) (lf 1876069) (lf 1876069))) (node (node (lf 13624270987) (lf 3506479) (lf 107761669701700) (lf 13624270987)) (node (lf 7583834161) (lf 1080980466318344259) (lf 7583834161) (lf 7583834161)) (node (lf 1663051) (lf 8855355989767643299894) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 12349300792) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7822230220957683957892) (lf 3228003) (lf 90170020102166) (lf 7822230220957683957892)) (node (lf 105015777091735) (lf 7527091322972686172188) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430150867) (lf 9150539935839179931724) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 630578720528236552) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10773348923200854310916) (lf 1134996726765027356) (lf 134151559610406) (lf 10773348923200854310916)) (node (lf 4362575925) (lf 8855301941074556616748) (lf 4362575925) (lf 4362575925)) (node (lf 8120901705) (lf 1130494775330652172) (lf 8120901705) (lf 8120901705)) (node (lf 9298276040563618382004) (lf 114358336749576) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 1107962482066653196) (lf 2483101701)) (node (lf 97318390243469) (lf 1080969471201927232) (lf 13959364688) (lf 97318390243469)) (node (lf 127008023060679) (lf 9150404814656219037748) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 1130504672546062372) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093893) (lf 3350935) (lf 130851414065240) (lf 112710479093893)) (node (lf 12282405043) (lf 117656200593475) (lf 12282405043) (lf 12282405043)) (node (lf 100344237589254090412032012) (lf 1135007170112225334) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 1130517868967493702) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117659959222406) (lf 3539313) (lf 9076626829067826954262) (lf 117659959222406)) (node (lf 35737953558581) (lf 900805695837372444) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327672045637) (lf 1080980467258097748) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192074417) (lf 5534689829625983565832) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10847144907794593103878) (lf 1080958479508570156) (lf 108863462883376) (lf 10847144907794593103878)) (node (lf 12685058205) (lf 7896161321232462676012) (lf 12685058205) (lf 12685058205)) (node (lf 2056403) (lf 16845471756) (lf 2056403) (lf 2056403)) (node (lf 136905775440087) (lf 792711609138413580) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 13221798021) (lf 3522841) (lf 891795199121473558) (lf 13221798021)) (node (lf 61026184060967) (lf 963880284506996808) (lf 130857453863016) (lf 61026184060967)) (node (lf 57730333745223) (lf 7896125296833490157620) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040927463) (lf 1130534359494672422) (lf 16040927463) (lf 16040927463))) (node (node (lf 5435924489) (lf 3457353) (lf 9002749779680795328532) (lf 5435924489)) (node (lf 101716973740181) (lf 138546921832515) (lf 101716973740181) (lf 101716973740181)) (node (lf 8117504253868195217548) (lf 8855401031261475225664) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091597) (lf 1130534362313244752) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1261056277933621256) (lf 3441021) (lf 129752439291926) (lf 1261056277933621256)) (node (lf 12953526453) (lf 9298239962830412316700) (lf 12953526453) (lf 12953526453)) (node (lf 1098995421161226388) (lf 698134917183275016) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662515) (lf 738665111585325064) (lf 16443662515) (lf 16443662515))) (node (node (lf 11879637129) (lf 1080959579020197934) (lf 891813887195267128) (lf 11879637129)) (node (lf 12953575607) (lf 7527082325669036064814) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 10403037272) (lf 14832804045) (lf 14832804045)) (node (lf 66528440295481) (lf 666609716570521612) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 13355901063) (lf 3260709) (lf 96766553423920) (lf 13355901063)) (node (lf 7010555477762724118670) (lf 954875284275494988) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912455614661) (lf 1116991672091082804) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960349040712) (lf 1071953478740197424) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7748434236364146507923) (lf 3408215) (lf 9002893894868871446548) (lf 7748434236364146507923)) (node (lf 9002839869819446395028) (lf 7379481341585722294300) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 663629) (lf 7896161336625625464904) (lf 663629) (lf 663629)) (node (lf 7584210991) (lf 1130534364192292972) (lf 7584210991) (lf 7584210991))) (node (node (lf 2342934) (lf 819740898585133084) (lf 134151425392676) (lf 2342934)) (node (lf 1564861) (lf 7527082324569524437036) (lf 1564861) (lf 1564861)) (node (lf 135804116164759) (lf 1044920334828765192) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641320661) (lf 101164197019656) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1044936280432230564) (lf 1080962877555081268) (lf 7674737355146901635140) (lf 1044936280432230564)) (node (lf 12953526449) (lf 9150449847353957941294) (lf 12953526449) (lf 12953526449)) (node (lf 106994141370981130044981282) (lf 1130500273425743892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1121531563521933496) (lf 8707601870102859120652) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1204359) (lf 9335178535360133824700) (lf 8707745985290935238668) (lf 1204359)) (node (lf 59926672416781) (lf 1135007172595253302) (lf 114362497499206) (lf 59926672416781)) (node (lf 112713432342661) (lf 9150548926545760272430) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 85222218203158) (lf 7047258149) (lf 7047258149))) (node (node (lf 3020005387) (lf 3424565) (lf 108861181329478) (lf 3020005387)) (node (lf 132503030849709) (lf 1135023662652096579) (lf 132503030849709) (lf 132503030849709)) (node (lf 15772262603) (lf 8855392018564662329398) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579048063176) (lf 936856485035114564) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5838659603) (lf 3211625) (lf 6789194535126662774806) (lf 5838659603)) (node (lf 135802102669463) (lf 9150404801462079504412) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430134419) (lf 9298122895628379537484) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913457) (lf 675618018558132232) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11611185285) (lf 783720904101576748) (lf 828759094365454384) (lf 11611185285)) (node (lf 4094074925) (lf 7822320301741961707564) (lf 4094074925) (lf 4094074925)) (node (lf 680011) (lf 1130511268005314572) (lf 680011) (lf 680011)) (node (lf 2023543) (lf 9127526408) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483200005) (lf 3490059) (lf 130851279847436) (lf 2483200005)) (node (lf 130304007577741) (lf 1135012670153392192) (lf 9076870055333542608976) (lf 130304007577741)) (node (lf 963880284776317062) (lf 8855301945472603127860) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15369543845) (lf 1130537657895387172) (lf 15369543845) (lf 15369543845))) (node (node (lf 918820095354028164) (lf 3473729) (lf 15570419816) (lf 918820095354028164)) (node (lf 16308953267) (lf 1117024662070427760) (lf 16308953267) (lf 16308953267)) (node (lf 114912724082885) (lf 8855337980866691924032) (lf 114912724082885) (lf 114912724082885)) (node (lf 68726792233005) (lf 1130533262130511942) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 5972877333) (lf 3309941) (lf 7674737329858134196246) (lf 5972877333)) (node (lf 8120639543) (lf 9150503880653881835548) (lf 8120639543) (lf 8120639543)) (node (lf 102762974726248130400632852) (lf 9150666042126304673878) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057660081) (lf 8707529810309797806088) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15503581351) (lf 94568939765804) (lf 1071953475720118320) (lf 15503581351)) (node (lf 16980091037) (lf 954857687458938924) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956932425629850) (lf 137998776778774) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 135805189939383) (lf 78074721533964) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4764803079) (lf 3473693) (lf 1071939184216621078) (lf 4764803079)) (node (lf 97318524510375) (lf 1117002666804314147) (lf 135255768875116) (lf 97318524510375)) (node (lf 57729796874309) (lf 7896161325630509187124) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 1130504673351368752) (lf 16577847527) (lf 16577847527))) (node (node (lf 149538950184968) (lf 3490125) (lf 7305703368091958116372) (lf 149538950184968)) (node (lf 103916265447589) (lf 6715389547731715719196) (lf 103916265447589) (lf 103916265447589)) (node (lf 7449747531) (lf 9150666030031676768320) (lf 7449747531) (lf 7449747531)) (node (lf 139104127590573) (lf 16846028880) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1286173) (lf 3359103) (lf 91270471270436) (lf 1286173)) (node (lf 1116998273120780468) (lf 1134992876461064220) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 65426915254343) (lf 1130485978969063432) (lf 65426915254343) (lf 65426915254343)) (node (lf 9224480056519836713138) (lf 747672310840082440) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15637733513) (lf 1135002771931029550) (lf 8560226100085774745656) (lf 15637733513)) (node (lf 1581121) (lf 810743598894448686) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 138004548141164) (lf 14832738461) (lf 14832738461)) (node (lf 66528305946681) (lf 81373255860236) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 73733) (lf 3211559) (lf 11812323376) (lf 73733)) (node (lf 8781505959783715618958) (lf 1080976068271767619) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912455614601) (lf 8855301946572114755638) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803303) (lf 11812429872) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5704491029) (lf 3539287) (lf 936830092259754004) (lf 5704491029)) (node (lf 31339772698647) (lf 9150368772665060474908) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436448841) (lf 8855401035659521736776) (lf 5436448841) (lf 5436448841)) (node (lf 8523735143) (lf 1130537662861443182) (lf 8523735143) (lf 8523735143))) (node (node (lf 1581213) (lf 900827138327379996) (lf 9076590809066900946982) (lf 1581213)) (node (lf 2056381) (lf 9297969755648862617644) (lf 2056381) (lf 2056381)) (node (lf 135804116066455) (lf 1130537656016338952) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706483601589) (lf 8560172030501967134728) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1044936280432214152) (lf 98964502765620) (lf 936856480538820676) (lf 1044936280432214152)) (node (lf 614467) (lf 7822320302841473335342) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 1130511268542185492) (lf 1876163) (lf 1876163)) (node (lf 1024123) (lf 747674509863337996) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1335435) (lf 3187075) (lf 8707754992490189996044) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 900825483422752832) (lf 129755660517446) (lf 90673421238059478307651596)) (node (lf 7822338331541218279556) (lf 9298239972726016966702) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7852564549) (lf 1130533258909286422) (lf 7852564549) (lf 7852564549))) (node (node (lf 3020136461) (lf 3424567) (lf 114358739468368) (lf 3020136461)) (node (lf 12953460909) (lf 1080981569252753494) (lf 12953460909) (lf 12953460909)) (node (lf 1679437) (lf 9150548930943806783542) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 1130533261996294212) (lf 15906726091) (lf 15906726091))) (node (node (lf 3691175955) (lf 3342697) (lf 9002803823975835500566) (lf 3691175955)) (node (lf 135801968320663) (lf 8855301932278463594524) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972369477) (lf 1080976069211586636) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129454063665) (lf 882783601417551880) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 15369281669) (lf 900814488306286627) (lf 7674728336952530599984) (lf 15369281669)) (node (lf 8389107757) (lf 9298059827641410191404) (lf 8389107757) (lf 8389107757)) (node (lf 1810635) (lf 137998105247756) (lf 1810635) (lf 1810635)) (node (lf 66528440148023) (lf 129751499767816) (lf 66528440148023) (lf 66528440148023)))) (node (node (node (lf 10000343173) (lf 3490065) (lf 828743704826544148) (lf 10000343173)) (node (lf 6936768500368374268044) (lf 107215269642304) (lf 1062977062656868440) (lf 6936768500368374268044)) (node (lf 1646665) (lf 7527172400960118521908) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 1130511269750145062) (lf 7047274567) (lf 7047274567))) (node (node (lf 918828892453707908) (lf 3178821) (lf 16509943926) (lf 918828892453707908)) (node (lf 31339638464533) (lf 131952335110256) (lf 31339638464533) (lf 31339638464533)) (node (lf 112713566560397) (lf 7896125303430559924288) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 1130538759688732742) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3825377289) (lf 3424633) (lf 8560226081394077073430) (lf 3825377289)) (node (lf 8120705081) (lf 9150539909450900865052) (lf 8120705081) (lf 8120705081)) (node (lf 117112149942421) (lf 1117010363788755030) (lf 117112149942421) (lf 117112149942421)) (node (lf 8892402629997261095088) (lf 6493929528659879837704) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 100617059360903) (lf 900815593925050414) (lf 8781713125362212110384) (lf 100617059360903)) (node (lf 532543) (lf 963864886713696300) (lf 532543) (lf 532543)) (node (lf 6241820701) (lf 96767426281520) (lf 6241820701) (lf 6241820701)) (node (lf 9150697582724241866934) (lf 1098956383800164364) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 9597689991) (lf 3408159) (lf 11007016996) (lf 9597689991)) (node (lf 105015240155279) (lf 1135017065582231619) (lf 105015240155279) (lf 105015240155279)) (node (lf 57729259970569) (lf 8855401024664405458996) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 1130512369932877872) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 3457359) (lf 8781442893991406600212) (lf 1543675923)) (node (lf 134702591025317) (lf 7822194192156302082076) (lf 134702591025317) (lf 134702591025317)) (node (lf 183623811153990) (lf 1116998269160849472) (lf 183623811153990) (lf 183623811153990)) (node (lf 9298240007368016167084) (lf 138005084799064) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1279072875734867980) (lf 3473791) (lf 101166076067876) (lf 1279072875734867980)) (node (lf 1007677) (lf 7527055302971760164908) (lf 1007677) (lf 1007677)) (node (lf 65426780905495) (lf 1130504670667014152) (lf 65426780905495) (lf 65426780905495)) (node (lf 64329148440629) (lf 7231916385199915925512) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 12416491657) (lf 864790095440904244) (lf 1044936275599753272) (lf 12416491657)) (node (lf 1441187619047702584) (lf 8855256906177794457646) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810641) (lf 138005219229814) (lf 1810641) (lf 1810641)) (node (lf 13872496542763149099064) (lf 7305586270103599759372) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 13490004101) (lf 3375405) (lf 101164599935032) (lf 13490004101)) (node (lf 3288719405) (lf 1135019267223158860) (lf 3288719405) (lf 3288719405)) (node (lf 128106595131529) (lf 7822320307239519846454) (lf 128106595131529) (lf 128106595131529)) (node (lf 16712016103) (lf 1130512370469748792) (lf 16712016103) (lf 16712016103))) (node (node (lf 117108525670547) (lf 3391835) (lf 114359142055956) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 7527082315773431414812) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 132505178579145) (lf 9150666034429723279432) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058031) (lf 1130538762775740532) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 352291) (lf 954848888547205148) (lf 7674737338654227218470) (lf 352291)) (node (lf 2056383) (lf 7896026213243641315372) (lf 2056383) (lf 2056383)) (node (lf 1108003719927611542) (lf 85221681758220) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641205973) (lf 891787498916200456) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11745468587) (lf 900827140072210486) (lf 1107993268392230980) (lf 11745468587)) (node (lf 1663171) (lf 9298059828740921819182) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 1130537656821645332) (lf 1892547) (lf 1892547)) (node (lf 2072827) (lf 7305703363693911605260) (lf 2072827) (lf 2072827)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 14020088513050675216444) (lf 96766418878476) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 963870386754863158) (lf 134153572876356) (lf 15771984011)) (node (lf 46734412128261) (lf 9298077843139431333934) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990851) (lf 1130500273559961622) (lf 1990851) (lf 1990851))) (node (node (lf 11476770955) (lf 3359023) (lf 1107986672933322808) (lf 11476770955)) (node (lf 4362477613) (lf 112163273293900) (lf 4362477613) (lf 4362477613)) (node (lf 1044945627757707400) (lf 900819989488533558) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835899593) (lf 1130534360702631992) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 954848892909928580) (lf 3514795) (lf 130851816718356) (lf 954848892909928580)) (node (lf 101717107957911) (lf 9297969746852769595420) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839167571) (lf 1135017065716875336) (lf 5839167571) (lf 5839167571)) (node (lf 131957436235950) (lf 5534653800828964536328) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1466531) (lf 1080971123422527516) (lf 11140792358) (lf 1466531)) (node (lf 2056347) (lf 7527136367765052981292) (lf 2056347) (lf 2056347)) (node (lf 8120901719) (lf 1130485979237498892) (lf 8120901719) (lf 8120901719)) (node (lf 139104664330421) (lf 936823495189987336) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 1089541) (lf 3350935) (lf 114358605185036) (lf 1089541)) (node (lf 130303739125925) (lf 963875884313002048) (lf 1062963868517204048) (lf 130303739125925)) (node (lf 5839069255) (lf 7084369478396991160372) (lf 5839069255) (lf 5839069255)) (node (lf 15638241477) (lf 16845553686) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479093899) (lf 3506491) (lf 13959807056) (lf 112710479093899)) (node (lf 1466419) (lf 1135024764781297750) (lf 1466419) (lf 1466419)) (node (lf 59928820162573) (lf 1080963974583681078) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941613) (lf 13154607172) (lf 1941613) (lf 1941613))) (node (node (lf 117657878806662) (lf 3375473) (lf 7674674279463350894614) (lf 117657878806662)) (node (lf 9076653869361651826838) (lf 8855337961075482624028) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327403610181) (lf 963886876946251860) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507192107217) (lf 1098956383531728904) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1368103) (lf 954857684640227372) (lf 891809489148756016) (lf 1368103)) (node (lf 12953559197) (lf 9150503889449974857772) (lf 12953559197) (lf 12953559197)) (node (lf 2056415) (lf 1130537656284774412) (lf 2056415) (lf 2056415)) (node (lf 113038991888536552793096246) (lf 675618018826567692) (lf 113038991888536552793096246) (lf 113038991888536552793096246)))) (node (node (node (lf 13221601413) (lf 3408153) (lf 9933275156) (lf 13221601413)) (node (lf 8707709976289488437388) (lf 954873085252239432) (lf 16509747288) (lf 8707709976289488437388)) (node (lf 48933703852103) (lf 9298059832039456702516) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798663) (lf 137999850078246) (lf 7986798663) (lf 7986798663))) (node (node (lf 11678113926) (lf 3211591) (lf 675621313871790100) (lf 11678113926)) (node (lf 93091568025198314593337380) (lf 136350381621368) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130306960629957) (lf 9150539929242110165056) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091621) (lf 1044949473161969744) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1261056275651919880) (lf 3375485) (lf 10067050518) (lf 1261056275651919880)) (node (lf 12953526455) (lf 9298122869240100470812) (lf 12953526455) (lf 12953526455)) (node (lf 1098999269653364932) (lf 1135043453995942008) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986913395) (lf 8707538817509052563464) (lf 7986913395) (lf 7986913395))) (node (node (lf 11208532105) (lf 954858784151855150) (lf 7674728341350577111096) (lf 11208532105)) (node (lf 516143) (lf 1116987274044571692) (lf 516143) (lf 516143)) (node (lf 1810637) (lf 108862054187078) (lf 1810637) (lf 1810637)) (node (lf 66528440393817) (lf 6789068428839538032652) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 882802293517877296) (lf 11208351879)) (node (lf 131404458746023) (lf 109964250038344) (lf 131404458746023) (lf 131404458746023)) (node (lf 99135164195684672269221896) (lf 9298239976024551850036) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642313) (lf 1044931880975925296) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013723795) (lf 3490133) (lf 8560117993903508357140) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 774704906270769180) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 9150503904843137646664) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1130534363923857512) (lf 1957999) (lf 1957999))) (node (node (lf 14832345229) (lf 783715955829489692) (lf 11006574628) (lf 14832345229)) (node (lf 1007667) (lf 9297942734051098345516) (lf 1007667) (lf 1007667)) (node (lf 12618104419007622332438) (lf 936833943771676680) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 112434676557187077582389300) (lf 7305739390291907379208) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 15637815433) (lf 954862087988478004) (lf 130854232637496) (lf 15637815433)) (node (lf 12953575601) (lf 7822284274044454305838) (lf 12953575601) (lf 12953575601)) (node (lf 942183) (lf 1130485979774369812) (lf 942183) (lf 942183)) (node (lf 136905708437736) (lf 6125057699778824273932) (lf 136905708437736) (lf 136905708437736))))) (node (node (node (node (lf 1335429) (lf 1139548161054703804) (lf 7305793435686459179020) (lf 1335429)) (node (lf 59926403964965) (lf 1116992774085738550) (lf 8781587036667273412678) (lf 59926403964965)) (node (lf 97926681115943859833552900) (lf 9298113871936450363438) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 1130511268676403222) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3244337) (lf 1044942875219787844) (lf 7453250302387237781643)) (node (lf 11216124835161333678124) (lf 1080980471888609364) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 630859) (lf 9150503894947532996662) (lf 630859) (lf 630859)) (node (lf 16712081641) (lf 16845832248) (lf 16712081641) (lf 16712081641))) (node (node (lf 954862087519248516) (lf 3260771) (lf 6494001593950499291158) (lf 954862087519248516)) (node (lf 135802505339063) (lf 7822239228152575868956) (lf 135802505339063) (lf 135802505339063)) (node (lf 16309199059) (lf 9298113888429124780108) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946257) (lf 9076428662987640897544) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10773348927598900822020) (lf 1134992876326379548) (lf 7231952435987167510576) (lf 10773348927598900822020)) (node (lf 4362575917) (lf 9150449846254446313516) (lf 4362575917) (lf 4362575917)) (node (lf 12691900403601495457864) (lf 1130500272888872972) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 9150688575524852891828) (lf 1044909887320686600) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 9395961868) (lf 4630585349)) (node (lf 130304007577765) (lf 1080971125838446656) (lf 8707908152260916215888) (lf 130304007577765)) (node (lf 118210990497927) (lf 7379562419573154644020) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676901) (lf 882795697320525860) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 3375425) (lf 135249460641880) (lf 112711552835717)) (node (lf 12148170899) (lf 1117024657037197347) (lf 12148170899) (lf 12148170899)) (node (lf 100344827885064449117683724) (lf 7527172407557188288576) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930605) (lf 108862053744710) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 963870385950048390) (lf 3178869) (lf 101165136543766) (lf 963870385950048390)) (node (lf 3825655861) (lf 7822338307344378200092) (lf 3825655861) (lf 3825655861)) (node (lf 64327135043605) (lf 9298276022413756923988) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507191877809) (lf 6493920521460625080328) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10847144912192639614982) (lf 1080971124496269356) (lf 936845485422542896) (lf 10847144912192639614982)) (node (lf 16980091061) (lf 8855392013067104190508) (lf 16980091061) (lf 16980091061)) (node (lf 1728667) (lf 85222084427796) (lf 1728667) (lf 1728667)) (node (lf 136905775440055) (lf 882783601685987340) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 1105927) (lf 3375389) (lf 936831195395260438) (lf 1105927)) (node (lf 11142112670088899674150) (lf 1080973872671359048) (lf 134155988795496) (lf 11142112670088899674150)) (node (lf 48933166964745) (lf 8855355988668131672116) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577798375) (lf 1130537658029604902) (lf 16577798375) (lf 16577798375))) (node (node (lf 5436219405) (lf 3375437) (lf 90169885884436) (lf 5436219405)) (node (lf 134702591025331) (lf 138551552360572) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854109071898132620) (lf 9150548936441364922432) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 1130537660848177232) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1286299) (lf 3473789) (lf 130851950936086) (lf 1286299)) (node (lf 136902151184565) (lf 1080949680932519964) (lf 136902151184565) (lf 136902151184565)) (node (lf 9003002017000365523092) (lf 85221681725448) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880275) (lf 8707601867903835865096) (lf 16577880275) (lf 16577880275))) (node (node (lf 15637815463) (lf 1080971124630487086) (lf 9076689898154307928120) (lf 15637815463)) (node (lf 12953575599) (lf 7896017207143898185774) (lf 12953575599) (lf 12953575599)) (node (lf 16980353237) (lf 16845488216) (lf 16980353237) (lf 16980353237)) (node (lf 66528440164409) (lf 8707529812508821061644) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 1071953477867782192) (lf 13356032135)) (node (lf 8781505959783715651750) (lf 963882481382768716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 128106595147973) (lf 1135006070600597556) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196222757368004680) (lf 1130534360165761072) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1220629) (lf 3424599) (lf 107762072190996) (lf 1220629)) (node (lf 9002857884217955877012) (lf 7527055294175667142684) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 7583965257) (lf 8855392028460266979400) (lf 7583965257) (lf 7583965257)) (node (lf 8523735147) (lf 1130537662727225452) (lf 8523735147) (lf 8523735147))) (node (node (lf 19193643030) (lf 864780749122306076) (lf 6789194543922755797030) (lf 19193643030)) (node (lf 1548467) (lf 7896017206044386557996) (lf 1548467) (lf 1548467)) (node (lf 135804653068487) (lf 1130531058946473992) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641320629) (lf 7305793433487435923464) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1044931881714614408) (lf 1116991674574110772) (lf 891820484265033796) (lf 1044931881714614408)) (node (lf 869299194305118384) (lf 9298023799943902789678) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892581) (lf 828747553519894548) (lf 1892581) (lf 1892581)) (node (lf 136905708339384) (lf 90169349013516) (lf 136905708339384) (lf 136905708339384))))) (node (node (node (node (lf 1335431) (lf 1720444884832141374) (lf 107761535320076) (lf 1335431)) (node (lf 59926403915789) (lf 100066497904694) (lf 1044943972181147718) (lf 59926403915789)) (node (lf 125908377215173) (lf 9298122879135705120814) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 82471627194390) (lf 7852630117) (lf 7852630117))) (node (node (lf 5167489035) (lf 3506485) (lf 1044943974731415622) (lf 5167489035)) (node (lf 12953460911) (lf 116559172321364) (lf 12953460911) (lf 12953460911)) (node (lf 13758980235) (lf 9150539923744552026166) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 107762542116932) (lf 7449976939) (lf 7449976939))) (node (node (lf 450583) (lf 3228009) (lf 7305703369191469744150) (lf 450583)) (node (lf 100617327796375) (lf 819740902544556060) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309182611) (lf 963882478899740748) (lf 16309182611) (lf 16309182611)) (node (lf 62129722695761) (lf 738668413341433864) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15369347237) (lf 810742501865848876) (lf 9002839867066505691184) (lf 15369347237)) (node (lf 4094074909) (lf 7896107278036934131756) (lf 4094074909) (lf 4094074909)) (node (lf 1558312547454173258) (lf 1130512367516958732) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 69827109511271) (lf 8707908112678497615880) (lf 69827109511271) (lf 69827109511271)))) (node (node (node (lf 4630683653) (lf 3375377) (lf 134149814779916) (lf 4630683653)) (node (lf 130304812884133) (lf 1135012667535679552) (lf 130855843250256) (lf 130304812884133)) (node (lf 1035937878814244998) (lf 9150449850652492824628) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 16845668388) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 3506497) (lf 15838855276) (lf 918828891447050372)) (node (lf 16308920467) (lf 1135039058432458864) (lf 16308920467) (lf 16308920467)) (node (lf 130306155323595) (lf 9150485886046581620800) (lf 130306155323595) (lf 130306155323595)) (node (lf 110016824881924623630630956) (lf 1071965573368102982) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 3825393673) (lf 3252619) (lf 891795195497594902) (lf 3825393673)) (node (lf 4362543157) (lf 918820094346887196) (lf 4362543157) (lf 4362543157)) (node (lf 102762974708232082422267924) (lf 9298239994716249522262) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132506789224625) (lf 9076464691784659927048) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282290311) (lf 810743601377476654) (lf 1107982273275953200) (lf 12282290311)) (node (lf 1564735) (lf 8855401020266358947884) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 90170356514852) (lf 1810525) (lf 1810525)) (node (lf 1117028513516142806) (lf 1044913188271620108) (lf 1117028513516142806) (lf 1117028513516142806)))) (node (node (node (lf 2617434119) (lf 3490077) (lf 1107967981235650582) (lf 2617434119)) (node (lf 97318524510351) (lf 1117002669690388552) (lf 135256305746036) (lf 97318524510351)) (node (lf 44535120437257) (lf 8855392017465150701620) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 882802294390292528) (lf 16040911047) (lf 16040911047))) (node (node (lf 149538950479884) (lf 3539277) (lf 792714904183635988) (lf 149538950479884)) (node (lf 103916265447573) (lf 7084324429206577840156) (lf 103916265447573) (lf 103916265447573)) (node (lf 7449747527) (lf 9298239982621621616704) (lf 7449747527) (lf 7449747527)) (node (lf 130307497500845) (lf 138004279394392) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1279055281468375052) (lf 3383707) (lf 6789194542823244169252) (lf 1279055281468375052)) (node (lf 516157) (lf 6641611587432091074604) (lf 516157) (lf 516157)) (node (lf 48934106488855) (lf 747682759421771784) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007157) (lf 8707610875103090622472) (lf 2007157) (lf 2007157))) (node (node (lf 12416589989) (lf 95668451393582) (lf 8707800052675719594040) (lf 12416589989)) (node (lf 35738222010417) (lf 7379517380278345973806) (lf 35738222010417) (lf 35738222010417)) (node (lf 16980353181) (lf 130852286742638) (lf 16980353181) (lf 16980353181)) (node (lf 66527500640313) (lf 6051207673089068548108) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 4899020805) (lf 3260711) (lf 882806691564388408) (lf 4899020805)) (node (lf 8781505959233624260750) (lf 1080976073842098252) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128106595147913) (lf 9150449851752004452406) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 16845766704) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5704687637) (lf 3211609) (lf 8707800032884510294036) (lf 5704687637)) (node (lf 65424767508519) (lf 9297942725255005323292) (lf 65424767508519) (lf 65424767508519)) (node (lf 7583965261) (lf 9150548940839411433544) (lf 7583965261) (lf 7583965261)) (node (lf 7449927727) (lf 1130538762373087342) (lf 7449927727) (lf 7449927727))) (node (node (lf 1573020) (lf 918823944650850332) (lf 96768163708966) (lf 1573020)) (node (lf 1564851) (lf 810742499382820908) (lf 1564851) (lf 1564851)) (node (lf 1108007568553951430) (lf 1130538755527983112) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028069) (lf 8707745983091911983112) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1400875) (lf 864791194952532022) (lf 8560226106682844512324) (lf 1400875)) (node (lf 680003) (lf 7896107279136445759534) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 1130512368053829652) (lf 1876131) (lf 1876131)) (node (lf 1040507) (lf 8707610877302113878028) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1597579) (lf 3195139) (lf 9002902897670079692812) (lf 1597579)) (node (lf 90673421238059478307602444) (lf 918839888039215168) (lf 130855172161606) (lf 90673421238059478307602444)) (node (lf 8412634141899923931268) (lf 1080959576537169966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 1130534358420930582) (lf 7852564517) (lf 7852564517))) (node (node (lf 5167620109) (lf 3506487) (lf 1044949472289554512) (lf 5167620109)) (node (lf 16174686381) (lf 1080981565829988419) (lf 16174686381) (lf 16174686381)) (node (lf 59928551710789) (lf 9298122883533751631926) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 1071964473856475204) (lf 15906726059) (lf 15906726059))) (node (node (lf 5838921751) (lf 3506539) (lf 9076590800270807924758) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 864776898818342940) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327135158341) (lf 9298276018015710412876) (lf 64327135158341) (lf 64327135158341)) (node (lf 111225344864161882050265136) (lf 891790800672309256) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 99517413499013) (lf 900827139401121836) (lf 882802289893998640) (lf 99517413499013)) (node (lf 8389107741) (lf 900814491930394668) (lf 8389107741) (lf 8389107741)) (node (lf 2056413) (lf 1044920335097200652) (lf 2056413) (lf 2056413)) (node (lf 69826975260759) (lf 130851011411976) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 11074084997) (lf 3522833) (lf 891794099609845780) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 918844286085726280) (lf 15570108504) (lf 8707709976289488486564)) (node (lf 44535120453701) (lf 7822320306140008218676) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 891803996086911014) (lf 7047274535) (lf 7047274535))) (node (node (lf 95667109314694) (lf 3195205) (lf 6124994653782087483412) (lf 95667109314694)) (node (lf 64325255864357) (lf 131949851967555) (lf 64325255864357) (lf 64325255864357)) (node (lf 130305886871693) (lf 8855355995265201438784) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 13288824902) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5972860937) (lf 3449251) (lf 9002947939163911618582) (lf 5972860937)) (node (lf 11511308769138242404404) (lf 9298113862040845713436) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 134704470319253) (lf 1135024762298269782) (lf 134704470319253) (lf 134704470319253)) (node (lf 1085498367919390896) (lf 6789077433839769534472) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 127005875364007) (lf 900827139535339566) (lf 129754184122416) (lf 127005875364007)) (node (lf 8523358271) (lf 9150666019036560490540) (lf 8523358271) (lf 8523358271)) (node (lf 8389369933) (lf 138000521609264) (lf 8389369933) (lf 8389369933)) (node (lf 1117028512710705334) (lf 9530605580) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 10134560903) (lf 3440927) (lf 792724803412164646) (lf 10134560903)) (node (lf 131404458762415) (lf 1135017070347386952) (lf 131404458762415) (lf 131404458762415)) (node (lf 57730333810761) (lf 9150548929844295155764) (lf 57730333810761) (lf 57730333810761)) (node (lf 15503777959) (lf 936845489918836784) (lf 15503777959) (lf 15503777959))) (node (node (lf 10109185075051545919507) (lf 3539279) (lf 9002803822876323872788) (lf 10109185075051545919507)) (node (lf 134702591025301) (lf 7895981168451274506268) (lf 134702591025301) (lf 134702591025301)) (node (lf 1504262754050588742) (lf 1135012667670364224) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 8855504637150434525356) (lf 138005219033176) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10478164998020038557708) (lf 3506559) (lf 107763145932836) (lf 10478164998020038557708)) (node (lf 516147) (lf 7822203208151649861676) (lf 516147) (lf 516147)) (node (lf 12618104419557713788998) (lf 882790748243132424) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 68727597867093) (lf 792708307113869320) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15637880997) (lf 900818886352986164) (lf 1107986671322464312) (lf 15637880997)) (node (lf 1441187619047702576) (lf 9150404811357684154414) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14899970256) (lf 1269902) (lf 14899970256) (lf 14899970256)) (node (lf 136905775554793) (lf 675616915825278988) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 109960357789828) (lf 3391789) (lf 1044936278150021176) (lf 109960357789828)) (node (lf 62125695688749) (lf 1135019264605519939) (lf 62125695688749) (lf 62125695688749)) (node (lf 128107132035209) (lf 7896107283534492270646) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257865) (lf 1130517868027969592) (lf 15638257865) (lf 15638257865))) (node (node (lf 99516339626117) (lf 3440987) (lf 1098959680724205588) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 7822230220953321111580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948557) (lf 9298239987019668127816) (lf 16174948557) (lf 16174948557)) (node (lf 131957436268774) (lf 16846323828) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 417827) (lf 963859940924637212) (lf 108862791794726) (lf 417827)) (node (lf 1466539) (lf 8855256905078282829868) (lf 1466539) (lf 1466539)) (node (lf 1108007568553853078) (lf 137998239891468) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641205941) (lf 8560181037701221892104) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11611234443) (lf 918834390481076278) (lf 13154058308) (lf 11611234443)) (node (lf 1728707) (lf 900815591442022446) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 1130538756333289492) (lf 1892515) (lf 1892515)) (node (lf 2056435) (lf 792710506137124876) (lf 2056435) (lf 2056435)))))) (node (node (node (node (node (lf 1106053) (lf 14020088513050138345532) (lf 7674674273965792755724) (lf 1106053)) (node (lf 8633859947400709554314) (lf 963870381587324982) (lf 135253084520516) (lf 8633859947400709554314)) (node (lf 97926681115943860034904130) (lf 918829989951537198) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990819) (lf 828747553654112278) (lf 1990819) (lf 1990819))) (node (node (lf 13624254603) (lf 3408175) (lf 12349194296) (lf 13624254603)) (node (lf 62126769446957) (lf 963886874261880899) (lf 62126769446957) (lf 62126769446957)) (node (lf 1044949476249747592) (lf 7822338321638029361206) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16712016101) (lf 1130537659237564472) (lf 16712016101) (lf 16712016101))) (node (node (lf 954862087519248530) (lf 3162467) (lf 134150351650836) (lf 954862087519248530)) (node (lf 135802102669491) (lf 810733703289798684) (lf 135802102669491) (lf 135802102669491)) (node (lf 7718215763) (lf 7896161338824648720460) (lf 7718215763) (lf 7718215763)) (node (lf 131407344877742) (lf 6789032397843495747592) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1351717) (lf 1116982328255512604) (lf 8707908129171172032550) (lf 1351717)) (node (lf 9224227824150015983770) (lf 7822284272944942678060) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 5973385289) (lf 738675560435449868) (lf 5973385289) (lf 5973385289)) (node (lf 9298276040563618513108) (lf 8560226073697495678984) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 872488965) (lf 3449251) (lf 1044912086343942156) (lf 872488965)) (node (lf 130303739125901) (lf 963875879145463872) (lf 1071971067906162768) (lf 130303739125901)) (node (lf 4899528711) (lf 7379517383576880857140) (lf 4899528711) (lf 4899528711)) (node (lf 15638241445) (lf 792723704772952100) (lf 15638241445) (lf 15638241445))) (node (node (lf 112711552835723) (lf 3522875) (lf 127552879132760) (lf 112711552835723)) (node (lf 3691421747) (lf 1135024762163740739) (lf 3691421747) (lf 3691421747)) (node (lf 59928551661581) (lf 9298276005921082507318) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930667) (lf 16845930564) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 117659959222418) (lf 3457393) (lf 828744800714293270) (lf 117659959222418)) (node (lf 9076653868811560468630) (lf 9150485866255372320796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972254741) (lf 9150666041026793046100) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107185) (lf 1107963582786486280) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10846928735012479320070) (lf 963864889196724268) (lf 8707755012281399296048) (lf 10846928735012479320070)) (node (lf 16980123837) (lf 9298077842039919706156) (lf 16980123837) (lf 16980123837)) (node (lf 1826971) (lf 1130538755796418572) (lf 1826971) (lf 1826971)) (node (lf 136905775538391) (lf 738668413609869324) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 11074183301) (lf 3424537) (lf 792716007319142422) (lf 11074183301)) (node (lf 1433647) (lf 963880282359513160) (lf 9003074085033454960744) (lf 1433647)) (node (lf 57729796874311) (lf 900818889976905780) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 1130531060959739942) (lf 7986798631) (lf 7986798631))) (node (node (lf 95667109314694) (lf 3293511) (lf 9002686729286012026900) (lf 95667109314694)) (node (lf 93091568025198314593337364) (lf 136347898544195) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130305886822541) (lf 9298113881832055013440) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823949) (lf 1130533262801600592) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1261056277933637652) (lf 3391869) (lf 8707908120375079010326) (lf 1261056277933637652)) (node (lf 136902151184567) (lf 963856090620674076) (lf 136902151184567) (lf 136902151184567)) (node (lf 990909030104334484) (lf 10403037307) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896691) (lf 82472499068936) (lf 16577896691) (lf 16577896691))) (node (node (lf 15637733541) (lf 963865988708352046) (lf 8560172056890246201400) (lf 15637733541)) (node (lf 8523341871) (lf 1135001672554086444) (lf 8523341871) (lf 8523341871)) (node (lf 2072797) (lf 138001998004294) (lf 2072797) (lf 2072797)) (node (lf 66528440393785) (lf 7305577262904345001996) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 891809492772634672) (lf 13355835527)) (node (lf 131403384938639) (lf 954875282128011340) (lf 131403384938639) (lf 131403384938639)) (node (lf 99135754527527676485877768) (lf 1080962875072053300) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807751488355205487820872) (lf 1130531061630828592) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 14161207443) (lf 3539285) (lf 9002839851673342902292) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 6641611578635998052380) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436448841) (lf 9298077857433082495048) (lf 5436448841) (lf 5436448841)) (node (lf 8523751535) (lf 15570526312) (lf 8523751535) (lf 8523751535))) (node (node (lf 8117414155484147122316) (lf 810737553593761820) (lf 127554355527716) (lf 8117414155484147122316)) (node (lf 1007659) (lf 783720901618548780) (lf 1007659) (lf 1007659)) (node (lf 135804116164807) (lf 85221278679048) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434528969722038816768052) (lf 7674674271766769500168) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15637880969) (lf 963869287243235380) (lf 134152767569976) (lf 15637880969)) (node (lf 12953559225) (lf 7896071250339426730030) (lf 12953559225) (lf 12953559225)) (node (lf 843843) (lf 1130493676355878932) (lf 843843) (lf 843843)) (node (lf 1121531563521933496) (lf 7305649320498383061004) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1597573) (lf 1139548161054572732) (lf 882782498684698636) (lf 1597573)) (node (lf 26941055082509) (lf 1116992771199623222) (lf 9002947965552190685254) (lf 26941055082509)) (node (lf 117111747322053) (lf 954858786970566702) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 1130512368188047382) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3375413) (lf 13154500676) (lf 1155085)) (node (lf 11879702701) (lf 1117009266760155220) (lf 11879702701) (lf 11879702701)) (node (lf 7181279307) (lf 9298077847537477845046) (lf 7181279307) (lf 7181279307)) (node (lf 16175145161) (lf 891820488761327684) (lf 16175145161) (lf 16175145161))) (node (node (lf 1237015) (lf 3309923) (lf 7305658333195195957270) (lf 1237015)) (node (lf 101717107859607) (lf 7896026204447548293148) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 8855401037858544992332) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946225) (lf 76974940848136) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88255274414894044026257412) (lf 85770363232284) (lf 7305739412282139934768) (lf 88255274414894044026257412)) (node (lf 4362575901) (lf 864785694911365164) (lf 4362575901) (lf 4362575901)) (node (lf 761939) (lf 828747552983023628) (lf 761939) (lf 761939)) (node (lf 9298262528114529304756) (lf 1062924286098604040) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 2483134469) (lf 3358987) (lf 127552744914956) (lf 2483134469)) (node (lf 103915728511117) (lf 1116998271643877440) (lf 127557308317776) (lf 103915728511117)) (node (lf 127007083520135) (lf 7822284277342989189172) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443547845) (lf 891802896575283236) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552966797) (lf 3408193) (lf 1163352) (lf 112711552966797)) (node (lf 16308936883) (lf 1117024659922944112) (lf 16308936883) (lf 16308936883)) (node (lf 100344827939109294114947084) (lf 7822320312737077985344) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 138001997561926) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1543675913) (lf 3195253) (lf 882787996242837526) (lf 1543675913)) (node (lf 4362543159) (lf 7896125283639350624284) (lf 4362543159) (lf 4362543159)) (node (lf 102762974726248130400632900) (lf 1117009264277127252) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856721) (lf 7674512142180183867400) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282355879) (lf 1116987276527599660) (lf 114361021104176) (lf 12282355879)) (node (lf 12684992669) (lf 9150539918246993887276) (lf 12684992669) (lf 12684992669)) (node (lf 2056395) (lf 137998642561044) (lf 2056395) (lf 2056395)) (node (lf 136905775308983) (lf 891790800940744716) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 1543577607) (lf 3391773) (lf 82472902262806) (lf 1543577607)) (node (lf 91277957943850287122169894) (lf 1080973869248479299) (lf 135255500439656) (lf 91277957943850287122169894)) (node (lf 57729259986953) (lf 9150503893848021368884) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 1130538757541249062) (lf 15638257863) (lf 15638257863))) (node (node (lf 5436219401) (lf 3391821) (lf 91269397528596) (lf 5436219401)) (node (lf 99517816152213) (lf 6420241642551826022428) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854107422429315212) (lf 9298122889031309770816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 1130538760359821392) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1269907) (lf 3506557) (lf 134150485868566) (lf 1269907)) (node (lf 16711622837) (lf 9298275991627431346204) (lf 16711622837) (lf 16711622837)) (node (lf 1098999269653250196) (lf 1130484879457419272) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880243) (lf 90169080578056) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416508041) (lf 1116988376039227438) (lf 108863999754296) (lf 12416508041)) (node (lf 12819292335) (lf 8855247898978539700270) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 127553751859304) (lf 14832803997) (lf 14832803997)) (node (lf 66528306077785) (lf 9002677717688710758412) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1122313) (lf 3326245) (lf 1098975075632054320) (lf 1122313)) (node (lf 8781442908838841073806) (lf 963882476215304259) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 110514274869385) (lf 7379562420672666271798) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196226605860044872) (lf 1130537658700693552) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1946329107) (lf 3473751) (lf 7674737328758622568468) (lf 1946329107)) (node (lf 9002857885867424645268) (lf 7895990175650529263644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 663625) (lf 9298113886230101524552) (lf 663625) (lf 663625)) (node (lf 69826438324271) (lf 15838961772) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 2342974) (lf 900809546141335580) (lf 7674638259462424887334) (lf 2342974)) (node (lf 1548459) (lf 8855247897879028072492) (lf 1548459) (lf 1548459)) (node (lf 122609976533143) (lf 1130533257969762312) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664576213) (lf 7674728314962298044424) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1044936279761125512) (lf 1135006073083625524) (lf 8560181070686570725444) (lf 1044936279761125512)) (node (lf 565315) (lf 864786794422992942) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 1130504671472320532) (lf 1925349) (lf 1925349)) (node (lf 136905574121656) (lf 7231871351402665394188) (lf 136905574121656) (lf 136905574121656))))) (node (node (node (node (lf 1597575) (lf 1720444884832075838) (lf 891789697939456012) (lf 1597575)) (node (lf 90671650296583557193433100) (lf 107214598553654) (lf 13288276038) (lf 90671650296583557193433100)) (node (lf 125908377247941) (lf 963865986225324078) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 137998776336406) (lf 7315693637) (lf 7315693637))) (node (node (lf 1946263557) (lf 3359031) (lf 1107994369514717254) (lf 1946263557)) (node (lf 16174686383) (lf 116556688949315) (lf 16174686383) (lf 16174686383)) (node (lf 15772246155) (lf 9298113876334496874550) (lf 15772246155) (lf 15772246155)) (node (lf 109412288176133265261412394) (lf 138001863344196) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 712727) (lf 3260777) (lf 7674638250666331865110) (lf 712727)) (node (lf 135801968418967) (lf 7379562406379015110684) (lf 135801968418967) (lf 135801968418967)) (node (lf 8929188018558074372242) (lf 9150666036628746534988) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722695729) (lf 792711608869978120) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12148056197) (lf 819749701120606252) (lf 9076626843361478115376) (lf 12148056197)) (node (lf 8389107765) (lf 8855337969871575646252) (lf 8389107765) (lf 8389107765)) (node (lf 1827037) (lf 1130517865075179532) (lf 1827037) (lf 1827037)) (node (lf 69827109511255) (lf 127552476479496) (lf 69827109511255) (lf 69827109511255)))) (node (node (node (lf 4630814725) (lf 3408145) (lf 675621317495668756) (lf 4630814725)) (node (lf 130303739076749) (lf 105564056043584) (lf 134154378182736) (lf 130303739076749)) (node (lf 8486466154191170060422) (lf 9298023803242437673012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 1130500274633703462) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828892453707914) (lf 3522881) (lf 15973073006) (lf 918828892453707914)) (node (lf 8929043885775664726162) (lf 1135039055815114819) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724082829) (lf 9298059838636526469184) (lf 114912724082829) (lf 114912724082829)) (node (lf 110016382146554406048989228) (lf 1130534361642156102) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5972877321) (lf 3277175) (lf 108861718052886) (lf 5972877321)) (node (lf 66524816023605) (lf 7896161312436369653788) (lf 66524816023605) (lf 66524816023605)) (node (lf 102762974726248130400518164) (lf 1080981566769725526) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1085498367919587536) (lf 81372987424776) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15503646887) (lf 819750800632234030) (lf 11811881008) (lf 15503646887)) (node (lf 4362592311) (lf 9150548925446248644652) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 91269868142630) (lf 6241820749) (lf 6241820749)) (node (lf 1117028513516142774) (lf 1062927586781134860) (lf 1117028513516142774) (lf 1117028513516142774)))) (node (node (node (lf 4764917767) (lf 3522845) (lf 10067492886) (lf 4764917767)) (node (lf 131403519221931) (lf 1117002666804314179) (lf 131403519221931) (lf 131403519221931)) (node (lf 57730333745221) (lf 9150539922645040398388) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 1130511270421233712) (lf 16040911015) (lf 16040911015))) (node (node (lf 149538950479880) (lf 3359055) (lf 8560081965106489327636) (lf 149538950479880)) (node (lf 134702859493557) (lf 7379472334386467536924) (lf 134702859493557) (lf 134702859493557)) (node (lf 7449698375) (lf 1080969472141819968) (lf 7449698375) (lf 7449698375)) (node (lf 139104127393965) (lf 138004547862616) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1279072873654419468) (lf 3408255) (lf 7305703376888051138596) (lf 1279072873654419468)) (node (lf 499763) (lf 7084333445201925619756) (lf 499763) (lf 499763)) (node (lf 65426915254295) (lf 1130494775062216712) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528306159701) (lf 91268592222216) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11879620745) (lf 107214061682734) (lf 8781587028970692018232) (lf 11879620745)) (node (lf 11806208975238779568176) (lf 7527091332868290822190) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1827031) (lf 138004682358894) (lf 1827031) (lf 1827031)) (node (lf 13872496543863466164280) (lf 6493929530858903093260) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 598025) (lf 3309863) (lf 891813890819145784) (lf 598025)) (node (lf 1450033) (lf 1117004868713644108) (lf 1450033) (lf 1450033)) (node (lf 128107132035269) (lf 864791192469504054) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145191) (lf 882806692436803640) (lf 16175145191) (lf 16175145191))) (node (node (lf 46732801187861) (lf 3277145) (lf 8781587009179482718228) (lf 46732801187861)) (node (lf 65424767508503) (lf 783712105525526556) (lf 65424767508503) (lf 65424767508503)) (node (lf 7583965257) (lf 9298122893429356281928) (lf 7583965257) (lf 7583965257)) (node (lf 8523735087) (lf 15973179502) (lf 8523735087) (lf 8523735087))) (node (node (lf 303139) (lf 918820090991370268) (lf 101166210285606) (lf 303139)) (node (lf 1564843) (lf 7379517379178834346028) (lf 1564843) (lf 1564843)) (node (lf 999917328870719638) (lf 10402988040) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104933028053) (lf 107761266884616) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3154485291) (lf 900819991971561526) (lf 114362363281476) (lf 3154485291)) (node (lf 1614019) (lf 8855337970971087274030) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 85222083985428) (lf 1925351) (lf 1925351)) (node (lf 1007731) (lf 91268860657676) (lf 1007731) (lf 1007731))))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 9076689873965052117004) (lf 1335443)) (node (lf 97318390292645) (lf 918839882200670272) (lf 134153707094086) (lf 97318390292645)) (node (lf 8412670170696942895236) (lf 9298276001523035996206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 1130537656955863062) (lf 6778560549) (lf 6778560549))) (node (node (lf 5167751181) (lf 3277113) (lf 1071971070053826640) (lf 5167751181)) (node (lf 132504104607917) (lf 1080981571400237142) (lf 132504104607917) (lf 132504104607917)) (node (lf 42336231399437) (lf 963870384271835190) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 1130534361507938372) (lf 16040943819) (lf 16040943819))) (node (node (lf 118209782145171) (lf 3195245) (lf 96767089967126) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 7527172387765978988572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 46734814781461) (lf 1117004866230616140) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577312605488510795824) (lf 936826796946096136) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 125906229502117) (lf 918828892922937388) (lf 8560172052492199690288) (lf 125906229502117)) (node (lf 95509714830349899516968988) (lf 7822338316140471222316) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1810587) (lf 1130531059214909452) (lf 1810587) (lf 1810587)) (node (lf 69826975260727) (lf 134149546344456) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 13221568645) (lf 3358995) (lf 936830095883632660) (lf 13221568645)) (node (lf 8707655931444491223180) (lf 918844280247222339) (lf 15838576728) (lf 8707655931444491223180)) (node (lf 48933166964805) (lf 7896107282434980642868) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 1130512369261789222) (lf 7986864231) (lf 7986864231))) (node (node (lf 9597698182) (lf 3293509) (lf 6493929535256949604372) (lf 9597698182)) (node (lf 64325255864341) (lf 131954482593904) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306155323589) (lf 918839885556187200) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 16845946950) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5973155861) (lf 3539321) (lf 9076734915458884042774) (lf 5973155861)) (node (lf 106115288719541) (lf 954848891365916700) (lf 106115288719541) (lf 106115288719541)) (node (lf 134705007206597) (lf 9298276037806919712880) (lf 134705007206597) (lf 134705007206597)) (node (lf 1085498367650955440) (lf 7305586267904576503816) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 8486322024707295297670) (lf 918829992434565166) (lf 130853695766576) (lf 8486322024707295297670)) (node (lf 4228309039) (lf 9298239971626505338924) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 138001058480184) (lf 6241755165) (lf 6241755165)) (node (lf 1112522164304265398) (lf 5534689831825006821388) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11208302727) (lf 3473695) (lf 891803995214495782) (lf 11208302727)) (node (lf 131403519221903) (lf 109959619084323) (lf 131403519221903) (lf 131403519221903)) (node (lf 48933703852041) (lf 9298122882434240004148) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870068535266164902) (lf 1130517867491098672) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 3375445) (lf 96766955749396) (lf 10134659219)) (node (lf 103915996881045) (lf 8855211860285916020764) (lf 103915996881045) (lf 103915996881045)) (node (lf 183625824469066) (lf 7822338331533634011208) (lf 183625824469066) (lf 183625824469066)) (node (lf 9298240007368015970476) (lf 1269848) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10537312397) (lf 3539327) (lf 8707755005684329529380) (lf 10537312397)) (node (lf 516139) (lf 7895990184446622285868) (lf 516139) (lf 516139)) (node (lf 12617969311018801217558) (lf 1130511267736879112) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 68727597867061) (lf 8560081958509419560968) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15637717129) (lf 918833290969448500) (lf 12348751928) (lf 15637717129)) (node (lf 1441187619047669808) (lf 819750798149206062) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 843877) (lf 1163387) (lf 843877) (lf 843877)) (node (lf 136905775554745) (lf 9002686724887965515788) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1138699) (lf 3457325) (lf 1062950676659535928) (lf 1138699)) (node (lf 4362477615) (lf 1135019269370642508) (lf 4362477615) (lf 4362477615)) (node (lf 1044949476249747652) (lf 8855337975369133785142) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136905372803301) (lf 138001058037816) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 117108525670533) (lf 3473755) (lf 9932832788) (lf 117108525670533)) (node (lf 93696104703966975552176150) (lf 7896017197248293535772) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16174948553) (lf 1080973870188331080) (lf 16174948553) (lf 16174948553)) (node (lf 1080995317913796782) (lf 16846340214) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1351843) (lf 963856087936163868) (lf 936839987864404006) (lf 1351843)) (node (lf 2056371) (lf 9297978762848117375020) (lf 2056371) (lf 2056371)) (node (lf 9076798001593970114710) (lf 698139315498287116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641074869) (lf 8707754990291166740488) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 15772000427) (lf 918834384642531382) (lf 127556503011396) (lf 15772000427)) (node (lf 1613893) (lf 7896125293534955274286) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 16845537300) (lf 1990891) (lf 1990891)) (node (lf 2056427) (lf 8707655913298387664908) (lf 2056427) (lf 2056427)))))))
set_option maxRecDepth 524288 in
private def p38892 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f1e0bc82f5035a4db433753c58016001c09153c3800e04929e0c63d00aa06b29dfc7470fbe1eea218c3f908610bbe033843485d70bbc1b682eaa77b1fd41e48815277749a40b64b7388ee1894349412b87220e2c1c68b72824f04ac00981268f23037c081478b8ec61d7c59d46e38f2217c43c546df8dc617bc36f44d18b8a13424a6c7f30b7a027c9a586b30436253443fc92910fd331e3af8761198d220e45c8882a77318ec33653b783ee09429dac63303454ece18d831303d54ec629d85b2a75f020c05853ad8e8e1e229d5c7470c5e1e229d4c30d060e0e1a9d3c3cf06394e9606f8124a74313c49d053a38c56131c37153a18dd6427a93fc2510fea49fa9cfc2d102054b1631592c4a2f718ec31e917a831705dc017821503154e7606f8108a737040417453998d321b823dec08301691ee63dc85f90f794e5e0c081bf8cb606fa258c3cd09614e561fb85c30b8a10829c9c95f114f0da445c88a6a7230bf44ac889b927a226a9c7c7b70f6a0c6c2bb538d810602ca9c5c151029a02ca9c4c50d0ea54e1e0818548925f250c4975385810602fa9c1c18303fa008a9c0c2f503594dfe1238700a6fb0054304537b87e20164214537990d624c64918930a6ef0aac1c35375809204129b9c1810cae18229b8c3710b6524d67f980cd22fd223649a888ca6df19ac0d5936d8e0624429b5c1fb04d537ee74382bb1bf5238e49e88e2a6d318243fe874d0b65063e0bb802f0c26063a49dc333067631ba1ecc3b907b1209e413893aa6cf0e44401440987de10224a0c94111854d960bb818a90071fcc401536380ba01f29b0c64b0d254d763fe935ca6bf0fbc308845308114d763a485b2a6b70aec309803303194d6630884570cd94d5e3c2880e8177037c08240b7816e002405d53558b96103c265535387824d4608a816ca69f0f140b7532d87724cb29a6c7810ede18229a5c39b0d66201a258c1fb052209c2256c4ad0b2212c29a4c11702d64d1e2b09345a5b22172408c5d110214d0e3739234821b1fec40788110e8e18a43044107820e002c08653418092106a40fc019002602fa40ec005103e207299fc69f093110e60358438908f24f4423443987f215cc32c8438a67b189420c533b8e2618dc33753398c26062a29fc72d018914e629c853f0b654cde044826101794cd60928019017d4c3e2e481748007000c000930ea6670acc1c3533185560c7a995d32b01794cbe0248108a65b0e441ee532b80320492994c94112214b6e0a692da87c30f84599809f15c1421606f8128a0fb41f485890ad0faa421283ed07d214e1f2c83d507d8f9a1f2483e489f9246227a993c3f702fe012c01153258a1616ca991c46d262524ce31584c50841208e41189329bab375c6ea85b2a643219c489531f88d64c2298ec6330096107298dc903117d4c660919317803202f247ac8f510cf250c433531588e24c4e3279308a62303841c3486f81be209602382e302110966412886e811b0544046425384b2094c1c3530f8c2219b4965840a91ef248c47b530d811602fa96dc5b306e6059a42cd2db10b110ce1fc8432a6174bac242530987f210d2983c6550cba09b297cc3f925f14c169648dbaa607064c011530189b64bfe414885ea5fb02fc4adc0190245236e4ad88daa5f71a6437e52f98cba10d297bc181037d4bd60728122a5e7037c09152f181fe03ec01152ef8b96151a976c65925d70fe421c52e987f2197421c52e7830219740df52e58b8a13e426548d792aa235a490c93512414b8e3a38786a5c3171426552df8b8e0eb496ec7fb102122f64a188bc91d3255447448299052236a43ec94910f94b6e4aa894491e3241447852d9904e23b296bc29507d94b5645f890310d94b4e1d192aea5a31a4424452cf912624f442852cd86a21a443f652cb917a250c48952c982a202fa963c75f072e2012962c6990db52496492871e9297224c49e894aa58707ec13652c18c9a1a4a95fc1fb0daa065411e52bd8bda1eda95dc5f90bfe1bf295cc5ed0bde1bf295bc855129d4ad604786a5255d254e32987b6924b254c4aa8924924f20a4493528d87324a32953c395254d4ace1be8274a563060c0c28386a55f07ec120525f8fea1b9c92f52ad90e2250445d52ab85160a145cb52818fe64a02954c063017d4a9e3f985c10ebe2012952d28307b54a8e414883901a94a86457884f9292213a94fd28307b120ee45a80d5105720ac41d529d83224a6e1d4823aa5330e441c68b9aa52f0b1c45788919292224294ac3fb07fa16ca949c5050ac14a461649286a51f0a2c1ee528d8b821ab4403528b85564a1a944c391071e2ca2943c1fb07520e1a942c5c102b14a0e4a388aea503170440249078c5e107a382c8650e07250443840c58e0617dc38240c38186004406248b7915a0f62416c82d116d205e3fa88169037206c48385eaa4ff49fc40b495b9252256a93fc95b111324a4444488592aa221293ec50b0a91251e4a48946a4f7016c05f526d8fea49b293cc28b24ef0eec93ac3dd24e705bc938c8ad24df255442c526d8dce0f2440b926b82de49a64ae8861920a2182933c95512a549960478240a4c70db418f5261875208f292fc3bd102e0f7492ec95312aa22b242ac82b10a9496e04d815b24b303544278949106d0f8604d809d17490f7e1f0835507bd495e19783b707bd) (ReplayFast.packedGroup 6 0x528e3bf8544a9431514084549f82ea4c3c0b3549d89424d7aa4dc5c50bb9526695d87bea92f171c405549580ba4e92a49c65525d5503e02a940ea9232104426548f8b86151aa46c15f020d522e30787d10cd9507e018941ea913186c2055487822e045463e5485823210a2a41c03f2903189420e547f807e51f6030807ca8f74f5c2ef54798c9a1f74a1053e5a7ca10a2a3bc5470b52132a338c28724bd19be48885df8ce2177c33754759222199aa39c543120d51c60308432a6331f2c98c546f80c24d5aa36c495011951ae0028876a8cf01749b1800b024951669659438a88b50e43088035122622f4205543f8c7a06aaa1cc6110cd550be9f193e8a83f128c9af54038fde1d1c3f653d18c1e1f4433853cf8c5610729e3c63b28854e7e1e7831ea71f4aec3da5361a5724d829b7c65d086d4d5e3278436a6974a54a1f53398cb64e3a995c65328914c6631e93c6a4b70e6492d52fd80825162963c63d26dd4afe306942ea51b18f4a22494d873625324aac06326312526031932a927b018c97e493787ee519a494c44b2871248e1fb93d0923b0164a01432587e20c92487c059283d2436070939e921705dc99c49058fe64d2a481c7fb26ad20263f98808831305dc0c4418d82ee0632203c3ef080d10361f7840c834f05e40d3442987e210a20d5c179035506a60bc81a890331fd440c48158fea2052480c28f257d23fe3f9928c91fb1fcc96348058fe62012403c7f3100d22e622b93ce90c722e443148579172215a425c8b9109520f645c883c9043241441048e5920a2392469c90511a521264828848800b240c00248c79206231a468c92911a1232e49488ca907324a441c4893927a224a41fc949107d20ce4a48832905f25244174831929220c2467c949119d21064aa884081bb255406e408192aa020244bc955112d0e7e491839e91f7248c49b4697923a1a5a2f5c90f0bd523e648685ea9153242c2f5459592021652452c8fd0b29228e47f8594908323e42ca483f91f616521cfc8a9073d0da645283689067228c1b440dd907e0372417c84101b902064178080904320cc040400590420012a34c5ff0db54fa602c93e89273113449c42ef87f20bba9dac17f27694e263fe9388831718640c5533f87f64cfa408c7fb10214d061fb934092670fdc499533d87ee4cf299bc065266d03ae0a780ea8ea71ff43a942078306081a24cc3fb0931059e0a68166834705fc0d1441b87ee106a210c3f708411a8e3ff86a2901f1fec407480d8ff62032405c7fb101510de1fc8436856f061415b451787fa145a409c7fb10254a061ce9280883b0fdc20e441987ee1062a16c6592859088e0c18222a5cf01b4973531d87ee4c72a33c4c1083951961be8377063d518e0d780c2a8c3142c2ba54478e121bf2a21c457288d06b631e8179288606b2122c2d1070d08fe11f836f0489517e2379308a8bb0184984545b84720e1a9e7c035279d51660af94578206515600c80b0a8a70184a00c65526114fce34c86d8a6530c6409148718c7621c499493b8a51718aca0048c3879e4a2a455c2b9021121e6455887890e305e41f88871118606b49f98428a8a300ec9b1544f86060e1aa26c05b00f94dbe0bc824b0e264dbaa25d36d0cd551263a387bea88f00d49ac92cb279d51163e5938128874db4336533580ba4cd2470c94911c14ff63ef93fca79f0fbc30893cea8834a841eb543787e250daa1fd35d0b66039c28b53a384664e8a9d8c5412761102e1f7840aa87b05e40d6540f82f218f4a0742238d3a088a0dfc06903020c6c0df543b82be040aa1cc60f0f9e4ee2a1bc55508514f560bc93d491db15742ca88ed127a23f2a1ac06725d550ce30886370e2619aa9fec7470c5e4ff2a18c69b0b654ba603692e8a85f1c5c33553ff8ada4ffaa16c3f900d615cc21b542b82a6250e1e98174923f250c48f5429887601f2a13c03f00f922864aa88a106d14fde32793f6a84b0ea41765423815e0412a10c7470f69507e17993e8a83b00ec03e443587f2193c23a843492131e9448488788a9f1ebc191454b8a9616642a7540980b25022a0dc3a3047550663d7857a883f0fdc20f54178bde1c02a0ac5a90b4615d2a09c36f04d5504601c807ca81f0bcc0d6540187ee0114a00540d869605d2a05c313024d0b2e16a82cb070d502632293e3270305e49c0540785ba041aa02c15f02e9500e1f882f9064a4fa49f1d3e3118d5006263841ca7ef18949fb53ff8ace16ca12ac15f008202ca111c25504460224103493980a61912484c8ab127122fe4a189090bd5208e41188bea7fb150c16e878ca7f705e402893818c8e4e029fcc6990db94fde2368692a7eb0fbc016840aa7e715441788128a7e3213c42d53ef84060e1a9f6c02d0af94fae0bc864705f206b29f4c1790c9206b2418c83101014f9e12380c69237057c02080ba8c8b0fc43228553085108be48d8878844308bc1108386a7cb22f446253e3920621da9f0c5a309914f7e11984c701694f76306866ca7b7194c3df93d98bfe1c1a9ebc94112214f5612581aa8afb0fbc30d8525081515ee2bd85a10af94be603692f8a7a7142c2bc53d18e8e18bc30453cf8a4e102a483c3f7120d4f36020815f27194f2e17c93c0923722ac48d8668a7930fac0ba43258c8a156c214432386460dd4192535b82ee4d6a9e0c1792781)) (q (ReplayFast.packedGroup 6 0x547ab23d2c91b9158369648dd49b1f58346c756458ed2203ab21c6e71ba959061a182e8ac7f1c140d54ead9d5a11342218e949d5b3a3c22c8eac9b0f00ac0138d86abf7011cafd53f98c564fe2b1ed2c91b6958ee2ff86e0ac7301649635637a5923702b1ac0490f214fe625f93f8ac67014c2145631828235dab17c69926e558b63159626ac5718e43e4866cac5318443098e550096389ab13c4bf083958963bb880eac4717dc370562195ae02745c8561f8e52140271ec4a708b61022063cdc5018e38f2760cec11d52117c7564ec188921134760561d82a2031a73bc0bf04e1382e7058e77061e4f12b0dc05127a958663478482ac2f0eec1ed5615a5923772b09d2c904d55846237846d03d9267e04e899eac1f5344485560d82823662b05c11702d5240e2e683ad12055826050815a8d8f1aec3638608ac0f0ff41fc8576ac0b18ac3148544ac070ecc2ea95e725ba1da4afb56018ffe1a7c2d955ff8306060413555fd8a16151aafdc2e32bbd57e61fb83fb099157de36286b90c111e0e3b887830c1149fe0fb927eabeb17e42f6878cabe71224240864f25d549fe13d83c70dee49faaf8c0ab02cd08762d485a30af1086610e8359043157ae14b95eaabdf0e6404d815aa7f31c949fc55ed8b9e1ddcaf355eb835e09baaf4c69b0931579e1d9880eabcb14142c08532a37709f437491baabc754342d955b18baa56c2af0c6290db617fc3c755df8c62068a139c68d0fd909be139837704dd57760d78322abb716dc25755d98b6e53f2ab6c1af28cb5194136553f902a54fcab655d789d256a2ab6c3372ad9575692e8814aba709c40e48274aba3234442f55cf8b8e4b72ae6c1f704f62532ae5c51301d557261d392dcab8f16642bc55b987921e8cadc55c58dd2570e1e48816aad703b4ab555c18b7a201aadfc7f50f320a9c9c98814ab7b1d3ca9155bb81ea441aadcc11d27762062445c88b04a156de3fa87f31a09222e430888aab6b06bc13655b38c6218b440955b187664b72482c5bd1209082e1b1820b058956be24684aeab5b1de440755ab8c524fe2ad4c3bd0dce2492ad3c79306451af636486bd0c1156961de9576ab470ef440a55a18dee42daaa2c9512a89567e1cb8763100956760c882ad05c9558e1d89562ab37108c2ba5599879255e2acbc19105c9565615582e8ab2720a426f55918eee5622ac7c5a309994a7e94f8804ab1b1e4c0878322ab174a0c40355898762561e2e3880eab0b1234254494b872e252c4025583878204743cd817182e2560617e957f91362172ab1c5c72ac555f6317841caaf7143c07548e790ae239a49fc82d127d55e63738816aaef1e5c40a55758ca64efaab9c39d0b821a94403557183220b9aab7c50b0aed55b63b087d8aad71d54174556986ea0ba2ab3c48d09bd55963ae875f1879558e36692dcaa831e64a9b875d0b125502ab0c2dd0dc5557e03592f2924b249440b555da5fe137aa4cc653293154ee3fa87a3054e54eaaadc3c924d62052aacc6530f69555e32c8430aaab1bdc40b55538f321e8c699555181e205624a5c94b058d553e4a388fcaa9b205c46d84deaa970df411e554986ee08f2aa3c5b90eba2012aa2c75d2501550e98e9012aa831f64a9fc82712b154f6471852eaa774e4c40c55398f462052a9bc3c30f3220520aec0f702b954d60ae953391a2214a478c8f112b954c632c945caa5f234c4a7552d893216caa95c8d1095d54a698e823f00924f3aa93c10f0f260c82887c1af04d53d4603584329e7320e442f404f809e3d4402c80571e713d460278f5100aa3cfa027c04f00a2014c887546f88ea51baa92c6490355548e07082b6aa37546c0d154bb8f82177a98bc065297504b60319317025954860318124818f099c063551f80ce5002a44c52d2911547631e87d526b1046e08d881caa3702bc08355058c665412455c61f115554661c395178e960adaa8ac0450835544e2b792eaaa23184ca6f550f8c66012c210550d810e4cfaa85c0e30a2d54262ff85ef0f19541e30986370e265344a6f55058096107aa81c46b126d53fe30894feaa03189423b8936a8e70124a394937808a24daa7fc40b081216dc28294fd895e53ee46888a2a7ab190c9ea53af82be4eba991c06d264553d615e94f4a9f301ac98954f78c3e1022a72c64f29c953d630e818ca9e7124c35154f185560c82a77c06327cd53b629394c4a9d710eca6254e980c602f2a73c0632709539623882eea9c71c6c223866aa9c31024965866aa9bf00bc1079364a9bb0154179943ca9b700dc220818d26424ee2a6cc2ab079e0c82a6bc5970af153562f69308a9a70ea495754d190ce244c33554cf806e187ca6782bb118209640c654cf8a4e102aa66c0370c26533420588bb117a1c0c48981ab04fa19aaa66c4572989532e1d7823ca99315542228428a98f00f403e54c58c3e4d9496a840aa9870ddc120443580c210d2a60c061262552fe00c8108a97b11cc03e48ab806e102c0c685191155226644c82fca7cf192402c870327ce06aaa5dc2670cae4bdaa2cd459283d52e63df85150e9e03aaa5bc913117a13ac9af543780ae50daa52c7690c11089e113869d294952d61e583eca9670aac172420384061822a58d2cb0bbd52be2ab87a4a95b0c3c09354ab8a861082a54c5f70db1529e35094a5810a081a9c7c653271d) (q (ReplayFast.packedGroup 6 0x4b563bc880ca55b0df41b6819104793b261d4834f0322552cab84ec58722551a760c5c102b53ad62a9904e9d5b1bac85b4ea989ea035274ec09d1d2b035441a8e93a4de05ba747c6d7102139ae04e815a9ccb010c11b81a2898b12e426285b2860318ec016861106024ee42c4858527ca102a180c02d1226244445e894108161604b1942ff86020d7417f4e5da60205aa3fbc7f70ff2206a72ac35b1145038607095169c830144a1f48ab917a219c4554e2f809252aa716c47b2981389e01b861f0815382e02e90849be350dc9f194dc9b9f3c4c09e90369b971a646e4c6550df9371631c87c30cd93706160818c9b77001c9844db7881e12226dad44b035536c63e7866c9b1f0bcc0d64d87897e1b626acc61108ae4b1a2d8c61f0b610096012961500b637722d8c0370b61352632480590e064dfc0d54025804a35da05cc0370c3e4d92014c6cf0165009677780b9005235240128ead018e3b026a4cd4b1a92019c9c24d49805210ec777928b1a923b4422a8dc09a933bbc05c964e805302e40148db71a9500a60148ebd1a9635249c28db51ce5352673980671b6900a60128d49004e00a46c381dd1b1d00a677780b91a9200ac0168d59005238b26acceef017205340a88db09a9302e47778d4b2c9e35246a58e731ab236d46b2c065270935661c0837904da030c6da4d499a9639cc77780250c421a643918d490db21b6c26182371ab23bbc261864b0e461a6438082471aca099c6dac0cf1b91359677784c30936014c0678e411d26549495694f69ab3033c8b14d499dde352c05c814d02a202cc36b80b09a8f005c9be45b188124b549b240c788ee58b205cc0072c2900967778d4b004a10ec9458d590171009601280b99a96399405c8007270a373a05cceef019e593c7624029898e4e2a012cd4b00de3bbc0a68151018e0fe46a485b1004a00b401580291b763a4c6a380b91c1608dc8b145b19a92031c6a585b11b6a35946e583f91b7601140208df1027a3a526b2cd4b018e16c41fc8dc51b76011402080431caa3a743898d649b8b352c0638d490b6236d4777814f02a258dc9938e0b22c63b2472e8e410c263712705c62b2a0536d67778e93000e4e2a2d8cd49018e352c77785b1000e019cb278dc88b6336d46a480c70b62372eb238eef07020de4b0996528b6336d43088d491a9601bc2d88e5d1b6e010c0f64db7ac9e3bba2d8d2c91b6e16c46e2c051258d36d66a480c707f2352c6dd80431b6a01b40378381029a0de4964827125ce07cc1a281749b6b0fe46dd8043008201b4b0e8dad1b923bbc0a684c3016e08246da94ed1b9516c62d885a70b3e16b4b064d659c5a37c43098e9d0c6e19ac489886726b604bc7054d499a92001c06793049a9335246a58d651dde05340a880cf0162389c96a8e6a9acb4e2c6a54d499a963bbc0678e2e9a8f38b46f8862d046e068c16c81f0818f352c6a38d49018e009401680cf2cc23bba063ceef029a054406380cf0166593c0588dc5041208dc4608d6522c5371624d96591d2536c611b80b0818f3bbc00380411b623a3c24d80c7117a59640678e929b63010c02080070412031c433890b2c79031e063814f118a371431d84290aa24b240928dad025e36c26e2d2c91b89031e0a8805300a2031a747c14d016d396607a818c9a93352472c4e6b8936130c2638e5d26be3952713ceef041208dc4858e269c5f05340a8965e9a93014c777814d02a2597c777814d02a23524059964f0162126c2638e5d041208dc72a935f1c4e23046b2c2591215352631d8d49011e053402280432c5239547138d65016e0824485886510da250498d84290812123427594fe9acb011472a863b1dde130c72e94b709e250e26a3cd4b1dde351c72c8e6b00a635940128e2e9acb39acb278d649c5f18ec6a4808f1dde053402280431caa389c26a8e5d098602dc104890b10ca21b44a0931b0852135ca7f4d479dde16c42d3859f0b5a033c7178d471baa3b24b2e964e9a8f18ec777814d0e26351c749938b016e00940228043041238b4309960e9a8f18ec029808f005a50cc3088913122222f44a084090852126c26b938b29fe001c9c28d469c5f3bbc0a68eb51d52130cb27964b016e00940218e8f041238bca199321121559869c58e938986131c749565f804a00b40158e551c4e131c11b80b8acbb001c964565b848e06aaa42c703128252149f456598c221022b2bc46b2c5959562359650aca71a6432a87250e01594625f931cac9f130c9c553c9829a4f22b26c03b02091c163829364ac970114260938a9cc30e041b8814d02a202cc05b8043047936ee0a78151030201b40114d8384be030a6b5c60d0cd5359e2e0839d100d359672e84d51cb135869a78d5da4e20f6a6acc45b08c63a526aac14d02e9354642b8951100d3536a9b926926a5352e6dd96151a9a352c6bd80631b0604dc6cc4d4d9b763564b0a804d06e205341bc80cd019235946a6806700ca018c6b08d551aa219240ba83ed1ace15546ae88c910f239826aecd550c920e041bc84290876112c21f80c31ad6357413686250e52192c1a886929cc306ac701c247018536eeb0a805d00b636c40a6817506f20dc41f69615000e05340ba8dbb00b6372c0998dac9b77053c0a6834b02053566b0a8dbb00b6018c6ac8e03026e3982b13c62b007e11e4b13564988de) (ReplayFast.packedGroup 6 0x3a4abc0c65b0f6d5dfe34687409f57215c7d5577d8b5616742a3577b878e3a4abbcc4eb01a95dde95083daaeeb07ec147823caee719840f7576b8b765daabb8c2d902cd5dbe1e0937eaedb16ec1c7976b81e6056228fc51f107d5da602d805f04d55526aa483ecaecf03ccaf25765879a0a441f6419d87520674b8e57638bf6180437e56ed8f26043cb764e9d89ea3a72bb0c09d02ad5d7e1ce8e6aad4f5a9c42e575d8f2e556a4acc39d25091f5e4ac882706661f5abadc6730fd90abe28887a70eda0aba9a3c505268d4eee1e493bb2b855c8e1e49722aeb30d2c1f656e7873a5b9ababc2ab06395d5642e80770b165a9ab9ac08f2e695d4e7b090df025e447aba8d26f26a55ba61ce85c12dd15d3e0998f369f5725444044029805208ea78bcf171f56032c834574d8f0e0b9aba5c05d02455d2633b8608ae8f213c76056678b9e599aba2c39d250a551642b9544ae8704548965741879254e408e93baae7f0f14b92573d91ce5792167c2cf070d5cee27b80d6ae73031485b5737929e2154b09573590aa3b02b99c3a9033a03f41725731a3be4514b97c1351f255cb602e8128ae570f341f65723a5861b94b915729887619b2b93c1f303d6017c9cb57258dd25c8e0b792692b85225e44b8842ae4314948e4571f8b0e052ab8ec0a904754a4e2c09292ad0f045417e5475815e5c223d0c5cf2d0d12962de84a5100d1e7e3cf87a1103651d2b86c4ef01ad067e155819f11861ff4b86571b879e07ec1d48191068206bc11e92c30e4607aab8cc3b7065e0f6ab88c0ed2e214de69bc8766855b0ab4173571787222012445c6e911155c5645683deae271e4caad5711811e0552b87d44102a95c3615588c3079e1ffcb29570b8ca61efab84c191053a08fab83c4f11d295c1627a8e94ad975b2c7355703a7e239aab80d29502195bfe9f8816eadfb065c17256fb89e20352b7cc6cb10215bde1c78e6aac7f0154b1f56f5835e0c7ab79c6910fdd5bc6b3d895eaddf043c18e56eda7765872a93d61d2a4e05b2951c84f050a4a8ab75c1852d5d53061de94c0add3201c95b8ec0adcf251c42785c11d82201c04786a529a55b962cb958eadc70dd417256e18ffe07fc1c3419f8752067c3be82e6ad475a8c06b54c1928a2544a60967aad5702bcb5552a3915e0f72440d2a310bd20ae4158880adbf5b7421285930ac95b76277842509b55b0e3aa96c2adb71a3414e819103d55b6615288a0a50f053c1569286adaf17041ce96d702b154be482952f2d815b5e95b9280adab21fc42956d38d66027c7ff55e382ca02bcaf156a9ad52216ab68c0f901fa008ab67d27102d15b364689680ad974a841ee56c98b965a22b63d27107b95b161dd833b1aba4df29cdc3ab27355b0e3528802ad8316f43599682ad7f141498256bd8d3208f2a0bc5ed282d508e36c804128455aee0fb96acad731044b4556b786fa0dbc1c08202ad6b13c406b56b386fa0dbc17342af855e1d4ab58d68b2d4a1082b57c2ad004559a62e5840f2cd21512b56d34f078a222a6a8c39b0b823544b3256ab8ba6059ab54c84f2cc95a9e4238148ad4b5a2c003803f25d6121ab51c82b1169080e9588203070d5a861dd937ead3f019c242569da5420f7ab4dc28512995a660c881ecad2f1a2c39f5695855e0e1ab27d64f05d95a4e1c392b103fe1822b48cd5d26a55a3e0228420ad1b0064094474d8e9a1822b45c48908fe0184975529183f60ea4012929104755a2620784c885930b241c356878202059ab42c27f26595a0e04f968189d656ba286c50d0a8959063599640acff027c06a567d876e4a92b3dc82d07b559e634782970e7559de1dd816eaceb213c7355673875e02bc1205671875e02bc957494d872224144a6895106be20b41ee566f90c64c12b36c11d02d959ae4a8882d287d59a62d484c8accf0ea408080af02cd570635595c0acbf0404b2f56658b8257bab31c2972c121ce2b30c1fb24c1597e207854aacbb23fc2e092b72bdd594e3049647037a0c7ab27c37d0485591e3d487ad0c11590604f821a910b2214456563d832207cab14c1fb0479582637c86fb0c11546e020951aa6e317449b8430188820c026f8c6491be135ae31e8d6a84170e4c10554db8c3e536aa71c63b29c551662299458aae31dfcb1454ab8b9e52aaa25c293289537163078dc49b8318746e05551872a5542a64c3a92ae1531602b94c8a7bf00dca6247f9808a4f7a34bc7f90d2d567e1cc9608aa730f0ca9c52d5875a4b52760c39d1d81549602c9524aa2716e4acf53ed88b24fb2a44c0352911399632a9512864b015c19242d18c5a3992070c2d101c138be3178e2eabcf0e9cae754838baa579a9dac47b29054dbe036936e8097012c9da53718ff612fc259937125b958de1e4926f24ce58740b68793021e15e2b04c5bf2c1158b698e928b047503fe07f8166ac530aac0809640ac3b0f2440a556b873a1704427894702b255ac94056138b7203cc1ce8158ac1f06bc9d3560d8f521eb4363554b877a1e5caea943eaa2f171427e85dca9ff0e34a7bc28507ad53b62dd95eea98349bc933816d05ee2052735c5bf1cd552ae080877f0a91512e0d986fb258550fe19d83dea7c7366c6cc85b2a68f4d1c0b6537f82de3ce406b537d822e05b292dc28924b5443e1e7910ea64f0ef4374828112494c1624685b70b29)))) (q (q (ReplayFast.packedGroup 6 0xf2408a8886b157161408b97b526f9221eabf9352849f1ba415383c30fea09f4c5581f712ae216c44388193182093ac4dc755313541b6375906cb1e70a9cc554303870e0c0c13558f1822e5a9ac57c3c1315e05bac19c3a5306563be1998148b1db0e4493c58eb8c621e223e9d0af210e1f4c85c58e9a15e42cc3ea9086b1cf0d141a582b69a8f620c6a38608b1cb18b40d158e38cf61fb2833c55520cd5c7602581a30c5a13220c9c1932e39638638a91aeb1b704c487d4fc9862e636a784cf09204604f47e458df80724e32c6ec009000e02fa3a6d2950e9a16ca74ec3c51d39351e6a3801d01791dd636987751019636e072874f056d05c615383c102e105761ca85bb02b96366314878eb1af4f9c43256ab875e5aaa07fc5cf075e02a407f58d580d24bd2c69c0c3216d5f361e197ccb1a30f1c0b758cfa5fe612ac66c3c3022a050e0a1816cb1971ebc09258c9874e61361e5984cb18f0e9cb1258c587160b1ac61c0470475630617c816cb17f0e4440358bd8f4e14442ba58bb8f4e1eac35e58b9afca504217dc24905f54da632c9368b16f00f49b158b5836e1c1ac59c0f52bc962c69a98799315f217444d9686b15b162c0a558ab83ee0e4c41958a98b7a23f2c53c6cf2ce55a1e153832d2d0d629637b984ab1470e5c40458a18bf24f62c4fc3492c1d62760479706b13703b416355818f320454ac0482b9056086ac4cc32d058d52fe00494beb12f074c3f656ed879e06bc1e4960f2dda0c7ac4ac85b269d5e4642d885f1066222415297910499624e95c93f2b1234d743c74e8f87623a3ac47c3352d3a5542c46c1c3047502b60c980acae075c0c0b7564587625912affc01b002a57fac45c3b1070d62260ca823eb10f06540f557498d065d22c42c23b0d3218b436c58838036005405e588181161262c3fc01900260302c3ec32d05f94b3e9679550aff30e5407897f92aa15ff61ce97fcb0f7010408140ad815a08eac09c2910746604ac3cc3c92d2161de159831eb0eb0a3c0d783cf2e4561ce14781af079e4b0ac38c5150ea561bec378f61200a032c8d754498fda51243f7586fb0de03340678f0eaf6f5edc0f4586fa04a03247c5586d8516497ac35cf8b21f604bc8a058698ffa0ad41c358678bfa180c37e58658032002c0595863803202cac30c7630b7203d44a5585f8d4a061cbba585d865a0b0a6dbc6911b6d3aa61418ea8b0b70e2cc22564bac96151a445c2831115616613f96cb871e5b2ac2bc3972b816156c0192b72a25614e19a97772aa161460bf818103d5613e3d787ecb09b0d1c1f656258b9a5892c25c48d09d6137ac24c3a3053660d29c8c1192721611ec0a88acb08b0ef419bc33707b5610e365880aa8d70fc4a35483b90760f7abb9c06f030e5dcac14d26f3051610627d983f8d1e1d02c0fc1eb303e07c2c1ec7470f6d60ee2df9680b0730f3414a983786a20fb2a52c3a7101d20462e88811101e1afc36894a4b06b0f2cc19c34507d960c63278608858b1d54162582f8dd6137ac16c777101560ae3a395f50f6d51ae02c946b2a4960a645694feb04f1a440f85465879e06bc14a83452fc221844ae961d2b861e4c3729464b047608c88758258dca1a9439c582386fa583abd9d7b310a1515e0209456a50b0e749425821876e53fac0fc03d2bbd6036c069806a7230f0c3d193912a7160763aa87e6b03706ec1355819862a09aac0bc2b30ed64e22b54d6a92fc1605693797e0b0274ad4c08c85b2fc10b160c382c4b01f06842d49354b01b215c4a892a6b0173fe497e90d0b013188c3c758078b825542c02c77b0fdd600e1ca85bb01ee0562c00c3b707b54ad61ce85c1109e251c95a57ff8076040abfed75f256e5702b36c3c12cd95fee2f68788a56b3b0495a8806aff3214444982c2a50b213c4a39285057e4a020b8c11d02e15cae14c972aafef224c42e57f5929e2154aa857f38ef618227d5c5c1073a3eac76057f18036003405957ef808601041725795af2a22b2abcc3bd2af15fb61c6821aafd7045488f57e9a70a019c02d8482afcf001c08257e58022001c05a57e3879205b2bf0c3c902dd19be381843b0cdd5f7e9e29362afbb49c49a957db8856121abb7c4f12edd5f6628581a1881e4bba07ec0fd03420baabebc06904dd55feabf82faafab570c935c3c924d535961388d6504d957fe05f95feafa7016c9c257d18c5a1b6abe7c1b304dd5f363d188188edb0aac3be876d2ca54fbe3ff93ee84c309849d349258dce13c449257cb8a165f262e5840f0a895f1e278888126a55f162fb86daaf870f341d083ecad2b1ff4b4a57c1875a56b2992c5cb26495efe22994391156244abdec8f10ab95eee28985b2adfb0eac07e96fcaf730e341ee539b8f0a4e6abdbc69100f95ed642e97b3908e051abd8c17f030a0b9abd7c75501da5792bd6c77f2f43173cbd057ab928a201aa93c3c924de499ca9357a9aba25a02bd3c2e50c620ba2b3fc4eb2cfd5e96937960aaf4716049a3488b878a222abd0c10124f95e7e0fb9784af3b16f435588089117222c0b7414390ba211c0a1579b92ba2062bccc587080214bc2c984a881a33ce406848d391a612babcbc86126f95e56933961caf275b5410d5791834a0c7abc7c3bd07b95e360318122af171a2c3f75789a5060f72ba2c0f32e895e1e32c87b6af0b1bacb565783878a) (q (ReplayFast.packedGroup 6 0x243c17891450976152493e850f2e5912ee25d8e0a898b0624a6f8211205a4a2c91f44bb83be079434686870c9a1e9c2eb853b276a0fdc9d884c50976124c91f902d047e1824cc188c1135515c62a0972f331e4ed4343843b007e107c28c81e503be09643ee87c1088a487cb789161057a1874ccd886510d61c0c49887670bca537489b99990ae2665acccc445243e666409f90f0b33310ec8b082bd0c3a666ccc7803f083e1464ccc599b8312537c10890212516486acccc86510d61c0c49887670bca5374a4a9136b32f10eccc7803f083e172c2ee4ed19da23af42228edeae5f09642a0843b285a665c71681392e5d665e8a0914508be38b47a357b18a820fdc21d82590d0e1f843ee864d06e61ff43ff8ee11dfa3b4c304845f088a05fc0c097b11af23afc71a8e5128de50b415e87af1c4a0bcc4ec456d8ada555a2a0c541007e10ec12c936300fa016cccad0af0272415a2a0c68704b210ec79b8049083e107429d8541096666546bc8d77332566560a08ee11dbe664e2ec85b2b3230bc49f4598fb31e664490b844924556646226845f2425663e7c98f8b088a3e0a79bd98f1f2604fc79b598f828204ec87f5981b302484c8f88451242d0aee15d82bd220d66368f88459242d662ecc58f771f2611447c5598bb316117c22c91f6b31747f422a922ab31304e47a35987b30e3e4c22191fcb30f10fc2268f76b30366048fe843d245566062118445330d65aecb59164ade338b48d548c1842a077c8b24259ade210ec12c87e123be2304024803f21d23dac22691cf285a04bc89648c1887666047b5844d239e50b4460598188766602b78c7e104b25bc47b5847b007e660603e805b210d5bc63f091df118209643f096f1239e11b4a16597f8f5e048ab78c7e132fe5bc48bb597f84b21f840e691990192402ca8080cf23b15bc63f091df2de223249bd8551210e018c09e93a521d15bc6843806310f204f49f490e923cb0bc497942598fc2477c8f28f6b04b24664064900b210e020c09b92a92259230609b912c84b31f848e491df0fba479c8f28f6b27da230412c88bb128265fc34881d9039a456c6e0917721d204dc896942d01be421c8e795210aa24dea9efc13d21d147963f091e503ca46629bdc64926f547963f0998923b265fc3ee91e72392477c32693df23c6077c8ad80370afa22ec460870304b21a4434681d322ee5bc48f284d527aa473c02a942d33015bc634c8d49239e547c84353df8fc2662c3ee87e123be5bc48e4997f27be0844cc5c1df22b56626cbf87dd0fc2477cb7891c903be1a348ad93df0412084410791e32016130c36f9483016d65fe3f091c923be193421d997eb30f47dc21f9212b30b472409c9130b303453c89699812215660e38c91b6b30300dca7a596d8c82206aaeac3bd2baa5e3ab90d96d1f255bc6b9091e6ab475bc4ad1597f887e11647b5945d239d65f62e18544b2f745f421f91788b3716a42cd8544b2f3175cab759778b421772cbac5cb0a8965ce8b19237057a4762bf3c0132fcd55261d19548b2e365c40a08459239165c67bb8f6b087e04e47c1942d1e8d65be1bb83ecb2db110c09a9217285a45129f0c5c527c21772cb5d161087e4572cb4c5c902cd659e2e1927ca863581436c87ff28614fc64ac93f102d96596aa893f126f94e461539390b2c7611c1ef5961850e5ee2cafc391050e1ab4ac597b8b2bb1b2cc16595b874e5be2cacc64f086157161e49576866f0e2c19b53938fea07dc9c995c4b2af1e5c2b157618b7e5d82b8dc2932e355b6e1a796da8603014c180565f8efe597a3bac3b10ee955561e39554aae30eacab84dc180663702c38c2b530e139960358e64b2ab0e0401286a506e20902438c05910e1533631e94ccaa770f0ca9d55bf878656faa9fc3bd2a7d5bae1d596d12dd60bb2bbbc38f2eed61a60a79868b2a71ebc2ba595186f616caca7d92332023dc67b884531f1965361cd8804b2970e640ad5949876a0e1abbbd77702b5651e3178420b28b4adc482594387764df2ca0c06927494996ab58ec106fa4992c9fc3d1070d3c0606780cd1e0164f60088007016164ee32e8608b27341acc9bcf2101923ecab47c4c72d1d081610286a2b26b426c0678f20b24b648c7b899251f1964ce13d8b8eb26309fc1428b66b25f006400580b4b25b038c082592782fe649ac95c5d510251e861d587a0b253116c8f95923b24647e42219214b24f060c11e592588823deac91c44f08b647b2bc7c3912f1d64863528024b23f50e49659658b23b09fc5ad591b9b3603246b45919819a3c2ac8bc625083d64563cc87a31999644e3cd914291cb239445a59118f322c3ac87cf071eb203347b3563b8be258eac86c17f030207bac81c17f3205642e20e800d0c116426142827f1325641e2fa86030dc1588e2f69622b20b4c742a382e30a895a4e1d49692b20706040f45901a412488c2278f84ad1f18acb4758ff894e2e42c7ec39107b50b4e1dd927285930b4c1645715a4de5c52c7dc06300ca5d5ac7cc09d15a963de1c68391136163d613d8be6ad5f0eac0a692b12d5e0e1aba6c17f030a5d32bc4c3912f125c5aba6c6070bea5d32762cec507224a92c60d0d11eba04ec86a50d1a3263d6409e90d0ad475a8c1ef568d80225a32bf9c76b2fe560b62e6982cab57520cad595b0a69b17349a6880e910f) (ReplayFast.packedGroup 6 0xc2be8deb0a3239bc171939c9fe31c0c7298fef122622f4a078e0512821ffc2d783850b4a16740bf8e631fe2396c1fc8659285a4da425084730c5a18c472b8e5f1cd2101c7374ff19ca6503c702937b0aa24cd46de4fef82fe3fba73ec1db03ae07140ef817f122239f47338e371ca63fbe7f78e711cc618f4a458e6f0ffe54743ea8e570bbe4f744918e690ca6589c73687111cbd3fbe31e87cb0bbe19b49ee86111cd2395c25096271cc6397ca048fe58e22396c32a8e6c9f6f4cd41354e7d83be07140ed89111b363ba26cfc6530e0d12863ff87fd02fe0fdc3198608880f185429284a1080d367612387069b3700f43ff85af0ffa0e142d2859d02fe36741fc8d9f0c664da430486350caa366c95f8e7d1d071f543e58edc9cfb177c99d871b1dd6595c7654d9b9b3639fa6cfc7ff1b3e38e473c863d286650e474287091b91367e1fc87ff0b5e1ff41c285a50b3a05fc6cf93690c1218d432a8e7d1d3e3a8c3e5933a9cfb1844a19866d0f963bd2701ceeb28663a6a6cfc62d0c62367c31e8e491c9a1c5c9e84d9fa57e522c7764d9d8ffe36746cf8f0f1cfa091c7468e831c76380ca1c8653288d3a0e75f952510ee231c9bd85511d4e0164308943926464a3438487c1271e3bfa73ecf0f1d0639e473e94389e1f18ec31e8e3e9d071ffc74186530dfe1c24a1c8ea69d073bfc3e585df1cfb1c240624e039c7e38ec72787cb2645367e3ff87fd02fe0fdc31986090c6a194c6cf8e391c9e4afc3e58e490bbe589c38d8e429b3f367c6cd92bf0faa177c38d8e0328123accb138eaa9c07494cb138ece9b373a24b1587c90c1a177c38d8d9a9b3f3abc02c8e7f257e366476e871b263136766ce8e7b1d6e4cec3ea8eae9b3b3be431d933b0e2650cc335860d1d4e13546cd87d51b31366e74196271cf9366676b96271d85266e308860f1d411fdea8284f92a1d062627e8729016e40bc3fb84fd016e3c3c27e80b70e4a13fc38494531b36062402d94271336367480d8ff5202618ec3088d989b3b02dc4cd860d20423fdc31d8d998cd6244402d93e7001201f24cdc05b284e36720c4cd9b09fe514c27e80b713361c946cc81889b3b3674220844b201d36768068457202d3666a298d98831313f405b84ff09ca1c246ce86131b3e18f43358fb71226084443381889b3f184c7fa8ff1042218eca6881889b3b3edc7d7860d09fe1c2431d8fa7007a19ac488894126c63ecca1b8fa49b3713fca2984fd016e266c3928709038a36648108fed0c7602dc27286130cd6244c4338189042240c20c4cb9115ae06249b280b9091a16fc1ca80332a6a12aa6ccd02d089640824cdc72d20091fde27e80b70e5a40144cd84fd016e1ca4392872d09fe139437287091b32366c6ce80b700a601bc3fb83011c0609fc6cf81ed263a3fba3fbc63b00a60fc48148ff30c1a35ac6da891104f625043fb937a9c07014c1808e0317222b5c5c1848d0b7e12acaf388d51736215cbaf4e0384f6367c7fa8fef04224c747f24d9f9b6a18348184d9d89fa1ca405b902e9b37113cad64d9989fa02dc39484ff1c063ffc32a94010862004400385d7267e36646cf8d9d204e1164a2290109b33116c23185d7201e366c6cc9445883610749d890038c5e659a7ffd01908c6405a701c99b09fa02dc394872509fe1c24701901b2a3e3eda701ce032a3e3ef2701cff120323ebc028860d1c0636d24cdc4fd016e13fc97c902109fa1cb43928729016e1c24817863b089e266c7ff860d0cd624444a094451ffa58cc2a880530c8a50dc09e90031fae3f0c1888069210951167fc81411ff9266e27f84fd0e5a1c9439480b70e1240bc227863b07e201bc27286e513365114306866b12222504b1987f70422550cc9b8fa706024c747d6554384ce030aa22c06f20520c04aa181f2933740c4227863b07e21b94306866b12222504b1987f703865bc23fbc66b1222266c5c88ad70fee12342df984b11b2213c467883f2ec212ac2829444ade30a14108827b1f4e4c5c133834517c156b62269026a9bf0d34b9553238c2211049dc4ed18c7a19b26dac63d1b6938b61e3934f0dee2184bcd48c186fa6062435c0f32f665daa2f2c3ad0b8e56b22b8c3313001131608a9353065a5ed225dc259087612ec262857103a64614cbd942d027244422b8c4bb087609643f099712e4247f22a0d987331a3e0a262c7dd0fc2096425d84c50a8215c421d9971027204fc898945121d915c63ee82590d1a12ec3f084c50a8210ec22c843f0ae250b4cc08f83243e077c30d852532d600dca7a886d2636103424d85008ae31f7412c84bb0fc213142a0843f0ae204e489b45718fba096425d87e1098a150409c914129ca415a2a0c43b23fa490c915972103be459401b94f510ca1c0c2a0942d242e549412380c3215d1506a7a88650e064514487921729ca6652262c43b09ca662ccc081df03ca074ca1684c50a8247f49219165236e451401b805529ea219438193d52482547c857454188a26612262d17908a2461225dc541097615c426291848ae315c422285e5331e074c8be45e59c5a117c9918f568ae3460c262c1d32646663a25dc54108760964b97998f007e12ec915813926c6450225dc5412e5e3b44cc793b50d0e10ec01f841f0b9607940ef97b104b21f742b89243242e45948db82bd0c3a1314432870327d2))) (q (ReplayFast.packedGroup 6 0x4fb2203c4071d32116476a440788c6116c74b404f800607641bf837b063a00042bf84a1080e013c3fe8d991b3a35b46ab8d751abe0bcc3db86110f8206b26cec1351b331ff470c8e211c1e383478787bf0f6e15443e0842927ae4c8a2bfc0010afe355c5efc1351c0115fe000857f0ca635d4504c1351c4115fe000804f000607641bf837b063a197c2bf82f31c4921be0a08e168aff16942d585770c6a50f438189110bda076400087ff0ff61ee43e08ebf1c4a15fc14782970db604d46b68d711ade19de306870b0cd115fe3dc87c10c6a50f4381891103b2000471286770e1221bc09a8d6d089615fa437c0010bbe04d46b646778cee2f6c5ef86e71df119de4378ca50dd619da437c6f70cef04d46b8457f9daa113c6b4400386fe0dec18e80010b4a16ac0bf81f10c4e000c437867b0cee192c327857f1dfe0dec1bf831d141236646cdc38306f609b472d8e3f1d6e0bd41258d9a9b330e0c1bd826d1b32380472582f70ab6366c64f86e91931366617a8d991c3a366c1258e049b372f745ec879717bd366617a855b1936327c64c87cd0dce3b62504c38306f609b41bf831d1ca638e47048e7b1d0a0be42ad8e1090df05fc1bf837b063a00040f8862700061ffc3fe84a10c120fe41bf837b063a101c43786911412356e6ad8e09026e39fa504c5a50b560fe42bf8d991c0238fc7228e4f0aa60bdc5044d9987f2101c2d285ab0afe36647108e172812383a6ccc2f3142e282450887971aea04dc76e486f8b4a16ac1fc857f06fe0dec18e89fb149629943d18e891c9e0bcc7104407880e35a475784431d2d101e2038d5f089a3a42203c43f08b2358a001c7ff0ffa169432687bf2c0e1822000c1c503ae076c000843b10de000c203953106fe0dec18e843b007a0e0c3fe85a50b563c3c2bb8d9b0f721efc319841d0f82194c1368dd51b32396c71f8e0f1d6e3abc1798713049611745ed84fd1d55366622584471c8a398c76c8d991b3a1c4c306822e9bab39fc2258e7a9b3b01644878e0527aa3872203c00310de00040ed81d7038a077c20385a50b5615fc787837f06f60c7421d8d9b1b3a3abca828e7b1c7e383c75d8dd505e6155c0988c9b1bea150c3f54e1184962f626eac7c90faa3a226cec44b088e39147318e7f1dba366402c87cb2702183438b822e9b37366c220844b1d2d366e75784571d21362e3898ef890df077c77444078002018421d94c6834f1ffc7f84003800210ecc5b400183be000400181a71d61000e00081df1cfa1c0c0ed8e81038a391c0eb8e67000638644a080592a4a4fa49bd93d5048e0bc4721855127b63b920d3c00103be37440ef81c503ae076c0008e671cfa1c0c7408e470006386421c8ff480071ffc02a94dd05e64f5431a81a71b3a3b92000ce7d0e06076c0eb81c50ffe0dec1bf80031b36244c45e8001063a21bc31e8d8b0ffa16942d58e091b66385c02d8dd51c42101c707857700b21efc9ea86531c39101e3ff85af070a16942ce817f07f219649b484a10c5a18c47068e1b1c3e101c708847305dd375670b85a50b561e4c17a94090af206a4707824b292638726c5c05529ba4f2c0d593d51d0a3a241238d9e90df00040e28e0103b638e409c8e44800307140eb81db1cfa000c6cd8913117a000431a863d1b163c3a000c1c503ae076c73e80030e061ff4000886f035650f412382f11c86375432c85730f7d37564a0870327aa50f417881ab048e16bc3fe85a50b3a16ac7db87bf0ca625546ea4fb78aa210a44aa8dc69c870bc40ed8e4312aa36fa721ce7d0e064e044aa8dda90df00040e28e7d128221bc71f84290aa2390a724cfb70e0d390e99a8db890df07140ed8e3903ae39f40018d9b122622f401e837b06fe21bc18f8d8b1c8637a409f8e449c870174705842b00f9362e0e283f9007a1ffc3fe859d0b5605fc25086091c7618c40cc8e4d291237a406f94a090df0fe43ff85af070a16942ce817f0cb250b49b484a11c8a11cc31686311c76390c72484071c9900060e281d703b639f40018d9b122622f438187ff0b5e1ff41c285a50b3a05fc0008fef10de0fe432c857326d212843df863105e2362c7228e3b0afa39326c5c1a9048e25246e68dc30afa3762437cfef000207140eb81db1cfa000c6cd8913117a1c0c3ff8d8b00b23ffc4378ff30496367c75b4ff383520bc44aa486f87060dec136865309423a44308840b1d5e146445c857d1bea21bc75c4d8b838a076c7f7800103ae39f40018d9b122622f41c1837b1fe609b432984a11c76596432984a11c7636e402e87ff0ffa05fc9c280bf0dfa362c00e9609094e18b47244ff3818636e27f7c1c503b63fbc7f98db91fff01646e34ff386fe0dec7f94fef9fde3fd61bf837b038a076c7f9c31f12793fbe7f781c503b636e46ed82f51b7d3fbe1bd81c503b600040eb8e7d00061c0c3ff83831fde09ac7f98db904963fc46eb4ff3835236e27f7c3f906fe0dec0e281db063e075c73e80031b36244c45e87030ffe0e0c3fe817f1fde06a44aa826d0caa547cb24860908e638ec3168e43293a39227f8c6550e0d3fbe123837f06f607140ed831f12a938de3e587c91cfd000e381837b06fe38dc729863d281e38147f78913117a3fc418f8e7105ea4e049f481a91cb636f47298e710f96398c0018e5708de592464286f71cd9000e000803d2886) (q (ReplayFast.packedGroup 6 0x46e42488210236051a34bc48f11a61a5a6adc99b0c7a19ac1418e409aaf1ff475189531d3d353e66e834b18d92f7e30887fd0ff60b6c318878f31d614643e0840b25963b42096c00303aa04b473a47dd8c661ff43fd82db0f1e150c6f5813d1cc504b602893d50fba04b40678eca825b1f744fd84a100061ff43fd865301922f7c0968a591b8a285c6ab82d11b2e353c6d24d578ffa1fec7638eed1a9f1c6ca5d98ea942f18cc3ff87fb05b606447768da5098e1b82096c9fb000618f4028943d0fba12843298a171c82091c5ef93cb01920bc4488894126f615443cd87a3018a04b41a7819106962f1413c8cda825b000c0ee81d51aae04b46a78d7c9aaf36146a7c2d10e812f7e0678ece942f128432a80cf1d551f7602893d513f6128472082470c7a285c48880c917be195432987dd1b8e3aec6ca93cb010653a470747dd894227ec31e805127aa285c48880c917be194c4a0943d05e200043ee8edd323637349e5808329de385a3eed37b0aa218f4a1b813d127238846fe87dd1bb52f7e4a086331bae368ca8180831db23adc9f3943700c6387250bc05127aa128431983f713f6000c0ee81d500021ffc2d787fd070a16942ce87fb02fe296450b865326d23bac75b84bf1db21b8449496991de61f7cc754a1794b201449ea84a117be195450b4bdf8942197cb2a8eea94b31c5c6b54a1789423904123865f018a1c243928d6b1de1284616c804a93f7000c0ee8ee88fbb018c842457f8ffa1ed43db855105e208b22b0c81f2a41000e0018ee90cee3a341b9837b06fe07642b0867b0c9a19f4325831f0afe0fb449d8c81065e32d2377c7971dfd15fe1bf837b063e05fc31380530b4a16ac2bf8ebb0aea366a2bfc44d1dc115860bf862700a6076433b8e8d0ffe1ff425086091d7e0dec1bf8ea70886158418f857f0dde1a444fd82f51ca11bbe1bf837b063e394417a8a1714221e5c116457f87060dec7388e4f0afe1bbc347976304da3bd412589d70dce2732377ca59066627ea2bfce4f1ce20e0c1bd868d0d225d8c1368ef5049626f22b0cea7088616742d585610fba1a442a28a451dc2149477e45619d4e110c3fe87b50f6e15441788d5b045b50bc9bd40538ffe1ff41fc9830800719dc2bf80010cc207c47468003021e1fc46ab86ef0c76014c227822d005a184418093231226244445e870312824fd420484290b6e141424688a525b215849fd8e44845b113c31d8e3b17be08b42ef4bdf889e014c31d89110e0625040d5943d0852091c1788551025a370a377cd570afe000433081f11d1a000c0bf86ef1c7601445ef93fb0e0624446a784631d2d353e31e9319045b4f74384822d1d352f7e74887fd1d462f7c2b98659285a182c3df843b05e206b2377cd571d1a000c308845b0dde353c6af88bd122619b47688f0f0872393a6afce8d17ba1844016845b0812126c9fa851900063a346ab86ef1a9e1ffc3fd817f008e037c0a08109020a06640c886e11abe3acc0af804f1b29357e3ff85af070a16942ce83f926d23b726a7c45b0c2218e43368913122222f438193fb1c9a4fb472246ef88b618443fe87fb0c62353c31c866d1226244445e870327ea4fec28c878f05c61bba6a7c63108b618443ff85af0ffa0e142d2859d0ff605fc6a983f90c124da431a866d122622f49fa8d4f0a320b8c3c74d578afe3a343fe87fb0f821f4477e86310f0e63ac171977c9a9f04ec6fe4bdf8ffe16bc1c285a50b3a3a8c74883f926d115fe746867717be15fc3ea87d11db515fe746857f0cee2f7c0018bdd01be356c6a7860f02823b6a6a7c44f028221c40318dcc97bf2f742a186330ffa1fec3c782e317bb0504507c13b1bf11bbe09d8de88cef00046bc457f894218d431983f7000219840f88e8d0ffe16bc1c285a506f616741bf817f17be355c6b1817926d2195418f8d751ae21f2c17a857f1ad21bbc507822d194a35bc33b89110e061bdc0d44a0f80020a74afd813f1a9d1bbe6ba86611ae61fac30787451942283c6548669052e244c5ee86ef117d2f7e75f8e8d000219840f88bdf0c660fdc3ff85af070a16942ce817f26d2394477f805100ee4c626adc1411c89354e0a08eae97bf12841ff8709045a2f7c71f8eb300a218343858eb70ca6354c75d4bdf894218cc1fb87ff0b5e0e142d2859d02fe4da432a8bdf1dea1c2c9294bdf894219541ff8bdf1dd6392c30680511aa74a3423185e097bf1c2c0a08ed690df2ff43738bf6800700040018d5a880f18f402894851221013e013860d1c79000e001804f080e04d44374a09826a386a116c7ff0ff608b248ec7ff1b9117867578e971db21954250440783b200046b68d571aa61f2c20385e10afe35c432a8d63123a112c6b445e1a7961c0c488887511f60bd43e5863d000219a42f087a50aae35a22bfc7ff0ff61c243858d6f045b08b4be84407a7961c0c488863d00021ffc3fe817f0942357c30893230cd2358c38483f90c1218b46b7870b0dfa35c2027c00303b20dfc1bd831d00021ff402784071ada355c6a98d750c7a503c32c870309421edc4888d5f0f824d646b4440797be101c32c8a08880f01441fc87ff0ffa05fc25086090c1618c42038d991b1e15fc3df4d8f9c423bec3e88d8e8aff18f402887fd0b4a16ac2bc87b70f82363c3368e0d1c3e385c2bf89129b3304d470c457f917a) (ReplayFast.packedGroup 6 0xc000843b25f20b6a000c0011d7e05fc00181110332066c318862d0cba09240dc8677038607040e3859d0b560aa47338e531cde39a417e804f0a8a0c0217ec7ff0e121c2c37e8e6c855305fc00181110332066c0ca86310c5a197412481b90cee070c0e387ff05fa0da419282a886d3000c0e381c30cee05fc088862d0c6206e4124865d0336066417e8d991d010aa6154836914110aa674382a90bbe1f3c73f4369809e04d470f404f8fa2177c48988bd025a522402781350a323794a468d8485fb1ffc2ce85ab0a8a0bf418083258e121c5c38986fd1dd50bf617e8e80860300b417e8e871cfe1f3ca58857c85fb4e745ee4249837219dc00181c3049239e20dcc6770002000c0e1817f03710b6e33b80010006070c6a98e7a837318cc2508111036e06e473d81351c1e04ec9798df482231ffc3fe83f9327500060008d790222000c0e38ee885a3518c9794111800607043ff87fd0c76113c08883f70c6612849b9865b05a20b6c74187ff0ff64f742ef870905fa0c0499d8ecb1b0e3baa180c7ff0ff639a46c38e5e85fb1c6c3888e6c85b70b440018111094206e40db81b3089e18ec48889412c6615440a0813b026a385cb4681290182037c6d742d180060444250865b0ffe1ff431983f726e6113c0e181c11ca63a1474487131c6e177c4888941127239fa088c0030386044474642a9805a244c45e9659093603246c887bd1b7d0446088824906023b6c15482e30602283a154c6310ffa1fecc75878f0f82146499192cb025909260a08e9682371ff432d831b0f7d0446227863b0006070c0888e79291624444a096330aa239e409d81351be6650470641118006070c08d844f0c7607040e3802d060204b4b2c94890a3a126c1248911128258cca5b81110552394c6f780c91b224f346df42a98006070c0e38135091a16dc3aa87f1114a4b6494987930fcd0446227863b12821234b1985510b6e183c1f887f102220aa43e88135114a4b6473192930e8a03242468841107e233446c84af30961a9438b86e50d2a206c5568a5309fe1cea154c7f11d124c14192884b028d04463fe8110849318eca458e8c8237183c227863b0ffa22ec45e8941122658cc6e293b92916154474487c10223196c3da40038006394206ec7fd2f0d000e00080031af102063e79358800727ec001808110e622f4088824913f60204381891101ba113c00181d5022239d452c80c90c7a1ffc3fd899b0cd61c2408d8dc51b4a0aa4776411b93f60204381891101ba113c31e866b0e124ee43e08051000607540888e75258e296443b80c9118e4dec2a8811b05b61ee432983411c060b446d142db8ffe1fec9298da7055308dcbe8411b8ffe1bf42bf8ef48223000c0ea8e75000627ec04088770e06244406e844f0222231c9bd85510192296408d89291b4a285c154411b8b5e16942ce85ab02360b6c76b82d127c50b6e3e084a1084627ec00181dd0682064450b87b90c1e1f0c32f94e324a64fe476742a985a23bb208dc9fb2772183c76d41118c661ff43fd82db0f1e150c0888ee081bb0204381891110e622f44fd863d000607543fe87fb02360aa41ff863301ba0b6c3c798eb0fba150c3e081111d861784230933a822304f46ff40dd894218cc1fb87ff0b5e0e142d2859d02fe037430781111cde3ae476d84610e364da42ef87c91df5046e08d82a984920aa472b8e6327da39ba154c99b0c7a0aa417e802d08b6102ca1c943314b216243848ed91d5e372c76b42fd9d421f3c74b42a98c7a3b44334846308b61c4c2f042498ffa1fec16d86310f1e1464753812d8c22116c9fa411b89ca1ff43fd812d0c1a044416d98eb0fba1f0408d85df0876118cb288ed6825b18f43fe87fb025a0b6cc7587dd0f82046c334412d8c7a0aa4096824908d6396a154d6552ca23ae4757843b1b610926096843b08d62964759412d8c660e0c1b9859d0b56541449b85490482284206ec0dd08c219ac38d8fe481bb1ffc2d783850b4a167472f8eab1d9a4da432a8ecf1d961f0c3898668810301444fd800303aa0204231845b089e037208dc7091b16247475f41118c1a183c7768ecd2caa3ae206ece6327aa1782040c9fb000604b40408ea7005a2f7a040c051000607544fd812d1cea4f5431e943d05e239041238d5b01ba02047798dd9034e3ae44aa84071c3d0376028800303aa27ec0968e75019224449ea8e41048e3a7c6e18d93010603749e58e0d00c6069c9f38e9081bb3a7c3ff8d9f1d450206028800303aa27ec0968e751ab6032448988bd123e245c4cd8e41049218f4a1e83bf02f20ca43f883ef005a59649fa94890a5614742be80cf050609fc13d8081117e0aa43a287590eb61ad406e8491103a0444417889881bb046c257836911aa0e7c42b81568103000c0ea89fb025a39d46ad802d019e244c45e857d00a2266c9fa851d0a565224b2c83ef0eae03244978e4104924f5431e943d02f20ca42f4848f0d2e046c354889d0eca0a9c17e93cb028e210c04080dd10390bf64fd8e410006075473a8249065218f4028943d077e00b415380cf07de032448993d502f20bf40888407103a20c446c84dc8eaf01446ad80c9122622f4488899b1c8209249ea863d287a0bc41df817906521fec3e087c30f9e355c1f7802d2cb24fd4a4487610eba1d5c13f881b091e046c4ae88191a9d))))) (q (q (q (ReplayFast.packedGroup 6 0xd24aee4a2d871e21aa4e6c3a113992826427976a93af1a3c03e49cd869a0fb24e0c0f1028d26f61e2937e935b5b8c1f649a18d9656c24cec1030a9914cec0188e70a6526460a5884711620f6a4c2d943022e5ed24b9c33507b524e627495ae91b31b34ae448d784fa5e7a469c6cd2c51212e282966f328518c61d981668c0b0cfca5a460187225b121fec3a107f917ee1c8929e8be717342a3452da54205621fec2ab067e0ba21fdc3912e310fe61e5831c87ef1a2c3a04021869e06441754017b096235c426400f8042212c296800f002e2362007c52d0b8e18c41fc83fb07ee17cc46984cb0dae023c49c800f090229944ce801d87920a24b83400f803a24e400b80bf0c0217ec37e89730c6207940e9826f001e4e844de400f87ee14b42e383fb0be6132c00e800f11a61b5c058817312e6074c1fe87fb029a16cc2eb86050bf61a443da81e70c021bf403789390c620fe4278899113ae268249cc3fb0a5a171c1fe87fb07ee17cc265801d001e234c36b80b1029a16cc2eb8017017e25cc54f8abf0c6229442fd86050d221ed455985850f2e42b22f9c6010bf61bf431889390be629445328a410dce13a484f45f38a5a171c2ee89390bae18042fd86fd12e617cc1fc83f7090201bc4c28173290656c4a3c86dd0d2207940f381d303be0824137905b139a18c41fc89ad138216c4274899113af48349139233281246024e6cabf153e28b44e68ab304fe552a4e0c3f724061b9c37589d6930b003c00e80b307f20fdc240852d12e618042f989850dba0ec40ba81e503ce077ccb7823a935b13c44d0d1d713231b9c51d49858a5a2266af381748e770a44969452d8c0217ec37e863111321cec2968a650dce2a12296c73b0a5a18c44b9889907f20fdc24088990c0217cc36c85fb0dfa074c0f28017003a02fc137801d002e02fc9d084f113822914918473b8a5a18c444c8017003a29d405f84eb214914b631888990c0217cc1fd83f70b8a234c26586db015e14b45288ab90e762612296c6311132234c2f986010db60fdc2e283fb099602bc2fd86fd0a5a2684566873b132126862789342913318042f98899135a1b6244cc5db0bb2139430085fb0dfa005c00789a1113205349648eef135a4e2c5298a75130a02746bd49ad89f229449368a649343005c00e80bf1bc125ce1fb83f9004211fc53f84f90c6218042fd85f3001e00744b988990ff60dcc1c180010dfa1b64504823d016a292c4d089ac949700047188ee31dd63684a838e6894130fdc1fc8021090a07840108a7f0c0217cc1fb83f908fe13e42ec897311321fec36c85db00020e0c1b9837f002e181400e80bf1ba626b44d0824304aa2824172878f0fde29624b9c0172c2923663fd96151131008601089391bba24e46f08898804318c41fc8021002e25cc2ee85d71496049408b913711b2450252ec5d70ae925ce2e385c90a5b29742968972950b0fe491a88d9243928ee51d828b2d4129fe1fc83f709fe11fa535c78f0fdd26b62728ab9148a29fa4d0c9a114ea1acc4d649a18d561ab44d04a5989ca18042f986d90bf6005c00e86fd017e374c5298ab31b7e37443ea8dcc94a7007400b80bf07f60ff45229643150929163558acd091a1b9c1e4954c8afb15f48d24a178bae15da508d1a722ae08547fd4a0f879a4daa504c3f707fa523a4fdc5c713c7175c2ee499b842202e249cc017003a02fa49bc55b1fb924bec91844d08c611648f7491f887e112c7b9491d88ae3df244cc3fb07fa226239cc68d052e1ce246cca6509aa5f52469c5c52bf114b629686318c620fe446c88d31dbe10fc75e48d98c620fe4770843f1d7d234e1fc83fb07ee0ff4cc088998bb6664a318c3f907ee18c42729980905f114421f8f788f7b1ef44ac47dd85560ea4acb4757b28a567a0bec28b07bd05ee0bd817d106519de14994d28bd30e84a6f452d801e054c00e85e90e7602cc41787570a5a19dc42d902d0fba5f8454247dd905e129cb9b8d668eaf003c0a9801d0bd21cec05987570fba29ac44c809d09fe409244cd7fd1519212e1fc83f709fe1a3c23f48438206152a418c2ab067e55aa417c7dd0c6320bc2ed8630905f0fdc8fb482181da256239dc4f90e751f763ee85e88fe30ef41ed47dd89ca0fdc1fc847f09021f740f381df09ca054c40085f30042003c3028757020a1e1c175873b09d629acc2a89e28fbb13941fb83f90d2211fa3ded2b71acd14b6427894712b214b4940475787ee0ff42e187570e5a151a2f4c3f707fa1ef452085c50bd229142a292ef0e5b1d5407696d68bd3171439686310cee3b7c77085e88f7b0e740a9800f07ee007424d809d1cd602cc42b895125021d543ab8a45202a19dc816475787ee0ff4cbe473b8b8a1cb61fd83f72bf2132c35ac6a50d2f023cb7446778a4a149cb6b463187ee3a9475385e98bb24a522f0c7e30f1115f68da855b22310c26184944e8a5717b42fb86dc8a3b0bd412581a889bb184c33544a1ad1e38bc0b344918a8e55f42a4448f8c26538a203c03708150e7e2e394a486d315547124325873a4a946b3430188de51c217ece5b1ce2154c73142db9b7236cc17c8dda8553091c0d340038ffe19540014249848e39020dcc1411dc102062be92cb0101066e3fe865b06221eda0ccc6eb0dee33fa088c17928d5013e34a870b0d6d000e39686fc8003) (ReplayFast.packedGroup 6 0xa2caa5457f80824eba293c03f0835148e06f943a8a3b1ffc3fd86210db10afe1979878857b000415e8e2b1c660afc6f342bd9bf60af41608dee833700040cd8e291b1a0854734436980fa00ec0b3431180ba5042154c2c11b01066e00082a9033638c2154c211041e36820d6c00107060dcc11d928b14e9066e1098d888333066460886e7182d066637b86eb1a6d046e0cc886e81bb06b40cd8ee902363afc06e8ee1089a079c6bc41ad83363ba406e82a9001e037408d8ebf03363ba40d685230ffe1ff41888ef90c96078c73a83690c12147453045238fc23bfc2a98ee08a3b15443fe87b50dde29521b4c64b000238d43ff86250c421a0c7538a9f1de10c4600786e5034a066c77480dd0ffe0e0c3fe837b03c639d4136824b13762ff4373974917ed06b60cd8ee902363afc06e81ad1df20c44464887903a2394402c93d503c639d2188d37b0553074472841ad83363ba408d8ebf01ba192c3ff81d103ce078c7288d791cea192402c937b119221e40d58247019e1bfc3948ed28337046c75f83f101ba000471a81770b4a16ac3098ee1089606b477c819b1dfe15d42a987c919f233d41a486e70dda1e7c63e419b82363afc770844b01ba0c440cd8e510afe17b415487b905e20c4c1b4822c8553046c75f81ad1df23b8422580011c6a184cb1c8e750c7603742a8937b03c20aa40158d788623112c31d80011c6a184c3e087df0cda3bf4489891110ce25046e094371bfe38946f080df0626018c43881291ca215440e796331af106b608d8ebf1dc2112c31d80dd0ffa16942d581ad1ca2195c28e93390622073c3ef87bf1af23bf42a8963327ae24a228ec00f0ffa1ffc08d8ebf1dc206b472893730cae0604225866101ba0ca42d287fb0b563bfc2ba85530f9233dc67a87e50efa1d54bf9862f187e33ac75385230a4e252c153834918f906b622580011c6a184c02c81ad1dfe58ac9eb8644835b01640008e35089618ec30986530afe1f0476881ad12220bc44a0851c8553000471a87ff0ff6231446388671232242c26e82090e121c2c36d8ef08237046c77041b980c2504208dc1b91dfe16941bd837f0b56046c75382a91c4a15e42ab936f1ca20c9c17c8c7d08ae1164774946f1af10aa608d81b91dfe0aa4a7c8ee88553000471a8ea70c3e00dc06e87fd0ff618e43e484570102510c9ac8efd1bfe244c16e80df117a22ac20380410a3263646c9411b83720aa432e864f1dd2046c3e684631af221de01f93628f9b06e4154865d0c9e046c0358e5110ee1f346bc411b9dfe3ba43e48e510b4a0dec1bf85ab1c4a15e4193855705f2326c099811b0fc921de0008e351dfe3ba4309962b12221c0c31c8051027a50f48f28dfe8f9b01aca1342a985de37820dcc659037251746bc41b9a85a389409b8ee0823751cc6ff40dd9d1a03740dc8d7881bb365c06e8e5125f2003c0c08ee1000238d47468d951cea0dcc1bd83ed0ffe0e0c3fe85a50b563afc1548877023615d432d9339063618240e987c10fde18a43178ee91de208f4753821129b62ddc1958b8282373b8475f82a910ee3a3408d8eff0f9a154cc4b8cf490ef3b8474681391c490aa600781810ffe1ff4225843f1dd23a9c32886250c1103767708e8d1b2a0aa471280dd1d7e243c6f8887310ce367206ec00f1c4a3a34179837b06fe069418e87ff0ffa21dc06e865916e612ec34389f70c112dce0d2800103d521de0d280010b4a16ac2bc935703d50aa60d28ee100023a346ca8e7506e60dec1f6837f055221d447d8877285a3bfc18f87cd0c8e0bd40f5800f0ffe1ff49ab864f0aa21e943a28efd0c46182450689f50d1a0a2c50548779d1a365473a8ee1055221dc46381a506f60e0c75f8d9b16e609b40618de09b3b000471a8445089610fc7698ee91d4e5404b138dab03163bc26cdc1a51dc23a342d2837b06fe16ac18f85751c1604fc6ff4b7380b219240d287ff07060dec329851d05e22dcc11685511c912dce3298445089610fc7698ee91d4e1ca425d8b728a3b194c3fe89530f7e1544214844b09763ba2154c2a91d7e4fa4a9282f1048e25546f042a9a85a3bfc32382f50a3a06a41548ef89b2b36540f28ee91b363b8422b94271d4d366e0f28ee91b2a018475f844b1dc136566ca8d9b03ca3ba26cdce8d000238d4309863d1dc21f5433689131222219c381935b281e37fca288e249b3317b43da4d9780b637826cac1cb1ca1364e7538ef1000238d41c185af06e616746d58243099e0854c7f4d91866a29026c7c50b0a89055e07981569b175a1493898d09b0f003c120823d01064c0a6c2c00f079e07ec15588c3250e0544caa97ef004663ecc0d4d7d86fa0dbc1724d7b80164f0a6bad55524d24d3a6b9c2852f7135c61c785709adb0a2c3904973871625ca3f8c38f0fe1357e1e58d5e9ad70cfc9984d69879a0a449614d63854260d26afc33f29e1356e1e4937c9aaf1a2c3f64d53878e4e4a6a7c3a7306d352613d907297bf0a8439f4bdd879a4b5a566c3c70dee553253ac38314e92afe08481668c0b0e843024ab984223fb2559c27b208d2a7e6a4886513352a3636c9774950b0ee41ee4a7f85121c7a53ac00104792996076808f02ad2966000838306e60a4411e4a538522283a528c3bb071e4a3a09dc13b2189292e14580d6948b0e2c19a98009483650c93896169477)) (q (ReplayFast.packedGroup 6 0x340c1817f003605d405983eb047539b64b380f30ff6003400d899502ea02c404d83e3074e35fc9584e47a9060e7c0ba4e078eee49f26f6c9e7002a007c0928581022e449a063c5c7305a1ddc2a587ef0a92031ccbb42f385e6007c00a81232e8537a61ca98529bcb2544416897285e7007c00a812305e50bd6196832f13b50bce00f800d1cd2040c6f18181030606146f682f3070e0ed4196832f13b60f344da89f1022a4d4c85e886105ea0f944ae90bf04962062179cde905e637926f6c131027e45126f1c00d002a007c0a68e690206391c0918ded022a381c6f1813f1c2537b600f80151c8e048c006814d1cd2040c4b489d901e237b46f181391bed391e1bc8181002a007c0c28e469cd3003400f818502fe0b9c172877f0209234e14988d29ccf0a5c34798509cc705343fd83b32561397e2fe81810c0e1ed41914e5b80ee62b272bc9af1ca726543af89b09c9f265407889629c9b0b4c1ef4e4b87763a4a724c3cf13666424cb14e47863a632c18f4e4593de0cd45194e4393be1d8c5334e41930e026c4d74e3f854e61f20b8c32b02e113a627495669c7b193ca1a4e3b835e4cc271ccf171e023c7c0648fb09c67027c04e8ae49c3b09c46c9826a905f24bcca7882f1c1b247c7b64e058022001c0594e01af6625626aecd5d02d937ce2e1840f25ca16a42a34def8b7e0274bbb4deb8dae59ca6edc7f30b7220fa6e9c3bb04fe5b1c9a74017802e39aa6d3c4ef084a1382651d0d5217e15548694c93891a13ac41c88d11052034c25584db00de0ffc2118484833b05cc6398ca5033a326409381171be637aa0cece1d194617246ed8c29033a324c5edc1011ba506760b98c731bb630a41dd92731c3a328c2f28ca10b1205cc639833b07660eec50583df29fe09dc13f8e0d16fa2f6c0c881fb033a498411d815f014637bc3aa82ed1b4e0dd40d897229bdf1464b478c8b23fa38047024ddb9c3a328c0b98c730776172450582b907160cd47198c9324e661141eb94ff194209dc5be8def0eea376cc714e378b6e5e62719c17318e60e2c2eb8e1d1946142caf68ca1308a38c6b1b88ac9c5703d4714c7630e09387670e8c2902e631cc710c3bb1c3f49cc4b94e1d82e631cc1c883bb1c3a3284708c33b1c2138760b98c731c3a324cbd68c99024e045c6f98ca49c3b16e40b98c73077632940b783910776216c9378947115a201440383dd1be21d5435282771d922df270dd6851c3349c49a743d984f20f6270bc3912b160f72708d2732c2d383e1c7809b2546652a706c27704fe0a145ed8b7d0dae59c2382d5e50e0a4df26edc7930f56376a3a5c3870e96203a705c5492c6a1512702c40118fd37c6142978e9bdf0f4c1a98c29066a37bc7028e0b021e37c46fd4e0ba90617542eb85dd0fc61f7c3b495b10c521d54af68c9307661fec0a68a0b0af215ec28982b71c16059c0848825007607b4973865d040620441318e013272161c63f4e0ba9061d54af68c932b6237bc0af84c31c0231fc0dc8e0980ee161c7984e059932049c08b8df29c03322c2db85c71c0217742eb8ca519321fd424683c90a0a380e41f885b26f938062ec8c8b091a13942e385b70a321a945058e01162205cc1d99483094231cc1dd816f10b6217c9378863119e238441488ad2d02136cc25808f013e108c372816716fa03b436095e51932380c7028ca10eea19e43d584850cbe073c3f64e058676585a701ca0b06b60e2c9828c290a065f0416e87830aee15d4650864d127a63a2700c5b7013a5a0446a885702ad37f62e385d70bba60b43bb99671b1e55bc02496569bf70eec6fad7b502d937be2f28def185137c61e4816d10b6213c43187f51be2175c649976d0b0e2c4463f85c90bba13e46458db3260a108c28197130ae937ce1e4816d228a216c42788630fea37c464985812eda161c64c8b1118fe175c2e485dd09f2322c6d993050846140c2bb4df1879205b4430895d24de22b46f88ca3072258741ed879306520cd43f4877f185137c61e4816d24de22b42f2962518520e241d8833529ee2df26f7c0f501e2324caf68b109bd732942a88ca10f7216143cb91429bcf0eb44074ddb9bae32626ecd55d269d14ce2dd80f70a65375e08b97a28e0b238c42e423580560144382943c844b089411a838685ef0bdc17991729bab447417a910c8c8b112c3e4947b0c89374e3c2927c9b1b17dc1a182ab0bf217b46c64dd1850a5a74af74775876259143ba92dd0d821822086c65325ba1a640864dcd80ce10ca6e4c6990caa18226e3d35d0a721e3a6e2c68b0fc9370e346873e9b7f104c05584ca9b730e44aa3928307f536ce24684eb1cb936c62eb94609b5f0114b4784210c5e204a6d5c69b010e1262007c00f3215369e00796ea9b4b003cb494da3801e5aba6d0c00f2699367e00796d09b3b003cbf94d9b801e62ea408c00f10211db6007876c8407003c1014d97801e5ada0cfc00f033d3656007960c9b27003cb1746bd801e1af26c6c00f2ca533d6007960896e7003cb314a9f801e591a4e3c00f2c0526b600795f68d8f003c3634783801e1e0a4a5c00f25e1243e0079382918b003c9b9410d801e0432304c00f0c11008e007802291570fc4cb64871874226b2437d3090bee126226ec63d09b91f3685584d521251e7e030945e8ddf0d0c998466d939e272c4dc89c713aa) (q (ReplayFast.packedGroup 6 0x5edcc2842db803e00340b881730206031c4f3801f002a28240928173152a0b6c1f583e907ca0fe41798de312d227dc95880f11bf10b6e00a801b017e2a5400f8a09024a170c0b98dbd309a281416d85a71d22177216dc2db0b4a4ac2502c3b507c60bcc4b48a13140a1704cb242db802a006c05f801f14120494aff82da9b7b003400a807d00360f9c1d183f9016264e44fb8115065a39f24fbca050b0627da16dc5fd0302181cc268e872562545c3df82db1b793a462d6964b1a953a1e30185fd0bea0054303800f2c2a5df49584a95803e0054504812515293a1627f969687f306040c283f89cff28549368a0a9cfb430409e8f3c9b7b28544db973f14152a562fe81810c0e06143488351259a61441f2831d0f7d279e00f80151412049400d89e7022e02fc8279037027e0d448244a098b86175c2858e7f0bba39f42a34171818e28240b885d7152a27944ed85c31b792a567428335071628247438a951d13611cb0b4e8782e2175c98780c71d0a36f60ba8e7f0bba142c0a685d70c0617f42fa8181030600540bf801b1cfa3a042a3815f02c202fc98484f90db2126412185b306f6619c13a9909054636f2742c1710bae282451085c30bba39fc51b8e811d0749b45144e818bfa005427f93089cff175c00a801f2ade65fc6d84e7d8bfa005498f4e458342057c9aa4aa987160cd41dd83db115a49bc6c897e1155136461c58d909aff007c00a8125030206144ed89ef13ce27c41c88a411b165d047224171803e005409280c702e235fc4ed89e7328649bc43088ad12ba39f4b0e89f09cfb276c4f88391030206146c587a32c2e39164da89d906524e9a6bfc01f002a04940c08d7f144a045c51b83c92fc62174430889b12ba38fc4fa961d0f260d241914e3f8f4638fa704c755058d36b61458e4c9aff0eec06381711b5a0e5c6c88aa882e3007c00a8125030a27bc7228a33154a0e2c1dd994324de22b41eb827f13a2627c50981710f462b22504ca0902e9299eb6b8968947b0a9cc304a09947a003400f8519021217d430380c70f1e00545048d7f14661d8c5338e09218e04943d790fd0b0e2864736c3491c871a443f54e098302043c08b8a251bef0d242a74a67802a007c0918a6713e935fe6bf8ac91bcb0eec6d6d84712e52a261de8a889aff0eec544cde52a25299e08a90c69413003400f85190212031c5044a3d801a007c28c8109018e0d9407a8a0993b627bc1dd85b913e2362c4da8a0913d628f44ca92731be128f61c8818105260ebcc9397230d4a0f3c40394c113b12826145995f2f12385c4ca86ab2d56390a4b7c5c30bb90d9607980f512cd031e4b78e63076a57b4ad894830766053406385c7001a005400f810902e6059c047968f12fa28241b28a2901ea627414189b9079e048c4fa811521910d9604787550b8e1fec00a801b06ca17742eb80bf002a17f4975833501ea0ed4006903b0fc65a2c03e8a3d105e3a3c52692ab2e0d0d9619a80f5011e1a941da8603003613942ec84c3093216cc2818a67318a0d947368a7094cf3a4c44743658b6e0d946f64a3d801a005403e833501ea0e2c1da8a3d07ae0a2c7048a4c947b0cd407a83b51162211c5338a4d147a0a2cb824a6780ee5c7a504ca211cda2a224bec00d0036558cb7c80b492df031c006801f020625f44b78a0901e21fec0c181851c2a299c6bf8175074e0e1c1e583e305e62802533c09b013a268c7478a6694130e5407b87fb2ed621349378175074e060c00a8185003602fc0b78dad329125f62e387770a922824cbb496f803e003408180c70b8e1fec30185f5030600540c2817f00363854738897901ea37dc2c3858112de25f42eb80bf0bba05d46d684f909fe0e9caf386dd070e0f9411d4e71b18e05d26fbc7fb030606146fb8175074e0e1c1e583e305e625a24bac963013e25d2504ce71141139ee27c85dc9413171c2fa800d0eee1524504854b0b42107473cc4ff0bb939c6c168777097e152a70ac00d003602c474797f09c271a34c284e07b05205ba504c6030bea5894c1683b10db9145e2e3951709fa1b2cac740c78a2e031c2e38a090bae177470a83290302061470987af1c0e0c7a709c32913b20bcc1d382f49c0f145c06385c71412175c2ee8e1506520dac1da8e07109a49bc70981810a9e043c0b64e1589ca171c006801f00360ecc73195b102e61a944ed810905ea059c4ec84c3079e02d44f889b52ac64c9c4f54a09818e279428b83290302005400f89e71412398c0b983b5024a0bd46eb95a713b128264b380c713ca145c1948a091c0e21349378d5b13e1381e4b380c713ca145c19487fb0306061470383872eda276c1e58e1385e62762703c5170652378a504c36b07120e9c4ed83bb1c0e282442d4e0783020614b36816d2dde2762063c5170652003400f95ed0206031a6f6c48d29f9145e2e3800d003e145c2ee85a11bda27943bb95ed270d37b670389e713e20f246f68dd70f460d244ec45179c0e279c08b801f002a04942e387fb001a181c2728e470bb21ddc4f281090a2e14142c08e15218a384c07985b312ce122c1d995b102ce1a9425a808f2bb2277a703c00d003e391c70387770211381e2e385d70bba003400d8e070766398cad8817302ce0ed44ed808f098602d4ab189eb1cdb0a2cb834e078b8e381c4f2896701e643a47368e8f0762) (ReplayFast.packedGroup 6 0x68405a86318f4205d2203c9af0b0a269a1b2c0bd001e27d45178d4d146d04ae05e822d001e0d4a05ec22d068204ac1b2800f1332005400d8407079e02f46a489b8880f003c4cc89db145e17d43038e6314661e243af95ff137209ec8e04365801e276c4cc800d003e006c058896d0206026c0788fd2825708b41a0812a82e30d9455489e4825704ac0b899088257003c0ba8329080e398c09583bb05a60f5a203c329076a3924a7f88ad24de0ed40b743e78776381a116c2f330a2003c1f3822d145e28643478407066627d431887932ab628da318c9f70e0108b61f382f332066144007818102fe18c4197833b14aa1a3c23d847508fa2abc17a86ff045a13c48b746ff89e2468a116d3e9045a13c44399163235a466c45e85811c4d18c617983e732066144007800d002a01f4203868f08fa2abc17a8630880f640cc28800f0302003400a817f00fa1a3c23d847505ea46348c7915522da464c30f864900b216242c293e5080d18c6278919087cf640c006801528510bde2ea863085eb26ac51482891331066e17a819a8417266419789968337276419a89f4801f279c105800f03360f341e585fd002a007c30387b707ce26cc4ea827b024606041a582f687cf003c1a583e685ef1bfc17b8dd522250bde17c82f722d91bfe8cb82f722390f9e0bf819b06d6003c0c282e501da0b9c3aa820b076a17d430383e70cc21bfc3c381010f0a2b04b6b89868f0b1e643eb88148dff003c0bf819b06d6061417282e7001a007c3c281730209082e007819b079a0f2c1b5818502fe265c4db834b07ce0b9c172820b11421e1413d8a01141a640c00680150b12275c4db8a150c0617f437f8a0b0dd246ca450c0ed0eaa17d43038a130f0e0404533420b83360dac007818502fe0f2c4cb834b05ce0f344db8a150c0617f42fa820b0ef21bfc5058e970db646ea105c3511c25003e007819b079a26cc1e58a15002a007c091811513aa005400d80bd1565003e007819b079a082c4f3801f03360f2c00a8123079a006c05e83b50bfa181c3db88a1132e28344ec827b06720f8c83148a18302229c13d88a11329229e82e907105f2411a105c99307960f344db89b50fea005400f8123022a082c42d97e284170f2c1e689b7065a0a9c1c983b5112220cc10583e322252286c5889ae8b9f41cc1259060801f031c00744d1b0060aeeba8884c801f003c127c755073d003e0cd83cd0796395c15d800f0d4a0f2c1e68855049e1d7c4f8953712ae251c6b3817312cd093e42a839b13da1344562400f8c0e0f2c2fe87b7079a003c4f5824f07362154356925313be27b456289cf054e354a127cac913de284c12789d0801f0f2c1e683b50b9e003a42aca0d0ebe27622e7c6030bfa13f4383873c89a3273c0fb87f3076a0a9c453895f2aa9003e2e784d1151e1d5430185fd0bea181c0078d8f10aa2b244f78a1313a22a941c981f70dee54ea42ac6070bfa1edc15e86b324a6277c5628a0d0f462a822e7ca8f0b96173c15d86070bfa1edc15e86b3120a494c4a789df10aa567c4c344d1951e1d5445084fb081e0aa426885a90a9a057c4ce48a18c0e17f43db82bb0fe60e6c15e85bd0d66494c4ef89ed141a273c15381f71141277e3af89f10f32276215ece9113bd0aee5648ac113de284c4e8839303ee56fa154c4fb2d11066e7418ab90576394c006801b057a05cc058819b0d4a36042fa86070ff61e241548d5112cd0aa60bf8e7f01363eac1548d889cff1fec73f8efc9b031fec4f7898b013603c46c04e83957217d430382bb0ff6394c3c48e571df9394e1a88e5291432284bd54e5385760dcc1f64ab985760dccbac49638f32284a1f3c34b30a10aee0c1818505760e9c74142bb8576060c00a818507ce390215dce8715720e8415d80c7135d0aee4d883a10bea181c3e08e530f120e844ca83a512c605fcb6b91e722d603b415d4ab995723a1a748c75f14ed29ee7488ab50d5e29ea748c6b30d5a29c2720d615070d2ae61d28e411d222ae274bca130d5a282a55cc17f1d2e2ae48028e9782fe085410991589d23003400d80b09d0f060c0c28e839bc60e1a547ca8f158227bc3b08a90933b003400f85cb081e13242d4899c951f2a3c4f2875d13d939fe4c5875f130d39f622994e0951f1d7c3b18a8e9c9f1704bfa8d669c8300949588e7f1c820f9cc284e4183ce3a0c73e83a5074205fc74380cd22c6083c2fa800d003e181c17981031c9e1e247208e5321f13a1e0f3800d003602c430185f5002a007c0bf807d020610ec347847b0db6404c7f590092052533c7e64e83801a00541f3985108fa01f273ed1bd1cfa39fe1f399029cfb0f9c30185f50db6003400a8df993ae61426f1c0152c2936f60c181850746649cc90838693d727ac557875f156935fe36b83b1324d00a61d1800d030605fc00d829f0052649a554c0f112f12a565548d7e94131b64c9349ab850a0a2c4d54a058302060c00a801b30ce02fc13a83cf1cfd27de0c08185273d1c0651489b90506180c2fe801500360304380906c87f3170c285927d0fbe15e216dce83146d0af6006801f02e6040a0b8c3cf2bfd031e06385f5001a060c00f8607030a05c40b9810305b61e3c4fb83eb07d20f946f18387057a27c44f289ef12ce0f241b293f1021e04541fc89d893ef05c44f3c35105e70604006801502fe)))) (q (q (ReplayFast.packedGroup 6 0x27f44cb8285013e0a5c80247bb9a9a61e41c689ae895f0d9407b8e6313b212bc1e7871f033a2abc6a68aba8e3f0f3c4b183b5051625d2257c36507a612bc3aa80f71cc60ed44ec83d1136e0cec4f2828b0e3e19b43c9830d06321eec896813702161394b51471f86ca27641e980f71cc60ed44db833b13ca0f440c0871f139e0c8a4f2c9cb13af09fc72649cf821e0a2cb6783de936f2abc5629725139d1c7e07b8e6306ca0f4c1e883410e3d26ae13f90728e3f276407b8e63076a0d94194871f0cdb0f4c2eb866d04fe25d693983de8e3f12bc4ec85f50c0e1e3407b8e6306ca0f4c1e8830b27a60d941e980f71cc60ed44ec83290cda09fc1ef88ad24de26ac45989270b8e25d435285dd09ca1bac38f4975ab6203da257d48301ed0d9607b83b30b8e520cad88365095e25d4384956312fa5be439387310e6626640b38a1d1c5e027c14b8181001a007c0bf98831f723e9c7da8fa91f5a3ec432197be92eb12bc4ec8a2f01ee398c4ba84af131728a44dc973f146d12be0b980f686cb03dc0b980f707660d944be8e6313b228a451783b5095e0a0c4dc8975879e28dc49fcd4d13e912bec4e8a2886cb03dc1d989d9030605fc11d836481ef24fc4a18e1501ee28a44b68975095e13c481244af928624fc4b689751c2a03dc4eb84af200925d604d809d13323a3c50e44af89ca250c49f896d01ee28a470a89d713b2171c2fe85f512ea1a4c27c8a1d091a02742df898b25ba1a9425788d5107a5de24c5c5bf013a0e241d88e6b1332214c357952a92eb250c4ec893f145e25b407b8a291c2a171c4ba92dd0762266404d90310d5e287427c89e7143125d64a189d9127e28bc4b68e1501ee262c7478974931728a430185fd0bea005436e899909f212fc04d8a192612199480c9027087e40424bac6030bea1b7450e828f013a620c7de493f81ee38544db89f7127e27642fe85f5001a00544f284f90d2601f4c86493f83061fec1d381851c2a26dc1f283870b4e042e2e385dc81ef385407b82a1136d03deab18e151316145c4ba894313b217d4006801f0c0e25b451789db127e1e340858a2101ee1d847e7493f94020dc44a1896d1c2a145c50e95631332567c42988d1107216fc4ec8a2f12ea171c3fd86030bfa181c00d96810932282c74084ff0bb228642d9850b146e1ed45128797127d282e275817f22c60844bbc4a01928625b470a8517143a558c4cc959f10a623442df89750b8e4b7435296809317558c4a18e150b8e06140bf83ad12064b74b7c86a512ea262c17289f7133225b450e85bf2b3e5b3442949f787d626da4c5c00d003e04124bac98b12e927561de83b913a9279e332902e85eb003400d827713ae0bd46bf80b293cb180c2fa95e705361b724efc7250e6609ba4ecc5e5018d275e0c1817f04ee26dc17a83b1047526de0c1817f074e08ec00749b5957606743cc8aae93630e3c2df815893574df454d49a79286276a4d1c18502fe0ea4172499f87520d0c73449638676258a3ecc7550fb12676ae385dc92bf2b244af961c9327090c399823a9317026c4cf4987830a05fca1249798a0a14ca4b4c3411c75259e173872d05c9258e1978a0c92bf258c560494d872259f4402493f884a407a45ad11f05f2470a453c5f50c0e0d041a4878891433e4c8a2812f21fd17462e898428fb303b4cb347d78b0a26123c3c58910d50b5e1c5838d132908b611680bd05530d3c063412b8302003400a817f0d1a07b403e82a9081e166a05ec22d0652003c05e812b06ca0b5c16e878702ea04043eb8997134636e4a4189b08faf0ca41f34701915a49bc9a842fd8136055216bcde305fa1fec09583ad25620ed41b2822d017a0ca416b8e07132d0b5e17e812b075a0b5c05e800f001a006c38085d502ce02d43eb8015003e048c08a91188faf5be417a47bb8fb224fc1ef4701801e05d217ec2d706ca003400d870113620a1417e80b11316026c7fe42fd845a0ca41b280bd0e02284c4d898211162209c0958ac105fa0b5c0c0800d002a06140bf801b07561e8417680b50eaa1f643ed879b0cc22a940f6850b034201f2380c22d065202f41b287010f0f26bc50697dd30411c061b2839105ae04ac05e822d065206140bf8701132e0a144a683df13fa22bc458884f128e209cb32896907560bb43aa88030fb61a9474b86610f0b13f43a0470186ca0e44bee857085fb17d4303818502fe1e1c17683ab05fa26bc4cb89b11b72268a17ec2852d3a1c0216bc12b017a0b5c17e47018e0253b44b4898713160edc762470192f2599454846ff8902079c23f46318bfa17d40c0800d002a05fc31842fd801e0bf420381748c6301f434981ec880f0eaccb442fd801e180c2fe85f50302003400a8607030a05fc00d80b1016a058c17680bf0f0e398cb7c83d10dfa09ba16bc365025600340c2817f0036170c16b82ed0a961524cb383ab075a168420386ff01620a1417e840f320e5b4c53b858514d90bf62fe85f50302003400a817f00fa10740f695170d250b5e2e18365045a04ac05e83290bfa17d40c0800d002a05fc16b863100fa07b434982fd0bae142c2a3951708390bf66f185fd002a181c3dd8407086e0a1438082fd25620ed4a7f979711691c06550858b148d1bfe5608585154918c609585c3001e003400d86ff0b4218c473d80b48dff04ac007800d0036) (q (ReplayFast.packedGroup 6 0xf3c1da98f707ba22b493388150e3e26d20cdc66d029a17d42fe8607030a080c1c4819b302a0f2445697b905b5066e7448998802b02f42a0866d029a17d430186db018217f40068183002a181c0c2817f003626e410582031b4605840b180c70f12066c87491e722b6402c8f182c1042a26520cdc1852dda066a105c5f50c061b6c7788e8d01ba169433685c9041639ec53d420b830a5bb4105466d928625b44cc8a292cba28ca2a0c2950183030414d80bd149a1504060827713160eec3368a130e02495a336c94307760f4c1c883dd115a49bc33685bd0b72215445396671ba6270a453d8ed14e1215630385f50c0617f46a380c703361e241a9908326a62152336c39107ba22bc4a389431c2e5e2435287551432057c0578987018e27acae082bc8a830bc452680c1041202f40c0818302fe15044cf832907d60784453834103c605d40a683af1316281495893a9061619b48c58f9f249a45ac30989b68cdb2754547866d27a62a52502cd791ca2258c7748efd0c1e26de31e8234933f1504526899f02e6262c30385f50c0617f46a389d5136e0cec843499f8c0617f452686070bea351c4a18a051315150652680c1018e0d0c4d1899f0b92057c50c8a550bae1ebc2fa80bd0c061b6400a85dd0fda13e425f81e5262a15045064a558c0e17d430185fd1a8e0d0c00a801f024a66548434a4d853a0302523c14d075e4ac2512c0af0d9e2862510c5c31cf1030630385f50c0617f46a380c1140b0f941f48ddd1bc24ac2060c0c1017a63dc13b9276937326e405e8277146e63dc1da9274937328144cc927f13720a5c16d4a05940a02f4c7b83b504ee0f74456818107a2283e933926f141e05b2502c297017a63dc15f8a04818328dc30185fd002a006c4dc87070182568250cc18302fe0ebc1214a15a4de499cbf18a0fab1a5872506ca4d24da2982505c1952ee928061c882be93fb0a9c19697f893ef0e9c40849f58e7e1a643a049ed83e200f40f54221844202d24f3c2b12b9520962a1882493cb168c2d093552e2206824ecc5cd0eee60b436286b9101e1f941b68673271218224e8c6873009273e2de848d0b29021e04384b7267d12ee3f484bb0fdd272e14992ae937f0eccc95400b8016001c094476d86861db2112c001044926ee2e98dbe837311cc0dc41578b76055a48fc44d123d013e306804e8bc3188c2f048c186ea23024d9c5c313c526be1d19764934f0f2c6b549978b86363a291c0410a4513761bb84dc9303067458844bd897a36aa4bec37314e92596239945292c7000471a42d585aa0584083493f8ff65c02181c3cf060524560a695e28edb0f3c3b648d3873659020cfc343033d0b2600082c8905b0f2cc1946cd87825a1a2e7c2a1306d13761c18d9686cb0eec6b9428d8a1e151a0d3c1fb314d04ae49f828d025602f40d342d78b9e42da0d3c173034d08e61cb8806834f069c4e8802905062ad20d3c277030605fc1d1823b011e649c35296e912ca00a4141898082570a3449f800d030605fc00d8277034e649c11f926107620ebc04789a7128628cc4b685c11d82615442b8a2112a24a0447e8755145e02cc16b85cb025628a20d3c28d127e069c11c83b506ca09dc0bf86a50302003400a86cd0d9e09fc4e889bf072216f44038951105a0f6c1948df903d108e611c836584fe0b5c4e542f58ff6622a11cc6a50d9a1b3c11c827f137d08e613b80250306061411c8387075e250a11cc27701ba275413f89d1072216f4347880730a22544194967a834f09dc3528025051a24fc30185f5001a005400d89b905ea08e405e8a3305e6287436c896300fa1a3c1b292b1146e095437b81811ca200540bf801b1c6a37847748dff1df2069c30980331d7e635c9b2436584ee003400a896300fa1a3cc2889b90b7a28dc1e898d106820d2442d89db2a9e28ba17ac6a5127e060c0bf827704760ec41d783a9146625b472789da85e7023c05796e912d90a36179893f030605fc13b828d02a60bd41b28a3309ba215c4a88d670d4a4984446c9db301a031c51744dd8b82060c0bf8ec12aa2023c94d89da86cb06046b4802930cd0bd63fd836505e90a3605e893f0302060c00a817f04ee0a341d18a0f270a08ea146c2f3048e24fc30185f5001a060c00a817f04ee25b41d79927047602bc50e86d90e12234c146888d122a258c0f3807d087613740c08015270a277a26ec709030205fc275922f230613748b14963830205fc0f6868f0e5e286403b84f31f15234e13b800d002a640c733807c85e724fc13b8963017a250c1d7832906760cd4179818502fe27b4ba6810105c90bd60bf83b111a60bd24b1c2772bfe09dc30185f5017a250c1d79927030605fc11d80af0db21a940c083cf12c60e441c58ac9142627bc6a696db1581258eb0b8e89115e2a0456489470b7a62fa49fc27704591eee1a0893e895f36f4007432b86560a9cc624365879a0a446de42d785160a0c4dc40f7872a39aa05ec5c713b203dc73183b3076a0d94257956312fa5be40b394832b621eec1e780bd1c5e1cc439982d703c2177400a85d7274a397a16bd9090bfa060400a817f03de0ca416e85dd09120b5c2eb843707ae20bc4568a612ef626ea3ddc0f7076612bcb7c956312fa0d9473189d9003e005409183d307a21eec50a89b315020454142809f052e3f5a3ddc9630f76) (ReplayFast.packedGroup 6 0x16d42ee85a30b425f8c430895d0b7a17042528127114a25ec4bf89772aee103c0d093551312528c291497b914a0bc4bf1886112ba271c3f983c913a616f4252817307920fbc1f891f1081e29bc50f957712d7364453c89d913c122964e387f30792274cbf1926f115a16e42e0897b02e6138c51189c51be261d44d244a58bae17742e485c50b6a16644d989c712d61fcc1fa83f310821654426894510c622944bd8a9714d20e744ac8ec12fc604cc252922a914b1fcc1fa83f310822134b0989890b1222924b5c5d7138e1fcc1fa83f310821654426886326a625ac3d78579021e5f8c54b9613131d25ae4b596131405274e1fa83f30b2a218c0b649c7938e2a9c2eb89d30bba26cc2e285c9152629f44c680f30b6a0fbc1f9809d2ec2214c46884eb0955274e1f883f309ca136c46e88632fc22b2a4e3cacb0fea271c56183c9022e4df49dd88610dca25743739555156e274c14b8e8493df650c2c289eb90ba4b644b649c787e216142ae89c693b722b46f849d9aae2597c4ff49d58722585a4e3c3f507e6161441f89c391d625b216dc28b05b526e62e28e7a936f56644c749b58fe60fbc1fa83f30b7a210446684a90d5628ac451c173114526b64bb97c912f5268e1fa83f30b2a267e431816e9147228c4ccc5c10b7a25da451c7f307ea0fcc451882907e20fcc26d48f18d56359a2aec55d11e257124cac0f30a61262e0b9898e91e725b447988631ab519c61c68670930f05cc4bf48a587de0fd41f987f30eba54f4452496d87ea0fc408b855e89c762541fa83f30fe620fc2e085bd09c613e427f897714e663b40b98a1e89c70fccc4a83f50fe620fc2de85c10b6a376c1f885dd0b42168c9a7885f1052138c37b8a83131e391454b453787424dda29ac5350b1e14da4b1c15f318604224afc1fb06da0ac411e89cb0086008a4a7c3cf035e09b4744837d06525bb24a5c09d269e0a0c440493f853a0644b9349238746173a453c3f307ea20fa446c3cf2ad915762c787970ab9172e2e596d7250203b44a7973528ed215635f802890871a2c27d8488902312340b7885b10be233c41c88290956034c22184da820b0cb41978c3480830104c3181048f770a3c8874789879e0a541a2956c8f071b3c39d47758aae154c891476da30a0be48a2474d827e3cb2380c37525650b6e35582da8d8f448c8958553224d1af635e80f101ea2c8235ecaf901e630f2334c2c10cd119b63a287c5295d19a69bc818c8c6318a434d80288c13184c334400d801a27da303c00d13b1180e0068dc8821b003408645fd801a1dd22fac00d1b1916c60068d848a9b00346c34053801a014a257c00d0e990f8e0068da0876b00346cf42f3801a3672176c00d1b350af60068810855300343b6419f801a067a116c00d127d082e0068d94830b003435e4183801a33d20c0c00d16e505fe0068a9e82e300344e3412b801a26b2081c00d0d8d031e0068782817b00344a540b3801a248a014c00d0c11008e0068022803f01549f5401b891a5b7200ac5532355003605e800c801f175c975400d802a08b4007800d02e600a2006c5f50c0e006c06387890256005411686030bfa02cc5178a3313b619b419c8e6f232a0d4c0068a47079e351c837400d802a003400f83b5020603c486e40b38036031c0078015045a250c1d78a25324e1a940b880b3159105c609581712506082a0b8d8bf26ce16f415e40b39bca27ba00dc00f025600541168181030606140bf96db24c20ea435286cf01660ca41a0801b05da1d540b883df115a22bc933894726ce257a0b8c34b145e1eec51b401b802a08b4007817f03064984367929d00360952059c183002a08b494e801b04aa268a007c2a9002a08b410485fd0bea0604006801f0c0e05fc00783e302e207a40f6869308760bcc3c480b285e706040bf801502e207a4116800f07c6250c1794171802a08b400783e3128616c40b882f386960bca1f1c0150c0617d41d780af141105c62fa860705521e2400a800f0c6210ec2d8822d0412003400f80b3803602cc4a181030936171417983a307c6649c25784c70b5615340b8400f802a08b40c1817f001e4a7411d83af12861c041da45b18552005411685fd0bea06040c1817f03d61a4c23d85b1001e08ec1d781748b630aa42fe85f5002a06040bf81eb0d2610ec1168603030616c442197f10db2532a421c5f50c0e1e2400a822d0412003400f849b015e210c0b845b1855217f42fa8015030205fc0f58693087604ac11682090c06060c303926113461b640af849b12860bccbe18d4720b216c483242a9802a08b430185f50306007c0c2817f018e0aa4a64926113464a743bf942282570054116820902551c7eb5381688cdb28bc3af89da85e702f44b68701145202f4519896d002a060c0bf866d2ffa4a749308a1d0d4a0bca380c88d146505c62fa86070f12003400f810302fe05c454790cb0b6243aa007c015030605fca0d800e8c3338649964541a6a649c492b43b5928625b216dc5bd1c2d03062eb9516802b030414b801484170f7cbc7833513e1005605e82770a82005451b8ac90776066e1c89274802b030414780bd0a82030412382770c0617f42fa81810db600540f081e30552066c06e89631ca23bc46bc8ee9087618640288db50e161bf477c419b865219b40cd83cf06a6082c3dd8a2e8417))) (q (ReplayFast.packedGroup 6 0x27644f0424f849e11942dd83ef07ea0fcc3fa884111be2652127c2351556045c23285bb09560fbc1fa83f10abe138c47587f311c22b2c127852e8957119411a876b144e25ec51c4465895608d40ae83f507e22aac53181170b06157c47788cb09de119226cc2910c0912ae11a876b02ba0fd41f884ab1436289c1e481170b0627cc9be44ab87921364255823502ba045c0b6885d25b225b40b9897089b312ac11a898689571364255823502ba13cc2768a871486276447944f3846a057452b8aa3136e23ca276d8c702ba13b42e08a5b07922772276c7f507ea0fcc2da44d989561fd43b5815d143628c451184d90bc6287a26cc2350ed6289c0ae8a1b07e20fcc1e484f3146a657451586e709da136446e886326f913ce1e482350ed6289c3fa83f507e6170470144ab895616141f8855d09e512ae255823514de08d43b58a2702ba29243e087f5079226dc28b8aa732b62a7433289f88a2f17044d144ab8b7e12ac2c284f38fea0fd41f883f30f2e23b2255c7f5046a05742f18a48846b08d43b58a390ed6057411a8a1b0956287c27985168bc713cc2df85e289571dac11a85d724da545c515423582e608d42f384ab0a2e263a255c5bf07de0fd41f9809d0956235446888571caa39aa2f3c4eb0469178e1f783f507e6027445142358bae05740b988a52936057406e85d707de179c2f183f10bb6239476f921723fa271c97c84c1096612fc8c2902d0b664ffc91f850b0ad24914a82876d22ca085411a48e58bae545c0ae88e5131a161c4bb498d951649b454b48e58bb613942eb951702ba037428588e501da04fc97784c1096616cc74593c91a9523964c6858b11c926360ae8977949e49b453148e582e62394558926d158d23961fa83f3318e145c565898f0fe625642e09490914b28fc4bb8077138e162c2c38a7914d2142cc638a8314fa22943fa83c92c6e274c426813312b1145e1e48516914b26644c685bf14f9138e1fa83f109c514d647285348fb3251c42789590fb24a023b5c9f102ba229452789a5114a05744e28a3f14c61dac0608a4893f30fbc1f8923d242e4fdc8fe49f78bae4f4a4b8c97f0b0625c24f9d3450abd27762778516938737f43bb8e0a934b270c4f983d3138a05744528a3f2a2e05d41dd816f14c6175c42e8a4925b2045c4bd89a5148627e4ab88d9113b927ce0ae8a57114b13bc45249c787de0fc44e349c3938627c627888a49387057452784ef13862af24f7c431086617b4003841c93d710744cb49e980d64c224f0c581149127662c38583150d27269a0951532d1271e7c991fd28fe485a4e2c15d138a298c1de84eb0a2d271627988a493870ef428b49b78b06162c55149b58cb20bba4d6c41b0832001ca6a446587de0fc403b8464935301dc4c8498b81ea26424c1c38f066a5104aa8496b915a616a473c28b2d951dae2c2876a914f078c0f084888ed70ef41fa83f10f2e5ef4abb46978bae172e2e485dc8b37103c2e587552cd2166c352869726a9138e45388eb0abd1296473976a86c3213cbaf415d92d613e427284a509c605744c18a3915060d84af386a50ed6262a4b5c4a509c605742e383f107e628e42ee85d71556045c6d98e5d150613c4cad8abc914b0eec28bc3f107e625aa0aec3bb1306138c25283f107e605bc42d885f109e20a445284db150613c455e95172df21b2c28b85a307660eb4b64808f131e27cc0ae8a9693070fc41f984e512d74c040b7460782a605d2271c3f107e6181c27284e28c0f12942e3896b0bba175c303898312f629ba4c1c607094a171c2ee85d7133e260a4bdc3c912f5260e1e483f107e605bc42f885d10524b6426d84f1153a16044b64607894a171c2ee85d70b4616844b583c907e20fcc0b7885f10ba218441492d912ba136c278898314de29a4303896d318e161453c498393062a2c4cfd95b13135be41d9817493073a3c48181a125fa4d524bdd37d0b0227aa303c3f507e229bc50f8a69022e27bcabc856514f229cc3c986068fe30cec3f8496bafc2217c41488a587e20fcc27584da89c7136c27188dc914753ec255476b87ea0fcc2df809d29f916d62ca84e390c65f82252c4a509fe13e427289c709c629ccc7688a3143d138e25284ff09f213944e385bd0fe60fd41f989b50b2a0eec4cf44a5938e129427185b50b8617742d085a30ed617042de898f1c8a2a0a3b5c4a509c6271c55587f307ea0fcc2ca88632c1516d63f983f507e616d43b58a8712fe16e4a4896128ed72a5c1fa83f30b02376c4e145b58fe605cc54b8aab147216e408b83bb13a5138e25289c707ea0fcc2da811709c62a1c6ed981089c712942da8115022e281c1e489c70fe60fd42e185dd0b42168c27189c90ed627144cf89ce8ed7169c2d287f307ea0fcc2e0839d10822134aa889e513d229bc461959f135116d61e484a5138e1fcc1fa83f12fc6274c42e88610b6a17042de85b925b225742ee85a10b4625ec45289c52aee15943c9896b136e25dc4d689891306103cb64877b0ed61a2c42186030e7e07843f6496bafc6217496c84a5138e1fcc1e489d30b8216f42da85dd0b42168c45289c5134a21844ae957702e639144b58a1e938b25fc7228a6e934b0fd41f887a30ac92296bf1885d25b2271c3f983c913a616e425283f507e22a1c45285650f46280a4bdc3f1226e271c3f983c913a6) (q (ReplayFast.packedGroup 6 0x5742f5481b82ba22fa401c15d11f11d5e0ae881a800b0574002459b82ba20721b0c3611c360eec1c88e11182512ee19d832f19350d861b085bd0776030c2cd84eb02de429442d926f09fe251c4568bf52e2e27543aa83290975166eb4288ad24de1d5a271c23909c630446c58d3689c70e4414589f3115e251cae0836197fe362c68a423984722864271859b05320d8427e880311a623cc4ca49e1835e583c887933503e126564ca884d24de278430297e114712656b328995177618144bb48f386c2138c2cd829909fa234c401839d0b8217a44ca884d10ae49bc4a889e1068e1a3447949dda8aa0492479c7410d4a082c4794999afc22eea4cac5c12aa259945b648d385320e8c36789af03f61d040ee823c8b370d84271880311a627742cd8a3714525994426926f132a26645174a3789fa0a7c0618757214a41cc42d80cd2e8d28a65db9745175528960678f2893bb13f44ee80c30eae429442d884f2cca13bc5ca49dd89fa0e8c14f86cf0e7a1d0432580c30e0e1a8411e983503be049c51248d389fa234c3ab885b10c2213c4ae966516be55545dd48d3853e20c6367977e89c7200c4698a29106228a427148319a66277469b83a11a9a326441885e289c728dc1d18291256a216c4f098131a7660342714a399a7660346304a29945228dc5da96a91a6d28deb2e8a3694530e8c4d7829130264ad41a3885b145128de9368bba946b04cc91e4a33a69e304a517cd3b2e8a3492513c0772e75234e06180c5033242da3abd7e1269e305a1b0c80306c2234c3ab8299145e289c6884a2f86c2200c469875705325d7c426885324de2344517926f13c20e8cc1a47578eae2ffc5198ec12f062132519cd1101362e8414f8a279a2a3534c068c890c0a312a3abd75f109a49bc3ab8a27132a28ae1d1829f3069234e1b088030b82234c2f48a2b1a2a312caa88a31b02a2132515c36110065d7c426885324de23445158a2fafc25b045dd4a2b8b6a2786bf08a2891a717044698d152fc2216c42795512c2625644f08c4b1a0e03b41d189cd069a1dfcab448d3aebe2134429926f10fe26542da8a2711a65f8460b45b5874616d2514d353193d289e5af98d1177526569a7899486c3200c1b08a2930260f24b7f89e086c3200c5138a2b31a25cfc42d83611a1d28ae4018a299a6e5ff468a4a2798225ff45ff4a25a0ae3ca403b9486944703c40798c5292470f344914a1d83ee09ec10d4803943a288c27e8a2505322d1c1e497e110b621844a3895d102e1b9439e86a50d9e2b741cd88031b862d0c6a6875f161e181457f4a2595de35d45a34a23943a2cbc5a383c913e213ac246952f15de553456e83cd05321b941d189af03f65c8c50fcd65311928765a0926d168d0fde27f83f691a709ec0fb88d2943732c427f9618943308e40ba4a1387820454507c0f327e1166e27c859a94134964760423982e608e2503d7e1140b3ce4069488191025f8211cc9ff047228145048a06941b03b4c664a0999a20f240b7886112ba216c4a381a717120e6c27e95c32c3a1b943c98a09199a6454aa38c711982103c1e782970d1e57ac0d7826d2d16122423f881f040210bc03d802294131a2c6e296c30e6d281e66883c902de21844ae885f1072216c4a381a717120e6c27e8cb100ee13bc9bf80d304ee084c04795c3100e200c37285b91b86330466687a10ebe30c24fcc0cd1f7908e64ff8a0519a20f2465d85bd029a08e4275952f091a05bcaad8b892a9a216c1d782930dca251c6e18ccd322a23f461888a318e108e666883c9197616f427284ff196201dca97816f13f220445c4885b011e0ebc4a389cb0f421a9411c8c30940b2f9c6ba8cd0940711fc32c968a93ff332c9368cd093f332c465d8cc10b0e10048fe841b007e3e4a421c40f1085069e14981a693e75a14bc78c1693e3629446d955491cb0a4447249e1acca5d7c5d049dd9a66603462d4831968220c464c49d9853655224e6c29f1399274e1979690938f0afc4e2d875193926de14298f4934b35d469e49a3855655aa4ccd8d113322bbc46ec33f11b92666c688aef179a603460944e389c631824cad35317b1263e6ba8c14931b049cbf58c9c930f045464d497f87921fd4c6881f72ab61e4cbc8497b9a72353464e497796f635345db49719abe65044d3496d866655024afc18512bd0bee42d885d1066226c17d493f8d1a24fc3f6496784de3a146e648f3b03a2022274c6eb269e4bfc27448ef891a2b32476c35f2daa5fb2475c3a903220aac4b3412981ca01a409448e5869a5f0a35ac6b52ee9237e1a58bdc91bb0e84155956b0bc5229615583412dd915c61c8953724ba15c2451c1fb079e230cb91969512fa06f40c2476d83f60a3c6f5476b81f606822f3c3a73071178e42d89572c3a5f8c3c9810f1abd16d614f984c8abb0e3cb8c45358c5e10621f1c3a707c5145e340874087fb1dfc1fe44f385e61f9c33f9817005113b63d587a70051138e19f97c2845b08b42d9869b25b912ae1dc985887cf023c07682f6849f0cd41f341fd83fe07f4a9640abb2c2093c45640a5814a02ac01144658c4618844df43f587161d8429a83da87e70a2c2a043f18baa2f6a1f7d2ff02dd093e0d78a0e846b0ecc2ea8daf05ee012471784210c5626fa0aec23508ca12ac0b9815d049e25fc4bd898e82bb119428c823502ba) (ReplayFast.packedGroup 6 0x5cc25449238f2662ba47cd0fb027e476245bc12f21d11f9e0c1873c8953066c254898902ea066c25495630fce23e449188b7050a2eec4cc8b6d176e49bc4b54923924625ec1428bbb114a25da491c3bb1246259c0b7926f115a50fc2718d1092cf26645db926f115a50fa491cd151776027c2758e9491f31f9c0cd84a92906558c2f281710ce623e413b897b0df606ccc0f89670fbe197a47cc19b0bca558c45bca49116e093c62584e3813e138a45bc3bb133222dc5b647e7833612a4ad886a52ac632ec5c4809f091a13ac66897e1140e216c42f806f119e20a425684db07fe108c2218a1a8953066c25489ff0fce0eec0b7926f115a23e45a0838f1d1e248c1ee48f98fce066c25489ff077605bc93788ad146e34cc19d94ff176a1db447c8e4c946f17947478c5b049e2ed250cc33501e25c3a504c09b2e0d1f9e4ff87e70952066c7478a0905a62942504ca0915b9249627c840f09011f9e4ff819b051612a43f383bb124a49cc51b49259d1e066a3f3c5e50fce56c435283bb051624923f3c28b149112a651f84a90fce343c275848d1a660cec69b8acd1822658caad892330ea263a3f3c7e724da34523f3c4a9147e28e43f349f3a87e22b44c1d2672af11f9e14587e71a7512a651f819b0b8e17944f98d0f18b612a45a0809d2dee16fc42988d12d021a9496e83b1124634dc1de89828953179462d838b1a1e13ac24685c7290657b4ad887551a4608d435285b7077605bc42d885f24de22444678829115a5a0425484db011e027c200842305ee2ed467980ed0bfa0cac33c8335193212141eb87ad292a28ec47c49f38336179451f828b148e28644f985e514320a2c521835f06ba0ef45a38c612dee03c419a885310a221fc44989db318a2eec3aa958894872864145986d168e290c6304a47947e0a2c0cd95b10d4a291c51f819b2b621a942f2828b2bae29261dd816f18c222de937838b066a22da523c4f12b523452521c5bf130528fe6658cbb19a228e6bf086e7319d04a6094826a87eb0cd42c480f507e928debdc83df06762eda517c33b13ad28a61588326815302a40114a19871e0e2c57f4a09871a49e24f9d25f1a291dae287876a828f03d40a349db813e1abc10d49c78dd64eda4e2c6d30d8200a24dbd7951ae12696668991518e126561e795b49263196c3df49239262248a4bdc9b712f5263e69b95531931221e4438bba931b0e44942961692f72d7c13f8b8892630a141448cca92472e241458bb491f323e45f3828b182123e613f8283199523ce1ca815a91a717c4a3445eb9c0a4e12002c0050bd522a64279264910f2edc3cc8b7a91032d0cc888b4684530a74c43421f843e08a41c346b79a2a34443cc8c8887ab0f5404f809d15b90f565d0809b165d066e0cd83d511021adc69a8887182a34f44548ccf050a2ee40d38b45071e271a454c6b71a6a221c60a8d3d09fa05cc5a297e110b6213c4548d3911a62ee41cc809b02aa03c4a328c5f193a049c3dc834b022a1e6445fc333225522a62f4892318be2ee4078839505f9221e35b8d3509fa09dc13f827b199e2ee41d186cf306a1d0464e83c50d1a1a3c08a8d3919ee05a419997548d6f0a2c1418ccf182a1adc69e488183360f5444088a9199e221c69a8d3d077a49cc1ee97b9071e2ee40d38b44910f066c44348a9833622041ea88a9053213f469e97e110c225748d790732b86135437291ab1c7a1cfa454c19b1a6a221e9368d3c9103066c4434871832221c2271c4eb11010f560cd84e3199e22a4142827f1772305469e9875138e32744bd812707160f5408a8c5f069e44b2454c19b09c6333c1dd88871a7a22a45dc98472f7122a60cd85411389221e4d28c148fcf0cec72644e38336344c69e84e304ee263c0b98b45013a16fc3f38bb92bde2134ba8946519391f9e1e69723135e60540d28329109a056caa8835718be221c3028c9c8d6f0a245dc9465074660e44bd44e38336344c69e898f079a05cc5a2809d09c634d414c8e731cea401405b83a303f626bcb9183091319138e0cd8d131a7a05cc5a2809d09ea22021b0c09d141108e634687e68337066c1b082390776138c14286b691470a141dd86b7a4e65ee2271c3911776138c35b88ad24de2662408c2970e81200e047807709de034a35bc3bd2f1e25cc14288a516d9138e15f8b7a833708e41b0819b09c6250a354c7671262200a271c391034e0eec454927489771ff4999419b84720d841e9819b02ea0a4c1dd814d075e138c74988ad13aa25cc19d84bb1a76228c62e44e387221adc1d783bb0b7a3a4c456894507f62754b8b98bf06521d54352978b1396023c354987509c631f2354ccf909c713ac408419b8722066c45486a909c522a61458d37057e61d464c46a987761aa20cdc3bb0722066c1458d37057e1e96c3a819c8d531f041c886a90d6f345415f987519111aa61c883dd115e251c45692670b7a570470b9789153234dc35486b12b86587415f863f0e8a1e9447d880289c7138c2e0988f07760a3c1c896cb07ba312cb7388ae89c70e445978b41168659acae0436184720d8470d8b5f077605bc93789db182d0d861b0823909c613f436783bb1c3605bc9378861115a257460b95c32f1e1b9413b873c82bb1adc490815c903b01dcb8644e384720e4470d927918210d8611c836109c505760ae88a88bd7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47626dec7552f4136e608789f695470ea45514d9d865a3674aa846698c3a19a26dad92f2fca0492624cc4915f603d45964c4981e203cc624421b8136086a6d7c95d10c2356a474c8e9109936ae3528a1c9b47026c5bc4da1b18e066a4d1c3431345367e19a838b07ad270619a89c091d323a49494d9d81e25eca44bc1190f464a4a3bcc77925aa0d0c36286b902fe08e20a3c897028d366e1b783ec9b2f1d8cc594d958d4a628a6c7c77f0fdd3636372888c9b130d04bab42c5847a0b144094b8d85122e326c3d6831715361619f94b29b030d547354b3785560d049cd4aff8846157a511ca2315fe03d459b4d7f8e06007a6afc2011ad131d6155834103220b94bd794c89547064453445f5813e1abc144872104325dcc06c45b1956a042224fc3a70b9d0e1624f8530859f3154c638c62855364543cb8c74823f067c1c285b081fb1ebc1e7814d07560d0c2fa82ab055e357c55193ef0052047c15497a701fa008c1738201059d35c61c6838b16d5274e1dd89d2828f0cb40a348418a0621020cbc19703e5146e28d9584808f011c0f64d6b852e1becbe74d69879e4dda6b0c09f15a519d637d867488071754ad8852b080506ee00081ba9abf0d0ca6c45b1868616c2184c1fb146e65541208001061135763598d429aa704541998df49aa3567c05097929a933514b098d2e878f0f1c3fa98f29a8f0fac84348b7916e3daa69ec069024519d633a873e9a730ce44e04d35813a027c5674d2395e21bdc5a64bff871a0e445d3408d921e0232541c50b1505276e14489da939f1fcc4e743f98bae0fe25abcc3116ad2a7e14e8bfe85bf0e5454f42cf85be0b3a689c3a92b3914de1e5853699830f0c6604315862a6352683c46f28fd1eee0fd87ba92d30f3c4b44cf585225f0a2fac3cf0be933663178dc6999f184473e4ccd87763572663c4572999330608c8e3e8b630ea42d8408188ae020265dc0f127e110166ba8be288070eb4063880e800b101420180048c1b183400248a9875222a213cc3b904f25ee264ec7932b350f661c683d898e32f043558bc696af31c45f4828916ad31c6141827b1715317e5ab809f17c5314ec998bee986f0abc3be8028840b125c1024c31851609fc1428b60985f00e4a3e4a4d8346011c02182f6807300e452641bb83f606ea550c02515426552454c9471151309601f8420915355cc4544c178152057cae549018f6261da32bc7ab0cbd119698e962d047907fe2328692815b512c0fd81c3036228dcbba80a930d20612053c3a3052207ec0568901079a12c452980a70cae070cc3481ff0051305638b923098231bac6a048b7916e44b25ffc6cf30812f6e60c86f71a812f6668f8d452ebe2d42183c7b10f660c1a125d1af246a4504812922f2306458ca888637049658fa5e6c65515512eae4a9865327b107fe0ff96bc94c30f2c25d4a25a14a289483949f9a14a27e483940db81b604424afc57b0aea4f142858a60837706ec4af8e40943f287c6b44a81852207ec1d18a80814f294c0d880a6971300946a58aa18d4a39824afc2b3037a257a183c307154117ce28585f296f704d489c4b738be24af25b6c4930e0d2d7e3d98322968b06446be929c9687142c5a28b4300f92d1601f803b0a8d2d0e02e80612add279e054815f023e279a597d26d15ed2b169e28e0515892c460ca81ec95031cec540823c95972aec2bc4ac995821fba563cf85204603248d64ac5b0c6048a561c7fd0d8625f2560c47f090e2afe01f9946957b3cdc7b593df23bd2aeea7c857480cb019402d81f08e9b630486881410e992ae62f694a8956f3d7409c8f3a956b053c9884ab38b662ac634d86d8955f0644b59929c95570d44c714aa98e7e27d43834a6ba80629aa316d0731e5203247de4241848218b411d4aa7a6ba6022552c4bb0d852a8e0dd81210a9d023601180a901192a86b70802884531a0c1144a9f854e03c4c4c4a9d88c6115c7b74a9b8776358249fc34f127d2a6628594a2952f11fc01f8486952b1df433f87ee95270a74bbf4a918cb219342434a8f8a1615d403593d29517193c2bd4a878eba5e22542c27f150929463d58a5095070ec42cc8511101e291c96e4a8180864e32527d22f0e1648c23c6c14f2f751d263c687490ae9029e52780a700450cde1dd833694ef018c9794a758d8254244df469f8d3e6202082ca77020a29d463a4a7d83de543c2424a7b851609fc60c4a77820a29da53cc121023e008a53bc33b066a30aa53ac339184929ce5398c3519b21d8c6624a73998e30dc3ae8c2e94e3144c48a4a6f875e05341c396e103f61c1a36ac59929ad041619981048d871b543618028949f293c0114a6d834e030a24ac495017929a60fd828f0475299e3f282dd0fd90b3e00082ce94c748ac7c5813d21f529862cc8513157d19e633c86850051296e8ef912d026e3daa52cc5110af1295e915914114ab04dc7c54a518a160bcc276841732e9293e487946c832707ec1478192949b00ec17b40a38212008c05182f6848707fc12147538a221d4a524c0190a2654b20c9c3af032502a605180a8948f1b4c3c64a4385620bd251fc061297928f624c85ff0bee1eda51bc1fb052608ea50dc999198527fe0c28a5893330cb451e498980ce008a4bdc3952e050c2618484bb030609b24bbd48302e21f8c37d873e92d7004c003810892cf) (ReplayFast.packedGroup 6 0x2574bc789d52b8609dc1948d8c9e73318c6328db92e8a31526dcc3c90fb2255c42d961d02da1e4c6dc4c35b0ea2dba585cd4d18512ba657498a5161521661dd832f022a0afc9a983572afd20b6035805d09051b2602d969e83770a3c0dd86c930e63cdc1d783a302e91b2614781bb079e65540fd9873060e060c25d83a328963c3c1598a6f02e90c1e364988883770a3c3dd80831e7605341d783071e72282c0dd43079e760c1c1a487bb270a018c02d815f1cad0c1e3dd94e7035e0f3c6c4828f1e7620b4183819b186a3644c3a8cdd19ae32fcc2b88592c1530d661a987518da180463543079e760ebc0fd814d03261eec041828f30e629e49e689e700b64ae49f9823d060e077472b430780ce0194183857a9e7717ac3dd4f398d4a1b2401281ba9e6f07ecc4292ae9e5b44e487997e727493c7e6eb87050f8e62aa78cc5891aa53c5e31093f29e1f1ff43ff80289c3304dc88f45fd8b8e17f26f1c36b29852e3621895570c9e1fb2271c28509c524e649c8b8d19a52a7670c8a9d1e1e378c22a91f89e1f1184c944f019eb246440658ff89dff41e40678f189dfb0ebc48780a9047537b6147982692730a2c1428bbc8ab3216c42f955b107e20a42ac84da910716f442d885f128e20a4c519825309502ae1de80aa86cf13c404f86af0b6e24e46f688d506ce220c4ed4efb90fa276a77cc27b17093bd62db96809de7548cc9f4ef18f5e5bd2776d30705dd3bae37b8eea9d8f49bc6ad41bdafb2626cbe541bb83f60f3c25d8183052607ec1e784bb1d8e06f40dd818504793bae3738be89dd32c9cc638b288f0f1ba43c34ee5875e02a49574ee1938a5dd276ec2810c313b6e38796fa9db3045c2544aa583f60a441d1873b32aa2a9276bc761192d3b5613d96ba9da719441914ed1b1f22e12767d3532cee31da502ca0526a52c4e67496c11a09220627d8ece892b1a2c27d8843081e1dac23f8061014a4d5424a980e8d772c4c44044f38d76082cbad84f29d9f1a2c2078a031aad3b3606a8ecb9e7205aa479d25911e53b26851909b0aa642426d1c05d024935866d18d6095370e2c19a8a9a9d8f0a4c9614ec3af4a213275fc76f02553af620a968a85530aa466d879b18ed367608c8d9c8207040cb724b1396262d443cd8b14986b30d4bae8c388e5719fc39542a98aa20aa2629d93118a5252e27a894a9d7716ecbb3421f8002087a703d5631c0d365e2dc8d969d670eec7594a43874e5caa3a8c14f148503a6074875092c7258c0834307861a0c1a056c3af01592a1e2dc8a869493053c524474b8ffa1d2a334c0330cd135866b08b0a856f0adc10145218a4220fa75cc7630ec2347275bc6ad1a413ace1e483c517dd3ac6ae186e5129d33360878ccc9d5f1964a1a4eaba27e48a42aa92108d0317b43404b138f462c4a4bfc27b12fd31c66388ba89d4f1cccad84ea580c65f5a6afc1511abd091617082449d47588c39b4ea1a28248e42ab922a9d3f447c8db85572385368e04e8da29b935f9417b492f8056063248fc6ab12712476c928dc9125e247c48e4e99a45645042aa92129d2f112490a4e939f223d0c2ad8f7a8fcf64d4835451789f619d408185170fcd3a4689c855b24113a1e8ef813121fd3a0e8a098db23b100568db801523853a068fd855b225d04a61be812891bf0e8446f4e7f840251b208ec11d322539f62f885ed0f7d04ee09d8f429cf7269c30281c105c939e688f83eb225939d634881f29ce735d45a6472b8ce61cac3988e6fa9e600a2734c68d0fdd08e63aa82389ccf0d0cc274e638cfe1f92730c7b3036e269a4e3c3ad2df109f613e89c69cbf17e4bfd47518ea20ada72ec09d01362daa57ec75d15f9395e79b88b693db07ac4f698e48d031a04b5c48e991d25daa28bc4fb0a2d269615489a49cab1e8c6394e5388721fb2589c797162532ae50187e48c2b1e6c655415d8c2a05725c0c7c1110e1e6c5c04e519a2a1e6c64847cba48a477c3e5923c9c931bac6a14e41acca2cfa71fc7a9302d38ee3bf8101004138d6367947485f7045417d81689c4f5b64a934e1d909e601a70cce19153b387454e8de29c3b114422e845f1ee5386e7c3990108963de270ccf711f09385e024841c9c2b5a94ca34e1380d60492706c65300511e0600587908da71b4c3c089be9c170f243cb8dd69aa30e646a84147998204642c0814686574d4cbfb832a94c3142c7054a4da6a662bc262885b0f8a29323c3c11727750cce08a83330f0d293644882de93ff05b493788ad32c11f5e19d87d690670cd494b8d9e88074fbc20145d587661754ad98a4c858b224441981f505890c261139518832b1a1c0ca81f2858b0ec41624303853e2a840fd83cd07460c2453085eb1aca0c0c37d89fe9c0f579c1cf8769025619cc2f283510542607c32d8aaa90831fd442096368caf1a3439c81850366195a701c5c30a9135f63648740955f1d74404472d83224a74557872d1af937fe27f983e9bfb07b46fcd8dd289937d63b8812a9bbb37742184deb82564b72050c5bf0d5e0284acf9533127126de1cf95e70c520e9c2e387fb079a0a440fd89af15420bd43a58e1d103e639a3ccc799136d204e1d886d30c46204a6f1d1f5244611647c34de187621b4c5054ddd9b9a371a6eac81f0145290e0fd83cf14853726c92892f1c19371e32a92f904dd36fe8e4900b0946)) (q (ReplayFast.packedGroup 6 0x32ca2b5d1bd31c246e2299c9a505523342279c56b147a16ca26bd7a92ced127e2f295ed0211109e27c810a87c70c441f185e51772109cba088a516fd109e2f28bb90f0e2d921f1c31107a612a4145978f1d8e22b2188c3110036109c5c5838f07c6047424f89d316f9127e155834317825bb46ba8b60884f109c1e48bc0884f0c441f1811d0bca2efc1a68bb5022e006c9f881ad01da2eb41fe877f024e0bac3f781df02750c46188817317150c465da8bc107764df442e92d910b6045c2138bad0b0214142af80990622179424f8bbe8133160404c449f9bb6135c9dd442787764df493788ad2bda2efc1fd8d91033a55c418843e380360f8c5d69803109a49bc2138bb51ab62f02213c42730aa2efa213c5d730062134213810f022a2df43d785790a062f041e4810b093e1d542998587172e13e44bd8ba2893f0d243f44427a4de5f8c5e043e3803603c415c85c307c62ed42858bc10792109c9f889c3177d109e087811513ee1ebc5be43e39782045c00d80f107924fc47388bbe85331624871422384460e1a00dc94315aa006c56f926d15c9051e1e4871e81330cd407a89848037026424f809915ba045c0a3960b10be2174572883910524b641f1801b15b213f414c842715a617cc56b429989fa051c1a3888109e62b5c40196e48037629400d984b159e2b5c37282991d090f8e56e960b10be20a41f1951715ae006c56c449f95ba582c570886112ba57145724427881e1a2cb45817514062aaa1f1ca2102ea051e1f1814715c10f8e56e8adb1c162b920a3cadb01322b741f18147159d0f8e1f18ae48133175c04c8acf15ca545c4f88ad887c7634442e92d910b6238444b8ad307960f8c5688d97093e2b8a1f1c3cb0742173a0a3cadb01322b9456e83e315b216dc0a38e0b15c1051e57283c9053217a456880f5028e2b4cc648e2915c50f8e57283c901322b7414c8adb32b62b8c3ae85b915c217a47158ad08133175c04c9517103902662eb8ae507920a6427284ff09fa2b5c56c816f091a216c42f88cf11c220a4c2584db0dca108c04c8ae30ff60e7caf385c70eaa1a9435c8e3714922b6c1f1956f1b621ecc7528122813313fc56b84e515ca13f456c848d079205bc42f882909b6109c211984b0dda1bcc03b8a0701320254465885b119e218c4b085bd139e183456d97131b6118362c384010a0e1424ac2860d08d1207657283c905322b644d98adb13f62b8c3ae8ae10bd22b44083876301ea13ac0b790f31106161c3458ad68ebb1f0456d88010eba25b4569860515a2041c37195ba87d70fac619829b052a09dc40e817318460f246149706944f238475d481d84ee0a54619881d144e316c1e48a392e0e026c0b98aec98b7301c597c4f1013e035606a9707106e0d7c1aa8efa857b579c35f839f0c520e9c15e84ed1555289e14a80c30542031440e8c3304ee2cbc0b98af709e21b9cbf0909f10be13e441c8a2715d52cbeaf386a510570e6404d97072df60d7c415481d98660a6c150829516ce031437398d287d70a5414d8b2f186605cc56784f104ee5ff45ad80c3214a13e41f58b59210e42bc40e81391d95315669a8c54965f30cc14a8173165d315604d8aec965f59745974c4d8bda5f12619c29505420a6c60e8b611866306c0b98af10732026cbf0885b109e53b40aa8c09186b03c4481811c98672d8460e97e110b6213cb32817315e130a657a809b16c92f3e88191490262478209dcbcf0276050409f8f2a979f3cf4893813d21812dbe719809b16692c2e6388b0b0d5e3ada585cd5d1a352c0674596311dbd0ed62ea81ec811305341da808905952bfe15380f130b923ce04e85bf09ea23ca507c28313792836312862b0e81197e23d803f083d0b3e51894ec835b045c507411d823a0c440ba411d98ce047463183c906222c040b7885b10be2174427883910524b6432f80ed01e631541678c652ebe59947608c4d16de023c1d18df31882207413b984d1a9630a408a81ad18b617ce3d196de835b170c2eb89b30a16659c2a381ad0966336208ec3c906222c043e0816f10b6213c467865f01da03cc62a811d1e72142c2eb95e70d4a26cc2f984e507fe4dc462685bf2b0904763e08c5b0b0a1e5c7168bcf28ca30a43dc81270239197e4ac976118ca31347478b6f05fb0e6417e43118622318c63383c902de49bc4568173186650fc13f8285161630d45e7431198ce172432f85510bae17740b984e518660c446148115065e4d4c42f926f105222b4c108b6f075e283421d84f9189a36ccc52984b0c822bfcb1988c910f2549442c4aff940a633404780ed32d128362e4865f02e630cc1888c29065e319c9a9926f115a60845b785d70bba31042808077141a5aaa188caff0cbe0c44087941925f237da57fc65f0f5e175c188810f0af2140c4fb8c550b9205cc61985dd18ce1fd427c8c4d2cde59da188c65f0f5e05cc6198c672fc60c446c68c6515fe3cee1a487ec95ff0eccb128c550b0e2bfa188cc672fc62174423865f0f5e05cc61983490fda3cec0a280ed0d223e4c6c68c6505ee0c448a24f3b80ee2bfe3488c408cbf316c32f81731865197e63383c926fa21844ae961d0f26045c9dd86e52e8230a493788ad10ba4b641b28d8d16de3194ac885fd18aa06dc33d85810a0a2bfc32f4d8d98ce0e4415f8c291b162f3c9378861115a) (q (ReplayFast.packedGroup 6 0xbfc19a8c270bca320c1c88957290e5f8c9dd926f0dca0f724abc335184e17946418391077a255cb0e95c30f261b943ae810f2fc649bc1eec8ad07ba09dc6e1828b18fd255e2eb8335184e1794641895712ba213c43097e3026225642e58b088ebb175c4ce42ff877a0bfc61385e519060e44c2383da85ff0ef41c58ccd148225cc3ae8c7d115e1e4c4fd894713ee320ca898c7a842b31bc6a68cb482cb073c0e8830f00d22dbc0e4821509120594787862b082225f4091881f05fd2e8e34d878c8adf14a4334416583a2073c10a8487295a15bca4d81d1039e085424394ad061e01a4091881f0ade2dbc0e181c925ee38e45628165325e058c3c684bd2ee92dfe38d924885ff64bc71c4215839e074410a82fe913b1074801841a85ff4be417f486982a61af44ac8c4485ff0c3c03494ad034a043c434879305fe4ef464242ff86520bfc44e8861078205b25b7d4ad061e01a432e865b10d124861db83bd190921a609180e714b9085697c880c809f062c10a88691242013a5a7c9070c5e02cc29c8493083908be117940e904346648ec871b23c10e161d08d84804317041c783dd2f1222bc3aa884f104200821adc5bf11c2213cbb580f30b0214141ad8385107d2b66033949294e72b645398b6f0ec605cc5a783952ed6213493797e11a892dbe5398b6f02e62cea539ca730776387c56c4b7d84fe49cc6cf4b6f9a5a2b642e09551109a49bcbf08d2e95b32b645be8b6f160631a4539839124ee0a1413f89d316e22f4461587bb14da06ea56ccc6915b231a462b8b7f17a24d3c42d8173109e584c5814b7f82e62c0cc098c6a95b3315c56c8173160631ac518976a96fb04749368c6a96df315c539976d1c96213256dc11d15b634fc3b18d2696cb378c135413ba9ce04ea598c09b12c12c661d99625134225ac6e44ae58a064c12458d2cf05bd2206275937e80cb01949c2426186fa0982413cdc728b920364068881104e22c47bd4ae39a82554c65046158f2e18520d1c1a303d52b865a7876116792b7e2f88d9895bb58746a04adb8ebe1d8469442039e1e080a56cc39707362dc23a9c75330e2049256ac3a517b92b4e1048b6e95a30824487809b163d2b3e567813d02663c12567cfbf026e3c0a544c68b09fe19543298ac11b89291e34c96230e0d27ae52389ea949f243c768809b1631291e4cb804932cd207608e80f1103928f67cd870b1f391c361a582e48807100c527870d0e22492250cd11f236e04cc86f4a13853233f4ae68b96938b3a1c8a249c3938644d48e581351ef5270e4e19123026e3d924e1c13902823cfa4d4c28b2d451d2e40792dd0e96291a4d2cdb11f9255ba487c09d013e006a42ac191047a4ab4bf7890e8da31b4442a452d8a5a2a123eec3410fb926460939487027526168928f67026e4742458c881088e3e32440c80d104e11742228f7c904f118422f8e96901b386cc808463089a482a3edc54b05310f0e1e18eeb19ad1dd63ba91cc8f6718bc406460d8dce30822a5c6e70dd6301a201d25124961c5491a43c39dd61bac5f742cf87621b0412141fd870207f214cc2990786345c2f28d19065632f41a682cf1a1e045c68d83c902e62cc40d693f11a1203b43bf83fd0a961fbc09393b502750f0e1678d0f2eba346a167cd1b0806322c1e182cf1a320a641958cbd022a353468b81731662284c9f88d0901da170c3bf927c88070cac65e82cf1a320a6468d88dd11010b3e1958cbd0532346c2e397c11206345c0b98d0907922cc42c480f31aa6322c167840285330cac65e87b3022a322c1a2832b197a1f6c68c811d0f66043c08b8d0f022a322c3798d1706720a64745860c853304741958cbd0f66043c08b8d0f0fb634640b98b3101e2045464586f31a2e0ce4684810705311bce1a387af0de663223edc7b3065632f408781171a1e175c08a8c8b10021f6c68b83470f5e1fb44fb86d50af208743f486230b5a62423edc32b197a04740b9980d16611ece08e8d1b065632f40b98b3107925f8c07883951976216c42e8d19109e224442385c7073e5724bb581550eaa342404d82df318e1dbc5d18c8b1a2e271419c8e5b3156338c687842b0f6636c23cac3393155100e5d1829b0c090cae1958d0f0806300413f87951a2e552c68d47958f2a04742018c010bca34646c58d1a8f2b100c54d8c008807346c1958d0f1b225d0408e88a519150cae1958d1a87eb0b4c4ea432b8656142c2eb942b16620fd468b97ad2bda047468c83351c6227521fac32b0a16175c19d89d71a9a58dc6008c8b115a0d94c3a8ba2865750ac598814d1a120cac68b833b130a322c68d83bd1d8a34643fd83b313ae30041e783f5023a0aac461840287eb0ef42c4833b01ea0e2cc2d87612a7e0fd44d4899111621e540398827323e1f6a4c2cd1b0656353468b432b9a120cac68c839128562cc468d8a891b160afc4c2432b9a1250ac59883b30bca573c08e80f5134a2e8c360832a934b1794127811c8657179408e942b1662520c3aa832b19161da42eb810b0a021ebc33c8f3a930b047460080fd191525b63ec88ae92c30e3c50c488182e62cc240ec11d01ea2ce2401c3a918e91e1e19d87970ebb0ef4ad1471f8a16144c08446f38a9e07343f6460d93660e7c3b7850b0bae171cae487fb0b6612d431887b31b6210ac28045f38b8e379a2e7cbf704fe) (ReplayFast.packedGroup 6 0x43cc4f8bfc850f1794623839501e2631cac8982d19722e743528287013605544768960864b33e41928cb90a5a1ae4623452d9d86601a192c32519f10d7e42d926f134622b42ae801c864b17041ce83bb328629046c88dd31c1e216c1948c4717fa2e7414788a88437340c30080690d9632e419d821b1a0a603462385c11ba22e740c883a906be03b43ee801d1242253419297770eaa1a94047964e86bf17041c787bd0a5a1a94bba8bfc843733e4681860100d21b2c65c871d071e086c4d8815519d23a3c04d8b9c84371c9c623871d0b8e0e3c19d885310a2213c43f8893115e0f6c1af835d318a1d54405880f0d4a0ec45ce828504351c9e38e85c7071e0eb4481880f19e21d542dd973d2ed51c7607880f3188e240c67846cb8c0201a467c8d030b0a1b2c62380f1072a0ce408b98ab1a7238041ae88451a0a2244379ce09073d1b2e300806919f21ae608b88df17fa4d3c42d884f0d7234141cf89030eaa289c67846b991be2ff41e2834b2cca4fc45ce80ed053621c2300c6010d6305cc65c460199f21ac468286011a051ac66818cf907760cec3eb994301da49bc45694ff173a558cb55867399fe196e1ee8ce88bab18041dd85bd07221fcc40b961d317e201431f86950f3a1ac43ab892d10961d9a2ccc59932ed17464878afa86133c342ab8f048257381c0954207816e0f8c7e94171959e3f2a095c175025619ccab185e5134256c4a4185d502e257b40b986b90ed21f8c1038d6b03660c2414b8976861313fc7538dfc840f0ecc0a687fb040d04aeab185e502561c74ad8948302e23a9c39787ed0cb6607a095c12b0ba2381c3468dc3052e1cdc3f7877702ea1ae433995630bca1fec0a683b329061da4103c3d106120bdca5f82071de50c26c9783088ba304ac36585d10e6d19ce37986c50d7205fc38e81710ce63cea38ece0702e919fe7d78fa50aaa3eca2e8c6730cfe04ac2e896f90ed20dbc73743b59c2a5a2a095c6f30e4e1b1438e95630256391c3b48d931c0e17941da8174825704ac1d983a702e904ae09586f30d96558c2f298b91c0e05d458c941d32d104ae37986cb1c8e1ddc3b48a8902551c76339872302e22262379d5b111310f8e5689620865717941e9832b023a0f8caf68ced01321b321f1c5e507ba04741c583bb2e0601a21eec3e307760b6c51c8d048157053438480fd0686067c05583dc87c70f8c93685e50e120f4c6238d910d9b12a42acc50113f50e261dd828b07110f8e1dd828b06420e2619d897486430c841c48cfb1a065cfc5fc83e30ce22e621f1d8751a050e266818ce507123404ab188a317310e26b4d8d8b173261d45fc4321803a1504145828519f62e64ab18d0314023402163c38f07765c0a129cbf1071e374a126d70319cd01a6595817504a609dc0348b29049a2c9cc6482c70039094e4a18b1704a6217c49380691652093459385e51dd21af459095e707920b1c00e98c9068e0e243f683210e6207344fd8b2506462c8c087858109e23cb21c4c24d164e1e4c3d78dd716450c860348b292bce093459398c90e662c9427283470d4a1fb4330871d0dca1ba43c48aea858f094c42e889b10b622440348b29073e1d541268b270bca3ba435e8af9065a0a9c36682c70f260e4c56b8aab0bf90ace08781150de60072129c24d164e01a459493532fc6356c00e810f0de62c8a126cb2b04a62c946a6801d049a5cfca328aea849b2cac1298b25049a27cc58b425384a600740ba806916520a061d38d6284a73534595424d849a2c5c0348b29074e09dc5958d4d306a0072126cb2b0676353400e824d164a0a04143893b15d509360348b292ac6006c1c68e8880d315645918069003a5d0459540698ab22c8c06e83e3162e0f2c5508b27068e2cac1e48d5b10b6217c43089471112257440a879307126134034837d05660aac57c83970fd21fb43aa88050b7a2c7c395899c80d309dc18f8321034a01a4092814f070e094c0fa824d15d50e261f18b1715422c9c1a385591646045c59583c91ab621844ae88150f264eec37283cb06da0e241b783e907460c7c190801b00d225fc0928aeb003239da550cb2b0ab25d745914559965615644ced26d164915662eb83e3162e545c58f8b2b0ab2255ea97801a8ab3175ca8b8b1f053e2a842ac89f115d5156614f83a301ba0f340fd9723070e4be418a97130af50f8e5958d8b15d615641f18285003a24eec3a8ad68ab30b4cbc744e39b622a3ca0043e390024a2415f43dd87c62e7217fc3d309520eec1c8994324de22b4947401d85fe31bc1ee8c83190a138c58483c90ab22ddc1cc801d18fe656cb818c78803b138c584855916ee026c00e8c848ab30bfc63783dd1906138c58495631d1e31fc63c89b712962f52271c2ff02e631ba1eec2ff18de0f740b98b0887bb32142e082ff18de0f240b78d7510b62f5442798132bde2dda17fc3bb07ba320c17f8c8107a624ec93989d487bb138c64082ff990a0f7417f44e387a624ec2718b772ac636b463f44e3850a0f4c49d8e4c87bb0f7427e926d18fd0f7627283bd0fea31e4280848d09c6320c0b783910b7a54bc6c5885b10be556c1ee970301ba20fc5bb8bd510521e4c63e8b090a060a4c55084db0bae17242d984232829138e27e956318f2138c5bb43dd89ca0ef43fa986d18fe13f463c85bd091a15640b742ff877a)))) (q (q (ReplayFast.packedGroup 6 0x3e4080875506ca5c5cbc4894504ee3bf40da8a1486cb16e42de8cde86bf0e443008de5041249b46c58364804337941af801d0ae20c8401082b3093a0a74346815307520d3cb6d963d0e5a017c04798652dd21a9442a402186be00742b883211bca49b41de83d3023a0ea40c88021069e09dc2e786b50e590d7e1af8de5053a0cac33b83210d1a1ae424ec49d18751ae636787848cef0cac3f883bd07a622b44579267128e55dc94084a90fb255921afcde524da0474195c34111d50ace27e86cf152502ae1c883d309521e1c19083bd26fa0d7c0558068847308e41c78069029a0e2c1c687fb24da19dc1598671064228bc00e82872ac60caa143cb97023a230c5fb423984720acc1de8e11064108e633b806904720c844cf926d0f32374c00e8bf724da228cc3a8b96847319dc034880124da0ef43e0812b1d1e179411c8287188119de93689a11d1e228c5cb46719a9a0c82300c2bf00391756300924d0baa4952300c6010f861f3c9224601a49e1f1491e45d58f92490a297c8b522e914b63f48aa70fd90f76bae8c3e82f714b41ee85d5093605ec2eb850b2c6e2134338452d87ba175424d83210a5e27c4300817b1b7214b2300c49b07922e6c5fd83a302e65cac034832906065c0cbf0801d06ae5602297c52f07ba17543008b9b172e5ff4296460187ba170c2ea849b0c0205ec2eb850b2c6e213435c867701ee14b235cc3a30936136419f990529662fec080975f00d119dea328bc88a5f17541ee849b064218040bd85d70a1658dc4268671128a5d742e18519269e5cfc42d8cfd142614bc2de88fd023a0e8c034833f320a0404a5946718936240c0b980690b7e55445b489b72ac62f244a5811c82f70c84bae819b02f6558c4db8cf32e7e2fd2300c60106410f7619083dd0c03353400e43dd864217542f38945115a0f74300985b17065cfc6599563315232da300d55b0f261e5c25485d7151e28bc6168b8302ea279c3d043dd864217542f388ad07ba2f841638b59066e01a45e481010fb90f762ea80dd0c020f746168b831aaa230a1eec49b07ba22941b246018baa0c842f388ad30b661d45c145e7879249bc93397e3102a5714087879313ee12a22ead81106425f84427959f00d221844ae83c92b8a20544b3879313ee36c408784231b65157635784f514fd0c86681855d196a1754034838f064261b467d43218aba32d42ea8069071e340c1908dd317f218045cc95630d9e34042e085e72fc2023c42d926f0cee22b44c68c428c0315744518cb48bab340c2ea926d19f51756681855d196a0c846ba88a317f2069c5cc455d8a5a340c2ae8cfb0c022e641e4829f0baa34041ce85c10bce5c0c0478ce50f06171427e86cf0f0a133439e864b16d918062ea8d01073a170404d85e79a0628c40ad45d582e601a468183c90b8e157467d88d91732656c67283992e0515762ae8d010baa340c1e48e8f17320a240b98a0900d117560b980690aba340467284f50b7e252c5fc89b724b62e622aecd032e7e2fe42ae98130a5915765cc965d0a5914be6798ced0fb233f217fc01d01ba230c0a682fe893b0e3c735884f115e0ef44738d73150a16fc2ae801d1bd20d9608e8bc916d2558c0dd42ffa85601a2159c3bd07a60bfc1c5833507b622b4937812b26fa1b32103ccad2d7e32c20acc0690bca1af40838365195e30f466f839f072a16fc3aa8cf102b222c41e4884d003a659493798c905660a44103436580d204ac1b2849d0a5e32cc65684e917c114bec01885111c6213493785bb02560e7c3aa88b131660074c648277056633fc5fe8e9d19d10acec6897e305662fd224ec5e50256047461d894b17910d962f283650bce30b21b2c069300621349378207136e5f8465c43259876600c66f42ff8bca04ac08e8c2d05fe19c45b442ff9d1e0f7461d4287a5562cc210dc1730d7905ee5ca975d173102ae1e980990952086c197801d01560bfc06e87f507924df442d839102f649bc456978f10c22574abb8947029a37c46c585d5050e0c94195cb69114a2d62192c27710020f4c1958325023a230c2e7432b83762fc2192c4fd10610a1e1908c43173238d467d40ab84360cbc00e83c926fa21844ae957724de22b408b93bb06ca1b9405583211a022e644d0876d023502ae143973f01562da4c398bc8815702ac2f28bfa850f03740a68239075e0a1c6228cfd11861a3414e96db0fba06445fd873f13564cdc0af8992850f04ac747832a84732e5c5cc812b1735086e1e4937d24de22b44ea886112ba55dc520953907be0e3400e828b04362e5c5cc8b9b0ef22da210dc3df13aa0f4c4eb828b30ea2fec5fc812b0b9d026667c821b050e01a404c95ed1a0a08e46239571003a05cc1e0966d197249bc19788ad31f908e667c86011b2232e204cccf919e2180465c82390132311a11cccf904360a1c0348cf1064a34143008cb9072216e4adb85050b0217241d586b905560d0c17f994319fe216c4708947107e122c11c80ed29660ba4a828755101214bc352849d19d213f426442398b020eec08b93470f2608e438246b9864a341400e86b18722274a300c2870a5b05cc03443258bca311c04c86b0850f086c67c83251a0a04ac2e385e519fe311c1ca828719e216042dd976b12f23674428884f0eaa007442388af073e56244078cb9173a0db419a89c107b2) (q (ReplayFast.packedGroup 6 0x741e0811b1206066cb36886112ba03e40a7c0992aee0c8208dd9670ee61dfc2e1850b0a8e659c2eb89b303ee053cc1e97810cb255bc9e2889d2a2e12cc49e80dd264a0de41c08ef704ea046a0a7c9b30b86142c2a385d713ee2a3c9e28123113a053c25980dd264907de2eb895309c503e62e1877f069a0ff493e87ef05d6077c4c84005800a213493780f92fc2311a07cc8df049a579c352884f012a01a413c95630256656c190827d1206094c07c839919e22ff4674833303ee00746a882770c0909f6002884f3022311a13cc005109a49bc13c8c4731a22f2213cc24d0b8e5f04190884f012a01a413c80f919fe2ff44a58ce884f30934af386a510a621fc04a80691d1e094c1cc827917fa026c50e4279849a171cbe08321109e03e2129c24d0b8e5f04190884f01f22e72126c27910ae2544426926f012a01a412992811ace1d54352824d013209f44d9899719fe23fc4788b9d19d2130439d934f17f909361298279049a0c84002884d24de213c04a80691ab636e407c8c3e84fb09e4002885311a221349378099188e26cc27e9353162600749a78b9d09b22ff213cc279000a30f4426926f269e237c5f94279812a01a4129824d2a8a0c82129c005109a49bc62288df04f10936426926f049a1544140424d909a49bc0cd8253068e1ebc3f6824d0c0a07344d3424d8f5e0014426926f188e5f8c08789f704f900160028099049a2134933926f1ab656646794287812a01a467b8585022e34e2129d3530039001612985d7049a0ae415f83470f5e1fa43f68623000a171415d85a90b5a142c15e9890800b0d1c1e582b9012a01a40788005068e1ebc3f68095039a074cc1a83a307c602dc17f81071f8a0a1c7e542ffa5f236c2002c7af0fda1fa43118901000a056628089b2800b025400281590f1d0afe15c8095057e041c10d832106720d1487442bf8642142c2eb884d2c6e0254034839510ae25444288893109a49bc95380f1067205bc682835d0de50aee1a387af15961fb2140cd5b013109361408099049a20040cd8ec710990a061298281068e1ebc139428782823c0a140c09500d2093442b8951254e0c8213ec5d7068e1ebc2bc821d0daa16b4296424d84a60a0404a8069072a2134937824d1a0909e69a78bfa849b025403483c91ab633dc2eb95170499094e15d801c84730274c1d4215b0ca61ea07ccd4d01f102560b98094836b174caef95fb2be1047e2b0909a812b001465c811f12ce045c04a926d2faa556c659879309fa06d410a8561214a135484c42159d42081e26a9136836b3d446e69056823f0254002811f018232ca08fc00524da32e204ac00502e632b404a8cb9091a00142758acd17c102560b98005012a32cc65c87f5195a17240a684eb091a047c5c19563075e0a4c0fd8cb708ca16f4bf0885b10be218c4a3883f1052140cc2584db0dca108c0da82150bae081c65794ab0a8a30b43aa868d1105085604a8005196632b4ab18cb70b7a0a4c1d781fb08ca32e43fa85c9042a081c65794ab0a8e1514616815f0eaa36549574215b17a195a0dac005196e32e419088fd01ba08544618c2c823f00140b98095196632e465685c9013e5f8442d88cf2d8232dc09583b325ba05ec3528ef5195d03e62f1801c8157142ca184095800a05cc65c8173000a28e46564021a6ba6362002c00501f200845fe80951dba341204ac02101f22ff4002809501563a3c5ce40ab877209e4442827c812b008432d8005812a001407c802117fa33fc1dc827f015601a408f9563173a271c04d8961188d047e01080f917fa09fc04c83211a0a047c4b69684815702540108cff01f22ff413f89a10c32341204ac005012a01a4010809907760c8419d80f9004206d45fe8ce904fe08e468280ab173a0e3404f83d9116621fc6d595b084730c8440085bd023e36f42fd41b5877603e40108bfd16fa311a04ac095003a001419080f9036a5bdc429885711a2254411c84ab17f64a9c5e4832b2d822d6211cc0210472558c67f4239adee214c41c809d01f20084c989778836b00846744095871e0edc00283210662025413f83d7115e213cb7b80f904a50256002832106620edc07c8def17e1001607c802101322ff467f85d7077209fc09595172b6e341467485bd036a1394ae6848d173a0d8403483af018659dc6ec926f10c616544de8e950dea1bc44568071011e02546cf829d188e1e840108ce914be33c44e485090a0e001483241b5804202642eb951719d203e45fe827f0bba172403496f7013a214c41c9778823f03e40108bfd1a0a33c41dc8a8681f3228c01080f91739040619d83f481f3008407c8e21188d03e601081fb01ba0ea4a158069029a35a400e80ab0d623412055c0211d1e558c3394021914602ac6c5823900424a645ac97e1057e49bc430801d115a2574bc782771d6102ae11c802125320ef45cd828524e900866f282390042311405580692512374c5fd80f906421e6417f40f9847249b40108cfd01564a246e98bfb05263794622811f0c0102ae01082391bca31149368cfd01ba05346ba8bfb118600743388859034a5b6a010c1010722008403480f9075e053406e8de5041249b46e989d3015600742eb9517050d0406010806901f20e446f2926d1882069c6e98bc881f3008403483bd06be0644500801d05560d043ee97332992) (ReplayFast.packedGroup 6 0x1dc076800505ee13e40478d170b6e135a192c0f114990c8625495c903350bfe3d38a5885d715f42aa855322390b9e88a857d0aae46a2168c1fb07460f341c342c3a77a2c2a15ec2bd1ca60afc3f742bd80ba037c09193a50692613a15dc0df0d220aec1a881732ffe363cb2642bb85760af415fc48501ee13e471742bd81be10e403587ed068e048a15dc7ef068e0d340b981070f02170c530429f80ee0012115c58f0ac9084e6d3800480db31544878b5a801f1974036800e83833bfc831413ba5f211ac0e1865d0f3e07040e3821302760a7ca738eff04561d3214fc13b0426023c97c846b038619743cf81c1130a0a7c15d8f58853f033c8c98137222504ee10992f908d6070c32e879f0382071c09d87e7027e04e40a08f111e2608ae0af891b0a46103cb1e80b6827704ec109d2f908d6070c32e879f038238e408d82bd03ee08ac06680cf0cba1e7c97c846b0386070408d829f01da084c71c42bda8c624f208dc11b1e010a7e3a6829f0237046cc87429f853e033c0648f08853f0af409f829e857b3cbc0668f0284273c2c09c82be82774be40e1865d0f3e0af4109813a85774be423581c30c6619743cf8eff1e0e0b0c20794e7116e0aec2bf42c3a79a539c45b42bfa5f219743cf806d057e3c0c1688f04857f0af4a738f2a857b020c31982550afe103c15dc1912a350a965698ba8853f646456342879cba1742140c285323909f681d8133209109e67398af084a718343748c10849b1dbc286422b956e050409a911883ef07dc0a08b7a8333045c0cc4225a44a475409f90f4843f2a7424480048437349c0798b48842f045c6654213826204e409a8f308423047419c833519a507de7c281391e8107d69e787b308390766000931d2a0a12cc9924187a5d250d4135417b884a00120acc3cf04da09bc10092a904c105562c28d3882a32834210414f9422053c7f382112035053e107821322bd046e06780c9200d03de243880d00090306506841e816301aca494099890620bc0024095923a0012034c4010009010e0458988800b001404a8174803b1b3c27e93e0800b007402180c1318e0014ab18e8f02b20262002c09500d2001400e95e70d4a02c40a7804302362da4cad80f71721053e1cc809b143a5e0c43d411b972e5cfc5ce40c1803a010c002809500d2086cbb082fd02360c92058c01d0086001404a80690162086c17e80c102373a3c5c9980316d102c600e8043012a01a4c6380b1018203c4623817b18750306002809500d25d8417e8bf1136e2e4204cc321012a01a404c83c902f630ec67080f10f2902c600e98c70642010c002809500d23a3c05880990792030407883dc8183025403482fd16d21e545ca40b1abce1a943fd85d7136612d499283eb004900760218005012a01a4058832101820e54c039551300603c419c85bf19de0554673808f05fa2e6c1d1811b17f60f3414881fb0e76352c11d8187044a0a94161888f112a5d44424801d050e2a942eb93071349046e002809500d20304c0395510b7e339cc018cef0b2202c4190833901e20f149a798ab10be33dc41485d71366545c272982f19f90306021809500d2001406040f9822e16148578561228902c60218005012a01a405880c190d23114760808f01822da4baf8c3b01f226cc4b780992dca49b4367811c81f3010c04a8069000a5d7c61d84fd188249b462340c1812a026c03440b1800a02540348395300e03c40aa80b101362e6a058c005012a01a4c0395510b221f0410483a3016200742da984d1a0a33f414886e717f613c46ec40b1812a01a41ca800501e20554c019807065a13141e0811526a6050c42d885d004e224444d8d0505be2bfc660861d26ca23d42c640438086001404a80690162030467880f329da5d845ce8e8f19d103061e485c72f820c841cf87712bce001404a8069018203cca7681571c163c6400e80f91d1e1b447308b9481f3181404a829b07c50306002809500d2030466f959f1726558c4db8ced2e7e2fca060c5c72f820c841cf87712bce1b446a6975d003a398467540b18086001404a806901623b0404780c1069a03e4b09975f2cca337c5c98cf517e65cfc67689cd053e1b3c6f140f9808603e2060c09500d20014058811b003a2374060411b8642353407cc09500d2001405880c1ac2633c2058ccef1a0a001404a80692ed60d64a768b9b01e65d8467380b1003a0d549a9885d25b2225c67b8f19064223940608bfb111633f2058c4d917f6181413b829f2f0a33f2042c7ef03b20b9a021c11b01f2240c3028005012a01a402180850709010e07c8605012a010c0fa408581da0bf40a740438002010c11580b102a2021429b41f581f2046c4818605012a01a468281f501362e6c148829f17f65cfc67e41f5823603e44818d05079256dc00081870c0a09dc19f82ab0796025403481f717360e646d4853703ea085c713887a83ef36a410f414f85362e6a08dc0f90c0a0cfc1558005012a01a44ac80ed070a237400283cb0b86025403480990bae2d0cb328b9d1602087a07cc09500d2001407c80ed12b2240c00e83c11a0a4d4c42f88611052257408d85d70a1626cc272976119ce545c67e86e709c2327440c411b812a01a400280f901da2564481801d1a0a4d4c430895d07820e8467b95b90f46053c1a68e2d0dce2fecb958cfc81f3))) (q (ReplayFast.packedGroup 6 0x1de636a8bdc8b6b191c2da45e78f0a1de43c194e50d12179c22c90ae8bcf1e143bc878329ca179c0f386270c42188c3058f151e463c9401b899b10da4c6c3c0840d0a4a3c823c2c7790f065394312908e8f071e0c0f386251eee47c4344844d0c4a47f43c1c6890f06110c22c92168f07179c0f386270c42188c30587831e923e047bf8037133621b498d8f7b0a4a1e04206478383a2079c344843f0f0a1e0c7a9478590ca179c0f386270c421e144cd8f8e8f0b079c7a547838bce0164381952527aa091c0f38683282e3e723c0c49b0d061de434485008ef3079c31286890e551c7638e91f31ede11348f545e783c6079c34485e7236d1dde9ff95568eeb1a2424143bd877a2e123b9c7971ca11dc63f685731cad1dbe70b93b10bda1d9e20b801126110f6e4a3890507b50b0687782c1241d11563b7876708aa114c7b4476fa38a3d9c22d91d28ecf3d8c20091c68d0b17b43428ebc8e9b1d3421e84491eed1d367c1845523e11cf65708b048b2b3e6c90d8443240112662ca898e877b0ef45d244178bde105c24c4733967a03c4398cc5901e62c12396d23d080248aa395c72b23fa48ac22a8f928e571cac8fb845d1eed1cae19884591f151bbe3d786ee8e53110c7b5472782f611442b14721853e0522374c69909c5113e30e86e9089a113c91e471d9f16110c909471989f2103c3b5847f043e018403d80a500464d540458e7e8e1b1bdcbe688db042505769408d672cca057237ac71916fd16c60fd83cf118616c2379c291079a07ec1d18a1e8de312cc9d846e99f06486421292168dab0daca0946cfa23e15548d546cd8c2200c420546cb93be06020acc345035e0562363c50f0a911af6073974a8d6b0f3c0fd97688d63175cca946658cca426a340ceab1d22155c2a991328ce719cc34085570ab6424a340ceb5209519de54887e1286a03da339d097215a155482a4671927a395a335d4e50e5209ba333c12b1d0a1a2cbc5867507ee1be4a249403186e0bccc6c4665a122155482646639eee10fc7c1465f9f2e115c7bb465b84ee64e432d844d01923eba32ec9df03f62d9232dc27732723c7421f8f1a8caf195c32d909d088a425232dc3fd0896424232bd09b2126111c85346338c66422c8498441214d18ce319908908ae4252319c43f0896423230ecf931f2e112c7c1460d85120a0c5b145f39bea17ca300c74f0f6917ee2fd828504fe2d722fdcb8704f62f922faca7b17d60a0c66940438b86142cab780430b65165657185950f2e32922f3c5e729f238647b045e7a35611347b045e385ba25aa2efd42f0851174e2eb93248ba300fc20e85ed28b9173e2cc8a16842b057c10a45cd8c6e333a2dac01f05f224222d6c007083d0f6e3ec801a877b2ea41de83db05320a2ca1f88ad077a0f6c4c18298877b2e7c1de833b0b123b145d385b50b5a2dac939943f050235344528b788b6b0a7c93595a5174215fcabc82988b5b0e2c4c543db8b860f6c4818d710f0e2e842eb857f08c20a7c5a18f9287b72ffc1de83d306760f6c2f388ac8b2b1e6c571459189aa5f8c9a299568b1f0454639458d8d8e16348e5855b23b916362aa87748b1711447494587941a4ae22c1c1cf03a203da2bfc4ff13f515f672b8e2f043d15c66bd993d13b915960658f148a6f0a7c794452391762504214451b86a20d14653450d8fde1fb4271873e8a1317a42da893e8a0f3a14bc583f70d32138c6ab44fb87c61c8227bc4f926a9047e08f913889df36bc40c44e78df21bec0c182f31cc5138e3a38e0c8167194c05944d9813a13ac0698835106e49bc42784d79b0205ba262d0f32186155487744af8aae3f6a20dc03f083612462e1849086bf175c1af956e89573a048f6443b8876199a24ec43b0cd5102e21d840a881310ec204448988761632214c43b0851119e21d85de800b119c002446988d2001222cc4590009116e22d800488af115c002407580ea0012241c4ef0009118e273800488c3162c002445f89ee001222ac4550009114e229800488bb117c00244518b060012227c44f0009113622680048897112c002444988920012223c4470009111622280048887110c00244418882001221fc43f000910f621e8004884b118c002440188c200121fec45d00090fd6331800487c719940024383afc23b3a152ce330549061e9838186845f18f411741fd870607f21eec3cf1de104a61ba812887b313ec34043d78dee39221e2c5d713490efe1d0870c877316f448f424d8b9a09321dbc7231e2d0c1e14e8306875b189432f43a989ea17d217dc3bf05f50e661c5883282532304094438f9e1e36921c2cf0f095d0e06a389959043d0de63128e1686cb35ec3c843619b4212a21afc5c30bae27dc28599670cb2151c9848007169d0d768359067208d0cce280821e86631144002432b886a53e40fbc1f713090b169e9850b1575051e2c3800480ef334c03b86b11a7d01de66981471a820b145de935310ba4b6442d88cf10c61fd41d685c712064b747478d270d4a345c44b85b71a66175c2ee807709ca146c98242c5a6a649bc456832f3041051e6a0811d0782334c9a9926f115a367c13b832f272234cc2eb98af0f26216c3fa838b054e171c3fd82f112723a3c54182c50aea15e4360806b1492048a03bc3ad0b8e0cbc08a890325ba177469386a5145a2d246a081471bf6) (q (ReplayFast.packedGroup 6 0x43404a87e30c9a19e40c38559024d061e2bd89c3095211442c58443095504360c385fd021a182a0c3c0392bda016c6ea410d8b920ebc0b980990eda57b401c81870bfa19ec2fb95630ff604343f6850103b601e453480a3270a08cc15fc5d7149108ce25481270ce5061e2fe867b2b122b04a268656813307ec1e784850eda0264af685fd046a061c01c98dd04ea192c32a8094830f026424285fd0eda57b411a95b10ea20f3c1d781fb093e028ccb4823304da4c1c35a864b012902662428751079e05340fd82f5075e12ec2e4987303261eec1478de10a9a1d2c3a881930f7661cc3b6869f051e0ebcab187fb029a07ec1e784bb0086061c9c783230b620afc1d7814d013116c60ee864b1dc1026602d87fb01321764ac3853901290afeab183af01523bf417b81dd03b6026428082bf2b0d026604c848703e915361d780632a4215340518603078912162d896ab0375025624280948e23155c0998f348e1b09b456c826a8ddf00dca754437a61610dc04a46d18b92053425a99928b6305340fd83af037661cc0c987bb051e069c05792af0476372c97d80010c9616c438c8df9089d010e2eb80428d5744b42aa91ce88ab140422a46958efe5f22349c711237d1a2602886928d071ea4c3b46638d0635f208dc62b043d0346068934e80cb0704032811a8cbf019c986464380de61ac06797528107022c04192e48c4f0a840ba461b8c563092305c28f2f9d17a614f937e8b2b144c50b450d84fe0a2c60d425384a62f6a284d243243e112c9264491892214248fe845b24791426212845923fd124632f8f9287ab0c0c76986928607014496042fb8e9a1c72143d2dd0b2a1b442804085868e0e843bf82ab010a181213dc6ef039a399a139c3511cd10626150834d152a141a0bcc3bb13fd05a689b8557244105660ac829f1f0505668e79217027e04e48789451226d052e346829709fa05264fa850c80db05cc27f84fd053e13940368149140e034c41a926f26a6189c0a58303135d052e15084fd09fe0a7c0b984e50292281c069883524de4d4c313806d031205620a4c06d02e613fc27e829f011e186c152890f2fc22174423814928ca358430583e10bd20a1c19698af272263343c9819b01da3124285849113ed05260b9808f0c36243c27f84fd053e0a845c487fb1486198c19484610c1605240a58d61021e045c076860507aa0d7c624406d854205a4321806d074e60d2036c17309fe0a7c272806d140e034c41a883724de213c0bc8ec1269e308a0bcd34f15ed01b615081690c8618140b984ff09fa139451582a5121e01b414397e102f209ec42d801b1c3a2e9a0b4c17309fe13f414f84e5078204540b4885b10be21744278839108e035c069860b0cc609cc1528bd90a121a245a98af7160e1fcc17d4689813a3484c038c508cc7558c09583e084e713fc27e829f078204540b4885b109e139442f883901a62174423860b10c6198c26c882904e6300c68e870d0dee38b4b098d1109c21e4c68584231b6109ce27f84fd053e13640b9827300da301428498071795198e0b984fd0cc62ccc57682739c5a1e4c1394663822a05cc27f84e5121e36cc4779563084605ec57a8af315de273c28485d70a062b9c491857485f70e5c17d464382e613fc27e829f09ca189c5038d612ac65f8442f882915d25f8442f882910b6213c14f84d917ae323c37b8e2d2c2613841098793190e108c6d88c888c4f2c5426c8c908c4704bc7ee461b87465cac4e587250de512469e2849084e70d4413942fb854e0cb417d400b80ba002a305c1150bcf1184c7745958b8e37aa2afd04f28ce3c8229bd1e1239211048e7440da3fa477c90b844103ce48f21ebd1cf0e5247221b8c09b0412602a1b4d41106d10d6e2c085bb01e6141408b83c91ab665946eb870510b621743ce884f11c2211c96c81570a6205142af835b0c3600c4221840910461d920d6c3c903590bae29e950a85cf0bac173414f829e2eb2177c4b300924ec4c8b4035806a244c45e88671cb2102a164c61110da219c98d891326be13d424e428185023be20d2c37106de0dac0f682c903e1002e2e1807d1686002a0bcc29f137901d63558d0a80a31dd402886250d1201d40e992f90e3901d602885e70eea1a0c34486870c4e458c31286230c1647dc8c19973006e063443287030c4648dc31092310c4e458c0bb85ed0c164d8491a86430d2a1d5c852874505de48e4909999116e50146312868900a201d40bc92f90c1905e67ab917908b2461203ac68900a218942f681d328ba46148bc843f22f901462f686890a6e0bbc343868326c218843119497034a05e4280849b0bce189c312860b00a201d40d585951ed63e747bb8f4f1f061a5401b94f510ca21b438188ab26360f5ca9241ab83ca46ac8d0843f236d01d68e081e51f3d014603780750b2a01449028443243d0146028860b035647248ae91f129ea2194381938127d2481c1788b72835701440bc8443243a473c8b086430d2a53d4432886d0e061d5c98d81ab07af10343ac83d68a6f1a240d2853703ca41ca306c60d0cc6113422c91f08c1b3e4c8fe8443242d069634186890bce189c31286210c461a1c0d2827703d24d8430685010b8a1e0c02d87808f0709dc3e9826f0be9183613b95491bf21f4c137860c8f034e1498684ce8c1b183460c827b1779) (ReplayFast.packedGroup 6 0x2f40518043035e049c04c81b303620a3c0b983af03f607740ca81871e1e038c368967281c7395c07194490d2203a20eec0bd0132010c0d981af03a651220c3c1af024e06c414783af03f6061c0578a6925d2071c07b41879cae038c10f92d101d34d5c0c340e388ca38bc72140bd8146010c04c81b30bfa0ebc2e4814d039e070c0e88a692eea02bc05e8583043e003ca1880fe817b02f4b4792e9012902f605785c9029a1764a1840a3808606bc04c81b30bfa06c40c983af03f605342d485ab01d20e1c131808d0a1e145405181c303a25dd4c6c87e4814716a42d085c9029a14b204cc04303620a3c0d7819302e60ebc0fd814d020a0d4c05e80a30b5216ac1c38263011a144c04c40a3808606bc0b98193051e06c405197810ffa1ee42eb85ff0b92038c2bb92f302465aac52440e3808606bc3dc85d702e60d4c0c985c90ae6177451f81de81470d4c08280a3024e4bcc2eb85750d2e28fc55e40bd808606bc0b98353020a06cc0d8828f075e07ec1ba837f01d20c5405e8ab52b7a258c4fb92e9049902f614783af32d202a415a87b7014702642eb8578813307fc2544043813205cc0218353017a2af4071809902e6010c1a980bd03ea01440c980a303ba11c40ef8477024e4e742eb871f0aea4eb44cb41dd813205cc0218353017a17240ef85dd0bae049a071c09902e6010c1a980bd020a038c7b591df08ba4762071c173017a010c04c810506a6038c14781e9029a077c093955f0bae07641eb40e3813202f40b9804306a62af2021c0bd00862af404c822d278a4e740ee85d725e62a3c38f80e3008617240a689d109da5804147826e845b010c05e81dfae62296c0a0998881c707742eb8043017a02641d781fb029a19c453b82ff2a46077c1c3825b045a038c2858962845b175c2e4814d142e197c2d941df817a010c6f680dc83bb026409381730952010c05e81df03ba37b414f41df82e63b620eecf431bda1142021c0bd013205cc1d7828f008665a4b5581dd03be07b41168237024e0bd645082f52e9e3d1a17ac13d026e432211bc001075e17242ec9969046e1fdc235927d0fbe36c211bc09504da10b41378a71015108b614781ed046e000458885d9075e07ec23280950a0237740c087390a2224520efc6910d1a14020eec1dd25a21caa0eed6ab075e65a414781fb0b92119407f8691090e16644d985490952049c38687df06ea55ec32180a900ce1f9c3888f12808705cc14783af03f6077ca02823b03ba02f410f80f7051e07ec1d78173280a08ec0008193013205341168a77103e042441280431d5e1f92116c28f1c71077e0ef869109fe13e4116426d8d924e12116c0bd051e07b40008b110326028c0b983af0b920534a0285d9255e3cdc55c86d904de1a6c40f85b302121c7c29d94350129077e0b98099051e064c05e83af03f6501411d92af000259440ee809503be1404368871f1bb9077e2ec94050cba377449e89b5021b1c7c2bc40ffad1e543cbba40bd851e05cc07f8099075e043405e977503b6077c116823380c2524a05ec10d01fe026405e80a302e60ebc0fd823314d202bca0297d3076e09ac0f583750652624c4ef8d6b0b3203ac0548079086212a4228859908361032119c10d02e603fc04c81db03be08cca38822c8467077c0ed810d02e603fc04c8079292608b611487ed28065c2a086c19302e603fc2548099017a028c1d781fb04de09b402d944d2fa602fc986837b32d208ec12092af297e13dc0ed81df021a176439f86d9157217fca1a87bf289204142c6410dafa6016c05f94bf289a4c3427b85c9029a4ec42d9853d021a11fc27f8ab9289208a6082824c821b016c2548a3f25d63abc31a8ab90fd61c240828117225244847ec9459224903fe04c80bd0b92175c07f803b0e3e15dc51f85dc81ff0a3c1d799690b925f4cb5585d7013202f40fd814d04de09aca86837506f6305c2d9851100c201e407f81db0b9e5dd44ef850081ff09bc2e785012c3e08a436540bd875e07ec09386bd2e960a3c2eb80df103e65a4137826b06f62452051c099075e17240a687fb0eda043407f822d0bae0a3c05186bd2e9601742d980df32d24e14a86826e81471db411680a3185e08ca051c03900f2028ccbc846f085602f2051c5d70ff6172405142339506285a116c17306a60414ab184a9051e07fe3dc81270466049c2998499022e0a2c88940ff81fe02640b9810d06a604143b683af0ff617240a6824d0bae07fc4098193051e07a417a83331b62142c326822c8667175c1d7939d32d208dc4df982b0e910bd62eb85951cae55bc084424d8952049c3dc858c83ff175c3fd85c9029a025411a8db132f213cc008895a81ff02640b9810d06a6558c07f93f703e903fe04c8173021a0d4c07f864f03e903fe07f809902e604343b681ff03260a3c2388353020a02f471e81c08467045c89540bd8ff617242eb842d017a028e53a8a49014507fe04c8173021a0d4c0fa40bd8bae1fec2e4814d0da6142c12695fd0b6600a424b80bc83eb0a3c0f840ff813205cc0868353020a1db4ab180ff03ea07fc22a41f581fe0d4c08295630c9e115207fc3af046a03fc0fa410d821a0bd4617823285eb17f432a95ed085e064c6ea860a846704342fe876d2bda08d4ab1864f066504362fe85f70eda57b411a85c92c8a5624ab1809902e6))))) (q (q (q (ReplayFast.packedGroup 6 0x5c43118f0a881b1f047e190010ade3ff20d8cf1b1e4210fc78e4195832a485a0d3c195242e06c48f84195834e06521fcc5c5099906560ca91fc86130c2478543d787ae428c0658f2687af3c347e8813d20550c763dc86530f6a1d3c18e43c78be64b7a1dbce5519ad0dee911920b0aaa44ea00fd36d003d074e0f281d31bf209ba1bcc117022a32621bad14108a64522156c10726ea0e84156435b8e620ae407a8732867b2d2c6a1835b1a510be644f833c85df175c3f687ef0f561ebca39862f1e1e395c9e28b4e85db1b9c3758af6856b094c85b423b87460a440fd823b00021cec35283cd252233d211cc967168d026630a809880a7014c7cd921b089a48fa097c5d901ff0bbc1bc405380a63e6c22c923e80a70ad407f8053047248041ba92f9230e1714777923b08ba48b425982ed24a604bc7a883210aae451a097c6471dde175c2d98569228e0be400f887511f604bc336910128e6491a1bad201056a03fc0298eef32b24c4c00399170ba612cc4d943158bae0bfc249868700510ad607f80531dde4804004c9ef0bae0ad444e8009000e4c2443785ed083214e44f540539dc63a6c3128052847303fc7ba8f950c4a193c11c8dbb083908e62e286251ade3bbccac93130bae001c20f85d30966177207fceef053e3dd46b78f8f07fa3e2411c8f9928e63ccc07f85c509660bb492983150bae16cc2b481331e8903fe3178535083a002400389ef10de03fa11ccf8f07fa3e246b78eef0472494c199c56d05da1964aab82b52612001c44e42ed8b8a12cc3bb42399f1e0ff47c48d6f1dde1d1417685c509664be47aa83150aa2175c2d9856904723d1218ac3211ea2155c7a242ed9f1e1f3c6b78eef263a3d344d685190cd23ccc4f785d7056908e63e18238856b1dbc9a04271886610c42f685ac84cb0d443f64263822a2c3a126c50b32590906120922b1f26112490b424184821174226921284833e0c2228f8a84731d142da42379af60bd2116c239045a08da11cc22d249108de9288713237908b6116870b0e2e46fa116d24b0e1e46e2114d33d089d07fe5198c131a762edc62e8c9b078e216a0facbe717c61234231817b09b502b6056919f236211647af41dd8bae074698785dc838f175c2e18b42830f11440bd920881c7061c07141b391462ef20c9d0e9026644b20c3c19307fa061a0c9c193088a0cc48f74193832647d20d8c4572431069e220843f2479065622591fe832710fc905418781c6112c22b91ea830b08e446688d524de215c26b418189d613c414c40ab8bae02aa0b2c62925c504ee285948e821b46842519004820b1a241818a8a8157170c05541039f7642840658f2481ff175c29c40e9894e0a62071c0e323e647b422391f881c7038c90484412445038e21e8453242902b6056919d08b63d72056c42508ae3d6a054c56b0dea305491740a3a86a4ba413740999a8a1e8c653408784d609c495c88c48087010c36d4065aa2e13f408140438c4218a43f54021808606c40d7802100ca02641d780872f02028c9798511036660f41478193142e02a477e81090276265a054c043035e00840328099075e021cbc087fd0bfe175c0d385c91491028e3fe85ff0bae069c1d785c932d2292405440878d1a0bb43d38086813301942eb8021034e010c0d881af03260ebc04c99690152144c2ba80a303660a3c0c2897d122a4be427f967881470ebccb480a90bae17242ff87fd149102662eb92f302190196010804303660a3c0d78173075e026451b81c703860714a2481050452019427f936e8133010c01081af024e069c0d981b1051e05cc1d781fb0152026405e80ad06a607441328e8508ca10da04cc1af024e06cc0e29775030a145415a940501d5021e50581808043010c0d981af075e17240a68021010e028c3df8e7d0bfe02641c28a69001e17640e381c501ed026602181b3035e021c01087bf0bfe39f404c85fd02e60ebc05780e3038a2a32071c1b1015206bc09381b3075e172405e81c303a21f7cbba84372d1e03ec36340a3808606bc0438127004206cc0d88173014602a4a0294b8817b501472b40a38b5e16a402181b3013217f414783af03f629a49578241038e071434d86d909721b4410f40878042010c0d980990bfa06c41478193075e07ec3d380a301d2038c04392af04821b0c55840878326010c0d88021014603a4071828f035e0ebc0fd80af017a021c25e9775038635941ba8c1725e62af2074c1b303620a3c1d780011e1e29a44be8ac30c5614741bf8c170ae60252071c5d7075e17240a685b30f1a1c7c05499688147175c0d981b1051e064c1d781fb0b9205340e28a692eea3bf428992fb097a65446b24021808606cc04c85fd03620a3c0d78193075e17240a680a30bae038c01081cf03a607143f597751dfa18a42898f0f1565038e2eb85c9029a5aac56192f30e3e08742d940218132028c05e8501008606c42e4869101c603a4054802101f657f2074c3af14d2070c3f640218d2202542eb8043036617f40d881af075e17240a680a90a2615e497987e50ee2070cbba84bd0041038e2eb8043035e0ebc2358db101fe257a05ec099051e010c0b983af017a1a4496880f7027629a473a940501fe05941fc40bd8132175c2e48043036617f40d8828f03260ebc0fd846501ba087c0e380512eea3bf45d186d88147) (q (ReplayFast.packedGroup 6 0x5d40a6814b32d2101c17b8373001208a4285996706be36c49e286b1275503ee2ec81750b92053427f84fd00d20584a3993411c2e5e8428580fb02b216cc27f80dc82b317b42d784170ece505400882012ade0f1499483868297052c27f806909fa587c0e9414b829601a427f8df9052e209c27e8159007e05c420e807d09522b7c02e867282b301a427f8df9052e209c319414b80d213fc6fc8297104e060c27f868d09fa589c293803f02e2107439c85f10ef6139c3f783491cf901a627f829f09ca01b475980690296314c9bf414b80da3acc27f829f09ca4dfc0a5806900da3acc27e84ff053e030c272816f10be20e441480d3011e05640c7842309b61234603827f197d01a60a580c300d1056627f829f0296030c4b38451022e157a034c4ff09fa0a7c272806d1d664dfc0c4828504fe05bc93788ad140e023c13b85c900d22d6cab183af060e3014cb48e1713aa18b4857908f06520da4030843f02b101a627f829f09ca01b4759937f03120a1413f816f24de22b442f882910b62384503808f091a136c211817b12ce063c034840712e62d52034c2770c5a03b4a2881c7142e17ec281814700d216dc298418f84ee172427e84ff075e65a4a94865b0c660da40e3872f2e1225aa0c4c06d1d6613f40b7885f105213fc14f84e5140e023c9bf827710c617240c49563075e65a42ec818f11de12345f681f509b6273c21185030aee07f4a2884650361063e27e806d0809062662f88ef0501060e346863282e3071c293414b80da05d20a4c5f913d20bfa095d9590c19011e03d80468207045c4c340dba20e1f3c87f407f87c20cec5274065ad4a24ccb45401380260194150834707ee5e2c314850680cb004c032807f06925e2a03fc4ff02ea1254009957113660d8434280130d1604ac27f83490fda05243c987ad140609dc14b829d2d4a38bc06195df01b615f4037846f00fd036e3c9843901ee01bc03fd05b00fe024c08180db20f2135483b4103a07e135481e40db827e1f3484d4093a086420409f90aa80ff1b9452380db00fe040c0898093171d044e1e484ee820733747168bec81b7291c37283bb01b613bc5e3824f18d9036e1dd95d500fe024c4408ba881271acc10696ad180d01fe854907f027e4102032c01302561a2c1a4984f0fda1eb4a01978b09fe05d4987807f029a17741ec82b30296082c03285a514d6052439b940502c6529c15582e5070e075c18c8e5680ff1a2c27f930f13c60ed2019c5d72d6100be00792eb00d60c9a009c4ff002600bc4f185c90c4e199c1a884ff03b900be0198013012639f408182972a2e168c34584ff0126280c209840f0b8a04ac0cd824707ee3a140a485170d72131c9958743069e5c740178e39022611bc33f80cd0cc900be742868b09fe280c095819b0f821c2440f8eaf262e19dc997927b00fe00bc06d81710aaa060c066837b22c60b048bd820f031d060e80e8fe70ade3f1a0b8c7c102e203347ef8fd50ade3efa0b8c7c1098a458c2b7913c81b724d406d95250e0624442339027019a0dea06dd017019a4822017c7c122b21034651802f02e2469488c80db22e105c6099856f2235044e71c846f06b9040e34584ff002600cc0498a031cfa16640818189022619d4b528421295605d2089c1030d1613fc00980330126280c73e859902560a4c0899449277e3c3c3df96a52c764e5421087370bba152412e82570b4e0b2a089c6fb1d45040e0098033012639f414b868b09fe04ac1fb8e85171227d433a86e103063c3c010874f05a205d2049c68b09fe37143f6809302065a94089994705e60a5c4fa41138256066c27f8113098e0a5c742817115b21a0417380cd045e0c2449b90168613154c257422f9fc240ac2aa901e82e338e4237867282270a5c1fb410389fe0a5c33a40938d1613fc10f968b03c219d2019c013024e1a2c27f89e3006610e454b847f272a0a5c506403389fe278c3458265261d004e34584ff0026040c20d80f701260a8401981dd024d00ce27f801301861d7434584ff0026040c20d80f70066024e34584ff179a3a12019c4ff00263714081862f0256066c345822f083603dc0ea834f012600cc8b18565085a210c3c785f931424bac39b896b2d1e3f047f4813d0611024e82890b10aae429a019c12b03361a2c27f80130206106c07b8dc50c5e1f04384861308ce244c21688430f1e17e4c5092eb0e6e01344b5968f00660f5c2ab8dce8067413c4338177006605c408993650126166a216ce2f085a045c827442d9b9e04dc388403380e600cc79887111e55106e27f8599025611bc52e819b024e030c3394103845e1a2c27f847f020619544538e84831f184c0c793210875040e34584ff08fe087c0308aa925d60a840ee40138d1613fc00989e30f562aa4150930e80274f6c74284ff0d161cdc5018e7d025608bc3ef87c1024e030c0f080f715221efc97585ff0e86004400987f90206106c421834f03aa4cbcc35842d085e15947d3442f8cd214a479080cb1f6510b678880cb1f45106e14e86e0845f1a2c09587c109fe1c243f694030836278c0cd94491cfa4f6c4988a910cb2052409380c303ae416c332842d085e10c484a905f0c2608ba218c5550f9910be83d855520ed10b682584d520a5106e34587ed09fe170c2e28ac90b9219643138aa88833476c099912882e3) (ReplayFast.packedGroup 6 0x3d1c23c91310166452423991370c76451401590c9117222f44899359004e3d1c0599149228a00248a080cf08f244c409f912d117222ec4a08473226e18ec2c2842900b2073c888402b804e3d1c01d802b2216033c004914108e644dc23c9131228a02cc8a4802d0faa162489681cf03c2444488f8059198d00b601b863b0c224d64a6d8913057222f4138840b0a3216044b38106805702cc8a480cf001245040138f4708e644dc31d847922624514015914f03b644b43ea813f21920b8c0e2935922220854489891100b23f8c45e89410d9a1604214402b804e3d1c0599149019e00248a08473226e18ec23c9131228a1f3c0159443219100ae0599149228a033c0049141004e3d1c23991370c7611e489880810062022a013c06f05ea02cc8a48009228201bc0139137012a45140228e2f229e03a4885802b028224a40ef89131222219c381890b041200b488f8e7903920a8c124911081d302cc8a48009228201bc01380951c5e453c89b9145125202cc8a48009228201bc01380950fee45147118e2512221c0c0a0912d03aa070c88f91110bb2586c9d8914d0d3e415a067d1450166452422b844b084a44c489b85d11e8d02ce0049141008a02cc23e8500816702cc0f181de8167447c7a382f5005b03240454009819e0604004868f09ca09b489880090b3245140679149005a44dc07b8a1701d21c2426a914d20ae0bac061829704ce19d43a09111064a02cc0d842eb8c36360c6ff41b18aa64542016d149001209b4898846f1e8e0bd401680cb1fc503a60678180801303a4067826d2262388c71293b500123d1c2249136819f033c0d89137088a45120d8c1b1019e09b489884e5040f4c4ccac80071366645a0d8c0cf01d309b489891490802111c7a3947f226d033e17d80cf01d102ce329869901664bec8a780130c1e06c2074c4e5040e453417580e901ed0bae82b8d832fa60bac88f420784da44c41988f470602081a198d149228a139403780cb027a03dc7f1802d2191033e136913108da44dc06784d52299033e1369131081e0eb47a380cf223e360c82b426d86620dd41ae82fb04da0ffc27282c11c7a415a1bac35d07fe020c82b435d830209b4347833186624512136d057229209b41ae84e506ea0e1c88f81cb222218f41ff81812fd21c24a2c8fe284db13941ba83ff04da4b842d189b884db13941ba83ff04d90e1e8a2833107fe03347f1826d84da415a1aecf4701963f8c82b93cd05e90bae0668fe281d32b6482b408b871e3f8a013cf47228a04f48648f47228a10941ae915108d644c427c802d1fc6009c7118e2503be17642ed8387222218f4040914f0e8e022c9ff82eb0b65022e074808b20ad0e1e0e480c9223d00b61cf802d22224ba47a39145084a13e4235835d22a2159c1c385db02be1514020439f82be198410f91451e8e4504200838f05f6103c26397e7020e4bb48a5949314ce454438a87370f920bfc699438fa79a415a016cf47005a10948a2402d9e8e18f427c846b228a44c40168081229e0e1e0ef82dd04290d76238914908d644c430884731e8e00b48a284f90c721f2417a83871fc65ca448988bd081614641ae438788e24524239846b22623d1c01686110c7245143e49729122622f420488670192027c0ef911f017207548854381a7fe4bb2074c045267e57a48a6914b0e1603a21bdc55b0aa645121bbd8f12c150a165e0828519ad0dce2528eba86bf01ac9d2435d82be0102193c69904ad0c962e1819b06423afc184c4a9073e066a17dc4f905f50c1e254995b03350bfe2c285811a4d0bee2e289e28107020c93d42f38c56180a176c4610e410b9eb05934910be164cac942cb85060b2c3b1875f068a32546058289175e0e8c01081ff01e217044fe985f0f790b2e1a2817303fe0b2c0b981ff05cb146c2688d2c85970c9476b42c189020bea159cb0b079208da156c173020e593446f987e84f718141e5827a8503136409b816a84fb184c49742718e3e285a12bc62909c5093e8d78693237108de278937e845f49b466d42298d9e46da0b4c169242d08363278688841749b46a24201978a026c5a841f58ee607d20ffc73d0f162bf458141fd85da348a0facc8d0f46347a0f5cab9071e1b7a0f2c5852455007602285c52a2e00744f185a325ca64f4af9868f08fe08cc5ef40c18aa2004c0e982710d1a011400980f7007e030448381e10fdd074e009804507021a3407141b18c76127448887032a4a4fa412382f11755063e2f281068313077c0a3845108c2062401f944d031e06c413b81d3038e241c0f287ef1c9a33120f2c189007e51340e981c7120e1144230818f0362075c0b982ad04f9074e228803f289a12a40cd839f28e609f20d8c03f00fa017c0f5931d2a0a17140e3819b06423a3c48189ec831f00fc03e805f075a079402893b5038e0d84254819b0ef2656c747890307aa07fa0c4c18908ae10fc0c78133083210d4891418f831210fc22b91cf00c2507421a90e48313448409990e10076513483a41838796498cc26415986ee366a0a5c27f183901b6280804580da0112034c5eb096202da022c045029601a427f8159092213fc97c87350cd5056627f860c81f7172496d4045808a012407d404589fa13fc02289ef0296520422740fb808a052c11b404589fa13fc07d889d008a13f427f80fb113a))) (q (ReplayFast.packedGroup 6 0x41cc857906100ae18ec38d94c50c8a232446390bb10f22464a079525278224a484382d705e255d485c4031801242bc09c81cf210d00ae008847308ea11bc01f802b006200440048a0325d21f2c3f68323020500c6015803f002211cc030846f08ea002409c80311042280ca4992e906461cfc1bc4031802211bc01580090272472423991d908ea478403e803f03ae072c8ad9177006e18f4020811712ce00c2020d1e12392184400880090a32102c50188bb1afe47a2018c0370c22041c15c82c9031900ae01f801108e611bc23a8009114e076c01891ff01d246e48b3802b281a0102015c0110012259c501802a8083041c28c86ef0412083ca2b902e8063076c0e7801108de11cc453800900be04cc01f803123ee43ec8c191af22c6015466385190a4a160491b8967280d00c60ed81cf002211bc23988a700be00fc23a807f008200c48ba80cd1fed00c600480550166043480280310c7a002404091c126be333c45d80a9049e1c0c193852f278102ce0668d591f7a2b64819407f802200248d0917922ba1c6c02a863d0c261274488870327aa480c56c908e8083076c0e7801108de11cc453800900be04cc01f8041219e45d48a9815f0e3600dc8308ad931be462424d85cc8083076c008846f08e6229c03d805f007e002402a804122b2416c6ac8ad922d1010631e800900aa04cc00880370102010450c91c102be0b7408394570a3208243774041806e18f438d8cc7199e14642c0849b12ce4e34020904480bf02e4008403f802211cc4f185c90b8e1d7417d89b3085611d4004803f0f82017c059922b030202e48ef89c50fa2041c020924305c240b40b2983d2e12358c03f40b988de11cc915847503c246dc066902d2fd242ba059c009002211cc23a846f13660bec4f185c900be00fc3e085c70eba10ac09c81330b121f3c05c80b3032643ec06d81e1030205946ff40b3820e01046df95610166060491b40b9965a5b5c68640b383c2076c16a83411bfe27d45548a6916e61b8202fd22f01d248f40208139205e017c8f0403f802211cc4f185c905f626cc2158475001200fc91780e9247a06040208139002640bc8f083e103c2076c16a80b2807f004423989e30b92171c3ae82fb136610ac2a8846f08ea00fc91591fd03021c242338913117a219ca0f902d016e010410489c50172076c8b2403f8022002409c8133007e064c87d90ed03c2073c0ed81811bfe433c866801302ca18f401b8081220d00fe0838041007e47dc8e49015030207840ed82d5069e0f84059ca69155100fe308803f2e52119c31e8709030247640e79182807f244c48b88bd11ee1224292803f246e47643ef9560807f0604a0f80132016558481a403b83023a82015d23d0aae493a008c03f007a00440158009016607840ed81cf007628640d3896500c2504407480e3205a04cc7e940e9946a440a071c0e32a2221944338703122603a49018457248103a631b87130c1211848c2805527a9038e8ae845722c900ee01d8a3f034d02ce01f803d002200ac004807d007628fc29b8139032901f600489c50272064a01fc02b03ce01f4004803f138901f601581e70076513400490af007f04e40c4403d802200ac01e941d00c2016c01f941d00b6429201fd08f087a426201ec02b007a079c00880091d0610d401f813121e210f4876403fa39e10f48e4403d80560044071806100fa5074a08803d007e3a0ca2981e1039e092a01fc011001200ac0718061283a504401f81310166114c80a91c903c203348d040b3802200ac0718061283a50445e7902f00bf078406691b8807f43b42299102802300ac01f944d0022120c852404d822e0022008c02b2c4e00fc0048d0700fa004402f85db009a05c4a40931d083a0c8422881190c5e48fc90b918522ca4fa4284887310ce062c6e0902d04aa43fa026c02b007e01f402f804d289a341cb13849b098202cc07499790fee107c8578045005600240a381390312078411f90b30896053c22583f5204245f48b0921b0316013c432921d0e06596ca0b40e98bb600ac01f944d1a0e589c0048321019f42bc2aa90988167176c2ec802b1a0e589c1d681e732f20c8406e84511dbe03fc4e2402b8056022e120872b040e022c059922f08ba3e5a059c42507fa3e2a045c2410e56081c3968f92805b35dc2128ee6805700ac248804501ba002417a9473009200b4228814708c204dc1848f970c3a35dc7cf85d703b20cccb2b860f1e9e3e843f2857927a6014ca4b81770c721d146938d2d0e3e1a9c15c86a8805b0a7c7c9402b808a00ac211860d05ea077ca398049322e65e4184845106f649143f0830280570024045802d0056001c98a402b8056022e90b99590aa2011410687c10012077c3f087e3248a490c3a292f90b6a4612015c04500561834106812b0bae0bd40ef87e10af20d3c38f402b808a1894a4084bf272a00ac1068105060605a4190402b801200ac016c1371f0500aea40991709660374cac85d7058a174c12c81351aed00267128e2300124504022802709f200ac8a4802d226e193c98a820d086a65640038f470bae0c54992914508b2645c898402d8012450401384f9005a3d1c2269144805b00248a0802709f2451421f9131007e513482b402ba28a00248a0802709f2115c2258425226244dc6838f46804f00248a080cf004e) (q (ReplayFast.packedGroup 6 0x39140c08037007607840e785d7095248ac8d785850bea045c00481270ac20c2c02e86d501fd022e2ec803b0bae51c425481e728ce05c201dc03b01b501062eb87b50bfe62840748810807717642eb8d7b0ac200ec093830b060a0c4c0308041058252042eb84a90d1e060476440418bae049c1858305062600ec02080618bae193c0174041924a1764045403b8bae00ec030840f1ea2010201dc0610bae168401d8e03274a01ac02040618bae165c2d0854706be025201dc543007601062ec80f68077175c6bd862f083a049c1898305061600dc70980b1005e11ac00c817514c6060439f8341031a0bdc72f40378bae039402080370bae00eca38830108e6280c3f6403b808200ec01b8e530fde395c2a185d9043d010601d80370bae168c2cb85a10c9e10d4cac846d25d6004c238854500d61f8c05e81f726aa060201dc0370bae00ec02080610c9e10d43f1846d25d601ac0954061806e00ec2d385a50b46165c098838108721f7c03081de82631fb42eb80e58312036e2eb80c1809a12a2020c5d700022e3201dc0370bae00eccac8130807700dc07285d7095203042ec80410c9e11b4975806b02561f8406d85d70952168c2cb84cb007504ae2eb84a9018217642d18597017a07dc2658180808300dc2eb84a90fde1f94020804c81cb17642eb9471086a0c0465540378bb200da05ac11d065a260201bc0b50bae12a40b880b50bae12a401b80b9801205a42aa837b248900de05a87e10012077c12c8139006d02d60ba85d9016a05942eb86911af611fc07280b9328d039605a81650bae1a4409383490fdd02e62eb812b016a0594348847f0822368c0728127002615841a485d7292a1fb4a0183190f5a05fc05c878f0d7e56c205cd6ab0b4e0eaca59820303ae2d5c05c9062825702d40b285d7024e35ec0c9812b0d2203da095c4f90256651c3f283130fdd064e05a81650bb212020c5c5d71b6905962eb8d7b28ce05942ec82c082cb645c4838130816b17640b295ed0bae049c6bd84a90b4e1684009818b292a368c34883490342523c00c80e508f210543f68793063205fc0c999692dc202d20c9c1810b460dbc1d786df0d461b940898b0b044906362d385a50441062e2eb81271c7e57b42d094ab0b2e062c2a485d9090e178455e418b8bae049c1a48691057906261a4812682e303dc0188e9882cb175c0a8d4670115053e3488718826706dc5af413180021fba095c4772679045608d8125022a556c64f4125822e046e0938008823307d435b410d808a61ba082c2930d71040e1e7831f04ea0dfc98685b281ff17242b08d7b024a4e94187826b0032059c0fd80b481f701140a840e98c02556412b87fd290629bcb1d40e38b92053456f838481b7501417a40cb9f7a42940658f28815b011439b405580024cf429a87ee806f00dc915401d881e0072028c04527321c8c08d402d9a560a2c664400180a20004016804f834e21dc008402d80020144227400180023d4400840018bae0d440e880450a0217141a485d7009e0004285802d13ee2a3c091955f051a130425980fa805b00041a880450a0235543ef8a51132e1ffc1994001808a1404028800103c200b2000c001009e0d442eb80450a0217146aa8349069e014406d80ad05ee0154a98945d2fbe1f9410e85ed312102b602884c1037202b206dc04f008a14042e2834f01b5000602780450a0217141a7800101b725ac16a836900a9000613b804f06a2011428085c51aaa4be41a780512d562d5c06d9969037212dc0f68001036a4ffc3f240dba5f20dac1b78eed0da9013e2eb80450a0205241a4834f06a2014402a81e1038e076ca98945d03721f942f6878f0ff63a3c0088061283a25940e38d55008a14042e2849b0bae15a449e85b3104e12d45ab822d22b2207486d90d71f86013c86c40cf822a31da02ac051008a1404016c5d70b8a177406e8011092215a425985b3005a3b7a028c0550bae0d446aa80510cf63c3c1a487e303a2033c07f9967322e4f1400840cf83ce033202ac34900a9033600894f90c1902e681c813f20d5008e03d8079004502ce1d994832b6202cc945947332d102ce2eb85c70bba56c41d987fb0a02004436884c30ad265a4a28860c8107045c2c280f30b763c7c1aa837310d61f1c47440818a0a1604298407f879e28a202fc22728b5016e1268a1680af19242ef4055824e0042020c573281500de8578011006211ec041868f030100c601585cf002211fc0188037008248f48db805500fa016c0158031008248f401b91b700aa485c00485cf0ab6491402b84d52a86490202bd1df247a46dc38d801100124614a07870309aa2444061924108ce09a43e0831c80ab00ac90b863b0012015c00881cf03b646148b2848f12221c0c4a093c1023210a2020c0090272002401585cf002211fc0188041006e00ac02a86ab00fa016e25483090a860ab202ac02b002200240e780550452155408c85850e3645f433793c080ab0024099896709520d441a583450f72040c3e4881f2ffe4422020d2190aaa259c184813901d247842a19406806f00c4015805b2592004454b800903c200dc09c85cf1d1a1aac4b384a903360c2403e83e907ca579c4868222806f00ac01892170186097c26a9240806300ac2e78009006242bc06784a90272351a018c02b0b9e42cc01880092132) (ReplayFast.packedGroup 6 0x12c04584f10bae283c26c80d3011e00e40cd8e8f1a2900e626c80070746175cb05885b109e00f408c8e8f01322564c0380ed011200e45a283cd17a50226003832906960ddc2c28c6a80ff001c02583a3011605cc00385d700761aea025c08b0f2613c42eb80070b4601fc11c960b022e217c41c80890512235c76696b52cfe023c0378173053e2cd435d8af725ca00dc1a281af009607a2044c00702e6006a03fc7930bae01fc1448bc517762e04020803716e901fe0a9808b0f2613c42eb800700ce022401b807f068a03c419c804106e22eea044c4f10bae0222045c4f1000e017e14a805e81132e0404d97c71d9a045c64f40678bae34ec100806680ff175c5ba8c610136019e08b8ecc80bf1c2400380c3018a017c37583ea80bf176484f4041ac16045c42e884702a900f6003803b87960d1401cc3ed000d00de00385d712e20aac1d0833f1cf500ce0c8811c80630a24504401589f22792003c5d70952045c0188015000e556c8579057210e00cc09f909906be4112019c0310bae12a42a990ae8063175c2b080c0802b001c01b85d7007600f401880c30ac200541e78033035e0c72018c5d7095200ec018803719b61614b05885f119601040228117000e00e4827907d213610e43e640418cc21a3c14f848302f6001201cc03100722fbc01d85d70952582c42f88290dca612c1098ed5197e2a7c5c740398076175c25480312c16217496c885f105200dc66d803d022e001c14b8039002a00cc0d798230daa0ce437286f91cca1e4c56f84e3062e30e4c25821325260ba465f8cc9292a2492018c03d0076175c2548007006e01042c2833b007200c2020c03d006e001c01d83bb0bae12a4ca1926f115a010419a8c6b00be01864518bc480bf558cb8d8d452d0a3082020d4ff00722f140618c21053a09fc831403d807601142eb84a9022e001c01b81270f720104ca1805f24de32a4456832f304241240ba9125178a13ac5368d1e8077175c2548117000e00dc01e803b024e1ee4020805f1a8232a419785d909e2449202fc5850676449a020ccdb18ee0aa445f403d8bae12a4003803701860314759803d19ae01045f7403d807a35042c2833b006101062ec93a0807b0a2c08b816b24de22b442f888902fa49dc19d835904a60944610403b8076175c2548117006e169c2d2803d0776650c19d833510be35046358839051613c44b488c314963b343c98141011e08049a387a11a5d00f601d85d70952045c00380370b4e16942d18cd719b613c419c960b1872216c42f885d118606bc4b4887d1072249c96c8b8f0f260ea49498727051232fc6648ecd011e13da01dc03b006e175c254858519b636b46a0403b800e477a01cc3cf0bae011414b8015035e1bec0198adf063a50846bd85610f761b540e09467292a1a3caca81a2806706bc14b83cf0bae577418f8561118100c6061907a802b175c14b95eb132a1584130400782ea001c2ec85d702a200f2007c82d2749001e003803700661764020803b0bae00e400a86ff001e372c01883410dc6017c2b0830b060a0c4c137806100cd017e2eb802b2be625ac17a40318bae00be09284a8802b175c25480150682049200ac03700765a3c2eb84a90b2e0d4c00a816700924e740848031103e18b200ac5d709520db41b5836f075e313446992c50f6a26540178b57002900e6003803700661764020803b0bae07840f181c9114e03dc9d18dcb0072017c1a9807f32d20dac1b7823105463134a1a827480ff175c024939d12d60424976881f00fe019e2ea82b480bf169420380cb0186096c03380888073558420386e280671764020803b006e175ca41803303c200e4453968f05ee0b742f195f525d500e60f180f6806700cca4185d9008200ec01b85d70952168c11a968f13760bdc16e85e327fa4e74afa92eb017100cea4180070bb2010401d80370bae12a437f8dcb006610d433e94792be6028c03585e300721b5c5ab8e9e80730604c3540338c52175c2d185a1043e5a2c01c80790bee57d41a082dd059a049c20380eb2fa6029404686dc800f1764020803b0d1e001ca4189a10d8a08d40198ac1114e195439f40078bb2010401d805f000e078445382972d1e030c2ec80ca800f1a3c2ec85d70b2e27d439f808b01ee087c007949315b2195450696112d1e001c3838033020a1b54bb898e481171764347873f0bae12a4119817080bf1a3c01d80370bae049c2b0831306821b8c2ea8a732171010602085d92b62017c34787410e6e078473280f680bf17642eb81270626158401d8329006e0d04371805f04ee07840f180f70baa02c42018e4d19a5017e01d80370652175c2548a2500de079c05482ff06ed010602084f90b2e168c26684c90076175c254940505ea00c606d83ad0061010601d85d900821a3c3a082970e6e078407b86550e0e17bc01940418bae12a40c080db14ad00ee01d808b0bb202f434781e10e82022c01d80bd00f21a3c2ec85d70b2e1684b028041292a06840ba85d7292a07842cb873f00be0bdc0b383af2731017e2eb8127060a0c2c2d385a502c6062c07f805e8083022c01d80790b4605d4020876b014a13da020c03b017a022c34785d9006200ec05e808b0bb200dc2eb84a902ea078403c868f0bae1cfca4986810f720c34329804081b700ac74c40bd82ea168c2d0808b0bb2)))) (q (q (ReplayFast.packedGroup 6 0x5400e8027024e4f1401889b92fbe001c4dc896f0b8603745808abd0de22a643c84031800e00744b78045002a009c09380310a01009e003801d12de0044013997908e6077a013c007002226e400e98c70336045c0134031857604ec23c8abc803b005400e80130072500c01b8031079a0a5446f81591a9e29ac49e85ef010d00c600380390fda00dc0df80310fde00744dc8013002a05cc21c8a7d157e10e43e08ac512aa031404981fd0fb602747d78fa31f6a3eb49e38fb2806f01f4018c0390fda1fbc00e801502e6041cbf382e311be4e5c0f7807b057600dc0b98031007e016a01cc691003b05cc00e97e7002a4bcc008401d802a0044bef8abc802b001c00a87af0fda4b341628007002a1ebc3f692cd04f61a1c3f4801d039a63243c781493179007600380150f5e1fb4966827b0d0e2aac3f483cb0d06060c3c783e90b8e0a1c0854015802a0074018803782e6631c0c74031809a066a00ec07d002b00c4003803d007226e40098561003a01bc6d1847908fa612496680372de6039c158831b291e005413b83eb03ae0efc0628173009631243ed91048097243c068403d800e00e44dc896f0062017496686912de64bb45604039a8ce00c201bc295035e1de2018cabd003b35ec0b98365010a02ea00ad8490c0a607a006c9b90021001e0068037000e175c00a819b074e0074c1a83eb052a1bdc0619738801b175c0938037002a259c184819b003a00c41b085e51446041c01c800d29321f7c72b85d900de00f464c8379023a0f241968142807b13c437390f68073175c00a8967033600c42f28361020e288c093803704c62d0427885d92185003600a85d7033600c42f2859706421a941848755003a0f240b7818510b622440068c4b05be3222006c5d70336001c555800c806300dc2eb8597002a0c8435289670336007408a84990d7606141e4811900623a3c44340378bae165c00a83210d4a001c0cd83a712ce0c1c01b8d63022a1aec0c28118802b175c0928015000e0a8402285d714560d146b1860502b20db4025868f1bfe1cfc4fa89e1316a27b201bc007054201142eb8dc304e6074c34682652efe161c37440158bb200dc00a804b245600e400480db14a900e62eb8007024e0aec1a388f8802b00dc0038173003a060402584f1022e0f2400a803d167200e46eb403d800e16840d082bb0011005600e8037009613c4bf0885b109e06042d0803d0d2a00541ca811c807b00740038173006e13c4bf0885b109e0f242eb811703021f0401e833d035a601c9f88ec12cca0474076808f06220d3411d80c3018a302437b8092807b175c74785e50622207417e40398f264b3201bc5d7007200dc3c987b9007a079400e80070226519412940418de626ba01ec04b000e05cc00e85a30b42060401e8b492fc2045c1e481131bae216c42e84d51a4e213c96c81a109ee08ac532403d803a161408b8591022500de01c803d0302012c0038173003a175cbf081170792216c42e884f25b2010408a8113006e135408e856304561614cb28b488083001c0b9801d0bae12643cb8037169204741ca9803002a349a01ec5d7022e002401dc561214900e600e85d709e21b9cbf0811310be1e4c41484e108461a042b08ec8803b00e400385d70b2e00740cd8321047234dccad8088803b175c2ec805f003a045c01d8181023d00ee00e8039000e05cc5a6960b10b6238442785d90096168401e808f02ae3b046958d430076068201ec5a30b2e132c27b83ff1a5616ec0798080803b019c00382a10bb2012c347873f0dca05cc2eb81172c16217c414984b003a2cd4020803d18a10076003960b10b6251c427806702e60a840258dff0d4a656c00e8a9f00fe2ecc7208d3080ff020c00d8b53073616e45574067800e05cc150804b1bfe1a940098b512c16061442d8d1f109e656c00e8d4880bf012c00385850b0205cc02f82a1002637fc6978b510d4a00740c28d1e80bf001c01c804b0b0a05cc2c08d411a562d34b0598c710b6350c427839d002a5d7c14c404b8bb2120c2eb829f08a2012ca388f848097120c0c3403d8c0a046a01dce8f1206515a01cc00709e200f401d811700720a6c2eb80670ac21764834403b8bae023411c40398bae001c01c8277007a0e8c01d403d8bae001c01e804b04ee0a241418bbb16ce0d4456a960b079a237c00d885b1a9e2dd44279807178d012e27885d70096049c045805f022e019e2ec911680bf175c5dd8239193e0f04018404b807a13c4003805f0bae001cc6485d9033641a408b8561222d00f601c84f10bae001c2d18115011600f41b783a5074e066cb05811710ba4b6439392930096161417386e50dd6019c7668995011e0a9427b8c0e80cf0a244ca8b668097001c01e83a509e22f141448066807b022c00385d7007200ee01d8114807300e43c984f10bae00f40258238807b00e427885d7007a01fc5dd836124b616ec692407f80721e4c278804bac16217c4658007259a0994228829f02f61984002403d8072001c1d1808d0536175c0038117309a046a01cc04b00fe0234b05885f1072001c2eb808b00960e8c03f808d007a049cb05885f1052216c427811709e200e414f80a3014a3a3c27c8099222e032476040a5800e175c01d81188147061404e8edb309502362eb859703360c8474780898d4a061468a403980fe) (q (ReplayFast.packedGroup 6 0x28eca9080630a16040a044c00f19ae0f240ce858f2e824d4c254885b10ba21844a3884712ba58743c9808900de0a7c03f8691198616e4a89994d023a1d541a787ea8113003c0a98143028a0ca405a97ad198616e40a3994d0d226072042c00f02e6335c01f800f02e6020e6ba8be88087003c013829909d6010a028c14d00a1010e003800f004e0a640b98cd319ae0f240218cd50bca57b4a4195b1023a330c3aa86a501ea16dc38284a911de12345f48841004223346c34043801e0a640b98cd707921fd40a685bd11de12340b7952f2ab62fa442d885f17161e4c010883f1052067c28184db076e108c52e84a8804f003c0138173008649b45f780c3018a3ab2021c4f10085014e1a496ec808749b401380830112023404c817301262e3c66e86ad014203f43d780a3014a048406e804306da0212021c00f000e00040a685c906d2014c021869b264a14b2052c00f014603f43d784f906921a4473682bd0e32578411240a38f5e28ea050c1730952045c05084f9014644e42c0814f1991028e0b984a901461604664876b1b4601fa051c4f905e2091c0b98349035e1a4415e91d122fe1c6491190f30c7a06a4664887501ea0be2050c29f08a20034a338f928133003c003814d0b921fec08595ed2906109cad8800d016612d49a54093800e003c04c8cdd084e024a04ccb8f07361ab41448c7707820e0cbb785e910b601bc4a3807f100e16e4664408d811205cc936808d197d024e059802e811b001c007814d0b922e3ca978cdd0ff61794af69483187256c46648769072614ac31885b30a060d9a045c349035e1c04b764089804205340cf817300260224043800881135014044974b069e344a044c34f1579021e93680ce8107009c0b9822e8103347cb9f8c02804f05d400a808124da2d440418055004d020e00780150186031415a4027802a3514bfe8d1f07460a4495a885b2c1605ac013819a8103005493684f116a22f14100828901423b3468f810f022e009469d404f829a013a033d2810e8a022a032c00f2fc235d442d8c19109e604cb328bbc80bb003c1638b4880b7003c145814a80a3067c010404f91860082025d7153285011e027844e808b120c27d400d800e003201fc021015e2a8a013c10f004b0bec008401395460082007c007010e003c46f8047004e0a5c040868f00ce37fc01f8013008a05d40ee8407024e12f40718968801f001c0438297004e37fc3528025007e28843478013008a003c028893d02ea4f1409382fb0afe278c56280fb0dc61674025882d0ae64bd42ea82d107c229cc7dd4051801e05d404381af004e0a5c6ff868f068a61244f6400f800e011c0438027052e37fc01f8a210d1e004c02285c9001e00844f186e3024e35ec2b081af31ca1b5409481ed276665a402e8753010636d2023c007010e0a5c01f80271442037c0288047035e34f2028c007007e037c0138a211236021c14b80810d1e016c6ff804515460f1c0328341024e0bec4f180510b925932032c007007e037c0438297004e28843478065017659340cb4065800e009c510803f1236021c14b868f008a17244f19495328201940f9400f800e011401385c913c600fc510868f2ac6268411a83b31b6a003ccb44087800e01142e58175004e1a3c02282a11bfe021c4f1804b08560222043c03f024e612415085711292024a023c0270d1e011c0844065804e1a3c0f881a505b20d2ca4f403f800e019402285dd007e009c347808d1bfe016c02582f30caa5a2a025c0270d1e011423f8a970095019600380450216009c4dc868f0be217e42ff8065053a0a5c37087070159019600385f9008a1774013803f0d1e01946ff403f800e009c3478013008a0bec2bf85990af2026401f85f10f62021c14e82970dc22eac0564087800e011401385990af200fc3a789e30b3e16742e7842b0afe0bec3478dff011258ec16881d0807f026401380450b9e10ac17d857f0d1e00a40468dff00b6021c01f80508133001c02280270d1e019c15081d0804f001ca8b802702e6026405b984930ca38140918010813302646fc808d021902660468093808a27e2046c2a1004f009c0ba408baebe0572032c5c300c900d630f8034811301145544031879e00c202cc5c90941015e02c8056810f0114331408586920f72041c2970a2d0206022867480ff13e46db407580260c42033c04513e9017e4b38b4080b7011439f40559d1e26da025c5c3126500f62e284ce80733c3c15b403787823c62018c1af075636241a082ab1abe5bf453c4013800e545c0094027800e172402285dc8027001c0228013000225bc346801100aa1fb4a1681a6803b0ae400a81070dc6009c1ad801d03fe441a00ec0310572009c1ad80150dc6041cc018853107200743b08eb915b6005415c835b013a041c75483eb006e02dc5e182891f8500de00a8c1f05ca26ba00ec015300621349378037003a347201bc28121f900c615c802706b6005437181071a5a34346948b3d067216fc01888b121ce0d1464b40319a1a2cf4479801505720a2414182cb176226bc6064027802a009c01880f11c9e5b5c15c875f00ea2b6a018c027002a0ae43718b3b03fe0ce4018834523cd00c60138b39165a005415c81ff072e5e744a2926f26a62c32013c76301ea005415c86e3020e441a00ec58921f900561a8800702e6) (ReplayFast.packedGroup 6 0x4005801531da082a001c001001600541458003000e15046464007802a000c0008007147232a2003c01507e6002a001c00b07760064003801505b6003400083d302ea000c5e181bb09d2307a00cc001002a49b468f400d8002002c00a828b001a313c1c59276801b002c1dd801511ce00040068a3916a1003600c8001001600840068c6b1536308200cc00100160f4c00c88a30779006600583bb0002001c5e2800d94720052003c01509ea002c145838d32c21abc04f88af116621f44678839124e08644ed84ad01b215746b6817706c607e4308845b0c6e5ca44898035117a219c40d812d04fa1d6c1cc4003801a0aac00a800b07a6000c25487fb05160d040189199000e014408794c903221f740af82cf0266031a006c01500160f4c00184a907761fec1458031000e04d411b4007802a000400384e91841001e00080b92775000e3fd811700062cdc003800b3286216c4708015022e05e400080191a5e00345e240198016650c42d88e1002a045c0bc8001114a5cfc5b18c0b001b16dc40140078002005468f88a50101000e00080150016364463581792e7e2dc40278bd0800300540058047001a000c003801d000211e443b400180320074272806d08ee000415e8abc803357b411a400185160ca41ef88ad24de0004087814d07a606241a493c5127a00ac1a781d5003e00640b0939d25e602bc20a80ab216a1e4c276824301b50066cb483af0106006485a401d87a60044235847903be0bd402480c1069e09c2003c00700150066bf180b28007002c003800b002a011c006801d000601bc14583bb046d000e033809508721fb41a4828b065201ac272814d0b920f4c093955f127a048c2b4802b0032000c00f996906d60dbc1d795d300a1007e145808f10750076023800d0016005400e802308e60bd40b081df001205342e4828b07a60d241a7807b12d652fc05f8079005635e40e4801f267e14fc12e80990caa524c04980a5007101ee76c89970fbe27da00fc047001a002c00a801d004611cc0ef834f05ea0024033814d0b9225aca5f80bf216601e47ce8a3d0c6e57a41c0801e80f304dc857401f9f263ddc7ab8fa1003e4d62011c00900160054023800d003a019c0a6828b07a6025403d8079018250642ca8a17014215eccbc80230b561eac04480b103c21fbc03e80e104e2127c3be8c37040a020c075828f07a102c60058015001a019c04a806f09ca0a2c8db813913510226037814d0162010c04486a1012656c40668ee501d246f2066c1e104ba1fbc03e824514d5019e348801c805746dc7b0862d027a501486f401d8516117c036801d00560004195402b8c1a03cc008401d834e00740158490800f0f4c003400d808e0054005800d07a6001c0628067000203740a6828b003a03cc066812f157903cea3381c7075a06aa033d4f90039011e4a1800a803b0004023942d0fd9000e99f800300cd003e007801c805b003c01640f1801e0a12003c00703a103ae00781ea81d3003c15940ab801e02aa073c00f26c10396007818081c7003cc4940df801e1a2206dc00f058503460078210819f003c0cc40cb801e09e2062c007137102f600783028177003c1e140b9801e094a05ac00f0a1902ce0078b0a8163003c97d40af800e2a3a056c00f2b5502a60078c30814b001c3c640a3801e0672050c0073179026600792ba8127003c95c408d801e335a045c00f1a85022600786fc810b003c36e4083801e1b7a03fc00f1301017e007805e80ef003c5f44075801e0472033c0070b6501960078b8a80c7003c5e0405d801e2c6a029c00f1699014600782a28087003c0624033801e0a62014c00f19a9009e30b840a802b002c00a8027128600a404c800f2cee228c9378bc1177e22b46ba97d507225e3c1fd8b610dca09dc4a7819c8053003c14c81812cee228c246885f10c601d45e088290fea556c26d8793084636c452e8ae51759009e1e9817505a6003c1dd8973023a1794013819d07f6495c13b850d2cee00fc0c88aa31c76598442d82990302023c69486a5119e1234aed4027801e0eec4b9811d0bca014415583432ae2003c013805b1a86186460e4027afaa5f8442d94c9128e1d5437b800f183630242dc9716802b003c00583d3036635046ba8c19002a01dc3d24015801e3504005967710c225741dd88170dda35d460c8add0c7e49bc456885b128e213c0d98aad1692017403382991a7e61d41d886d719425dd452280328017003c0138029002a002c5a48d412fc235d4032885b183234fc4278055177a0bf461a821a805305d4005c00f004e05cc6698cd70086020c0078173010a026466a8b8b00a6003c66b819d26a6216c4a3858f27761b94ba084a9011203b41cd8063001601bc14f84f900fe1a449688cc32fb610442dc84dd0052201c35294f28017003c66b819d26a6216c4a3974109520224076858f27760e6c3fa814d02a6002cbd684071986023c2dc8a05329a134c290400b801e001c66b935310c22574b0e879310b62244ba084a9023a02d44cc82a7198606f409d8db127a60004a7c800b05dd018e003800f055e62f4288811d0292068450d4053801e05cc04c8cd5001e05cc66b88a5035e0d2408e8a15128a544c6618053021e153c10b4053800e014c158837d069206bc1e4814d0b9205b49dd88610dca2574045961d0f26))) (q (ReplayFast.packedGroup 5 0x16fc04e8c9310a6217c0ad835502dd0066006809d030a005c38796fb2e0e20dc1aa9674802f003400b984b06aa0fba009c607001b003400c801300360172009c001001a006402997e124de22b46a6807f2faa1b9406598730025006e000800d0032032c0298d4d28ca01fa00cc00d24da012458e80190036043c0128b3509d200c457b8b53002a255a00dc001001a49b40248b1d003205ac42d885f124e006c5a9801d0b12118459f82fb166a13a41ed801515ed0076006926d001200642a8801d05f642bc59a893d28c636cc178805723090076000800b001a49b4278816b10ba211c0248b1d053e0bb400f8a0f0bce0ca407380bd15ee0fac4468b148037000400695e700621a9459a8e8f05f6006c14480448033006411c926d00bd006607c8000801b05cc000800d09e2039400e80211a9a006403f402180020234023833b1c9a1db402d401d801a13c400e808d1146018a00ec001001a13942e4975d13c6259a009c01d000100360008173002649b4bf08d4d24de01fc4568019001a0076a1f80a9066e229403a400d801605cc00c97d524da02ec45280d1000249b403297e110ba211c42d89472eba259c006802b006624140144019afaa0064c3a80ba80330004bf0926f115a49b419d943f13aa0cdc03a801930ea02d200cc7fb009e030c1a09086802700040b980130ff60ecc00c88a30676393402d804900c61db40278021003a00cc03f819112ce5dd41f886a5004600b200cc01302e602340178b8f00322cbc65f95b10d4a00d401c829f09f20bec85289670ac2013201ac001106a20f4937892b2c16011417d8966805f05cc0098001011a0ecc3fd85c92b62520c0288e8f0d82013c0108cbf010e00bc63b83831206123400482bf10b60164664978d211e16dc01b8ddf0a3d004e0b98035008e00e414f804919ba01440258b8f002600fc0478cbf03760ee4ae8838280a3030c0218ead17dd012ea9780c5197d01261c48000808f00040458101011900e60b980d70032034c047828b141e004c5f74035906a20dc93789472cee05bcb05816b011a33741aa8967021e57040128cbe806313c42748af700aa006c719828901a900ae03297e110be20e4ad894830c52039401980ad010a23bcb3f869d00ee09dc4ca4023800259dc42d88cf0b6e00dc1f39680803f00041f1923c803b0004bae808d00025d7419d96c50fae3644025835701da01d4ac180a30fba0062006c00105f60034012401981e20a2c1448b8e802b0a440fd83a3135e1bcc0718a81047a070c529400d821e0bb2005c7c10001001e144882a800761240914001800e000c00a8e8f24da0004030800a800f) (q (ReplayFast.packedGroup 4 0x5d40068005000e002c27c8033030a1a9404e81532bce00047de80b70012000c0078074801306444ec4001800a001c00584f9006600340c286a52bce054c000800f069601d2000c001000a001c00584f90066005c0068185013a002403980710a32006c238847700063ecc7d78fad0b0a190429180268007001c005800509f200cc00d8471002e1b94006815300d202dc70298653092000ccbc80cf0235002e002800d02a6002c0728033214a02742f59024801703140034009800e001400684d9018a00ca003c001053e11847c98df9215d0016000800b001a13c400383e308c20a7c008801f141e043c06f816b0ca2217c42e88391196211c0698005028a024404b80ef02223d5c6fc9060800f004c062800924da006400380550186152c02190b6801300340a98175001a49b400c8153004259740048ba9002a030c60380431d590026278800d003a05ac004885b10be213c4a38839119620a47608d670046035c14f84f905f600ea011c0010d4a023c27880c90e2e1c3c26f848b07f200f427c83ff08c211a2010d26d0032348400e800900420a0c1448c23178e26bcc24893d014d0086006926d09e20064690801d02d6217c41c8ecd01ae026c14f8bc709f20a6c8d7401d821e045c012819a800f006400695e717521a94003401b801a) (ReplayFast.packedGroup 1 0x38005001a002c27c8033030a005c35286e50002030c00995e7008202cc1e488df12f601d2000c00d02a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38892 : (runProg 6 (evenMask 217) (s38892,get4 s38892 0) p38892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h39 h64 h72 h76 h79 h80 h84 h103 h108 h112 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s38892 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3158,Z6979,(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),Z4486,(R (R Z7762 u64 64) u128 128),(R u93 Z1082 93)⟩,⟨Z1723,Z5555,Z1723,Z1723⟩,⟨(R u113 Z2516 113),Z6244,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z218 u7 7) u13 13),Z3533,(R Z7124 u7 7),(R (R Z218 u7 7) u13 13)⟩,⟨Z1210,(R Z4618 u127 127),Z1210,Z1210⟩,⟨(R Z1866 u108 108),Z5669,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2666,Z6512,Z2666,Z2666⟩⟩,⟨⟨Z504,Z3741,Z7278,Z504⟩,⟨Z1385,Z5123,Z1385,Z1385⟩,⟨(R (R Z2079 u72 72) u103 103),Z5786,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2836 u103 103),(R Z6713 u7 7),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4174,Z7608,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1496 93),(R Z5453 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u12 Z2246 12),Z6036,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2989,Z6853,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3325,(R (R Z7008 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z1124,Z4526,(R (R Z7796 u64 64) u128 128),Z1124⟩,⟨Z1763,(R Z5585 u127 127),Z1763,Z1763⟩,⟨(R u113 Z2549 113),Z6288,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z267,Z3589,(R Z7149 u7 7),Z267⟩,⟨(R u84 Z1245 84),Z4682,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z1936,Z5702,Z1936,Z1936⟩,⟨(R u113 Z2720 113),Z6560,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z558,Z3813,Z7343,Z558⟩,⟨Z1409,Z5150,Z1409,Z1409⟩,⟨Z2146,(R Z5816 u127 127),Z2146,Z2146⟩,⟨(R Z2866 u64 64),(R (R Z6741 u7 7) u108 108),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z929,Z4336,(R (R Z7651 u64 64) u128 128),Z929⟩,⟨(R u93 Z1527 93),Z5475,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2318 109),Z6084,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3017,(R (R Z6883 u64 64) u128 128),Z3017,Z3017⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3403,(R Z7048 u7 7),(R u65 Z66 65)⟩,⟨Z1145,Z4556,(R (R (R Z7829 u64 64) u108 108) u128 128),Z1145⟩,⟨Z1821,Z5613,Z1821,Z1821⟩,⟨(R u49 Z2587 49),Z6418,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3641,Z7177,(R (R Z349 u72 72) u103 103)⟩,⟨Z1327,Z4722,Z1327,Z1327⟩,⟨Z1963,Z5732,Z1963,Z1963⟩,⟨Z2769,(R Z6602 u108 108),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z585 12),Z3866,(R (R Z7376 u64 64) u128 128),(R u12 Z585 12)⟩,⟨(R u84 Z1441 84),Z5179,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2180,(R Z5870 u127 127),Z2180,Z2180⟩,⟨(R Z2892 u128 128),Z6771,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u84 Z1016 84),Z4388,(R (R Z7686 u64 64) u128 128),(R u84 Z1016 84)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5505 u127 127),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u45 Z2339 45),(R Z6130 u7 7),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3052,Z6903,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,(R (R (R Z7106 u7 7) u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1186,(R Z4586 u127 127),Z1186,Z1186⟩,⟨Z1837,(R Z5642 u127 127),Z1837,Z1837⟩,⟨Z2628,(R Z6466 u108 108),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),Z3708,Z7238,(R u65 Z440 65)⟩,⟨Z1352,Z5099,Z1352,Z1352⟩,⟨(R (R u39 (R Z2002 u7 7) 39) u47 47),Z5755,(R (R u39 (R Z2002 u7 7) 39) u47 47),(R (R u39 (R Z2002 u7 7) 39) u47 47)⟩,⟨Z2785,(R (R (R Z6652 u64 64) u108 108) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u80 Z709 80),Z4129,(R (R Z7538 u64 64) u128 128),(R u80 Z709 80)⟩,⟨(R u29 Z1476 29),Z5427,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2212 u47 47),Z5994,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2962,(R (R Z6828 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R u84 Z1032 84),Z4435,(R (R Z7722 u64 64) u128 128),(R u84 Z1032 84)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5532,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2492 49),(R (R (R Z6168 u7 7) u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3087,Z6930,Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3183,Z6987,(R u65 Z20 65)⟩,⟨Z1095,Z4492,(R Z7769 u108 108),Z1095⟩,⟨Z1735,Z5568,Z1735,Z1735⟩,⟨(R u113 Z2521 113),Z6252,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3540,(R Z7128 u7 7),(R u65 Z232 65)⟩,⟨(R u8 Z1217 8),Z4658,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R Z1870 u108 108),Z5674,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u84 Z2670 84),Z6528,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z509 u76 76),Z3767,(R (R Z7292 u64 64) u128 128),(R Z509 u76 76)⟩,⟨Z1391,Z5128,Z1391,Z1391⟩,⟨(R u45 Z2090 45),Z5798,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2840,Z6723,Z2840,Z2840⟩⟩,⟨⟨(R Z905 u20 20),Z4179,(R (R Z7629 u64 64) u128 128),(R Z905 u20 20)⟩,⟨Z1500,Z5458,Z1500,Z1500⟩,⟨(R u12 Z2258 12),Z6048,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2994,Z6858,Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3335,(R Z7017 u108 108),(R u1 Z37 1)⟩,⟨Z1132,Z4538,(R Z7801 u108 108),Z1132⟩,⟨Z1789,Z5594,Z1789,Z1789⟩,⟨(R u113 Z2553 113),Z6356,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z290,Z3602,(R (R Z7153 u7 7) u108 108),Z290⟩,⟨(R u29 Z1267 29),(R Z4690 u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1945,(R Z5706 u127 127),Z1945,Z1945⟩,⟨Z2742,Z6570,Z2742,Z2742⟩⟩,⟨⟨(R Z562 u76 76),Z3830,Z7347,(R Z562 u76 76)⟩,⟨Z1413,Z5155,Z1413,Z1413⟩,⟨Z2152,Z5848,Z2152,Z2152⟩,⟨Z2872,(R (R (R Z6747 u7 7) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R Z958 u20 20),Z4347,Z7658,(R Z958 u20 20)⟩,⟨(R u93 Z1531 93),(R Z5480 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2322 109),(R (R Z6098 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3029,(R Z6888 u7 7),Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3437,(R Z7057 u7 7),(R u65 Z70 65)⟩,⟨Z1149,Z4567,(R (R Z7836 u64 64) u128 128),Z1149⟩,⟨Z1825,Z5618,Z1825,Z1825⟩,⟨(R u49 Z2591 49),Z6432,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3651,(R (R Z7187 u64 64) u128 128),(R u8 Z365 8)⟩,⟨Z1335,(R Z4730 u127 127),Z1335,Z1335⟩,⟨Z1971,(R Z5737 u127 127),Z1971,Z1971⟩,⟨Z2773,Z6614,Z2773,Z2773⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3875,(R (R Z7387 u64 64) u128 128),(R (R u12 Z590 12) u16 16)⟩,⟨(R u84 Z1448 84),Z5187,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R Z2185 u108 108),Z5907,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2927 113),Z6797,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z1020 84),Z4399,(R (R Z7696 u64 64) u128 128),(R u84 Z1020 84)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5511,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u112 (R u109 Z2359 109) 112),(R Z6138 u7 7),(R u112 (R u109 Z2359 109) 112),(R u112 (R u109 Z2359 109) 112)⟩,⟨Z3060,Z6909,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3491,(R Z7110 u7 7),(R u65 Z128 65)⟩,⟨Z1194,Z4595,Z1194,Z1194⟩,⟨Z1844,Z5650,Z1844,Z1844⟩,⟨(R Z2650 u20 20),Z6476,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u65 Z452 65),Z3716,(R (R Z7247 u64 64) u128 128),(R u65 Z452 65)⟩,⟨Z1356,Z5103,Z1356,Z1356⟩,⟨(R u39 Z2033 39),(R Z5760 u127 127),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2796,(R (R Z6672 u64 64) u128 128),Z2796,Z2796⟩⟩,⟨⟨(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16),Z4142,(R (R Z7563 u64 64) u128 128),(R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5433,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2230,(R Z6004 u108 108),Z2230,Z2230⟩,⟨Z2973,Z6833,Z2973,Z2973⟩⟩,⟨⟨(R u84 Z1036 84),Z4447,(R (R Z7732 u64 64) u128 128),(R u84 Z1036 84)⟩,⟨(R u80 Z1646 80),Z5538,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2499 49),Z6184,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z6952 u108 108),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3208 u128 128),Z6995,(R u65 Z24 65)⟩,⟨Z1108,Z4504,Z7774,Z1108⟩,⟨Z1750,Z5573,Z1750,Z1750⟩,⟨(R u49 Z2525 49),Z6264,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3564,(R Z7137 u7 7),(R u8 Z249 8)⟩,⟨Z1229,Z4666,Z1229,Z1229⟩,⟨(R u45 Z1880 45),(R Z5679 u127 127),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u84 Z2674 84),Z6536,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u12 Z515 12),Z3793,(R (R Z7331 u64 64) u128 128),(R u12 Z515 12)⟩,⟨Z1395,Z5134,Z1395,Z1395⟩,⟨(R u109 Z2121 109),Z5804,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,(R Z6731 u7 7),Z2846,Z2846⟩⟩,⟨⟨(R u84 Z920 84),(R Z4188 u127 127),Z7635,(R u84 Z920 84)⟩,⟨(R u29 Z1504 29),Z5464,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2299 45),Z6060,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2998,(R Z6867 u108 108),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3363,(R (R Z7030 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1136,Z4543,(R (R Z7811 u64 64) u128 128),Z1136⟩,⟨(R Z1812 u103 103),Z5602,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2557 113),Z6384,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3616,(R Z7161 u7 7),(R Z294 u72 72)⟩,⟨(R u93 Z1292 93),Z4711,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1950,Z5711,Z1950,Z1950⟩,⟨Z2751,Z6580,Z2751,Z2751⟩⟩,⟨⟨(R u12 Z568 12),Z3847,(R (R Z7361 u64 64) u128 128),(R u12 Z568 12)⟩,⟨Z1420,Z5161,Z1420,Z1420⟩,⟨Z2158,(R Z5852 u127 127),Z2158,Z2158⟩,⟨Z2879,(R Z6757 u108 108),Z2879,Z2879⟩⟩,⟨⟨(R u84 Z968 84),Z4362,(R Z7667 u108 108),(R u84 Z968 84)⟩,⟨(R u93 Z1535 93),Z5492,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2326 109),(R Z6106 u7 7),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3041,(R Z6893 u7 7),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3454,(R Z7062 u7 7),(R u1 Z91 1)⟩,⟨(R Z1172 u7 7),Z4576,(R (R Z7845 u64 64) u128 128),(R Z1172 u7 7)⟩,⟨Z1829,(R Z5624 u127 127),Z1829,Z1829⟩,⟨(R u113 Z2605 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R u8 (R Z374 u7 7) 8) u16 16),Z3675,Z7227,(R (R u8 (R Z374 u7 7) 8) u16 16)⟩,⟨Z1343,Z5089,Z1343,Z1343⟩,⟨Z1976,(R Z5742 u127 127),Z1976,Z1976⟩,⟨Z2777,(R (R Z6626 u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3879,(R (R Z7397 u64 64) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 Z1457 84),(R Z5191 u127 127),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2189,Z5966,Z2189,Z2189⟩,⟨(R u113 Z2939 113),Z6809,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z1024 84),Z4414,(R Z7705 u108 108),(R u84 Z1024 84)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5518,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u109 Z2363 109),(R Z6148 u7 7),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3067,Z6915,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3498,(R Z7116 u7 7),(R u12 (R u8 Z146 8) 12)⟩,⟨Z1198,Z4606,Z1198,Z1198⟩,⟨Z1850,Z5657,Z1850,Z1850⟩,⟨(R Z2654 u20 20),Z6488,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u12 Z471 12),Z3722,(R (R Z7264 u64 64) u128 128),(R u12 Z471 12)⟩,⟨Z1360,Z5111,Z1360,Z1360⟩,⟨(R u39 (R u8 Z2040 8) 39),(R Z5773 u127 127),(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨(R u39 Z2803 39),(R (R Z6688 u64 64) u128 128),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),Z4151,(R Z7571 u108 108),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨(R u93 Z1487 93),Z5440,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2234,Z6016,Z2234,Z2234⟩,⟨Z2979,(R Z6841 u108 108),Z2979,Z2979⟩⟩,⟨⟨(R u84 Z1040 84),(R Z4466 u127 127),(R (R Z7740 u64 64) u128 128),(R u84 Z1040 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5542,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),Z6194,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3105,Z6962,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3237 u47 47),Z7003,(R u65 Z28 65)⟩,⟨Z1118,Z4514,(R (R Z7786 u64 64) u128 128),Z1118⟩,⟨Z1759,Z5581,Z1759,Z1759⟩,⟨(R u49 Z2529 49),Z6272,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u8 Z260 8),Z3574,(R (R (R Z7144 u7 7) u64 64) u128 128),(R u8 Z260 8)⟩,⟨Z1236,Z4677,Z1236,Z1236⟩,⟨(R Z1920 u103 103),Z5694,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),Z6548,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z522 12),Z3799,(R Z7336 u108 108),(R u12 Z522 12)⟩,⟨Z1405,Z5139,Z1405,Z1405⟩,⟨Z2136,Z5812,Z2136,Z2136⟩,⟨Z2856,(R Z6737 u7 7),Z2856,Z2856⟩⟩,⟨⟨(R u84 Z924 84),Z4326,(R (R Z7642 u64 64) u128 128),(R u84 Z924 84)⟩,⟨(R u29 Z1508 29),Z5470,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2314 109),(R Z6074 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3006,Z6875,Z3006,Z3006⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3395,(R Z7041 u7 7),(R u65 Z62 65)⟩,⟨Z1141,(R Z4551 u127 127),(R (R Z7817 u64 64) u128 128),Z1141⟩,⟨(R Z1817 u103 103),(R Z5607 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),Z6408,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z298,Z3620,(R (R (R Z7171 u7 7) u64 64) u128 128),Z298⟩,⟨Z1307,Z4716,Z1307,Z1307⟩,⟨Z1956,(R Z5716 u127 127),Z1956,Z1956⟩,⟨Z2762,Z6592,Z2762,Z2762⟩⟩,⟨⟨(R u12 Z575 12),Z3857,(R Z7370 u108 108),(R u12 Z575 12)⟩,⟨(R u12 Z1429 12),Z5174,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2170,Z5860,Z2170,Z2170⟩,⟨(R Z2888 u128 128),Z6766,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u84 Z972 84),Z4378,(R (R Z7677 u64 64) u128 128),(R u84 Z972 84)⟩,⟨(R u29 Z1555 29),Z5497,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2335 45),(R Z6120 u7 7),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3048 u127 127),(R Z6897 u7 7),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3460,(R Z7083 u7 7),(R u1 Z104 1)⟩,⟨Z1179,Z4580,Z1179,Z1179⟩,⟨Z1833,Z5636,Z1833,Z1833⟩,⟨(R u113 Z2615 113),Z6458,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3682,Z7233,(R (R u8 Z379 8) u16 16)⟩,⟨Z1347,Z5093,Z1347,Z1347⟩,⟨(R (R u39 Z1998 39) u47 47),Z5750,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2781,(R Z6640 u108 108),Z2781,Z2781⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z3883,(R (R Z7511 u64 64) u128 128),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1470 29),Z5421,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2203,Z5982,Z2203,Z2203⟩,⟨Z2952,Z6818,Z2952,Z2952⟩⟩,⟨⟨(R u84 Z1028 84),Z4422,(R (R Z7711 u64 64) u128 128),(R u84 Z1028 84)⟩,⟨(R Z1628 u64 64),Z5526,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u112 (R u80 Z2470 80) 112),(R Z6160 u7 7),(R u112 (R u80 Z2470 80) 112),(R u112 (R u80 Z2470 80) 112)⟩,⟨(R Z3075 u64 64),Z6921,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3506,(R Z7120 u7 7),(R u84 Z177 84)⟩,⟨Z1203,Z4611,Z1203,Z1203⟩,⟨Z1857,Z5663,Z1857,Z1857⟩,⟨Z2662,Z6496,Z2662,Z2662⟩⟩,⟨⟨Z491,Z3733,Z7269,Z491⟩,⟨Z1380,Z5117,Z1380,Z1380⟩,⟨(R u112 Z2067 112),(R Z5778 u127 127),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2817,(R (R Z6700 u64 64) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4162,(R (R Z7596 u64 64) u128 128),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1491 93),Z5445,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2238 u108 108),(R (R Z6028 u64 64) u128 128),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2985,Z6848,Z2985,Z2985⟩⟩,⟨⟨(R u29 Z1051 29),Z4475,(R Z7748 u108 108),(R u29 Z1051 29)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5548,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6208 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6971,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3180 u64 64),Z6980,(R u1 Z11 1)⟩,⟨(R u93 Z1083 93),Z4487,(R (R Z7765 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨Z1729,Z5556,Z1729,Z1729⟩,⟨(R u113 Z2517 113),Z6246,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3534,(R Z7125 u7 7),(R u65 Z221 65)⟩,⟨(R u8 Z1211 8),(R Z4619 u127 127),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z1867,Z5670,Z1867,Z1867⟩,⟨(R u84 Z2667 84),Z6516,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z506 u76 76),Z3756,(R (R Z7282 u64 64) u128 128),(R Z506 u76 76)⟩,⟨Z1388,Z5124,Z1388,Z1388⟩,⟨Z2083,(R Z5787 u127 127),Z2083,Z2083⟩,⟨(R (R Z2837 u103 103) u127 127),Z6714,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4175,(R (R Z7611 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1497 93),Z5454,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u12 Z2251 12),Z6038,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2990,(R (R Z6855 u64 64) u128 128),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3326,(R Z7009 u108 108),(R u65 Z34 65)⟩,⟨Z1125,Z4527,(R Z7797 u108 108),Z1125⟩,⟨Z1765,(R Z5586 u127 127),Z1765,Z1765⟩,⟨(R u113 Z2550 113),(R (R Z6290 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z281,Z3591,(R Z7150 u7 7),Z281⟩,⟨(R Z1251 u72 72),Z4683,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z1937,Z5703,Z1937,Z1937⟩,⟨Z2731,Z6564,Z2731,Z2731⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z3823,Z7344,(R (R Z559 u76 76) u79 79)⟩,⟨Z1410,Z5151,Z1410,Z1410⟩,⟨Z2147,Z5839,Z2147,Z2147⟩,⟨Z2867,(R Z6743 u7 7),Z2867,Z2867⟩⟩,⟨⟨Z934,Z4342,Z7652,Z934⟩,⟨(R u93 Z1528 93),Z5477,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2319 109),Z6088,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3018,(R Z6884 u7 7),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3432,(R Z7049 u7 7),(R u65 Z67 65)⟩,⟨Z1146,Z4563,(R (R (R Z7831 u64 64) u108 108) u128 128),Z1146⟩,⟨Z1822,Z5614,Z1822,Z1822⟩,⟨(R u49 Z2588 49),Z6420,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3642,Z7180,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1328,Z4723,Z1328,Z1328⟩,⟨Z1966,Z5734,Z1966,Z1966⟩,⟨Z2770,(R Z6604 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3868,(R Z7381 u108 108),(R (R u12 Z586 12) u16 16)⟩,⟨Z1443,Z5180,Z1443,Z1443⟩,⟨Z2182,(R Z5871 u127 127),Z2182,Z2182⟩,⟨Z2893,(R Z6772 u108 108),Z2893,Z2893⟩⟩,⟨⟨(R u84 Z1017 84),Z4394,(R (R Z7687 u64 64) u128 128),(R u84 Z1017 84)⟩,⟨(R u29 Z1566 29),Z5506,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u112 (R u109 Z2356 109) 112),(R Z6132 u7 7),(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,⟨Z3054,Z6905,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3467,(R Z7107 u7 7),(R u65 Z125 65)⟩,⟨Z1191,(R Z4587 u127 127),Z1191,Z1191⟩,⟨Z1838,Z5647,Z1838,Z1838⟩,⟨Z2634,(R Z6468 u108 108),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z441 65),Z3710,(R Z7241 u108 108),(R u65 Z441 65)⟩,⟨Z1353,Z5100,Z1353,Z1353⟩,⟨(R (R u39 (R Z2003 u7 7) 39) u47 47),Z5757,(R (R u39 (R Z2003 u7 7) 39) u47 47),(R (R u39 (R Z2003 u7 7) 39) u47 47)⟩,⟨Z2786,Z6656,Z2786,Z2786⟩⟩,⟨⟨(R u80 Z711 80),Z4130,(R (R Z7545 u64 64) u128 128),(R u80 Z711 80)⟩,⟨(R u29 Z1477 29),Z5428,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2214 u47 47),Z5996,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2965,Z6829,Z2965,Z2965⟩⟩,⟨⟨(R u84 Z1033 84),Z4436,(R (R Z7726 u64 64) u128 128),(R u84 Z1033 84)⟩,⟨(R u80 Z1638 80),Z5533,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2493 49),Z6170,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3093,(R (R Z6931 u64 64) u128 128),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3205 u128 128),(R (R Z6991 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z1096,Z4498,Z7770,Z1096⟩,⟨Z1736,Z5569,Z1736,Z1736⟩,⟨Z2522,Z6254,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z233 65),Z3542,(R (R Z7130 u7 7) u108 108),(R u65 Z233 65)⟩,⟨(R u8 Z1221 8),Z4659,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1871,Z5676,Z1871,Z1871⟩,⟨Z2671,(R (R Z6530 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨Z510,Z3769,(R (R Z7319 u64 64) u128 128),Z510⟩,⟨Z1392,Z5129,Z1392,Z1392⟩,⟨(R u109 Z2110 109),Z5799,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,(R Z6724 u108 108),Z2841,Z2841⟩⟩,⟨⟨(R Z906 u20 20),Z4182,(R (R Z7631 u64 64) u128 128),(R Z906 u20 20)⟩,⟨(R u29 Z1501 29),Z5460,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u12 Z2262 12),Z6052,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z2995,(R (R Z6862 u64 64) u128 128),Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3337,(R Z7020 u108 108),(R u1 Z38 1)⟩,⟨Z1133,Z4539,(R (R (R Z7802 u64 64) u108 108) u128 128),Z1133⟩,⟨Z1799,Z5595,Z1799,Z1799⟩,⟨(R u113 Z2554 113),Z6360,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z291,Z3613,(R (R Z7154 u7 7) u108 108),Z291⟩,⟨(R u93 Z1281 93),(R Z4691 u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1946,(R Z5707 u127 127),Z1946,Z1946⟩,⟨Z2748,Z6572,Z2748,Z2748⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z3832,Z7351,(R (R Z563 u76 76) u79 79)⟩,⟨Z1414,(R Z5156 u127 127),Z1414,Z1414⟩,⟨Z2153,(R Z5849 u127 127),Z2153,Z2153⟩,⟨Z2873,Z6748,Z2873,Z2873⟩⟩,⟨⟨(R Z959 u20 20),Z4354,(R (R Z7659 u64 64) u128 128),(R Z959 u20 20)⟩,⟨(R u93 Z1532 93),Z5488,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2323 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3033,(R Z6889 u7 7),Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3439,(R Z7059 u7 7),(R u65 Z71 65)⟩,⟨Z1155,Z4568,(R (R Z7839 u64 64) u128 128),Z1155⟩,⟨Z1826,Z5619,Z1826,Z1826⟩,⟨(R u113 Z2602 113),Z6436,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3656,Z7212,(R u8 Z366 8)⟩,⟨Z1336,(R Z4731 u127 127),Z1336,Z1336⟩,⟨Z1972,Z5739,Z1972,Z1972⟩,⟨Z2774,Z6616,Z2774,Z2774⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z3876,(R (R Z7391 u64 64) u128 128),(R (R u12 Z591 12) u16 16)⟩,⟨(R u84 Z1450 84),Z5188,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R Z2186 u108 108),Z5954,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2928 113),(R Z6799 u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z1021 84),Z4406,(R Z7698 u108 108),(R u84 Z1021 84)⟩,⟨(R u93 Z1580 93),Z5512,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2360 109),(R (R Z6142 u7 7) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3061,(R Z6910 u108 108),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3493,(R (R Z7111 u7 7) u108 108),(R u65 Z129 65)⟩,⟨Z1195,Z4596,Z1195,Z1195⟩,⟨Z1845,(R Z5651 u127 127),Z1845,Z1845⟩,⟨(R Z2651 u20 20),Z6478,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z455,Z3718,Z7254,Z455⟩,⟨Z1357,Z5105,Z1357,Z1357⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5768,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u39 Z2797 39),Z6676,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47),Z4143,(R (R Z7565 u64 64) u128 128),(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1484 93),Z5434,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2231,Z6006,Z2231,Z2231⟩,⟨Z2975,(R (R Z6838 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u84 Z1037 84),Z4454,Z7733,(R u84 Z1037 84)⟩,⟨(R u80 Z1649 80),Z5539,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2505 49),Z6188,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3102 u108 108),Z6954,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3209,Z6996,(R u65 Z25 65)⟩,⟨Z1111,Z4506,(R (R Z7775 u64 64) u128 128),Z1111⟩,⟨Z1751,Z5574,Z1751,Z1751⟩,⟨(R u49 Z2526 49),(R Z6266 u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z250 8),Z3566,(R (R Z7138 u7 7) u108 108),(R u8 Z250 8)⟩,⟨Z1231,Z4667,Z1231,Z1231⟩,⟨(R u109 Z1905 109),Z5689,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2675,Z6538,Z2675,Z2675⟩⟩,⟨⟨(R u12 Z516 12),Z3794,Z7332,(R u12 Z516 12)⟩,⟨Z1396,Z5135,Z1396,Z1396⟩,⟨(R u109 Z2122 109),Z5805,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2847,(R Z6732 u7 7),Z2847,Z2847⟩⟩,⟨⟨(R u84 Z921 84),Z4314,(R Z7636 u108 108),(R u84 Z921 84)⟩,⟨(R u29 Z1505 29),Z5466,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2306 45),Z6064,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2999,(R (R (R Z6868 u64 64) u108 108) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3368,(R (R Z7033 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1137,Z4546,Z7813,Z1137⟩,⟨(R Z1813 u103 103),Z5604,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2558 113),Z6392,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3617,(R (R (R Z7162 u7 7) u64 64) u128 128),(R Z295 u72 72)⟩,⟨(R u93 Z1293 93),Z4712,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1951,Z5713,Z1951,Z1951⟩,⟨Z2754,Z6584,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z569 12),Z3848,Z7362,(R u12 Z569 12)⟩,⟨(R u12 Z1423 12),Z5162,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2159,Z5857,Z2159,Z2159⟩,⟨Z2882,Z6759,Z2882,Z2882⟩⟩,⟨⟨(R u84 Z969 84),(R Z4366 u127 127),(R Z7669 u108 108),(R u84 Z969 84)⟩,⟨(R u93 Z1536 93),(R Z5493 u127 127),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2328 109),(R Z6108 u7 7),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3045,(R (R Z6894 u7 7) u108 108),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3455,(R Z7064 u7 7),(R u1 Z92 1)⟩,⟨Z1175,Z4577,(R (R Z7848 u64 64) u128 128),Z1175⟩,⟨Z1830,Z5632,Z1830,Z1830⟩,⟨(R u113 Z2612 113),Z6452,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R u8 (R Z375 u7 7) 8) u16 16),Z3677,Z7229,(R (R u8 (R Z375 u7 7) 8) u16 16)⟩,⟨Z1344,Z5090,Z1344,Z1344⟩,⟨(R u39 Z1980 39),Z5747,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨Z2778,(R (R Z6628 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z671,Z3880,(R (R Z7500 u64 64) u128 128),Z671⟩,⟨(R Z1462 u76 76),(R Z5192 u127 127),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2197,Z5968,Z2197,Z2197⟩,⟨Z2942,(R Z6811 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u84 Z1025 84),Z4415,Z7706,(R u84 Z1025 84)⟩,⟨Z1606,(R Z5520 u127 127),Z1606,Z1606⟩,⟨(R u109 Z2364 109),(R Z6152 u7 7),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3068,(R (R Z6916 u64 64) u128 128),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3500,(R (R (R Z7117 u7 7) u64 64) u128 128),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1199,Z4607,Z1199,Z1199⟩,⟨Z1851,Z5659,Z1851,Z1851⟩,⟨Z2659,(R (R Z6490 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u12 Z472 12),Z3724,(R Z7265 u108 108),(R u12 Z472 12)⟩,⟨Z1368,Z5112,Z1368,Z1368⟩,⟨(R u8 Z2043 8),Z5775,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u39 Z2804 39),Z6692,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u112 (R u80 Z819 80) 112),Z4152,Z7576,(R u112 (R u80 Z819 80) 112)⟩,⟨(R u93 Z1488 93),Z5441,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2235,Z6020,Z2235,Z2235⟩,⟨Z2982,Z6842,Z2982,Z2982⟩⟩,⟨⟨(R u84 Z1041 84),(R Z4467 u127 127),(R Z7741 u108 108),(R u84 Z1041 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5544,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),Z6196,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6964 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3318,Z7004,(R u65 Z29 65)⟩,⟨Z1119,Z4515,(R (R Z7790 u64 64) u128 128),Z1119⟩,⟨Z1760,Z5582,Z1760,Z1760⟩,⟨(R u49 Z2530 49),Z6276,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3575,(R (R Z7145 u7 7) u108 108),(R u8 Z261 8)⟩,⟨(R u84 Z1238 84),Z4678,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1924,Z5695,Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z6552,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3800,Z7340,(R u15 Z524 15)⟩,⟨Z1406,Z5144,Z1406,Z1406⟩,⟨Z2138,(R Z5813 u127 127),Z2138,Z2138⟩,⟨Z2859,(R Z6738 u7 7),Z2859,Z2859⟩⟩,⟨⟨(R u84 Z925 84),Z4329,Z7644,(R u84 Z925 84)⟩,⟨(R u29 Z1509 29),Z5471,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2315 109),(R Z6076 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3009,(R (R Z6877 u64 64) u128 128),Z3009,Z3009⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3397,(R Z7042 u7 7),(R u65 Z63 65)⟩,⟨Z1142,(R Z4552 u127 127),(R Z7818 u108 108),Z1142⟩,⟨Z1818,Z5608,Z1818,Z1818⟩,⟨(R u49 Z2578 49),Z6412,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z299 u72 72),Z3632,(R (R (R Z7172 u7 7) u64 64) u128 128),(R Z299 u72 72)⟩,⟨Z1321,(R Z4718 u127 127),Z1321,Z1321⟩,⟨Z1957,Z5719,Z1957,Z1957⟩,⟨Z2763,Z6596,Z2763,Z2763⟩⟩,⟨⟨(R u12 Z579 12),Z3860,Z7371,(R u12 Z579 12)⟩,⟨(R u12 Z1432 12),Z5175,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2171,(R Z5861 u127 127),Z2171,Z2171⟩,⟨Z2889,Z6767,Z2889,Z2889⟩⟩,⟨⟨Z979,Z4382,Z7678,Z979⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5498 u127 127),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u45 Z2336 45),(R Z6122 u7 7),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3049,(R Z6898 u7 7),Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3462,(R (R (R Z7094 u7 7) u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1182,Z4583,Z1182,Z1182⟩,⟨Z1834,Z5639,Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z6460,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3684,Z7234,(R u1 Z408 1)⟩,⟨Z1348,Z5095,Z1348,Z1348⟩,⟨(R (R u39 (R Z1999 u7 7) 39) u47 47),(R Z5751 u127 127),(R (R u39 (R Z1999 u7 7) 39) u47 47),(R (R u39 (R Z1999 u7 7) 39) u47 47)⟩,⟨Z2782,(R Z6644 u108 108),Z2782,Z2782⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z3884,(R (R Z7521 u64 64) u128 128),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1472 29),Z5422,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2209,Z5988,Z2209,Z2209⟩,⟨Z2956,Z6819,Z2956,Z2956⟩⟩,⟨⟨(R u84 Z1029 84),Z4426,(R Z7712 u108 108),(R u84 Z1029 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5528,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u112 (R u80 Z2476 80) 112),(R Z6164 u7 7),(R u112 (R u80 Z2476 80) 112),(R u112 (R u80 Z2476 80) 112)⟩,⟨(R Z3078 u64 64),Z6923,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3527,(R (R Z7121 u7 7) u108 108),(R u84 Z183 84)⟩,⟨(R u8 Z1204 8),Z4614,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1860,Z5665,Z1860,Z1860⟩,⟨(R u84 Z2663 84),Z6500,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z492,Z3735,(R (R Z7271 u64 64) u128 128),Z492⟩,⟨Z1381,Z5118,Z1381,Z1381⟩,⟨Z2068,Z5783,Z2068,Z2068⟩,⟨Z2820,Z6704,Z2820,Z2820⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4163,Z7597,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1492 93),Z5448,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2239 u108 108),(R Z6030 u7 7),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2986,(R Z6849 u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u93 Z1070 93),Z4476,(R Z7752 u108 108),(R u93 Z1070 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5549,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),Z6224,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6973,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3181 u64 64),(R (R Z6981 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u93 Z1088 93),Z4490,(R (R Z7767 u64 64) u128 128),(R u93 Z1088 93)⟩,⟨Z1730,Z5557,Z1730,Z1730⟩,⟨(R u113 Z2518 113),Z6248,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3536,(R Z7126 u7 7),(R u65 Z226 65)⟩,⟨(R u8 Z1215 8),(R Z4620 u127 127),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1868 u108 108),(R Z5671 u127 127),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2668,Z6520,Z2668,Z2668⟩⟩,⟨⟨(R Z507 u76 76),Z3763,(R (R Z7289 u64 64) u128 128),(R Z507 u76 76)⟩,⟨Z1389,Z5125,Z1389,Z1389⟩,⟨(R u45 Z2084 45),(R Z5788 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2838 u103 103) u127 127),Z6715,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4176,(R (R (R Z7617 u64 64) u108 108) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1498 93),Z5455,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u12 Z2252 12),Z6040,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z2991,(R Z6856 u108 108),Z2991,Z2991⟩⟩⟩,⟨⟨⟨Z35,Z3328,(R (R Z7015 u64 64) u128 128),Z35⟩,⟨Z1128,Z4530,(R Z7798 u108 108),Z1128⟩,⟨(R u39 Z1770 39),Z5587,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2551 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z282,Z3595,(R (R (R Z7151 u7 7) u64 64) u128 128),Z282⟩,⟨Z1254,Z4686,Z1254,Z1254⟩,⟨Z1940,(R Z5704 u127 127),Z1940,Z1940⟩,⟨Z2734,(R (R Z6566 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z3826,Z7345,(R (R Z560 u76 76) u79 79)⟩,⟨Z1411,Z5153,Z1411,Z1411⟩,⟨Z2150,(R Z5842 u127 127),Z2150,Z2150⟩,⟨Z2869,(R Z6745 u7 7),Z2869,Z2869⟩⟩,⟨⟨Z936,Z4343,(R Z7653 u108 108),Z936⟩,⟨(R u93 Z1529 93),Z5478,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2320 109),Z6092,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3023,(R Z6885 u7 7),Z3023,Z3023⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3433,(R (R (R Z7052 u7 7) u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1147,Z4564,(R (R (R Z7832 u64 64) u108 108) u128 128),Z1147⟩,⟨Z1823,Z5615,Z1823,Z1823⟩,⟨(R u49 Z2589 49),(R Z6424 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3644,(R Z7181 u108 108),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1329,(R Z4726 u127 127),Z1329,Z1329⟩,⟨Z1967,Z5735,Z1967,Z1967⟩,⟨Z2771,Z6606,Z2771,Z2771⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3873,(R (R (R Z7382 u64 64) u108 108) u128 128),(R (R u12 Z587 12) u16 16)⟩,⟨(R u84 Z1444 84),Z5181,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2183 u108 108),(R Z5872 u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u49 Z2895 49),Z6774,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u84 Z1018 84),Z4395,Z7689,(R u84 Z1018 84)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5507 u127 127),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u112 (R u109 Z2357 109) 112),(R Z6134 u7 7),(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,⟨Z3055,Z6906,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,(R Z7108 u7 7),(R u65 Z126 65)⟩,⟨Z1192,(R Z4588 u127 127),Z1192,Z1192⟩,⟨Z1840,Z5648,Z1840,Z1840⟩,⟨Z2645,Z6470,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z446 65),Z3713,Z7242,(R u65 Z446 65)⟩,⟨Z1354,(R Z5101 u127 127),Z1354,Z1354⟩,⟨Z2030,Z5758,Z2030,Z2030⟩,⟨Z2787,Z6660,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z712 80),Z4134,(R (R (R Z7551 u64 64) u108 108) u128 128),(R u80 Z712 80)⟩,⟨(R u29 Z1479 29),Z5429,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R Z2215 u47 47),Z5998,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2968,Z6830,Z2968,Z2968⟩⟩,⟨⟨(R u84 Z1034 84),Z4442,(R (R Z7729 u64 64) u128 128),(R u84 Z1034 84)⟩,⟨(R u80 Z1640 80),Z5535,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2496 49),Z6172,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6946,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3206 u128 128),Z6992,(R u65 Z22 65)⟩,⟨Z1102,Z4502,Z7772,Z1102⟩,⟨Z1737,Z5570,Z1737,Z1737⟩,⟨(R u49 Z2523 49),Z6256,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z244,Z3547,(R Z7131 u7 7),Z244⟩,⟨(R Z1223 u20 20),Z4660,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5677,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u84 Z2672 84),(R (R Z6532 u64 64) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R Z511 u76 76),Z3771,Z7320,(R Z511 u76 76)⟩,⟨Z1393,Z5131,Z1393,Z1393⟩,⟨(R u109 Z2115 109),Z5800,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2843,Z6729,Z2843,Z2843⟩⟩,⟨⟨(R Z907 u20 20),Z4183,Z7633,(R Z907 u20 20)⟩,⟨(R u29 Z1502 29),Z5461,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2263 u48 48),Z6056,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z2996,(R Z6863 u108 108),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3339,(R (R (R Z7021 u64 64) u108 108) u128 128),(R u1 Z39 1)⟩,⟨Z1134,Z4540,Z7803,Z1134⟩,⟨Z1800,Z5598,Z1800,Z1800⟩,⟨(R u113 Z2555 113),Z6362,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z3614,(R (R Z7156 u7 7) u108 108),Z292⟩,⟨(R u93 Z1286 93),Z4709,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1947,Z5708,Z1947,Z1947⟩,⟨Z2749,(R Z6574 u108 108),Z2749,Z2749⟩⟩,⟨⟨(R Z564 u79 79),Z3842,(R (R Z7352 u64 64) u128 128),(R Z564 u79 79)⟩,⟨(R u12 Z1416 12),Z5158,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2156,Z5850,Z2156,Z2156⟩,⟨Z2876,Z6752,Z2876,Z2876⟩⟩,⟨⟨(R Z960 u20 20),Z4356,(R Z7660 u108 108),(R Z960 u20 20)⟩,⟨(R u93 Z1533 93),Z5490,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2324 109),(R Z6102 u7 7),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3034,(R Z6891 u7 7),Z3034,Z3034⟩⟩⟩,⟨⟨⟨Z88,Z3451,(R Z7060 u7 7),Z88⟩,⟨(R Z1169 u7 7),Z4574,(R (R Z7841 u64 64) u128 128),(R Z1169 u7 7)⟩,⟨Z1827,Z5621,Z1827,Z1827⟩,⟨(R u113 Z2603 113),Z6440,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3671,(R (R Z7214 u64 64) u128 128),(R u8 Z369 8)⟩,⟨Z1337,(R Z4732 u127 127),Z1337,Z1337⟩,⟨Z1974,Z5740,Z1974,Z1974⟩,⟨Z2775,Z6620,Z2775,Z2775⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3877,(R (R Z7394 u64 64) u128 128),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1452,(R Z5189 u127 127),Z1452,Z1452⟩,⟨Z2187,(R Z5958 u7 7),Z2187,Z2187⟩,⟨(R u113 Z2933 113),Z6801,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z1022 84),Z4408,Z7703,(R u84 Z1022 84)⟩,⟨(R u93 Z1581 93),Z5515,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2361 109),(R (R Z6144 u7 7) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3062,Z6912,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R Z7114 u7 7),(R u65 Z130 65)⟩,⟨Z1196,Z4598,Z1196,Z1196⟩,⟨Z1847,(R Z5652 u127 127),Z1847,Z1847⟩,⟨(R Z2652 u20 20),Z6480,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z459,Z3719,(R (R Z7256 u64 64) u128 128),Z459⟩,⟨Z1358,Z5106,Z1358,Z1358⟩,⟨(R u39 Z2036 39),Z5770,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u39 Z2801 39),Z6680,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4146,Z7567,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1485 93),Z5437,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2232,Z6008,Z2232,Z2232⟩,⟨Z2976,Z6839,Z2976,Z2976⟩⟩,⟨⟨(R u84 Z1038 84),Z4458,(R Z7734 u108 108),(R u84 Z1038 84)⟩,⟨(R Z1654 u128 128),Z5540,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2506 113),Z6190,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z6958 u64 64) u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3234 u47 47) u64 64),(R (R Z7000 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1114,(R Z4510 u127 127),(R Z7776 u108 108),Z1114⟩,⟨Z1752,Z5575,Z1752,Z1752⟩,⟨(R u49 Z2527 49),(R Z6267 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3569,(R Z7139 u7 7),(R u8 Z251 8)⟩,⟨(R u84 Z1232 84),(R Z4670 u127 127),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 Z1906 109),Z5690,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),(R Z6542 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z3795,Z7334,(R u15 (R u12 Z518 12) 15)⟩,⟨Z1400,(R Z5137 u127 127),Z1400,Z1400⟩,⟨(R u109 Z2128 109),(R Z5806 u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2852,(R Z6734 u7 7),Z2852,Z2852⟩⟩,⟨⟨(R u84 Z922 84),Z4318,Z7640,(R u84 Z922 84)⟩,⟨(R u29 Z1506 29),Z5467,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6068,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3004,Z6869,Z3004,Z3004⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3392,(R (R Z7035 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z1139,Z4547,(R (R Z7814 u64 64) u128 128),Z1139⟩,⟨(R Z1814 u103 103),Z5605,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,(R (R Z6400 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨(R Z296 u72 72),Z3618,(R (R (R Z7166 u7 7) u64 64) u128 128),(R Z296 u72 72)⟩,⟨(R u93 Z1299 93),Z4714,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1953,Z5714,Z1953,Z1953⟩,⟨Z2756,Z6586,Z2756,Z2756⟩⟩,⟨⟨(R u12 Z573 12),Z3854,(R Z7363 u108 108),(R u12 Z573 12)⟩,⟨(R u12 Z1425 12),(R Z5164 u127 127),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2160,Z5858,Z2160,Z2160⟩,⟨Z2885,Z6762,Z2885,Z2885⟩⟩,⟨⟨(R u84 Z970 84),Z4370,(R Z7671 u108 108),(R u84 Z970 84)⟩,⟨Z1553,Z5495,Z1553,Z1553⟩,⟨Z2329,(R Z6114 u7 7),Z2329,Z2329⟩,⟨(R Z3046 u127 127),(R Z6895 u7 7),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3456,(R Z7066 u7 7),(R u1 Z102 1)⟩,⟨Z1177,Z4578,(R (R Z7852 u64 64) u128 128),Z1177⟩,⟨Z1831,Z5634,Z1831,Z1831⟩,⟨(R u113 Z2613 113),Z6454,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R u8 (R Z377 u7 7) 8) u16 16),Z3679,(R Z7231 u108 108),(R (R u8 (R Z377 u7 7) 8) u16 16)⟩,⟨Z1345,Z5091,Z1345,Z1345⟩,⟨(R u39 Z1983 39),Z5748,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2779,(R Z6632 u108 108),Z2779,Z2779⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z3881,Z7501,(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1468 29),Z5418,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2198,Z5978,Z2198,Z2198⟩,⟨Z2946,Z6813,Z2946,Z2946⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4418 u127 127),Z7707,(R u84 Z1026 84)⟩,⟨Z1617,Z5522,Z1617,Z1617⟩,⟨(R u109 Z2365 109),(R Z6154 u7 7),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3072,Z6918,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3503,(R Z7118 u7 7),(R u8 Z154 8)⟩,⟨Z1200,Z4608,Z1200,Z1200⟩,⟨Z1854,Z5660,Z1854,Z1854⟩,⟨Z2660,(R (R Z6492 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u12 Z475 12),Z3726,Z7267,(R u12 Z475 12)⟩,⟨Z1369,Z5113,Z1369,Z1369⟩,⟨(R u8 Z2046 8),Z5776,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u39 Z2806 39),Z6696,(R u39 Z2806 39),(R u39 Z2806 39)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4154,(R (R Z7577 u64 64) u128 128),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1489 93),(R Z5442 u127 127),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2236 u108 108),Z6024,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2983,Z6843,Z2983,Z2983⟩⟩,⟨⟨Z1042,Z4470,Z7742,Z1042⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5545,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),Z6200,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6966,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3319,Z7006,(R u65 Z30 65)⟩,⟨Z1121,Z4518,(R (R Z7793 u64 64) u128 128),Z1121⟩,⟨Z1761,(R Z5583 u127 127),Z1761,Z1761⟩,⟨(R u49 Z2531 49),Z6280,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3578,(R Z7146 u7 7),(R u8 Z262 8)⟩,⟨(R u84 Z1240 84),Z4679,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z1930,Z5696,Z1930,Z1930⟩,⟨(R u113 Z2714 113),Z6554,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3808,Z7341,(R u15 Z531 15)⟩,⟨Z1407,(R Z5147 u127 127),Z1407,Z1407⟩,⟨Z2144,Z5814,Z2144,Z2144⟩,⟨Z2863,(R Z6739 u7 7),Z2863,Z2863⟩⟩,⟨⟨Z926,Z4332,(R Z7645 u108 108),Z926⟩,⟨(R u29 Z1510 29),(R Z5472 u127 127),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2316 109),Z6078,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3011,(R (R Z6880 u64 64) u128 128),Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3399,(R Z7044 u7 7),(R u65 Z64 65)⟩,⟨Z1143,Z4554,(R (R (R Z7822 u64 64) u108 108) u128 128),Z1143⟩,⟨Z1819,Z5610,Z1819,Z1819⟩,⟨(R u49 Z2579 49),Z6414,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3633,Z7175,(R (R Z347 u72 72) u79 79)⟩,⟨Z1322,(R Z4719 u127 127),Z1322,Z1322⟩,⟨Z1960,Z5721,Z1960,Z1960⟩,⟨Z2764,(R (R Z6598 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R u12 Z580 12),Z3861,Z7374,(R u12 Z580 12)⟩,⟨(R Z1435 u20 20),Z5176,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨Z2172,(R Z5862 u127 127),Z2172,Z2172⟩,⟨(R Z2890 u128 128),Z6768,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z980,Z4384,(R (R Z7681 u64 64) u128 128),Z980⟩,⟨(R u29 Z1557 29),Z5503,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2337 45),(R Z6124 u7 7),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3050 u127 127),(R (R (R Z6900 u7 7) u64 64) u128 128),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3463,(R Z7095 u7 7),(R u65 Z116 65)⟩,⟨Z1183,Z4584,Z1183,Z1183⟩,⟨Z1835,Z5640,Z1835,Z1835⟩,⟨(R u113 Z2617 113),Z6462,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z429 u13 13),Z3688,Z7235,(R Z429 u13 13)⟩,⟨Z1349,Z5096,Z1349,Z1349⟩,⟨(R u39 (R Z2000 u7 7) 39),(R Z5752 u127 127),(R u39 (R Z2000 u7 7) 39),(R u39 (R Z2000 u7 7) 39)⟩,⟨Z2783,(R Z6648 u108 108),Z2783,Z2783⟩⟩,⟨⟨(R Z696 u13 13),Z3885,(R (R Z7530 u64 64) u128 128),(R Z696 u13 13)⟩,⟨(R u29 Z1473 29),Z5424,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2210 u47 47),Z5990,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2958,(R Z6822 u108 108),Z2958,Z2958⟩⟩,⟨⟨(R u84 Z1030 84),Z4431,(R Z7716 u108 108),(R u84 Z1030 84)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5529,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R u112 (R Z2482 u108 108) 112) u128 128),(R (R (R Z6166 u7 7) u64 64) u128 128),(R (R u112 (R Z2482 u108 108) 112) u128 128),(R (R u112 (R Z2482 u108 108) 112) u128 128)⟩,⟨Z3080,(R Z6925 u108 108),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3528,(R Z7122 u7 7),(R (R Z189 u72 72) u76 76)⟩,⟨Z1205,Z4615,Z1205,Z1205⟩,⟨Z1863,Z5666,Z1863,Z1863⟩,⟨(R u84 Z2664 84),Z6504,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z502,Z3737,(R Z7275 u108 108),Z502⟩,⟨Z1383,Z5120,Z1383,Z1383⟩,⟨(R u112 Z2070 112),Z5784,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z6708 u64 64) u128 128),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4166,(R (R Z7604 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1493 93),Z5450,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2240 u108 108),(R Z6032 u7 7),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2987,Z6850,Z2987,Z2987⟩⟩,⟨⟨(R u93 Z1076 93),Z4478,(R (R (R Z7753 u64 64) u108 108) u128 128),(R u93 Z1076 93)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5550 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),Z6228,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6975 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3182 u64 64),Z6984,(R u65 Z19 65)⟩,⟨Z1091,Z4491,(R (R Z7768 u64 64) u128 128),Z1091⟩,⟨Z1733,(R Z5558 u127 127),Z1733,Z1733⟩,⟨(R u113 Z2519 113),Z6250,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3538,(R (R (R Z7127 u7 7) u64 64) u128 128),(R u65 Z227 65)⟩,⟨Z1216,Z4651,Z1216,Z1216⟩,⟨(R Z1869 u108 108),Z5673,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u84 Z2669 84),Z6524,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R Z508 u76 76),Z3765,(R (R Z7291 u64 64) u128 128),(R Z508 u76 76)⟩,⟨Z1390,(R Z5126 u127 127),Z1390,Z1390⟩,⟨(R u45 Z2089 45),Z5796,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2839 u103 103) u127 127),Z6720,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z883,Z4178,Z7618,Z883⟩,⟨(R u93 Z1499 93),Z5457,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u12 Z2257 12),Z6046,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2993,Z6857,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3333,(R Z7016 u108 108),(R u1 Z36 1)⟩,⟨Z1131,Z4531,(R Z7799 u108 108),Z1131⟩,⟨(R u39 Z1772 39),Z5588,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2552 113),Z6354,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z283,Z3596,(R (R Z7152 u7 7) u108 108),Z283⟩,⟨(R u29 Z1255 29),Z4687,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1943,Z5705,Z1943,Z1943⟩,⟨Z2736,(R (R Z6568 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z3829,(R Z7346 u108 108),(R (R Z561 u76 76) u79 79)⟩,⟨Z1412,Z5154,Z1412,Z1412⟩,⟨Z2151,Z5847,Z2151,Z2151⟩,⟨Z2870,(R Z6746 u7 7),Z2870,Z2870⟩⟩,⟨⟨(R Z957 u20 20),Z4346,Z7655,(R Z957 u20 20)⟩,⟨(R u93 Z1530 93),Z5479,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2321 109),Z6096,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3028,(R Z6887 u7 7),Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3434,(R Z7056 u7 7),(R u65 Z69 65)⟩,⟨Z1148,Z4566,Z7834,Z1148⟩,⟨Z1824,(R Z5616 u127 127),Z1824,Z1824⟩,⟨(R u49 Z2590 49),Z6428,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3649,Z7185,(R (R Z352 u79 79) u103 103)⟩,⟨Z1330,(R Z4727 u127 127),Z1330,Z1330⟩,⟨Z1969,Z5736,Z1969,Z1969⟩,⟨Z2772,Z6612,Z2772,Z2772⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3874,Z7383,(R (R u12 Z588 12) u16 16)⟩,⟨Z1446,(R Z5182 u127 127),Z1446,Z1446⟩,⟨(R Z2184 u108 108),(R Z5883 u7 7),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2921 113),(R (R Z6778 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z1019 84),Z4398,Z7691,(R u84 Z1019 84)⟩,⟨(R u29 Z1568 29),(R Z5508 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u112 (R u109 Z2358 109) 112),(R Z6136 u7 7),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,⟨Z3056,Z6908,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,(R Z7109 u7 7),(R u65 Z127 65)⟩,⟨Z1193,Z4594,Z1193,Z1193⟩,⟨Z1843,(R Z5649 u127 127),Z1843,Z1843⟩,⟨Z2649,Z6472,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z447 65),Z3715,Z7245,(R u65 Z447 65)⟩,⟨Z1355,Z5102,Z1355,Z1355⟩,⟨(R u39 Z2031 39),Z5759,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u39 Z2795 39),(R (R Z6670 u64 64) u128 128),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z722,Z4138,(R (R Z7556 u64 64) u128 128),Z722⟩,⟨(R u29 Z1481 29),(R Z5430 u127 127),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2229,(R Z6002 u108 108),Z2229,Z2229⟩,⟨Z2970,Z6831,Z2970,Z2970⟩⟩,⟨⟨(R u84 Z1035 84),Z4446,(R (R Z7731 u64 64) u128 128),(R u84 Z1035 84)⟩,⟨(R u80 Z1644 80),Z5536,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2497 49),Z6180,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3100 u128 128),Z6950,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3207 u128 128),(R Z6994 u108 108),(R u65 Z23 65)⟩,⟨Z1107,Z4503,Z7773,Z1107⟩,⟨Z1749,(R Z5571 u127 127),Z1749,Z1749⟩,⟨(R u49 Z2524 49),Z6260,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3563,(R (R (R Z7136 u7 7) u64 64) u128 128),Z247⟩,⟨(R u84 Z1228 84),Z4662,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u45 Z1879 45),Z5678,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u84 Z2673 84),Z6534,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z512,Z3773,Z7323,Z512⟩,⟨Z1394,Z5132,Z1394,Z1394⟩,⟨(R u109 Z2116 109),Z5803,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2844,(R (R Z6730 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z908,(R Z4187 u127 127),Z7634,Z908⟩,⟨(R u29 Z1503 29),(R Z5463 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2298 45),Z6058,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2997,(R Z6864 u108 108),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3361,(R (R Z7026 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1135,Z4542,(R (R Z7807 u64 64) u128 128),Z1135⟩,⟨Z1801,Z5601,Z1801,Z1801⟩,⟨(R u113 Z2556 113),Z6366,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z293,Z3615,(R (R (R (R Z7157 u7 7) u64 64) u108 108) u128 128),Z293⟩,⟨(R u93 Z1287 93),Z4710,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1948,Z5710,Z1948,Z1948⟩,⟨Z2750,(R Z6576 u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u12 Z567 12),Z3843,(R Z7355 u108 108),(R u12 Z567 12)⟩,⟨(R u12 Z1419 12),Z5159,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2157,(R Z5851 u127 127),Z2157,Z2157⟩,⟨Z2878,Z6756,Z2878,Z2878⟩⟩,⟨⟨(R u84 Z967 84),Z4358,(R (R Z7666 u64 64) u128 128),(R u84 Z967 84)⟩,⟨(R u93 Z1534 93),Z5491,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2325 109),(R Z6104 u7 7),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3035,(R Z6892 u7 7),Z3035,Z3035⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3452,(R (R Z7061 u7 7) u108 108),(R u1 Z90 1)⟩,⟨Z1170,Z4575,(R (R Z7842 u64 64) u128 128),Z1170⟩,⟨Z1828,Z5622,Z1828,Z1828⟩,⟨(R u113 Z2604 113),Z6444,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3672,(R (R Z7226 u64 64) u128 128),(R u8 Z372 8)⟩,⟨Z1341,Z5088,Z1341,Z1341⟩,⟨Z1975,Z5741,Z1975,Z1975⟩,⟨Z2776,Z6624,Z2776,Z2776⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3878,(R (R Z7396 u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u84 Z1454 84),Z5190,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2188 u108 108),Z5964,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2934 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z1023 84),Z4410,(R (R Z7704 u64 64) u128 128),(R u84 Z1023 84)⟩,⟨(R u93 Z1590 93),Z5517,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2362 109),(R Z6146 u7 7),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3066,Z6914,Z3066,Z3066⟩⟩⟩,⟨⟨⟨Z141,Z3496,(R Z7115 u7 7),Z141⟩,⟨Z1197,Z4599,Z1197,Z1197⟩,⟨Z1848,Z5653,Z1848,Z1848⟩,⟨(R Z2653 u20 20),Z6484,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u12 Z460 12),Z3721,Z7257,(R u12 Z460 12)⟩,⟨Z1359,Z5109,Z1359,Z1359⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5772,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨Z2802,(R (R Z6686 u64 64) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47),Z4150,Z7570,(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1486 93),Z5439,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2233,Z6012,Z2233,Z2233⟩,⟨Z2978,Z6840,Z2978,Z2978⟩⟩,⟨⟨(R u84 Z1039 84),Z4462,Z7735,(R u84 Z1039 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5541 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),Z6192,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6961,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3235 u47 47) u64 64),(R Z7002 u108 108),(R u65 Z27 65)⟩,⟨Z1116,(R Z4512 u127 127),(R (R (R Z7781 u64 64) u108 108) u128 128),Z1116⟩,⟨Z1755,(R Z5576 u127 127),Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R Z6268 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z258 8),Z3572,(R Z7143 u7 7),(R u8 Z258 8)⟩,⟨(R u84 Z1234 84),(R Z4671 u127 127),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u109 Z1917 109),Z5691,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2705,(R Z6544 u108 108),Z2705,Z2705⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z3797,Z7335,(R u15 (R u12 Z519 12) 15)⟩,⟨Z1402,Z5138,Z1402,Z1402⟩,⟨Z2133,Z5811,Z2133,Z2133⟩,⟨Z2853,(R Z6736 u7 7),Z2853,Z2853⟩⟩,⟨⟨(R u84 Z923 84),Z4322,Z7641,(R u84 Z923 84)⟩,⟨(R u29 Z1507 29),Z5469,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2313 109),Z6072,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3005,(R (R Z6873 u64 64) u128 128),Z3005,Z3005⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3393,(R Z7037 u7 7),(R u1 Z45 1)⟩,⟨Z1140,(R Z4550 u127 127),(R (R Z7816 u64 64) u128 128),Z1140⟩,⟨Z1815,Z5606,Z1815,Z1815⟩,⟨(R u49 Z2576 49),Z6404,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3619,(R (R (R Z7169 u7 7) u64 64) u128 128),(R Z297 u72 72)⟩,⟨Z1304,Z4715,Z1304,Z1304⟩,⟨Z1954,Z5715,Z1954,Z1954⟩,⟨Z2757,Z6588,Z2757,Z2757⟩⟩,⟨⟨(R u12 Z574 12),Z3855,(R (R Z7369 u64 64) u128 128),(R u12 Z574 12)⟩,⟨Z1426,Z5172,Z1426,Z1426⟩,⟨Z2162,(R Z5859 u127 127),Z2162,Z2162⟩,⟨(R Z2887 u128 128),(R (R Z6763 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u84 Z971 84),Z4374,(R (R (R Z7672 u64 64) u108 108) u128 128),(R u84 Z971 84)⟩,⟨(R u29 Z1554 29),Z5496,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2334 45),(R Z6118 u7 7),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3047 u127 127),(R Z6896 u7 7),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3458,(R (R (R Z7067 u7 7) u64 64) u128 128),(R u1 Z103 1)⟩,⟨Z1178,Z4579,Z1178,Z1178⟩,⟨Z1832,Z5635,Z1832,Z1832⟩,⟨(R u113 Z2614 113),Z6456,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R u8 (R Z378 u7 7) 8) u16 16),Z3680,Z7232,(R (R u8 (R Z378 u7 7) 8) u16 16)⟩,⟨Z1346,Z5092,Z1346,Z1346⟩,⟨(R u39 Z1989 39),(R Z5749 u127 127),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2780,(R Z6636 u108 108),Z2780,Z2780⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z3882,Z7503,(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 Z1469 29),Z5420,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2199,Z5980,Z2199,Z2199⟩,⟨Z2949,(R (R Z6817 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4420 u127 127),Z7708,(R u84 Z1027 84)⟩,⟨(R Z1627 u16 16),Z5523,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u112 (R u109 Z2409 109) 112),(R Z6156 u7 7),(R u112 (R u109 Z2409 109) 112),(R u112 (R u109 Z2409 109) 112)⟩,⟨(R Z3074 u64 64),Z6920,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3505,(R Z7119 u7 7),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1201,Z4610,Z1201,Z1201⟩,⟨Z1856,(R Z5662 u127 127),Z1856,Z1856⟩,⟨(R u84 Z2661 84),Z6494,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z478,Z3729,Z7268,Z478⟩,⟨Z1370,(R Z5114 u127 127),Z1370,Z1370⟩,⟨(R u8 Z2049 8),Z5777,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u39 Z2807 39),(R (R Z6698 u64 64) u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4155,(R (R Z7587 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1490 93),Z5444,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2237 u108 108),(R (R Z6026 u64 64) u128 128),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2984,(R (R Z6847 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u29 Z1044 29),Z4474,(R (R Z7747 u64 64) u128 128),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5547,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6206 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6970 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3320,Z7007,(R u65 Z31 65)⟩,⟨Z1122,Z4519,(R (R Z7795 u64 64) u128 128),Z1122⟩,⟨Z1762,Z5584,Z1762,Z1762⟩,⟨(R u49 Z2532 49),Z6284,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z263 8),Z3585,(R Z7148 u7 7),(R u8 Z263 8)⟩,⟨Z1242,Z4680,Z1242,Z1242⟩,⟨Z1931,(R Z5697 u127 127),Z1931,Z1931⟩,⟨(R u113 Z2719 113),Z6556,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z554,Z3811,(R (R Z7342 u64 64) u128 128),Z554⟩,⟨Z1408,Z5148,Z1408,Z1408⟩,⟨Z2145,(R Z5815 u127 127),Z2145,Z2145⟩,⟨(R Z2864 u64 64),(R Z6740 u7 7),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z927,Z4334,Z7646,Z927⟩,⟨Z1526,Z5474,Z1526,Z1526⟩,⟨(R u109 Z2317 109),Z6080,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3012,(R (R Z6882 u64 64) u128 128),Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3401,(R Z7045 u7 7),(R u65 Z65 65)⟩,⟨Z1144,Z4555,(R (R (R Z7826 u64 64) u108 108) u128 128),Z1144⟩,⟨Z1820,Z5611,Z1820,Z1820⟩,⟨(R u49 Z2586 49),Z6416,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3639,Z7176,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1323,(R Z4720 u127 127),Z1323,Z1323⟩,⟨Z1962,(R Z5724 u127 127),Z1962,Z1962⟩,⟨Z2768,(R (R Z6600 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R u12 Z581 12),Z3864,Z7375,(R u12 Z581 12)⟩,⟨Z1440,(R Z5177 u127 127),Z1440,Z1440⟩,⟨Z2179,Z5869,Z2179,Z2179⟩,⟨(R Z2891 u128 128),Z6770,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z988,Z4386,(R (R Z7684 u64 64) u128 128),Z988⟩,⟨(R u29 Z1564 29),Z5504,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2338 45),(R Z6128 u7 7),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3051 u127 127),Z6901,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3464,(R Z7098 u7 7),(R u65 Z117 65)⟩,⟨Z1184,(R Z4585 u127 127),Z1184,Z1184⟩,⟨Z1836,Z5641,Z1836,Z1836⟩,⟨Z2626,Z6464,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z3707,(R (R Z7237 u64 64) u128 128),(R u65 Z434 65)⟩,⟨Z1350,Z5098,Z1350,Z1350⟩,⟨(R (R u39 (R Z2001 u7 7) 39) u47 47),Z5754,(R (R u39 (R Z2001 u7 7) 39) u47 47),(R (R u39 (R Z2001 u7 7) 39) u47 47)⟩,⟨Z2784,(R (R (R Z6650 u64 64) u108 108) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R u80 Z708 80),Z3886,Z7534,(R u80 Z708 80)⟩,⟨(R u29 Z1474 29),Z5425,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2211 u47 47),Z5992,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z2959,Z6823,Z2959,Z2959⟩⟩,⟨⟨(R u84 Z1031 84),Z4434,(R (R (R Z7717 u64 64) u108 108) u128 128),(R u84 Z1031 84)⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z5531 u127 127),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R (R (R Z6167 u7 7) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3082,Z6929,Z3082,Z3082⟩⟩⟩,⟨⟨⟨Z194,Z3531,(R Z7123 u7 7),Z194⟩,⟨(R u8 Z1209 8),Z4616,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z1865 u108 108),Z5668,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2665,(R Z6508 u108 108),Z2665,Z2665⟩⟩,⟨⟨Z503,Z3738,(R (R (R Z7277 u64 64) u108 108) u128 128),Z503⟩,⟨Z1384,Z5121,Z1384,Z1384⟩,⟨(R u112 Z2073 112),(R Z5785 u127 127),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2835 u127 127),(R (R Z6712 u64 64) u128 128),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4167,(R Z7605 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1495 93),Z5452,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2241,Z6034,Z2241,Z2241⟩,⟨Z2988,Z6851,Z2988,Z2988⟩⟩,⟨⟨(R u93 Z1077 93),Z4479,(R (R Z7758 u64 64) u128 128),(R u93 Z1077 93)⟩,⟨Z1712,Z5553,Z1712,Z1712⟩,⟨(R u113 Z2515 113),(R (R Z6232 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6977,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38892 ok38892)
