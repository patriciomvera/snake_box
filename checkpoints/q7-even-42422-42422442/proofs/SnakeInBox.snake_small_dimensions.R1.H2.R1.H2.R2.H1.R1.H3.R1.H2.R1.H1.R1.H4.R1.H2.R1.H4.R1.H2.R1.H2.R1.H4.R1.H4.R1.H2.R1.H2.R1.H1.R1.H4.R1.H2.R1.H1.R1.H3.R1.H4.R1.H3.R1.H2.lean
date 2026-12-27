import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s25490 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539325) (lf 57349) (lf 57349)) (node (lf 15637880999) (lf 7084333445201925619756) (lf 15637880999) (lf 15637880999)) (node (lf 14295801989) (lf 1130534361642156102) (lf 14295801989) (lf 14295801989)) (node (lf 8523735087) (lf 135253889826896) (lf 8523735087) (lf 8523735087))) (node (node (lf 1188989885655097348) (lf 819749701120606252) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 131403384938639) (lf 7896161332227578953792) (lf 131403384938639) (lf 131403384938639)) (node (lf 1504246260973486094) (lf 129751499767816) (lf 1504246260973486094) (lf 1504246260973486094)) (lf 16577781943)) (node (node (lf 12013723795) (lf 1144019869408149568) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 882790748645785614) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827019) (lf 1153018271696814102) (lf 1827019) (lf 1827019)) (lf 141304224555201)) (node (node (lf 1286299) (lf 8265006119719660945432) (lf 1286299) (lf 1286299)) (node (lf 4362575917) (lf 1130531060959739942) (lf 4362575917) (lf 4362575917)) (node (lf 7315693605) (lf 8781541988576371720240) (lf 7315693605) (lf 7315693605)) (lf 3350935))) (node (node (node (lf 1597579) (lf 783715955561054232) (lf 1597579) (lf 1597579)) (node (lf 1044936280432230536) (lf 8265105209906579554348) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729259987013) (lf 15570526312) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449747505) (lf 1153052362060709992) (lf 7449747505) (lf 7449747505))) (node (node (lf 9597722763) (lf 864786790463569966) (lf 9597722763) (lf 9597722763)) (node (lf 12953460911) (lf 9372081014206750490710) (lf 12953460911) (lf 12953460911)) (node (lf 14295916691) (lf 101164465455116) (lf 14295916691) (lf 14295916691)) (lf 17248886969)) (node (node (lf 117108525703317) (lf 1144030862041055299) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737953558553) (lf 16845537300) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305045) (lf 1153051257046138902) (lf 15101305045) (lf 15101305045)) (lf 3195149)) (node (node (lf 794649) (lf 6715389547731715719196) (lf 794649) (lf 794649)) (node (lf 12684992669) (lf 1130517867491098672) (lf 12684992669) (lf 12684992669)) (node (lf 7047274567) (lf 9003083061446384140336) (lf 7047274567) (lf 7047274567)) (lf 3490127))) (node (node (node (lf 11074084997) (lf 1134990677303123992) (lf 11074084997) (lf 11074084997)) (node (lf 90673421238059478307651620) (lf 8265096203806836424750) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107132035269) (lf 1108013062084804712) (lf 128107132035269) (lf 128107132035269)) (lf 2007157)) (node (node (lf 11611119757) (lf 1008905283517022260) (lf 11611119757) (lf 11611119757)) (node (lf 1482805) (lf 16845438984) (lf 1482805) (lf 1482805)) (node (lf 990909030104334484) (lf 1153018271159943182) (lf 990909030104334484) (lf 990909030104334484)) (lf 14020088513050675347516)) (node (node (lf 47832447000599) (lf 6346382606463792283672) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953526453) (lf 10403102742) (lf 12953526453) (lf 12953526453)) (node (lf 141302345474257) (lf 135250937036836) (lf 141302345474257) (lf 141302345474257)) (lf 3227941)) (node (node (lf 10773348923200854310916) (lf 6715425576528734748700) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575599) (lf 12349300792) (lf 12953575599) (lf 12953575599)) (node (lf 15503777959) (lf 7674737355146901635140) (lf 15503777959) (lf 15503777959)) (lf 3490145))) (node (node (node (lf 4765048839) (lf 954852741669879836) (lf 4765048839) (lf 4765048839)) (node (lf 26941189349415) (lf 7379562420672666271798) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027366541) (lf 1153011673687425032) (lf 14027366541) (lf 14027366541)) (lf 139104664461493)) (node (node (lf 14026924173) (lf 1135007172595253302) (lf 14026924173) (lf 14026924173)) (node (lf 103915996881045) (lf 936833944040112140) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917328870719638) (lf 8781442893991406600212) (lf 999917328870719638) (lf 999917328870719638)) (lf 141304358887647)) (node (node (lf 1253401) (lf 9371720692151699734552) (lf 1253401) (lf 1253401)) (node (lf 1548467) (lf 11007123492) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 127554489745446) (lf 1925351) (lf 1925351)) (lf 3506479)) (node (node (lf 10847144912192639614982) (lf 8265006121918684200988) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1597507) (lf 1130533261996294212) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 8707800060372300988486) (lf 16040943787) (lf 16040943787)) (lf 3195253)))) (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 15637815461) (lf 8264952087519248678956) (lf 15637815461) (lf 15637815461)) (node (lf 6912811079) (lf 13959913552) (lf 6912811079) (lf 6912811079)) (node (lf 140203773452463) (lf 8781713142954398154832) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 110511187370119) (lf 900814494413422636) (lf 110511187370119) (lf 110511187370119)) (node (lf 8781505959783715651726) (lf 9298122889031309770816) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1712209) (lf 17180983304) (lf 1712209) (lf 1712209)) (lf 140204310323415)) (node (node (lf 46731190542357) (lf 1008916278633300040) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968418983) (lf 10403037198) (lf 135801968418983) (lf 135801968418983)) (node (lf 2056403) (lf 107762206408726) (lf 2056403) (lf 2056403)) (lf 3187075)) (node (node (lf 10478164998020038557708) (lf 8265042148516679974936) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 4094074909) (lf 1130534359494672422) (lf 4094074909) (lf 4094074909)) (node (lf 15906709733) (lf 8707800048277673082928) (lf 15906709733) (lf 15906709733)) (lf 3522881))) (node (node (node (lf 1089541) (lf 864780748853870616) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 7084360467899201519662) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 15973179502) (lf 57729259986953) (lf 57729259986953)) (lf 7047094321)) (node (node (lf 1155085) (lf 1008901980485607470) (lf 1155085) (lf 1155085)) (node (lf 1450157) (lf 738675560167014408) (lf 1450157) (lf 1450157)) (node (lf 1744981) (lf 127552744914956) (lf 1744981) (lf 1744981)) (lf 140753999036600)) (node (node (lf 99516339626117) (lf 1135024762163740739) (lf 99516339626117) (lf 99516339626117)) (node (lf 1405158271937331224) (lf 1071941933398343700) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1810645) (lf 96768029491236) (lf 1810645) (lf 1810645)) (lf 3277079)) (node (node (lf 6510092317) (lf 7895981168451274506268) (lf 6510092317) (lf 6510092317)) (node (lf 1564735) (lf 1130531061630828592) (lf 1564735) (lf 1564735)) (node (lf 7986798663) (lf 7674737348549831868472) (lf 7986798663) (lf 7986798663)) (lf 3424597))) (node (node (node (lf 13221601413) (lf 774704902311346204) (lf 13221601413) (lf 13221601413)) (node (lf 130303739125925) (lf 8264961099116549947444) (lf 130303739125925) (lf 130303739125925)) (node (lf 936859236700815496) (lf 1130537662727225452) (lf 936859236700815496) (lf 936859236700815496)) (lf 16980549875)) (node (node (lf 10537246853) (lf 1135006070465912884) (lf 10537246853) (lf 10537246853)) (node (lf 31339638464533) (lf 1130533257969762312) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653250196) (lf 7674737325460087685134) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 141304224719085)) (node (node (lf 100615582834835) (lf 7084252369413516525592) (lf 100615582834835) (lf 100615582834835)) (node (lf 1515701) (lf 1130533258909286422) (lf 1515701) (lf 1515701)) (node (lf 140752589668560) (lf 6789194543922755797030) (lf 140752589668560) (lf 140752589668560)) (lf 3162407)) (node (node (lf 15369347237) (lf 7896017197248293535772) (lf 15369347237) (lf 15369347237)) (node (lf 17114325167) (lf 1130534360702631992) (lf 17114325167) (lf 17114325167)) (node (lf 7047258185) (lf 114362363281476) (lf 7047258185) (lf 7047258185)) (lf 3260771))) (node (node (node (lf 10134610055) (lf 1008892084880695324) (lf 10134610055) (lf 10134610055)) (node (lf 25841409253391) (lf 9371810780636921724982) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906414733) (lf 96766150443016) (lf 15906414733) (lf 15906414733)) (lf 69826975260759)) (node (node (lf 14026907785) (lf 900825489529700416) (lf 14026907785) (lf 14026907785)) (node (lf 9002857885867424759972) (lf 1130533258238197772) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 108861583835156) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9445881521099734106302)) (node (node (lf 31337759301641) (lf 8264925054926368129048) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564851) (lf 1071946881670430756) (lf 1564851) (lf 1564851)) (node (lf 1990891) (lf 17181229094) (lf 1990891) (lf 1990891)) (lf 3375413)) (node (node (lf 12282290311) (lf 8265042150715703230492) (lf 12282290311) (lf 12282290311)) (node (lf 680003) (lf 1130538759554515012) (lf 680003) (lf 680003)) (node (lf 8389500973) (lf 127556637229126) (lf 8389500973) (lf 8389500973)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 117660831105059) (lf 1204357) (lf 1204357)) (node (lf 12416589961) (lf 7379562415175108132908) (lf 12416589961) (lf 12416589961)) (node (lf 127008023044231) (lf 1062963871671484496) (lf 127008023044231) (lf 127008023044231)) (node (lf 139654017663150) (lf 134156257230956) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 10268778629) (lf 1008900880973979692) (lf 10268778629) (lf 10268778629)) (node (lf 35737416622125) (lf 9372081002112122585152) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223433) (lf 1153055654153191432) (lf 6510223433) (lf 6510223433)) (lf 16577896681)) (node (node (lf 86321931657363) (lf 1135017070347386952) (lf 86321931657363) (lf 86321931657363)) (node (lf 7010591510958326464662) (lf 1071941932995690510) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956932425629850) (lf 1153030366324899862) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3482023)) (node (node (lf 990895282651873420) (lf 9371900836136794882072) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8389107741) (lf 140754334040102) (lf 8389107741) (lf 8389107741)) (node (lf 16443613413) (lf 130853695766576) (lf 16443613413) (lf 16443613413)) (lf 3293509))) (node (node (node (lf 4630585349) (lf 900803493190197272) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 9371765740242601426990) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 16846340214) (lf 57729796874249) (lf 57729796874249)) (lf 1657385142991847472)) (node (node (lf 1206988891270258692) (lf 1144009971319988270) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 3691421747) (lf 1130500272620437512) (lf 3691421747) (lf 3691421747)) (node (lf 12544200348022960848916) (lf 1153051256375050252) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1007731)) (node (node (lf 7822122132367603810436) (lf 1135030262339436640) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717107974297) (lf 792718756635082774) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810589) (lf 107763145932836) (lf 1810589) (lf 1810589)) (lf 3408159)) (node (node (lf 303139) (lf 6641611578635998052380) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 1130534360165761072) (lf 8523358271) (lf 8523358271)) (node (lf 16577798375) (lf 127555697705016) (lf 16577798375) (lf 16577798375)) (lf 3490135))) (node (node (node (lf 1105927) (lf 810737553593761820) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 8265006135112823734324) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249731208) (lf 140754334629998) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 139104664576181)) (node (node (lf 122891) (lf 864791188510081078) (lf 122891) (lf 122891)) (node (lf 93091568025198314593337364) (lf 698136016963354636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1540295949585891398) (lf 8781587005880947834894) (lf 1540295949585891398) (lf 1540295949585891398)) (lf 9445872513899808129212)) (node (node (lf 118209782161559) (lf 8264843990133075312664) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953526425) (lf 1130538756467507222) (lf 12953526425) (lf 12953526425)) (node (lf 942183) (lf 101166210285606) (lf 942183) (lf 942183)) (lf 3309863)) (node (node (lf 99517413499013) (lf 7084369465202851627036) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197728441) (lf 936856485035114564) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241481) (lf 134153572876356) (lf 15638241481) (lf 15638241481)) (lf 3309929))) (node (node (node (lf 13355901063) (lf 1134996726765027356) (lf 13355901063) (lf 13355901063)) (node (lf 91277957880799342247591950) (lf 9298122883533751631926) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1062970472298791052) (lf 1153022668803866632) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 13798700558169410289718)) (node (node (lf 114358739894408) (lf 963875879145463872) (lf 114358739894408) (lf 114358739894408)) (node (lf 9002857885867424645268) (lf 1107970729880502284) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1007691) (lf 7305649325995941199894) (lf 1007691) (lf 1007691)) (lf 17249067261)) (node (node (lf 3825410057) (lf 8264952076524132401176) (lf 3825410057) (lf 3825410057)) (node (lf 1466539) (lf 882796796832153638) (lf 1466539) (lf 1466539)) (node (lf 1990819) (lf 8707691961886615994416) (lf 1990819) (lf 1990819)) (lf 3178809)) (node (node (lf 8486322024707295297670) (lf 9298113862040845713436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728707) (lf 13288824902) (lf 1728707) (lf 1728707)) (node (lf 15906676909) (lf 135253218738246) (lf 15906676909) (lf 15906676909)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 702645109250031640) (lf 1335431) (lf 1335431)) (node (lf 828759099600830600) (lf 9298023798844391161900) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8486466154191170060422) (lf 1098992668690514000) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976913) (lf 17181818990) (lf 7449976913) (lf 7449976913))) (node (node (lf 1646729) (lf 1144008871808360492) (lf 1646729) (lf 1646729)) (node (lf 1369129474381430828) (lf 9371954905720602493000) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101206729) (lf 1153011673955860492) (lf 15101206729) (lf 15101206729)) (lf 16577798329)) (node (node (lf 117108525670547) (lf 1008922871206674499) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 1130511268542185492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321693) (lf 130851950936086) (lf 6510321693) (lf 6510321693)) (lf 3178761)) (node (node (lf 237593) (lf 9371954879332323426328) (lf 237593) (lf 237593)) (node (lf 16980123837) (lf 1130511270421233712) (lf 16980123837) (lf 16980123837)) (node (lf 16443547813) (lf 8707908134668730171440) (lf 16443547813) (lf 16443547813)) (lf 3408201))) (node (node (node (lf 4630683653) (lf 1008895936929988632) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 8265006131814288850990) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 1062977065811017832) (lf 128106595147973) (lf 128106595147973)) (lf 16577896691)) (node (node (lf 10537246859) (lf 878307492533633076) (lf 10537246859) (lf 10537246859)) (node (lf 16308936883) (lf 891797947497889800) (lf 16308936883) (lf 16308936883)) (node (lf 117112149942421) (lf 91268994875406) (lf 117112149942421) (lf 117112149942421)) (lf 2056435)) (node (node (lf 7822230220957885309060) (lf 1144037459110920259) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526455) (lf 1130511268676403222) (lf 12953526455) (lf 12953526455)) (node (lf 17114587351) (lf 127554355527716) (lf 17114587351) (lf 17114587351)) (lf 3522847)) (node (node (lf 1400995) (lf 7822203199355556839452) (lf 1400995) (lf 1400995)) (node (lf 516143) (lf 140749300785200) (lf 516143) (lf 516143)) (node (lf 16040911047) (lf 17181376568) (lf 16040911047) (lf 16040911047)) (lf 3490139))) (node (node (node (lf 4764803079) (lf 864776894858919964) (lf 4764803079) (lf 4764803079)) (node (lf 8707709976289488486540) (lf 8265096207105371308084) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027415749) (lf 6124994647185017716744) (lf 14027415749) (lf 14027415749)) (lf 16443547861)) (node (node (lf 11745222791) (lf 963877534855512118) (lf 11745222791) (lf 11745222791)) (node (lf 134702322573477) (lf 747682759690207244) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804653068487) (lf 17181032462) (lf 135804653068487) (lf 135804653068487)) (lf 1720444884832141374)) (node (node (lf 963870386017198226) (lf 7084324427007554584600) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 516139) (lf 828752499644497956) (lf 516139) (lf 516139)) (node (lf 1925349) (lf 108862791794726) (lf 1925349) (lf 1925349)) (lf 3457325)) (node (node (lf 56628540203047) (lf 9371765730346996776988) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620231151800) (lf 16845930564) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 109412288176133265261412394) (lf 1153052359644790852) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3375473))) (node (node (node (lf 1188963496369373188) (lf 783720904101576748) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131403519221927) (lf 7896107289032050409536) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436399631) (lf 108860778528776) (lf 5436399631) (lf 5436399631)) (lf 17114783975)) (node (node (lf 114361021595784) (lf 1008913531800387648) (lf 114361021595784) (lf 114361021595784)) (node (lf 65424767508519) (lf 738675560569667598) (lf 65424767508519) (lf 65424767508519)) (node (lf 1810635) (lf 91269531746326) (lf 1810635) (lf 1810635)) (lf 17249067201)) (node (node (lf 101165338640532) (lf 9371765728147973521432) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056363) (lf 936839992360697894) (lf 2056363) (lf 2056363)) (node (lf 7852597349) (lf 107763951239216) (lf 7852597349) (lf 7852597349)) (lf 3359035)) (node (node (lf 15637733541) (lf 9371909845535072895004) (lf 15637733541) (lf 15637733541)) (node (lf 14295834821) (lf 1130531063107223622) (lf 14295834821) (lf 14295834821)) (node (lf 909419) (lf 127557308317776) (lf 909419) (lf 909419)) (lf 3416479))))) (node (node (node (node (node (lf 90117) (lf 3359103) (lf 90117) (lf 90117)) (node (lf 15637733513) (lf 8264925065921484406828) (lf 15637733513) (lf 15637733513)) (node (lf 8412670170696942895236) (lf 1107994370387132486) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 909359) (lf 17181573200) (lf 909359) (lf 909359))) (node (node (lf 10268778631) (lf 864785697394393132) (lf 10268778631) (lf 10268778631)) (node (lf 7010555477762724118670) (lf 8265096213702441074752) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1504262754050588686) (lf 130851011411976) (lf 1504262754050588686) (lf 1504262754050588686)) (lf 16577650871)) (node (node (lf 7748434236364146507923) (lf 1144019866924638272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 1130511268139532302) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2056415) (lf 101165136543766) (lf 2056415) (lf 2056415)) (lf 17248821441)) (node (node (lf 1269907) (lf 9298023787849274884120) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 1062940781927301158) (lf 4362575901) (lf 4362575901)) (node (lf 7852564549) (lf 1153030368069730352) (lf 7852564549) (lf 7852564549)) (lf 3375425))) (node (node (node (lf 1335443) (lf 810737553325326360) (lf 1335443) (lf 1335443)) (node (lf 1044936280432214152) (lf 9298122878036193493036) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 40136939708425) (lf 16846225512) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726417) (lf 1153052362329145452) (lf 7315726417) (lf 7315726417))) (node (node (lf 11476787339) (lf 900815593925050414) (lf 11476787339) (lf 11476787339)) (node (lf 1450159) (lf 9372081019704308629600) (lf 1450159) (lf 1450159)) (node (lf 16309215443) (lf 108861046964236) (lf 16309215443) (lf 16309215443)) (lf 1153056760913526968)) (node (node (lf 99516071190661) (lf 1008923970718318659) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542169) (lf 1044920335634071572) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843421) (lf 91270471270436) (lf 1843421) (lf 1843421)) (lf 3244301)) (node (node (lf 794689) (lf 7084324429206577840156) (lf 794689) (lf 794689)) (node (lf 16980091053) (lf 11812429872) (lf 16980091053) (lf 16980091053)) (node (lf 7047274535) (lf 1153052358302613552) (lf 7047274535) (lf 7047274535)) (lf 3539279))) (node (node (node (lf 13221568645) (lf 1144003925751349272) (lf 13221568645) (lf 13221568645)) (node (lf 90673421184014633310388236) (lf 8265105211006091182126) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912455598217) (lf 1130538761970434152) (lf 114912455598217) (lf 114912455598217)) (lf 68727329169461)) (node (node (lf 1286285) (lf 1008905279020490804) (lf 1286285) (lf 1286285)) (node (lf 31339638579237) (lf 1044920334828765192) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653364884) (lf 8781478919489890746382) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 14020088513050675216444)) (node (node (lf 3691175955) (lf 6420169582758764707864) (lf 3691175955) (lf 3691175955)) (node (lf 106115288703129) (lf 16845553686) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709958095056) (lf 17181212708) (lf 123709958095056) (lf 123709958095056)) (lf 3260709)) (node (node (lf 10773348927598900822020) (lf 7084360458003596869660) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114341567) (lf 16845832248) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266164902) (lf 108864805060676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3514795))) (node (node (node (lf 10134560903) (lf 954848888547205148) (lf 10134560903) (lf 10134560903)) (node (lf 26941189316623) (lf 7896071254737473241142) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906611409) (lf 7305658325498614562824) (lf 15906611409) (lf 15906611409)) (lf 134705544077493)) (node (node (lf 14026924169) (lf 1135007169977540662) (lf 14026924169) (lf 14026924169)) (node (lf 134702859460757) (lf 10403020812) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553951382) (lf 101165002326036) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304358887615)) (node (node (lf 31337759301653) (lf 7084333434206809341976) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548459) (lf 16845668388) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 129753513033766) (lf 1990887) (lf 1990887)) (lf 3522863)) (node (node (lf 12282355879) (lf 9298023790048298139676) (lf 12282355879) (lf 12282355879)) (node (lf 565315) (lf 1071964473856475204) (lf 565315) (lf 565315)) (node (lf 9224444023324234301610) (lf 8781587036667273412678) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277173)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416491657) (lf 9297969755648862617644) (lf 12416491657) (lf 12416491657)) (node (lf 4899528711) (lf 16846028880) (lf 4899528711) (lf 4899528711)) (node (lf 139654017663206) (lf 129757942218856) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10268778629) (lf 954857689941966892) (lf 10268778629) (lf 10268778629)) (node (lf 8781505959783715618958) (lf 9371909865326282195008) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223433) (lf 8781695088973470040072) (lf 6510223433) (lf 6510223433)) (lf 140204310192311)) (node (node (lf 46732801155093) (lf 1008916280780783688) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642742935) (lf 16845488142) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728667) (lf 7674737329858134196246) (lf 1728667) (lf 1728667)) (lf 3350935)) (node (node (lf 846763051944411276) (lf 9298059816646293913624) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8389107765) (lf 1107976778201088038) (lf 8389107765) (lf 8389107765)) (node (lf 16443580645) (lf 8781587024572645507120) (lf 16443580645) (lf 16443580645)) (lf 3547567))) (node (node (node (lf 872488965) (lf 864774695835664408) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 8264952088618760306734) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874309) (lf 16846274670) (lf 57729796874309) (lf 57729796874309)) (lf 1657385143260479568)) (node (node (lf 9887652997285959254020) (lf 1008913530592428078) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12953460909) (lf 1130493675550572552) (lf 12953460909) (lf 12953460909)) (node (lf 64327135158341) (lf 130851279847436) (lf 64327135158341) (lf 64327135158341)) (lf 140753864818872)) (node (node (lf 117108525670533) (lf 1135024766928781398) (lf 117108525670533) (lf 117108525670533)) (node (lf 1405158271937314840) (lf 1098963531162615828) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 16980353237) (lf 8781442902787499622436) (lf 16980353237) (lf 16980353237)) (lf 3391773)) (node (node (lf 6510092313) (lf 8264916049926136627228) (lf 6510092313) (lf 6510092313)) (node (lf 4362592311) (lf 1062946279485440048) (lf 4362592311) (lf 4362592311)) (node (lf 7986798631) (lf 108863999754296) (lf 7986798631) (lf 7986798631)) (lf 3408215))) (node (node (node (lf 11074183301) (lf 878296495806578716) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 9371765743541136310324) (lf 97318390243469) (lf 97318390243469)) (node (lf 8560226109437932765320) (lf 140754334613612) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16443662549)) (node (node (lf 11610988677) (lf 1144013272338382900) (lf 11610988677) (lf 11610988677)) (node (lf 64325255864357) (lf 1130534357481406472) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 108861181181966) (lf 1761367) (lf 1761367)) (lf 9445872513900345131228)) (node (node (lf 118207768879251) (lf 7379400274593406222360) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622745) (lf 1071941933532561430) (lf 12416622745) (lf 12416622745)) (node (lf 140752589652176) (lf 96768163708966) (lf 140752589652176) (lf 140752589652176)) (lf 3211559)) (node (node (lf 12148056197) (lf 8264952078723155656732) (lf 12148056197) (lf 12148056197)) (node (lf 1581121) (lf 1130538758749208632) (lf 1581121) (lf 1581121)) (node (lf 1621353597059760200) (lf 127556503011396) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3342691))) (node (node (node (lf 11208351879) (lf 1008895937198424092) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 8265042165009354391606) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472298791108) (lf 1153018270757289992) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 69826975031351)) (node (node (lf 14027202701) (lf 900825483422752832) (lf 14027202701) (lf 14027202701)) (node (lf 9002857885867424759956) (lf 1071941932861472780) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761939) (lf 129752305074196) (lf 761939) (lf 761939)) (lf 9445881521099733975230)) (node (node (lf 1677893641) (lf 9371729699350954491928) (lf 1677893641) (lf 1677893641)) (node (lf 1564843) (lf 140748495478820) (lf 1564843) (lf 1564843)) (node (lf 1925315) (lf 9003074048749571244070) (lf 1925315) (lf 1925315)) (lf 3424565)) (node (node (lf 15503646887) (lf 9298059818845317169180) (lf 15503646887) (lf 15503646887)) (node (lf 1614019) (lf 140754334285892) (lf 1614019) (lf 1614019)) (node (lf 16980484331) (lf 129755660517446) (lf 16980484331) (lf 16980484331)) (lf 3277175)))) (node (node (node (node (lf 1335429) (lf 138549404860483) (lf 1335429) (lf 1335429)) (node (lf 15637881009) (lf 7822284272944942678060) (lf 15637881009) (lf 15637881009)) (node (lf 1035945575462789314) (lf 1130533262801600592) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139654017630382) (lf 135255768875116) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 110511187370117) (lf 1008913530458210348) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288719405) (lf 8265096218100487585864) (lf 3288719405) (lf 3288719405)) (node (lf 15101206729) (lf 78074720927756) (lf 15101206729) (lf 15101206729)) (lf 16577896633)) (node (node (lf 99516071190675) (lf 1144024269602144328) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651925158) (lf 1130534357884059662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 114359276273686) (lf 1810525) (lf 1810525)) (lf 3514795)) (node (node (lf 8117414155484147122316) (lf 8265105198911463276568) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 828759096714264624) (lf 12953559221) (lf 12953559221)) (node (lf 15906676933) (lf 134152230699056) (lf 15906676933) (lf 15906676933)) (lf 3162439))) (node (node (node (lf 1409392645) (lf 954852741401444376) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 7379562416274619760686) (lf 1417261) (lf 1417261)) (node (lf 12101424440460528091144) (lf 2097307) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 1657384043480219696)) (node (node (lf 10537246859) (lf 819754099167117364) (lf 10537246859) (lf 10537246859)) (node (lf 7717969971) (lf 1130504670667014152) (lf 7717969971) (lf 7717969971)) (node (lf 12544308438262509879316) (lf 1153055654421626892) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1007723)) (node (node (lf 7822230220957885309074) (lf 1135030259721961539) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416639157) (lf 792716006044074006) (lf 12416639157) (lf 12416639157)) (node (lf 16980353181) (lf 1153029267752779812) (lf 16980353181) (lf 16980353181)) (lf 3440927)) (node (node (lf 319523) (lf 6715398554930970476572) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 1130537658700693552) (lf 4228309039) (lf 4228309039)) (node (lf 15638257863) (lf 129754720993336) (lf 15638257863) (lf 15638257863)) (lf 3359067))) (node (node (node (lf 1006706695) (lf 819744752848519196) (lf 1006706695) (lf 1006706695)) (node (lf 6936768500368374268044) (lf 9298023803242437673012) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 876619) (lf 1152998479547695112) (lf 876619) (lf 876619)) (lf 16980549861)) (node (node (lf 122887) (lf 900827140072210486) (lf 122887) (lf 122887)) (node (lf 93091568025196665124454420) (lf 698139315498287116) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1540278906820018198) (lf 1153035863346249742) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 9335178535360133824700)) (node (node (lf 118209782145171) (lf 9297861658262689251352) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515673) (lf 140754333909014) (lf 1515673) (lf 1515673)) (node (lf 843843) (lf 107763280150566) (lf 843843) (lf 843843)) (lf 3326247)) (node (node (lf 125906229502117) (lf 7379517370382741323804) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695665) (lf 1130517868833275972) (lf 141300197695665) (lf 141300197695665)) (node (lf 1908965) (lf 135253084520516) (lf 1908965) (lf 1908965)) (lf 3391851))) (node (node (node (lf 13356032135) (lf 1134992876326379548) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 9298167919530025418806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970471896088716) (lf 107761266884616) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 17114783987)) (node (node (lf 936845489046913160) (lf 963877535526600768) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1499191) (lf 140747891376140) (lf 1499191) (lf 1499191)) (node (lf 1558312547454173258) (lf 90170020102166) (lf 1558312547454173258) (lf 1558312547454173258)) (lf 141304359002337)) (node (node (lf 84122774184073) (lf 9371756720948718764056) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466523) (lf 1130511269750145062) (lf 1466523) (lf 1466523)) (node (lf 8929278100447367282850) (lf 9002839867066505691184) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211577)) (node (node (lf 11879637157) (lf 9371900838335818137628) (lf 11879637157) (lf 11879637157)) (node (lf 1613893) (lf 13288562758) (lf 1613893) (lf 1613893)) (node (lf 16980484269) (lf 17181491270) (lf 16980484269) (lf 16980484269)) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 878287699444989976) (lf 1597575) (lf 1597575)) (node (lf 1044936280432230564) (lf 9371810775139363586092) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1035945575395639430) (lf 1130537660848177232) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976881) (lf 17181868148) (lf 7449976881) (lf 7449976881))) (node (node (lf 13490135177) (lf 810743601377476654) (lf 13490135177) (lf 13490135177)) (node (lf 11879702701) (lf 9372081006510169096264) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 91268860657676) (lf 5839167571) (lf 5839167571)) (lf 17248985321)) (node (node (lf 117110136283283) (lf 1008922877850550356) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515577) (lf 891797948303196180) (lf 1515577) (lf 1515577)) (node (lf 8389369941) (lf 135249997512726) (lf 8389369941) (lf 8389369941)) (lf 3211529)) (node (node (lf 532509) (lf 9372080980121890029592) (lf 532509) (lf 532509)) (node (lf 12685058221) (lf 891809493645049904) (lf 12685058221) (lf 12685058221)) (node (lf 15369543845) (lf 8781695110963702595632) (lf 15369543845) (lf 15369543845)) (lf 3359055))) (node (node (node (lf 4630814725) (lf 1008889885857701912) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416805) (lf 9298023799943902789678) (lf 59926672416805) (lf 59926672416805)) (node (lf 110514274869385) (lf 1130533264412213352) (lf 110514274869385) (lf 110514274869385)) (lf 16443662547)) (node (node (lf 10537246853) (lf 900818892459933748) (lf 10537246853) (lf 10537246853)) (node (lf 12282388627) (lf 1130517864806744072) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 1153012773601722382) (lf 121510330671253) (lf 121510330671253)) (lf 2056427)) (node (node (lf 1237015) (lf 1144037463741677664) (lf 1237015) (lf 1237015)) (node (lf 12416639129) (lf 891797948437413910) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 129753378816036) (lf 1843297) (lf 1843297)) (lf 3178785)) (node (node (lf 1466531) (lf 8264925057125391384604) (lf 1466531) (lf 1466531)) (node (lf 8523341871) (lf 882806692436803640) (lf 8523341871) (lf 8523341871)) (node (lf 16040911015) (lf 9003074058645175894072) (lf 16040911015) (lf 16040911015)) (lf 3318163))) (node (node (node (lf 2617368583) (lf 900809546141335580) (lf 2617368583) (lf 2617368583)) (node (lf 8707709974640019669132) (lf 9298122882434240004148) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906463941) (lf 7305586267904576503816) (lf 15906463941) (lf 15906463941)) (lf 16443547829)) (node (node (lf 95667109314694) (lf 1008906383028650038) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322573461) (lf 792718755963994124) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804653068439) (lf 8781713106670514438158) (lf 135804653068439) (lf 135804653068439)) (lf 1720444884832075838)) (node (node (lf 7896026202252887867526) (lf 7379472332187444281368) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 417835) (lf 882795697320525860) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 8781541983078813581350) (lf 1990885) (lf 1990885)) (lf 3359023)) (node (node (lf 10846928735012479320070) (lf 7379562406379015110684) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1153027620231151792) (lf 1044942876092203076) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040960235) (lf 1153055658179723332) (lf 16040960235) (lf 16040960235)) (lf 3408241))) (node (node (node (lf 1188989884648439812) (lf 878297596391964716) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 96218744414351) (lf 8265042170506912530496) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449747471) (lf 8781541966586139164680) (lf 7449747471) (lf 7449747471)) (lf 17114783959)) (node (node (lf 1204243) (lf 1135012670153392192) (lf 1204243) (lf 1204243)) (node (lf 65424767508503) (lf 747682759824424974) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056413) (lf 6789194535126662774806) (lf 2056413) (lf 2056413)) (lf 141304358772929)) (node (node (lf 828746454143238280) (lf 7379562404179991855128) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224227824150015983770) (lf 11141341222) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7047258181) (lf 1153029268558086192) (lf 7047258181) (lf 7047258181)) (lf 3391803)) (node (node (lf 11879637129) (lf 9298167905236374257692) (lf 11879637129) (lf 11879637129)) (node (lf 15369576645) (lf 1062958374113345606) (lf 15369576645) (lf 15369576645)) (node (lf 7449960495) (lf 129756331606096) (lf 7449960495) (lf 7449960495)) (lf 3441021))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (node (lf 12416589989) (lf 7084360466799689891884) (lf 12416589989) (lf 12416589989)) (node (lf 1630279) (lf 1130538759688732742) (lf 1630279) (lf 1630279)) (node (lf 8523735087) (lf 8707908152260916215888) (lf 8523735087) (lf 8523735087))) (node (node (lf 1122439) (lf 864785690951942188) (lf 1122439) (lf 1122439)) (node (lf 8781505959783715651750) (lf 9298113881832055013440) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1504262754050555918) (lf 134149546344456) (lf 1504262754050555918) (lf 1504262754050555918)) (lf 140204310421719)) (node (node (lf 1220629) (lf 954873085252239432) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 891797947900542990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826971) (lf 8781478923887937257494) (lf 1826971) (lf 1826971)) (lf 1157564759124213952)) (node (node (lf 1269899) (lf 9371810764144247308312) (lf 1269899) (lf 1269899)) (node (lf 8389140541) (lf 1130533259983028262) (lf 8389140541) (lf 8389140541)) (node (lf 7852564517) (lf 114361021104176) (lf 7852564517) (lf 7852564517)) (lf 3408193))) (node (node (node (lf 1597587) (lf 819744752580083736) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 9298167914032467279916) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 15838961772) (lf 57729796874311) (lf 57729796874311)) (lf 7315726385)) (node (node (lf 13624270987) (lf 900827139535339566) (lf 13624270987) (lf 13624270987)) (node (lf 12953460911) (lf 698134917183275016) (lf 12953460911) (lf 12953460911)) (node (lf 14430134419) (lf 1153030365653811212) (lf 14430134419) (lf 14430134419)) (lf 140753999134904)) (node (node (lf 117108257235077) (lf 1008923977362178134) (lf 117108257235077) (lf 117108257235077)) (node (lf 1405158271937331252) (lf 1130531059751780372) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 16980386013) (lf 1153012775078117412) (lf 16980386013) (lf 16980386013)) (lf 3293453)) (node (node (lf 4362313753) (lf 7379472334386467536924) (lf 4362313753) (lf 4362313753)) (node (lf 16980091037) (lf 16845766704) (lf 16980091037) (lf 16980091037)) (node (lf 7449927751) (lf 107764488110136) (lf 7449927751) (lf 7449927751)) (lf 3375445))) (node (node (node (lf 10000375941) (lf 1143997876692082712) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651596) (lf 9298167915131978907694) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595131529) (lf 1130534364192292972) (lf 128106595131529) (lf 128106595131529)) (lf 13724936101522781798452)) (node (node (lf 1417357) (lf 1008913530995081268) (lf 1417357) (lf 1417357)) (node (lf 64325255864371) (lf 1130531058946473992) (lf 64325255864371) (lf 64325255864371)) (node (lf 1098995421161226388) (lf 107761669537806) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 14020088513050138345532)) (node (node (lf 5838921751) (lf 6641530511643681980440) (lf 5838921751) (lf 5838921751)) (node (lf 12953526453) (lf 1044920335768289302) (lf 12953526453) (lf 12953526453)) (node (lf 140752589668572) (lf 9003074047650059616292) (lf 140752589668572) (lf 140752589668572)) (lf 3309861)) (node (node (lf 12148121765) (lf 7379508363183486566428) (lf 12148121765) (lf 12148121765)) (node (lf 12819292335) (lf 1062950675384467512) (lf 12819292335) (lf 12819292335)) (node (lf 1908841) (lf 8781541999571487998020) (lf 1908841) (lf 1908841)) (lf 3162467))) (node (node (node (lf 11208302727) (lf 963859940924637212) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060967) (lf 8265006136212335362102) (lf 61026184060967) (lf 61026184060967)) (node (lf 15906513037) (lf 8781397851398063046664) (lf 15906513037) (lf 15906513037)) (lf 9298262528114529304756)) (node (node (lf 14027202703) (lf 1144014371850010678) (lf 14027202703) (lf 14027202703)) (node (lf 134702322458773) (lf 1044920335097200652) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 8707691946493453205524) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140204310388959)) (node (node (lf 1677910025) (lf 7379481339386699038744) (lf 1677910025) (lf 1677910025)) (node (lf 1548443) (lf 1044925283906158628) (lf 1548443) (lf 1548443)) (node (lf 1892547) (lf 134151559610406) (lf 1892547) (lf 1892547)) (lf 3211569)) (node (node (lf 11745419399) (lf 9371810766343270563868) (lf 11745419399) (lf 11745419399)) (node (lf 581699) (lf 1130534361507938372) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 9076734941847163109446) (lf 1941613) (lf 1941613)) (lf 3342709)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 15637880997) (lf 7084369473998944649260) (lf 15637880997) (lf 15637880997)) (node (lf 98531217821732469624815622) (lf 1044949473161969744) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1144045712696983726) (lf 130857453863016) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1122437) (lf 963864889196724268) (lf 1122437) (lf 1122437)) (node (lf 8781505959233624260750) (lf 9298167925027583557696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 663625) (lf 1153051256106614792) (lf 663625) (lf 663625)) (lf 9372058511608756486326)) (node (node (lf 46732801187861) (lf 1135017068199903304) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 1044920335231418382) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056395) (lf 108861718052886) (lf 2056395) (lf 2056395)) (lf 3416479)) (node (node (lf 990878240020267148) (lf 9371846792941266337816) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094009373) (lf 1130538757541249062) (lf 4094009373) (lf 4094009373)) (node (lf 15638241477) (lf 127555160834096) (lf 15638241477) (lf 15638241477)) (lf 3195205))) (node (node (node (lf 1409359877) (lf 878307490654584856) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 7084369475098456277038) (lf 15772000427) (lf 15772000427)) (node (lf 44535120437257) (lf 16846323828) (lf 44535120437257) (lf 44535120437257)) (lf 1657385143260479536)) (node (node (lf 1206988890263601156) (lf 1135002774548742190) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1581233) (lf 747682759421771784) (lf 1581233) (lf 1581233)) (node (lf 64327135043605) (lf 135249326424076) (lf 64327135043605) (lf 64327135043605)) (lf 1024123)) (node (node (lf 117110136348821) (lf 1144031961552699459) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719541) (lf 747682760361295894) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832803997) (lf 101166076067876) (lf 14832803997) (lf 14832803997)) (lf 3490077)) (node (node (lf 1297089473536032792) (lf 9297933718055750565916) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 4362592303) (lf 1130533260654116912) (lf 4362592303) (lf 4362592303)) (node (lf 6912794663) (lf 1153030368606601272) (lf 6912794663) (lf 6912794663)) (lf 3424599))) (node (node (node (lf 13221666949) (lf 783715955829489692) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 7379562419573154644020) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044945627757707400) (lf 1108016360619688046) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16443662517)) (node (node (lf 11611119757) (lf 1144013269854871604) (lf 11611119757) (lf 11611119757)) (node (lf 64325255864341) (lf 1130537656016338952) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003847) (lf 8781541969884674048014) (lf 65426781003847) (lf 65426781003847)) (lf 9445872513900345131196)) (node (node (lf 100615582834823) (lf 7822122132363240767512) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526425) (lf 1130534358420930582) (lf 12953526425) (lf 12953526425)) (node (lf 843877) (lf 9076590809066900946982) (lf 843877) (lf 843877)) (lf 3227943)) (node (node (lf 15369412773) (lf 9297969746852769595420) (lf 15369412773) (lf 15369412773)) (node (lf 4362543153) (lf 891820488761327684) (lf 4362543153) (lf 4362543153)) (node (lf 15638257865) (lf 129755526299716) (lf 15638257865) (lf 15638257865)) (lf 3178857))) (node (node (node (lf 13355835527) (lf 1008892084880957468) (lf 13355835527) (lf 13355835527)) (node (lf 91276186993368266130636814) (lf 9371846809433940754486) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 990906280788394124) (lf 101164197019656) (lf 990906280788394124) (lf 990906280788394124)) (lf 13798732086116386390102)) (node (node (lf 14027202697) (lf 900827140743299136) (lf 14027202697) (lf 14027202697)) (node (lf 9002839869819446395028) (lf 1098963530625744908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761931) (lf 17181081620) (lf 761931) (lf 761931)) (lf 9445881521099197104318)) (node (node (lf 3825410069) (lf 7084360455804573614104) (lf 3825410069) (lf 3825410069)) (node (lf 1564827) (lf 140754334023716) (lf 1564827) (lf 1564827)) (node (lf 1925283) (lf 1153051258119880742) (lf 1925283) (lf 1925283)) (lf 3359031)) (node (node (lf 15503515783) (lf 9371846795140289593372) (lf 15503515783) (lf 15503515783)) (node (lf 1630403) (lf 936857584546742342) (lf 1630403) (lf 1630403)) (node (lf 15906726061) (lf 130855172161606) (lf 15906726061) (lf 15906726061)) (lf 3342711)))) (node (node (node (node (lf 1597573) (lf 139651063988259) (lf 1597573) (lf 1597573)) (node (lf 15637815433) (lf 7896071249239915102252) (lf 15637815433) (lf 15637815433)) (node (lf 963880284776317062) (lf 1071971070926241872) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1144045712696983726) (lf 17181802604) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1253513) (lf 1135001675037114412) (lf 1253513) (lf 1253513)) (node (lf 4362477615) (lf 9371900862525073948744) (lf 4362477615) (lf 4362477615)) (node (lf 1712329) (lf 1152999579327774732) (lf 1712329) (lf 1712329)) (lf 17249001705)) (node (node (lf 117108257235091) (lf 963886874261880899) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925142) (lf 140754333843470) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 8781587010278994346006) (lf 6510321749) (lf 6510321749)) (lf 3547567)) (node (node (lf 188431) (lf 9298122867041077215256) (lf 188431) (lf 188431)) (node (lf 12953559213) (lf 1130504673351368752) (lf 12953559213) (lf 12953559213)) (node (lf 15906676901) (lf 135251742343216) (lf 15906676901) (lf 15906676901)) (lf 3293511))) (node (node (node (lf 2483134469) (lf 954846689523949592) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 7822284274044454305838) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754491495030974873608) (lf 2097275) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 7986913395)) (node (node (lf 11610988683) (lf 864790095440904244) (lf 11610988683) (lf 11610988683)) (node (lf 12282405043) (lf 882790748243132424) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726246480931749908) (lf 90169483231246) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2072827)) (node (node (lf 7822230218758660702340) (lf 1135030264486920288) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526455) (lf 1130500273559961622) (lf 12953526455) (lf 12953526455)) (node (lf 15101321431) (lf 108862657576996) (lf 15101321431) (lf 15101321431)) (lf 3473695)) (node (node (lf 1351843) (lf 7084333436405832597532) (lf 1351843) (lf 1351843)) (node (lf 516151) (lf 1107982275759226928) (lf 516151) (lf 516151)) (node (lf 15638257831) (lf 130854232637496) (lf 15638257831) (lf 15638257831)) (lf 3391835))) (node (node (node (lf 1543577607) (lf 819740898585133084) (lf 1543577607) (lf 1543577607)) (node (lf 8707709976289488486564) (lf 8265042163909842763828) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1925323) (lf 1152999579059339272) (lf 1925323) (lf 1925323)) (lf 16980549845)) (node (node (lf 385039) (lf 954863182198366262) (lf 385039) (lf 385039)) (node (lf 93091568025198314593222676) (lf 698140415009931276) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1540295949585891350) (lf 127552879132686) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 2089087)) (node (node (lf 819738705199775878) (lf 9371648634557661675544) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 499755) (lf 747687708499165220) (lf 499755) (lf 499755)) (node (lf 106994141370981130044981282) (lf 1153029267886997542) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375405)) (node (node (lf 8412526040113556504708) (lf 8264961085922410414108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 13154607172) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1908937) (lf 17181474884) (lf 1908937) (lf 1908937)) (lf 3457387))) (node (node (node (lf 7305658333200028598407) (lf 1144003926019784732) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122137102) (lf 9371954895824997842998) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062970472298741900) (lf 8781532959386884407304) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 16577880279)) (node (node (lf 114361021612172) (lf 1008911880586788928) (lf 114361021612172) (lf 114361021612172)) (node (lf 31339772796967) (lf 698139315632504846) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827037) (lf 6494001593950499291158) (lf 1827037) (lf 1827037)) (lf 141304359002305)) (node (node (lf 101715094462613) (lf 7084369463003828371480) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056371) (lf 891803996086911014) (lf 2056371) (lf 2056371)) (node (lf 1876069) (lf 9076626843361478115376) (lf 1876069) (lf 1876069)) (lf 3277113)) (node (node (lf 12416508069) (lf 8265105201110486532124) (lf 12416508069) (lf 12416508069)) (node (lf 11953940559313576148996) (lf 16845946950) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1135037413930598572) (lf 8781695123058330501190) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 774708756306296856) (lf 1204363) (lf 1204363)) (node (lf 1044931881714614408) (lf 8265042159511796252716) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1646665) (lf 1107999867945271376) (lf 1646665) (lf 1646665)) (node (lf 7449944145) (lf 17181884534) (lf 7449944145) (lf 7449944145))) (node (node (lf 1138699) (lf 819750800632234030) (lf 1138699) (lf 1138699)) (node (lf 106114751783085) (lf 9298167937122211463254) (lf 106114751783085) (lf 106114751783085)) (node (lf 14430150867) (lf 1153012773467504652) (lf 14430150867) (lf 14430150867)) (lf 17248985273)) (node (node (lf 86321931657349) (lf 1135023662652096579) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558581) (lf 936833944576983060) (lf 35737953558581) (lf 35737953558581)) (node (lf 6241820701) (lf 17181098006) (lf 6241820701) (lf 6241820701)) (lf 3260681)) (node (node (lf 794653) (lf 6420241642551826022428) (lf 794653) (lf 794653)) (node (lf 12685058205) (lf 1130512369932877872) (lf 12685058205) (lf 12685058205)) (node (lf 1892455) (lf 8781713125362212110384) (lf 1892455) (lf 1892455)) (lf 3408207))) (node (node (node (lf 9463472261) (lf 1008913529116033048) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416781) (lf 9371810776238875213870) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107132035271) (lf 1071984265065775208) (lf 128107132035271) (lf 128107132035271)) (lf 16443662515)) (node (node (lf 11610988677) (lf 900827139937992756) (lf 11610988677) (lf 11610988677)) (node (lf 16308953267) (lf 10402988040) (lf 16308953267) (lf 16308953267)) (node (lf 134704470204565) (lf 96766553096206) (lf 134704470204565) (lf 134704470204565)) (lf 2072701)) (node (node (lf 3691192343) (lf 1144052854756982908) (lf 3691192343) (lf 3691192343)) (node (lf 1515703) (lf 1130512368188047382) (lf 1515703) (lf 1515703)) (node (lf 193520556802128) (lf 130852890460196) (lf 193520556802128) (lf 193520556802128)) (lf 3178789)) (node (node (lf 1351717) (lf 9297942725255005323292) (lf 1351717) (lf 1351717)) (node (lf 1040447) (lf 1130511270958104632) (lf 1040447) (lf 1040447)) (node (lf 16577781959) (lf 1153052358839484472) (lf 16577781959) (lf 16577781959)) (lf 3375457))) (node (node (node (lf 2617434119) (lf 900805692213452828) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488437388) (lf 9298167918430513791028) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14832771269) (lf 82472499068936) (lf 14832771269) (lf 14832771269)) (lf 16443416757)) (node (node (lf 9597722761) (lf 1008906378532118582) (lf 9597722761) (lf 9597722761)) (node (lf 101716973625493) (lf 882790748511567884) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 9003083042754686468110) (lf 135804116066455) (lf 135804116066455)) (lf 14093884496544902529086)) (node (node (lf 963870386017198214) (lf 7895981166252251250712) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11585104751533025017898) (lf 891802896575283236) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1876163) (lf 1153030367398641702) (lf 1876163) (lf 1876163)) (lf 3408175)) (node (node (lf 10847144912193109418018) (lf 7822284264148849655836) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1153027620231119024) (lf 1130531062973005892) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906726059) (lf 114362497499206) (lf 15906726059) (lf 15906726059)) (lf 3457393))) (node (node (node (lf 9740205143286557491204) (lf 810742501865848876) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403384971431) (lf 9298059838636526469184) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449665551) (lf 114358336749576) (lf 7449665551) (lf 7449665551)) (lf 17114783927)) (node (node (lf 1543675923) (lf 1135012667535679552) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 792718756098211854) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810587) (lf 96767089967126) (lf 1810587) (lf 1810587)) (lf 17249050849)) (node (node (lf 101165338640520) (lf 7822284261949826400280) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548349) (lf 16845684774) (lf 1548349) (lf 1548349)) (node (lf 7047258149) (lf 7674737344151785357360) (lf 7047258149) (lf 7047258149)) (lf 3473723)) (node (node (lf 15637815463) (lf 9371954881531346681884) (lf 15637815463) (lf 15637815463)) (node (lf 13490495621) (lf 1130533262130511942) (lf 13490495621) (lf 13490495621)) (node (lf 7449927727) (lf 130855843250256) (lf 7449927727) (lf 7449927727)) (lf 3473789))))) (node (node (node (node (node (lf 90119) (lf 3408255) (lf 90119) (lf 90119)) (node (lf 11879620745) (lf 7822230229749414133804) (lf 11879620745) (lf 11879620745)) (node (lf 5839069255) (lf 140754334302278) (lf 5839069255) (lf 5839069255)) (node (lf 140203773485231) (lf 8781695128555888640080) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268778631) (lf 878307491996762156) (lf 10268778631) (lf 10268778631)) (node (lf 8781442908838841073806) (lf 8265105220901695832128) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1504262753647902734) (lf 135249057988616) (lf 1504262753647902734) (lf 1504262753647902734)) (lf 140204310421687)) (node (node (lf 15944596496403) (lf 963880284506996808) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730988573316399126) (lf 936833944174329870) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728715) (lf 1153022669743390742) (lf 1728715) (lf 1728715)) (lf 3162371)) (node (node (lf 1286173) (lf 7822320290746845429784) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 1071947981182058534) (lf 4094074925) (lf 4094074925)) (node (lf 6778560549) (lf 8560226095687728234544) (lf 6778560549) (lf 6778560549)) (lf 3473729))) (node (node (node (lf 7158066364012550996100) (lf 819738699561877528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 9371954890327439704108) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 16846258284) (lf 44535120453641) (lf 44535120453641)) (lf 7315529777)) (node (node (lf 7453250302387237781643) (lf 1008901984982138926) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953460909) (lf 1130485978969063432) (lf 12953460909) (lf 12953460909)) (node (lf 16309182611) (lf 114358605185036) (lf 16309182611) (lf 16309182611)) (lf 135256306679992)) (node (node (lf 117110136316053) (lf 1135024764781297750) (lf 117110136316053) (lf 117110136316053)) (node (lf 1405154423445291032) (lf 1062934734143586324) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101304989) (lf 6789194542823244169252) (lf 15101304989) (lf 15101304989)) (lf 3195157)) (node (node (lf 6509797401) (lf 7822194192156302082076) (lf 6509797401) (lf 6509797401)) (node (lf 9298023808193998979228) (lf 1044931880975925296) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7449927719) (lf 1153029269094957112) (lf 7449927719) (lf 7449927719)) (lf 3391829))) (node (node (node (lf 11074117765) (lf 774708756574732316) (lf 11074117765) (lf 11074117765)) (node (lf 90673421238059478307602444) (lf 9371954891426951331886) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1044949476249747652) (lf 1099008061853302892) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 13724904574675183108148)) (node (node (lf 95118293049477) (lf 1135006073083625524) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987412517) (lf 1062934733338279944) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 1153029266276384782) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 114852565098911132447113276)) (node (node (lf 84023517546404981246148614) (lf 6715317487938654404632) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416622745) (lf 1130531059885998102) (lf 12416622745) (lf 12416622745)) (node (lf 1153045214564942032) (lf 9076897052742051069988) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3326245)) (node (node (lf 11611185285) (lf 7822230220953321111580) (lf 11611185285) (lf 11611185285)) (node (lf 17114325175) (lf 1071957876786708536) (lf 17114325175) (lf 17114325175)) (node (lf 7047274569) (lf 1153030369411907652) (lf 7047274569) (lf 7047274569)) (lf 3195235))) (node (node (node (lf 13355786375) (lf 963856087936163868) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060943) (lf 9298023804341949300790) (lf 61026184060943) (lf 61026184060943)) (node (lf 15906611397) (lf 1153012773199069192) (lf 15906611397) (lf 15906611397)) (lf 2023543)) (node (node (lf 11879424137) (lf 1144014369366499382) (lf 11879424137) (lf 11879424137)) (node (lf 6936804533563976614036) (lf 1062934733606715404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553853078) (lf 7674737328758622568468) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9445881521099734106334)) (node (node (lf 3825410071) (lf 7895990173451506008088) (lf 3825410071) (lf 3825410071)) (node (lf 2056381) (lf 1062939682415673380) (lf 2056381) (lf 2056381)) (node (lf 1892515) (lf 135251071254566) (lf 1892515) (lf 1892515)) (lf 3244337)) (node (node (lf 15503581351) (lf 7822320292945868685340) (lf 15503581351) (lf 15503581351)) (node (lf 614467) (lf 1130537660042870852) (lf 614467) (lf 614467)) (node (lf 8389501035) (lf 1153035867104346182) (lf 8389501035) (lf 8389501035)) (lf 3211639)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 15637717129) (lf 8264961094718503436332) (lf 15637717129) (lf 15637717129)) (node (lf 118210990497927) (lf 1130531063778312272) (lf 118210990497927) (lf 118210990497927)) (node (lf 131407344877742) (lf 130857722298476) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13490004101) (lf 1008900885470511148) (lf 13490004101) (lf 13490004101)) (node (lf 1450033) (lf 9371954901322555981888) (lf 1450033) (lf 1450033)) (node (lf 794705) (lf 1153052355618258952) (lf 794705) (lf 794705)) (lf 17249001717)) (node (node (lf 83418980840614172431630340) (lf 1135017065582231619) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968320663) (lf 1062934733740933134) (lf 135801968320663) (lf 135801968320663)) (node (lf 1663131) (lf 8781541974282720559126) (lf 1663131) (lf 1663131)) (lf 3449251)) (node (node (lf 990895282651873428) (lf 8265096191712208519192) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8389107757) (lf 140748629696550) (lf 8389107757) (lf 8389107757)) (node (lf 15638241445) (lf 129754184122416) (lf 15638241445) (lf 15638241445)) (lf 3227973))) (node (node (node (lf 2483101701) (lf 900809545872900120) (lf 2483101701) (lf 2483101701)) (node (lf 11745452171) (lf 8264961095818015064110) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 16510050422) (lf 57729259970569) (lf 57729259970569)) (lf 1657385143260282928)) (node (node (lf 1206988891270258698) (lf 1144009973803499566) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1466419) (lf 1130494775062216712) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879364) (lf 17181016076) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1040507)) (node (node (lf 6641530511650192507012) (lf 1144031966183538774) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416639157) (lf 1130494776001740822) (lf 12416639157) (lf 12416639157)) (node (lf 2072797) (lf 8707691955289546227748) (lf 2072797) (lf 2072797)) (lf 3359007)) (node (node (lf 1335331) (lf 9371720694350722990108) (lf 1335331) (lf 1335331)) (node (lf 532543) (lf 1071953478740197424) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 114361557975096) (lf 16040927463) (lf 16040927463)) (lf 3473751))) (node (node (node (lf 13221798021) (lf 878297595318222876) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884133) (lf 7896071253637961613364) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044949476249747592) (lf 1130538762373087342) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 139104664576213)) (node (node (lf 1171471) (lf 864791194952532022) (lf 1171471) (lf 1171471)) (node (lf 64324987297813) (lf 1130538755527983112) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 114358739402766) (lf 65426780905495) (lf 65426780905495)) (lf 9445872513900345000124)) (node (node (lf 118207768879239) (lf 7895909108658213191704) (lf 118207768879239) (lf 118207768879239)) (node (lf 1581241) (lf 1130537656955863062) (lf 1581241) (lf 1581241)) (node (lf 827427) (lf 1153018272770555942) (lf 827427) (lf 827427)) (lf 3260711)) (node (node (lf 15369281669) (lf 9371756723147742019612) (lf 15369281669) (lf 15369281669)) (node (lf 11806208975238779568176) (lf 1130512371275055172) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1908967) (lf 130855037943876) (lf 1908967) (lf 1908967)) (lf 3211625))) (node (node (node (lf 11208417415) (lf 1008913529384468508) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122169894) (lf 8265105215404137693238) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062963874826322060) (lf 8781478916191355863048) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 13798732086116386390070)) (node (node (lf 96766553849992) (lf 954868679756505152) (lf 96766553849992) (lf 96766553849992)) (node (lf 9002857884217955877012) (lf 1130537656284774412) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 680011) (lf 9003074038853966594068) (lf 680011) (lf 680011)) (lf 9408965512754617893054)) (node (node (lf 31337759285257) (lf 7379508360984463310872) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056383) (lf 792724804284579878) (lf 2056383) (lf 2056383)) (node (lf 1990851) (lf 101166881374256) (lf 1990851) (lf 1990851)) (lf 3424567)) (node (node (lf 100617059360903) (lf 8265096193911231774748) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663171) (lf 1130517868967493702) (lf 1663171) (lf 1663171)) (node (lf 16980484325) (lf 134153707094086) (lf 16980484325) (lf 16980484325)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 734172511369134104) (lf 1204359) (lf 1204359)) (node (lf 15637880969) (lf 8265006130714777223212) (lf 15637880969) (lf 15637880969)) (node (lf 1035937878814244998) (lf 1130534362313244752) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449976937) (lf 135255903092846) (lf 7449976937) (lf 7449976937))) (node (node (lf 13490135177) (lf 1144008874291871788) (lf 13490135177) (lf 13490135177)) (node (lf 4362477613) (lf 9298167929425630068808) (lf 4362477613) (lf 4362477613)) (node (lf 1843409) (lf 82472767504396) (lf 1843409) (lf 1843409)) (lf 17249001657)) (node (node (lf 99516339626131) (lf 963886881576763476) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076626847213796245654) (lf 1130500273425743892) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402717) (lf 127553416003606) (lf 8389402717) (lf 8389402717)) (lf 3383707)) (node (node (lf 157234323701774) (lf 9298167903037351002136) (lf 157234323701774) (lf 157234323701774)) (node (lf 12953559197) (lf 882802294390292528) (lf 12953559197) (lf 12953559197)) (node (lf 16443547845) (lf 17181311024) (lf 16443547845) (lf 16443547845)) (lf 3375433))) (node (node (node (lf 4630618117) (lf 963853888912908312) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 7896071250339426730030) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614661) (lf 2097403) (lf 114912455614661) (lf 114912455614661)) (lf 7852679219)) (node (node (lf 1155211) (lf 864790088998453300) (lf 1155211) (lf 1155211)) (node (lf 12148170899) (lf 1130511267736879112) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509764628) (lf 8781388847497343172622) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2089211)) (node (node (lf 7822230220957683957892) (lf 1144037461594194016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288719513) (lf 882790749182656534) (lf 106115288719513) (lf 106115288719513)) (node (lf 17114603743) (lf 114360215797796) (lf 17114603743) (lf 17114603743)) (lf 3490079)) (node (node (lf 1368227) (lf 7379481341585722294300) (lf 1368227) (lf 1368227)) (node (lf 8523341879) (lf 1130538758212337712) (lf 8523341879) (lf 8523341879)) (node (lf 16577847527) (lf 135252279214136) (lf 16577847527) (lf 16577847527)) (lf 3440987))) (node (node (node (lf 2617319431) (lf 864780749122306076) (lf 2617319431) (lf 2617319431)) (node (lf 8707655931444491223180) (lf 9371846808334429126708) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1663115) (lf 81372987424776) (lf 1663115) (lf 1663115)) (lf 16980549813)) (node (node (lf 11745222795) (lf 954870335600754742) (lf 11745222795) (lf 11745222795)) (node (lf 99517816152213) (lf 738675560435449868) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419007622332438) (lf 130851414065166) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1720444884832141422)) (node (node (lf 963853893275631750) (lf 6420241640352802766872) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 516147) (lf 792723704772952100) (lf 516147) (lf 516147)) (node (lf 1892581) (lf 7674737338654227218470) (lf 1892581) (lf 1892581)) (lf 3391789)) (node (node (lf 1368103) (lf 9297978754052024352796) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 13154345028) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315742795) (lf 8781695121958818873412) (lf 7315742795) (lf 7315742795)) (lf 3285391))) (node (node (node (lf 1122313) (lf 1144000075715338268) (lf 1122313) (lf 1122313)) (node (lf 91277957943849737030778894) (lf 7822320312737077985344) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7449747527) (lf 1153029265873731592) (lf 7449747527) (lf 7449747527)) (lf 16577880247)) (node (node (lf 114361021612168) (lf 1008911876090257472) (lf 114361021612168) (lf 114361021612168)) (node (lf 31339772698647) (lf 698140415144149006) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810643) (lf 7305658333195195957270) (lf 1810643) (lf 1810643)) (lf 17249067233)) (node (node (lf 84122707067016) (lf 8264961083723387158552) (lf 84122707067016) (lf 84122707067016)) (node (lf 1400987) (lf 1130512369261789222) (lf 1400987) (lf 1400987)) (node (lf 7315726437) (lf 1153022671488221232) (lf 7315726437) (lf 7315726437)) (lf 3309881)) (node (node (lf 11208532105) (lf 9298122869240100470812) (lf 11208532105) (lf 11208532105)) (node (lf 97926681115941660810297348) (lf 1044943975603830854) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1957999) (lf 1153052359779008582) (lf 1957999) (lf 1957999)) (lf 3391869)))) (node (node (node (node (lf 1335435) (lf 878296495538143256) (lf 1335435) (lf 1335435)) (node (lf 1044936279761125512) (lf 8265096202707324796972) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535120453701) (lf 1130538760359821392) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944113) (lf 8781713156148537688168) (lf 7449944113) (lf 7449944113))) (node (node (lf 1006739467) (lf 864786796906020910) (lf 1006739467) (lf 1006739467)) (node (lf 11879702701) (lf 9371954913417183887446) (lf 11879702701) (lf 11879702701)) (node (lf 16309199059) (lf 1153018271025725452) (lf 16309199059) (lf 16309199059)) (lf 16443580601)) (node (node (lf 99516339658901) (lf 1144030864524427348) (lf 99516339658901) (lf 99516339658901)) (node (lf 31339772813337) (lf 10403086356) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369885) (lf 8781695096670051434518) (lf 8389369885) (lf 8389369885)) (lf 3293449)) (node (node (lf 532505) (lf 6641602571436743295004) (lf 532505) (lf 532505)) (node (lf 16980091061) (lf 936845489918836784) (lf 16980091061) (lf 16980091061)) (node (lf 7986815079) (lf 1153051258790969392) (lf 7986815079) (lf 7986815079)) (lf 3457359))) (node (node (node (lf 10000343173) (lf 1134996726496591896) (lf 10000343173) (lf 10000343173)) (node (lf 59926403915789) (lf 8265042160611307880494) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 1130537662458789992) (lf 128106595147913) (lf 128106595147913)) (lf 9224480056519836713138)) (node (node (lf 1155205) (lf 963869282075697204) (lf 1155205) (lf 1155205)) (node (lf 16308920467) (lf 9127813128) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364932) (lf 8781442890692871716878) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 14020088513050675347548)) (node (node (lf 5838675991) (lf 1144052852273938499) (lf 5838675991) (lf 5838675991)) (node (lf 12416639129) (lf 936833944711200790) (lf 12416639129) (lf 12416639129)) (node (lf 141302345490641) (lf 134151425392676) (lf 141302345490641) (lf 141302345490641)) (lf 3195173)) (node (node (lf 10773348927599370608674) (lf 9371729701549977747484) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575607) (lf 891813891691561016) (lf 12953575607) (lf 12953575607)) (node (lf 16577781927) (lf 1153055657374416952) (lf 16577781927) (lf 16577781927)) (lf 3408225))) (node (node (node (lf 4764917767) (lf 900827138327379996) (lf 4764917767) (lf 4764917767)) (node (lf 1433647) (lf 9371954894725486215220) (lf 1433647) (lf 1433647)) (node (lf 15906513093) (lf 8781325793804024987656) (lf 15906513093) (lf 15906513093)) (lf 139104664461525)) (node (node (lf 11879440525) (lf 1008913531129298998) (lf 11879440525) (lf 11879440525)) (node (lf 134702591025317) (lf 891797947766325260) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553951430) (lf 1153052356020912142) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304358953199)) (node (node (lf 963870385950048390) (lf 8264916047727113371672) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564861) (lf 1130512369127571492) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 114360350015526) (lf 1876131) (lf 1876131)) (lf 3457327)) (node (node (lf 10847144907794593103878) (lf 7896071240443822080028) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1153027620096901296) (lf 1062957274601717828) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040943819) (lf 8560226107782356140102) (lf 16040943819) (lf 16040943819)) (lf 3482023))) (node (node (node (lf 1188989885655097350) (lf 810742495423397932) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 105015105872015) (lf 9371846814931498893376) (lf 105015105872015) (lf 105015105872015)) (node (lf 1504262754050588742) (lf 127552476479496) (lf 1504262754050588742) (lf 1504262754050588742)) (lf 16577781975)) (node (node (lf 10134659219) (lf 1135014321366990912) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 828747553117241358) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827027) (lf 9076590800270807924758) (lf 1827027) (lf 1827027)) (lf 17249050817)) (node (node (lf 101165338624136) (lf 7896071238244798824472) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362575925) (lf 1044926383417786406) (lf 4362575925) (lf 4362575925)) (node (lf 7315693637) (lf 108863462883376) (lf 7315693637) (lf 7315693637)) (lf 3522875)) (node (node (lf 12416508041) (lf 9372080982320913285148) (lf 12416508041) (lf 12416508041)) (node (lf 15369674949) (lf 1071965573368102982) (lf 15369674949) (lf 15369674949)) (node (lf 1040495) (lf 134154378182736) (lf 1040495) (lf 1040495)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p25490 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x100e1f584029ee714b40c64f718ab2183a7b7c5070a02137a7b6c3630505153e2a7854d1ed70bdc0f0407f836601fa7abc5650ace009a3cac3e506023d3c7af8f570f293da60a8817c9ecf116c2884f658bb63c76305830d8ce615ca184c309061a0dea3f6c7810fd902060d9805700ff16ac78e400180fe00040404f6387c600c41fb4ecd8bb6183a0bac1751d993d861e683289ebf06cc2d681e09e1b06cc0b482f71e1a01fa7aec26303bd3d6e12f80da9eb31f442e54f578f761d427aac50108d53d4e2bb85ca9ea33bec3e64e4f84ca077a273c5d5089d139627284ff09cd18f6039863c8c73127427145978c72165c2b9414787d6393a002c055028e001403e44138602104a7a7c5a9099e10327a6cf4100b21f4438fc07d06331eec38f4317862e0da418c44138366104a7a5c1b303be3c2c03e44138b4601740f0416387da104a07ec1b301fa058c17b81e1028e1d3c394c7d70e510bc6036841685db0bc41b082ec9e9314847a3c5350a851f9e090852d09851f1e2498f448cdb155433687c70fe61f9a505c38506fe0e04505415d89f613d41e386ea82b3057400b81589db719f476d4f458a42150a7a1c7fd0eb31f7c3ac4f418b42172a79fc22704e53cf62cd81d49e7712e42884f3984e61fde3fb87f90eb93cde1e283109e6b15c40134f3381fe055a798c6b70c21391613986af1c8906460c081908eaf3cc43ab4d8b8b263a120c8c531032107060d88035047e07026c4c5ff1b45361e6c48d8b0c2e361a780c35d1e021fd2798c7f9100d3cbe0db81f18b7e07c2796c7030a91152e1a783dc8a93152c27a85489e57203c3bfc35d0f161dfa794c8090edf1fbc3b74f2783020642792c34f07a93c8e37183c10c19127e24f863e8fc31fcc3f04f218dbe182a78fc1b90456009a78ec2f903c13c6e1e083d49e3300642b94f1787ca01842064f158e861f8e3eb87e29e270ad41bd4f1186ca0ddc1294f0f836e16ec2b94f0d83c23c2e30987189e131b8430847e980f61cfe39f87f30e351d9e3f487669e0f184c3e64f05895e3c0e3fd87a98fde1ea271fc6ad1c7d3c0640287789dff0eb41e74efd870a1b021fac3e307e93bee3f887929df313f4287846c800f001c0564ef78362070277ac9db033e252a360c6ad0d813bce141860e8d7f1ab435f4ef183ca183a777c6ad07161b0231dc6b90c753bb61f1857b08560fd231dc63b0a213bae1938ee98e921fc43b84ee78a520fe423647338a6e1cca772c5150a793b8e35a852b0caa1b4a399c6b70df60f0c37646d18e1e1cca1efc52f0da104e635a86cf0da218e42c88572826704cc008813887bb0f7c1af83dc883701c420d4ee18d6e19cc37584ff0c7d3b7e71b87bc9ce30a74738441b87da13742de841a9dbb0f243774edb878e1ba276cc52908e13b5e1f6843d0b66106276ac2b506253b4e76287729da300740ab4ecf8fe21f32766c0ff02b51bbe35b86ee8eeb1f5c3ba4ecb87d606d402780269d9312742884ec788721d1a393c7f30e4d2c4e5898b110a211e463dd87909d8b1fcc39f4ec3887a1d1e2d98ebe8e171c2c3a340a7830a029a760c3ed08293afe1f684169d731704142463d87da3ae216cc2d90b3218f43324ebd89021c4439a4e49803a055236dc6af0bfe121436d879f9c921e7a75dc5db0c153ae62e084169d6f06dc0f84eb58926150a759c3a1031d1e6e3cd88050f793ac60958119004d3abe08a8125004d063e296818e9d5b04740134eab87da106a754c34d1d4f0e5415383d49d4b0fb42e0841a9d2f060474b4ea3836e17040f84ea1872e0f6a74fc6f70df21bc4546478f8f1e1c8e3f487229d2b060474a4e9d900a1e6a74dc6b50da11e363f9878c8e231c443cf4e998ff21d5a3d8c7c30f611c3e38787ac9d1306047444e978a623a561cb81909d271e443dd87449d230e547344e8f8baa1142746c53101993a262998e888dd31adc3744e8b8f1a1fcc3e74e89874a0642743ce7b1d0b176c2fa4e83854239ba401c8030c5d3a063b587ef0ff539fe11482849cfb158c2b4860a9cf7155c2ac860a9cf317fc73986311007200c40287d89cef396c2f487fd0c5e1f7638887dc9cb70e3472d4e759c6e1fd2739c6af0bfe1b5a738c39507a939be1a683d49cdb0d0c7164e6b837206ec1bd4e6984520962733c6b5074617cc3694e538d5a394a72bc3ab1cad1cae3fc872a9ccb1c5c1e74e63873608a414d81c51cc2119412a4e61838a0e6c1294e5f87de0fc428844d58936135271ece3d0c6539762f482449cb7147c2f486c49c6708a41cd837a8e2f38ec3c2470d8d5a0e3c2f4862f0fb21f6c38b870d0f361fdc7194e59873a047c7144e5785620c1272ac33b02f9394e28f86c29ca3049c0bf4e4f8b2e100a726c73d0c271fc43a446118c2215843094e4b8f060f3a3c4c80f079e1c5638a87888ec71c543b147c58d5e1b6a384c7090f8a1552722ce450db539263ef880a9c8f021c0a6817c9c8b202c3afc7df0ebd1d6e402875a9c8703fc0134e41893a130a71fc62f0d8a38f63ed8e3b8ff21fda397c8050e5d38e640687378f861cda71bc805100538d6401880b0e2e1c443fa879f1c671b14718c4ed090538be1a08e2d87260f52715c39d05d11cb61cd8254819b060406683a103211c4e389872c831f0604090818e9c5306040c74e27813605fa712c45508d5) (q (ReplayFast.packedGroup 6 0x27a2831c0d5032d417677a905d0a4e29ea830c3c30df20f6a401c8030f89417e1df833907a9417682d901b1de9416e1ca83a11deb3bd40cd819912f541660ce819b14f5415e2f4878b20ab3d0c12050538ebe09ba828c6af0cd60ac47e4504f877e0ce41ec504d8b7a058a3cfc79f08fd412e0de82529d7b05142038ebd032d3a0674082d0a0931f143cf8482a08f0dc412a504587aa0dac12a504381520622096c12d1c51410673a86c2a07f195c367503d8efa203281dc7a9095d40e632a86cea06f0a9481ac3c107b540ce1e082889f53149c7d450318cd61b62814c703205140be27f84bea05b14d42a2502b821a0622814c5210a89409e1a682ad07b9409615690238e06152a810c7630f45407e3d8880ca03b16f420b4d1799aa065468b501b81823c9a716c3bf065a38b280cc3bd032e1b6409d866706293a560f1828299ef149c74a4c638a4e3c9a62dc0711d8131661df833707b1015602a8c5b00c2017c62c4c5b80aa318c02e8c5a80ab015402b805919ed405e2c38fde9f3b05cc799443f887e3e727f4cfef05963fa280ac05300f1404e0b78fdd0e7e0002721c0691c8540462d681de896b1e9425a500f8fd23f7a7e0c06b1f8140360a28f5e9efb01a47be815ea01700bc3f4857ca0130a0406d435d84e61d7c1ae500780da3b3a802c04701f13eae2568faaa00700c43f750018b46172a7ffc4cb02c53de63bc87550489158e2b18f789feb166c7fa4ffd8f5613422bec57d1fbd3fee1df8e6c9ff300c403e4ff78056014c03d4ff5809e100a7acc3191eb13e860268fa09c9f169c7274ec780e63b1a7f9c5a70f913fbe1658fee9fe301c43a34fe18b663f827f2c5a700563f927f7c58503853fb62c383f49fd711542f14fe99da60c9a7f3c5a700ae3f961358fe380f63c2c0ef4fe1887a0bc27efc03504723bda7eec0390592070a7edc05d05ee3e327ecc7a909e53f5e15a83c506293f5627a84e29fa7052c08147678ece0f3414c4fd1878238ba7e7c4ff0a853f361ca83d51f970dac12c4fc99e561b723f6c0670fd93f1e3c883f485b70bdc16d4fc5823e0e747e1c5311c5111d639e81c288df11bc27c84749f830a042dd8eb69f7f19242b94fbd866e0f521ebc3bf07ad3eee15a82e69f730af424f4fb7846215ca7dac6950a911e3e2d78ecc8aff15fc04f8037047a02b43c783f49f6714c47d44f6b80ba3daa7d8c5b91d5533c604c8cf09f5f15e42e54fad806e3bb27d5c58307ed3ea61cb8e2899e333c465a4fa78576040a7d2c53103193e8e2a683f49e9714042a14cf19f3e3d2c69b8479032a33c27d0c4bd028d3e7e0338ec09f3b019c3fc4f9b88ae029a5afcb5d16be14427ccc06302ad397672e8d369f13016c7c44f978b46077a7bfc3c506253dde05980269e9f1c0c1ee4f4d8b5e3aea7a5c0631d8234dc69a847919693bae293818c996f11e423b8cb69cef14dc37b85230a8d397669a841f1a61396e2bd8f409caf26040cd89509c6b1a6c1ee48058b8210623fcc5b308311fce3568e348fe3015c7a547ef88523d323f5c6ad1ced1f7e02b8eea8db7123c36d47d7871e39723eac0531f1119c617c86708fa7015c7bf47c980ae3d722a7c05d0a9d165e1f585968f2b01843ca47c387ca3d3a3e0c0611eed1b1e35686c6837f06c40df41c38362070a3ddc31d1cad076e0d981da881b0f9420641df8366077a0eec1b303b91b7635786dc8db31abc36c46d78d5e1b5a3c5c6ad1cb51b0e35686c28d8b1ab436247398f161ce23bec7c30ef91ee63e187c08f431f0c3d047258f761c922ecc7df0bb11dae3f7876a8f6b1fe43da477b8ff21dea383c7f90e0d1ece40287b28edb20143b647b78fae1faa390c7f30e41002e3f8800a8bb31f542ec47b58fa617622aac7c90aa913ce3db84f28f671ecc279477d8f7213ca3bdc7b509e50d763be835c8e0f1dec1ae400b8e0e002a7cac5690be93dce0c08f729ebf01847af42f187da0bc279ec1b51e79127e35c849e838316040e043df8d6a0f7a738c3c11ce1040e0c181028c7f1ae431f46e78d6e1b9a375c6b70dd51bb635b86ec831706040c5418d830206320c9c181032507560da81d48bc71aec2f146cf8d6a1b3a366c6b50d991b2e35a86ca88330fb420c46d38d6a1b4a729c3911ca513762de84dc9d4701cc7514e678a5e399a783c37106d60c4a16dc57b03c3168c0d98f0703c1097616d837a84af095c1b1825c9f2710ec75f4f9180ce3aaa20ac3ed09961052767c5b91d7d1d262d087491d9e3d023c9c5bb0c151d260d983e50e921e4c0f0840d05e6132c0ad4f8f8a723b72783cf070b953d9e3df87a78ff21e9a233c4671ecd3cee0db821e9d4b01cc75244bb89763cea1fbc3e307ed3e360d981e09ed706cc2d18f6a83e301bc0db830f03e13e2e2e282229c9f06cc72747ad89e61eb43f787b69f13168c7ae4f8780da3aaa790c5791e811f2e2ed8f208f033c2c03c47538ea615543c087ca9f0b16cc20e8ebe89bb0fb403884dd083103f602e80fc9f0714a42614f818b66105e1f68067082d19c602b85ab0ce13dfe0b782cd1dd70be4775807e9efb007406d4f618e921fc43b88f608ef320143bc835c9ef7174c2b94f5d83663d727bcc5690c1d3dde17b8f5e8fdb0fb42d9843f082d19c603f86350ce21fb43a944c98d060c5a262c4c509ee13227bac68309c9) (ReplayFast.packedGroup 6 0x27b44db86ed8a6e1bdc1e486eca217149c72c5109823e440a883c0c31d11441637e8548a0f3066c4d289c513da0e1c14b90788de7149429b86f30a8d41e61d79078a2070e947145101874a3a2423283dea1ff030c0c650f387861bec87950fd87820a1287dc35107b31bfc1ec4e8387823a0a843c6fb0732149484386cea1f30e643808c58a18b0d4486250f787323a6a722c3bd1c8943861de866b21c143d629386fb21cd43ce1c9834307b109ce11380d504e542b685687faa1e3180487550ef82a20c52875c3bd0f89439e29b8544a0fb0904161877895330f0c37a83d893d30b246a2494b84da252c86a86ff0df23a5c54c90e721d6426c4038e3b20fa17a4362878b0a2e27a23f9c5ff0fe543b61e082a507a943ae1c7838d13d543a608f818aa1cf28740ce89a4953327b40ce8a989297252c810c2ad1e9d120e13990210905430e1e090c299ef33dc7a7870321cb03ac2a450e3877e0f527bcc2271ef141ae149906a9e533ca436e50e1828a1b74793ce39032d252e136894b21aa1bfc38186f91e4d437e3bc8755048143761c7851721b717a4857c3bd215d3c9e1cb8f2712b6262c4c4898d071e145c2f483bd069e1b143fa82ad1c6e0f543e283c10c022592793c3970342287454b8a99071e17a41de834f055a0f541e08a3f0c021f144038e991c76430436280a90a263c9a86cc0c319ed435e1a283d8929740944a550d5855a152a4a5d0d5129606744c450d5833206844f450d38cfa1baa868c7370ec1433e0f18284a19b1e2c865c7f51c6e43261db9022a18f0d8c1af836103c60a1436f8312a18b0e5c1ec4e9781863a5a710c6111c41430e1528e6ca183089c1498244a17f17a485850bd8a6e1bdc2a250bb83aa16643534ead812a0d4c0be80ef02fe03fc03480d71d5942e63dc90b7891e14f285ac095068e05fa859c6fd207d42c61d8901aa15f1b1482e87f4a15b1ea425950ab83de3cda854c08b01f13ef61df8fbc9e9f0d447a750a78716190c3614a6b838a0adc1734a578dfe0f72136ca5704da3a3453550a58fea428e71b909a94d7276c5358a9aa14301c40be504b817a412a846c4890a46150a535ca6b14fa0e4428f908d0d8a1fd471b909b14fe427e29b909d8a4641d284dc3bd204529ae2928a6a9e933d242a450998a26146c4f38127092e3f3c261508d8bca125c29180c520dd41e61e7878320bb38dc811504b816a009a759c2a9038a0862740c0951ca129ae24b80c50be641ba136c26d14ae2a6c77a8a61812a0aa4846476b812a05fa36cc47108da0b562c9840284db298452b905d152a09b2169ce650d8509b61d081a3075e066c536907913123c9c744818b1d6613ec2898a97020a047c08e811115261ab41c28a550c861b0c3fa87fb0e5e38dc3ad876b05aa0f3418e8a6b012a0aa407780cf04da1de41698225209509b61d0818106b60abc740837b078a0f1c51f8a9904da1b640eb81970cce425e09d831685ab0e1436188010e2a1fec3b58e6f05aa0f3c15782b1037a0a3c53582531d030dac78f814d03d20c42530ca5720ba0c6c5308e810336068c84b8a9b20f226241d08eb31e4e3a240c58a930a262a5c082811f14aa423e158908ea12f295c1a98a951de942561e787170d89406e2ff88029e931bdc81189ec9d03298418d8a5720ba25ec1a58a4d0562406c7408641212a3d2453e509587461bf429286ce9e930ac43218a77092e14841da85431e9214dc53c8a7f028a0c16335830521273ca436c508d892e41ce06280f89d030c6c1a58a4d0562406c74083a3074229f44ed851f1cde04140868a770a424232740c31b06962934158901b1d0229f437e90729d030c6c1a58a4d0562406c7408a771d6614844ed851f1cde0414846d08d0a42130c34e9091892e1522740c2b11d02146c737501b949a2a6c80d8eb314fa29dc28d8e81211f190c737505b824e130a82cc5370de6151280dc3a3153614cc80d4e81820a04344ed83a10182062a737c38b1d021b0a54ac3a11cdd298652b8a9520b64164530508d89fe41d624b8542a0b30e8482c4a9594ae417454a8e6f1dea41d4530508b8a6e150a844c4a1020541de06c8282a0eb39bc82cc19b067e274a811c5ff0f8939be293901a952b2a544bd81a313112a6e82c89db034627a254aca95067e29aa54ac1a314c30cfc5304a6d91da068c4854a57872a408c1558a57078639ba52bd0772046295c83a8a9894af422454d82ab072a067428b89ed031e030454a818b020a047c52b838b0c861b0c3fd876b21160f541b583bf04a629b40de82b105a5422e18d833705a20ac453650898556422454c819d20f627b2844c70120d1421e1e1853707b21a4c3755085869a41fe043817c9c7b38f435f5077a0ee41fc1558e71210a28fc0ce8e8d136d42161ee86ff077a18043e288071c7642140ce839507aa0dac74689eb018a145c7e685e50d8a0e2c73089c4a10b2a5c74680c513d23f34841c3910a3e17943625081838a0ba283fc351204540d61ca829d206941f654b819d13d541ee0608e88a0f303044f45077a04641d63819070a0e714942f98e9aa0e30d4415383dca0df3d2c238506d824e0baa835c601100541a61a883dca0470aac82e902313120674746894a8fe71fcc3e250658ffe1ee429e505d82c2067c0cc81a120ca4172833c0c504b141961558e8d2046))) (q (q (ReplayFast.packedGroup 6 0x41c03c457f884615fa519ca330c4a2fda519c50f09fa16e475f843708e525be28784fd08e225bc2c08fdf0e8a0c6443d8439005206147618a33201e3fdc02c8057160a40245ba4a338b023f7c3a2831900522fc402c842300f22f540268b1f186605bc3508bc094232fc42138c0892df143c0c184fd030a28444b78a32949b190c0868b2a946701dc10c86a116d528460fc8b60940f0614804498d8a1e13f423844ad895a0b3c50349899d8a1d92484c909009e010c5544909956a01045ad4889808611ca43dc61b185110e64c48438887726344848ae6887310ec21c836506ee0964287818306da13f40c2847307d6009c0db82851316099c43d898d11122b9a4c6c239047a2d9a133c98d04ce098c5c3498d8a1e141427e850b15f60994589498b830a036a21dc43906ca0ddc12c850f03060db427e818517562b6c5d78b57047e11cc1f58027036e0a145b7887b04d6036c57e44398a1e060c27e818508762eac56d898916ae11cc1f58027036e159c5b7843903822e6c39e85ad00c2184c0ef825f01b6035457e49898a1e060c27e818512df3b2c239495b96e2098c580488995b22b4456b8263047621ea21dc43b12b6060c0c28889047608f456b81b5004e25bc3138ae092df08f41f68adf030a060c11d8ad71d962b7456c896f00c216b40718aa50062108c4b2496f8ad615941bb836d1de525960c280db04be3f8a446cf0b00f5222644484fd0a1e11ca425c1830302061440fc88d004e212c04a8199103d22360c08847012a066440e488986ca0ddc12c850f09fa11c40c0818503060fac0138847092e0674447443b86ca0ddc12c895b030614141b6818515ce2e0c4b28027036a159c2b68b670472261c5ef843917f610ec444840712de22343a58ec50afa3f7c61c8585188e182c33d84438d361baa21dc1b50a1e13f423884410886087221ccebf087610e410e49878a1e13f44bdc3f308e525be0c285ad00c225ba4b2c36506ee09644ad8b8315ce06141f583ed17be2fec01b85ad00c225945b382390b0e3bdc4bd873c92cb2e0c1f68bfb00c216b41f58bdf006e15740c281d512ca30e41078ac7084601ec38c897b8c2625be7ae81df1eb62c3a4b2cb8307da2fec1f58bdf006e10842bd89651f8e1d447c48629161e038c608496587d62f7c1f68bfb084217145c18061006e2b1c11082dd05be01ec5938c470e361e347d5495b8a1e060c27e8185036e009c1f58472929701642d0857b1eb201ea43dc183030a21ec43c8026921308ec56b48ed83c60cec11048e987e20fb4270466185ca4482328c6510cc215ca259c451089216cc75543558e221eba123c5070a02138a121c24706aa090a184c1a3107109b629688ec80cb09b44a583091dea2624484852700ca0ebc0cf895b070212cc85e898d052e408c403880f1d3238ec38a83cf11d2262c476c6fd0caa2a4a474c95b052e149c2ff83810d7a17a485f86c109121904061854318c63bac27f8501073a04ac25f847112de0ffc79e82cb0bea09042ed82271a560a8c4b244b38612252c77a84b3131224240618eea896701940cf8309130e252c77a8989121212cc0618e8918c6262c1ce851b12de429c3fa8e3700ca067c1d7894b0612262448486f720462632259c30912963bd44c489090a4e125c06185470a0212ca032c94b06122624484849700ca1522259c47108da013416a406592960c244bd898912123bd4293849704da28445368f4714f204fc0618c63073a2934775810506c60df41af8e8914fa23b447486f714fe0ef42f484b314ee0464095910f0a86203427f85010e6e12fc238819707fe033c06a85f5014e03c451985db004e019414644b38a36190c3638f0309652a6e0428a97854603da2a2c5270a892a4e1d286ce94db252c1848ef514da0e744c489090186318a536c94b06122624484849712960c2477a8a6d220e29f2536c94b061226244848ef50a4e09b45088a4d0c8217a48888eee8967126c2594a55852618046ce4a3f877a3c9a4c4c1a1034625ea484ca7b033e2622184c94b04da0c244844a1d8a66440a484d11f0346287454d8a6d018629547448a9707020a5c1d785e91ee62a4c28d86c510021c541e787fd0eb21fd4356890920fa089c51f82a31d59445e1c08291222d41de1b1835f03ca41da52ad0e914a9447e5088a9b14f6030c7448a7d0a2e447c2f486c5224742e43ff45698b2217d42b48664a24316640ea511f871e0e1c53e8a4d221314cc884511d83ca086288dc33b03d2086288cc67b0a721baa145c35302f90a1e145836b050d3dce0908f72a1d30e748745113812a088a184c94b04da0c242919112a22f089c12251138336125c889910514f9445605480f0a227066c24b8a110f1644463fa8e37221f150c29b909b14fd44360f18316861309b44a583530db20c22877c68b21dd42660678196a0f3078c78382848db3125c29385430a02149c06186d91dd53d262f48297216127b60a7817c93cf163c0ea49d3846e384a36cc11d02421b62184c309136f1bf4848430993b626941c083af13d61ab42f48297136e1b0436286410a26146c84c90bd13ce27141d389ed092e426c2ff8543100e202c27f85030a0a41e43ee84c3097e0b1418e862d024a1c1c4e985c51e7a089404a86a70612087a4dbc7f50ffa38dc3ee8f49091218bc2fb90230c06) (ReplayFast.packedGroup 6 0x2ed430686df17712bfe57f8bc69707059456a4aff88fa2bfa40fc4c7103e11f460a4b6b830606142b5856d004d2d9e212806496cb16dc3074b5b84be184c0ef4b5780563fdc04f814382861c62595c26302d20bdc80a8f0b03b52c9e21180649647060c0c281b700e6009a3f4c58700761fa477b455380ae01ea0a1c1b30c26077c0ed85530286002a576c00d01b52bae03580da95bb2e7c60a8e4f16f12b5e28f83910d892b4640f84c6915722ac42b8817035621aa455c8ab158f066441448ab834a0c22427c7590f0d207e23d879188f22ffa263c50f0a0a13f42858b07162611dc58244438f9604e2178c5b91d9902ae26380990156131c3c88ba306ee0d940c0836d05e2094c0e481c70bda06d40fb84390886207c2b942f18156131c3c88ba30306061417881b5008207dc013843906ee06041b6881f81c6125c1418ecd04ce22ac0ce884e85e3131c178881f174608e45b042f1898e1e4403282f101c62b44055808d08723b3475f8aeb08fa2b7a178c0ab098e1e4422f837706da2b5c144828505e22b1a56bc0ab098e1e4422f837706da038c7678283158f080c56e8ae508422b7a55ccbd5184210845f84a9396d211f457c495b8dfe0f6a437c61f15d51e4628784c70f2213f40db8ac690970cfc0a8868306291e463c889050f222e8c2638a9306ca0ddc129886f103e212c04c90069097143c28284fd0a162b7c11c8b5e903f0234425479190de0ddc549881f098e2e8c055836d05062ae456b82670f1e2bb401a8239161e15f43a087450e461e445918fad12b52c8e2208b05008610e47c94b0f961a098c5bf4aed96aa098c57c4ad797462ae41b68377050621bc1b28a9304a6131c56b856710f208e45ae8f931df12b5e263850f09fa2b1e2368183030a0fac0218026957321bc2638ab915bd2b0e37886ce95732ae421c80991d7d2ae628784fd008611b2437c81f158621bc1bb8ac30a1e2ae41b28a9304a6207c2638ba309fa11b41b6837705062b1c0c18185008610e4013856d15ae183c1334ae788f22be256bc09911452b1e0c18185083e2ad40218439004e15b4307826710f208e465b4ac3903e131c4828ac3158e2b4e04c8064958f10946104ac38156176c1b283771526094c2638183030213f41b9850b0b123be42fa8043088a0b5410b865509860ba404a812e920b0ddc1b689049573143c27e83eb08d92ad623c8b0090df11e4568483d907a0664437481f898e060c0c28ab517da0fb440f81b50082009a55ac4c70306061440f8ecb156a2f4240fcae1098e2e8c1bb818306ca06040c282531a6e08e4046881e956b083c04c8c0d155b10840324107979a016423b847917c62c042ed85af0c1e0a040838b70898f131c07c4a938a1e060c27e818515252aa60fc8b74954b2f542168c0895273b2c2364a7980f63c2c7274a4d96f210b45b8498b80ae1e04727485f982a10b45f144c7898e217c610497b88fa2bea482c285131522f6015803115b9217e42f80ab08be2af42ea837706da241445e82889223285c0ce89a2920b262c07748bd9fc2263403248899c9a393a42fc0ab0bb6217c44485890bea16bc1b2850506da13f430586f10d9e1a443754889898e3082330c04b0cc1217e2638c210b5e02ac2ed836506ee094c53c850506da22244bd850b0b5e06140c1836506ee094c76580ab0b2a06d42ed84fd06e61a6c25f863f0ae6182c00a869b06ee1bc4730885e911316bc05585db06ca0ddc129859514f206140c18ecb036a13f41b9850b0d2a1a6434884bf0d9e2a4c013885f05d62224305817d0cf619f40af485f8306060409b85d5120a244445e8a4d10bd2a4e2d781b5002a3c7253cc18503063b2c20e8ecf14ef2af44c6cbd508462fc2263c0ab098e263453b845f083a3b3c53c8a7f885e2f5253ccab908422ad253bcabd098e29b62188c0885e30ddc1b6818501b63ae41784a3388fa2c02263c4c7131b26345d14a0781b603ba4c6c61f1851252e30f8bfe898f02ac55e898d1296281c0c281831d962f542bd81b50b8a2fc41f685b91d9e009c3e584c7009630bc5e08b1f0b3e05bc7ac8000940f176c2ca81b50a0a0db45f883ed0b7215cc755860b0d0a1baa4a5c98d030a060c7658bd5157a2b8c015894a931b2b8c55e8ba316c2402c30f805700a630a45bd8a071611261e2db87ca92f71bac30544c7815616540da85db06e6142c263844d0b7215cc3e5869d0c7d25be4b785bb0b6e2e2a4b7cc4d0b7e2e1a484c059081922260c18181009604c243dc5db1e1d15fe0da81b70435131e1f583ed089912b62cf85ca83a307441294443830606142b78f348877066c47a4439830606147ab440b8ce6110c31f40ab81562e8a177c73f00f102ae61284390a1e13f444480ab10f610e41b2837704b20bbc21d898708162422220c09f015910ee055898d0a1e13f44bd8ab508821894561440b9d9e2ae403280ef1316097c140840b08122ab40ef8e4d03810bbe5528043008200fc21d862515ca0bbc34d8af285df2b4c56b8add06ca13f41b9850b15da0bbc26384ac815702ac57141078b5a2592055c87b087200a44b7898d146601640558625161a262c12f828116fe16b40ef89650e96108c7628bdb0382013c5b240ab80b20f9411e8029013e18942bf8bdb009e01345b28b230362070439e87410e8a002c39183190156)) (q (ReplayFast.packedGroup 6 0x41e20284c715a2050c5bc40e18b4a309403a85890bb616bc07085f508ca08cc1288107184a11a423285af0bb60164307825f05e20a043f48ab517a10bc6612846900b201ec3f4871916e2184c808410780b234dc03d87190c2611e43078af904be0a048088b5481c301d42d78c250bb6169402c84050b120ddc1b682f100f61c6c3c6860f01c20a0c78781f908ca041c7f68ae6820f0fac61285890bb616bc2b78405020e2f42070cc2500ee0384339c06508d211222b7c01b1e310bc62d785db0ade15c417845a58156309403a85a506e601a403580190b1216bc00d85db0ae6016403d87191df6184c307860b04be404459687c30ce62e2a1b9c5af0bb60ddc1b68ef3015600642c485af0036176c2b983730a161b2431f864903f23c442fa46c9803216242d7801b1ec916965d185a5185211f458445a580b201ec38c8613015601ac6148e4f16f5110e2d285ad170d102e00c801b0b12176c2d785730c1614141b683730a16102a09cc3f51d263bda065cba3001a02ac0238045009200a403a81390886032c364896f0402252c02c8aff12f628cc38f8a92946728cc5f1497b801a02ac0228b2908fa2bd238fc86f02de1c7c3a2494b979a2c6c5ae894b177d25be00680ab00ee012409c86c901c21f5622480648f2306744a446c9801a02ac024898c819701d422185b5001a02ac00a8c250b12176c0658f0e88871b2409c800d0156004c00a8c2500ea1624221800d16ea2e1c482897a8d9304e400680ab009201d461281d700ae2634364890504ce1e4438c86131c9e077c2d68bfe8f2300a403d46c9801a02ac00980150b12110e2ed85af0ae6032e06585db00260054178c36509fa182c22186c88287015c0eb807b0e32184c727879115b904e600680ab00ea01dc0a181d705e216cc024813917a91e563ca807a827301245528057005201ec38d87190f1a184c72783f5008e30942a6858703be2da412f8013002a16241b284fd0bb615cc30681390197032c2fa414380ea0034055804702862dec02487d504022f545b08bc11297161c809486f8b0e3f723eac00d0156011458f47958e361e347f642f1801a02ac02381830a0a142c76b821906a61a6419e815509c5050e0068f8500eb309403a814308d229b20a1cc2100ea30940a182f100621e52178c14310de01d4612896f05e201440368465173e1f545bc42f192de050c4378075184a252c1788b7900ae2b52178c37706da0bc4070828295ab168c56a47d5960e22343ea4ad5984a0ddc1b682f112ca0a0a4a5c96f028601d44a58a79173d252e56a82671296014c03d87190c263e5c5704ad5819e252e30f894a94f31194612496f80ea21bc1f68b23008a050c612896f08ca2c724b7c0750286309456a816b0001252e287850509fa142c58980e11829050e0a180750092122403b87cb88a201920a1c075028621bc1f68b230f96252c03d47cb984a1c6c3c686290f95252e02b894a828701d46128629028521be03a8077184a21bc53c803115b21224234896e95b31e546124a798c52309453c805900f62b5638d878d0f921e5253ccc2508ca2fb24b7c44b00c921be6128b9b00b2050c03d871b0f1a1f2e2328469173e3bb45cb479588ca11a45e8459788d22f320a1c03108d22e5a03ac0ab00ea01ac2cb814315c22dba0a1c0ab00ea01ac2cb8c2502862d5c3ca87cb005621bc56d47cb8156014403d87190c263e5c3018c288f2b02ac0288ba715ca2dfc61e802b14f1165e0a18c2516ae01d461285db015601a4035814300a21e542cb8adf16ea2cec015807b0e32184c7cb841304be2d946014597815601440a1807500d601a461285db0f2a25bc2cb85b70f962bca4b7c02b00f61c643098efb168230942ed87c312de3e5c12f8b65185d25be2fb8c2512de2e2c3e58b8e8f2b2fdc5728b7f168a00ac2d6879500f6310438c8b5b16c9252e3148b6e8b2f2b9456a8ad915e210a43ca4075828601d42cb8bf682731b245d781388d9314141b683730a1618fc36486ea8b2f2c145cd8adf184a2cc47fb87190c263e245ba80ab1706252a03ac0ab00a201d42148b0d15c600ac03d871906323bec3e88b0f15fa165c30f8b108b2f01bc57b8afd0bee18a42cb4b0f815601bc612847908fa165c5c18b4a8b2f014461280190f86396c2cb845f17a9165e0eb896f184a2f4460a8c1d0bb6165c7908c18961b2c340158ae2961b2c2421480ab00a201ec38c861317463e245bd47c98af60fd203ac0ab00a22e9c5728b0d00562c3c03d87190c2601d45a2806f16fe16b43e44075961a02ac0a1807702762eac03a4baf8bb61b7c3064bab984a11f461e8b838b76176c7784ae795ce34da5abcb0f17ee2cc6218842f17da117c5e64b0f8852308253fc5a71c9e077c1358afc82870db4055806d06ee01cc141807100a230940a182f108be29fc5d78b9716de2bf45d38adb085e3f9253fca7f161e2c4430f8b0c961f2e0c38c861315c21f547f98c3c95c32dfc30f8b8694ff309422f8a6d94fe30820a1c0ab1662050c5368c20828701b4038807300a2050c5728b45161a2dfc5878b5682870144039807100da18a404fcb07167e2b845bc8b830056027c1318142970700047fb8b8296630db4055806d06ee01cc1418071184a2dbc57e8ba715b62cc45cf802b08623f9c7fb8baf0e32176c2dc86130826) (ReplayFast.packedGroup 6 0xd3c52b4bcd867a0e5415390e28d571aac7294bc7863a29ca5e0c6830d51127e2959038855f0d6c157849e977f17fc3018a469777155c306414182820c125dcc2bb06292ed639e861310092ebe19e83128d9714bc3654bab83ae0a0a365c5ef0ca61b2a583c3c7160d0f7e29783df0d9e17ac2f78fbe974f16cc2b94ba386c20c525cfce3721e109f60f1847b050e0dc413e4b9b8baa08825c7cb8f08f52e5e0eb80cf05052e3e1b8867897170aec33c449f8626075c1374305876e0c121acc77f10021b0213ac64b093d09c613a835904e1196632c864b15312e1e2c58664970719642b94b7f8a0211b25bdc3f107d612fa5bcc39f207d0f661cf834507b12dd61d8902296e30e041204a998c0e2a62122c381048924ee2ff893a817308bc05c8f9a8b2316442fa427d8dbe09f25b7c7dd0c592dae7a186c096d316542fa4b658cd61b7213ec27d06252d8624e8b5f8a520fe425f4b5d8ac217d25adce3721d52ad635c8ab4958714bc1cf865715852d5e2948ec896ab12942884afb8c822bea5a5c3c721a51aae32086aa968b16547424b4180d2055259fc2f50ef12cee082817e966f05348554b318aca15ac3054b2d8b761832595c4a30cea193456e4b29856a0c42591c7f51c6e217a58ec2f516392c7e1b8825285af0b5c1bd4b1d87660be41348fc882f704140bd4b1b82d23222589c2b50cfa0c4a588c5d5043d018e031815a83a7074c21c4b0f854e38ba586ce3921e12c2678a8646960f1a2c3774b0587060e044d54b018cba049c1764aff8b6e1a3257ec6091db90576378867d02ba1b3a57dc1bd05d12be60f18312881f053c20784e495ef13dc283847295eb17a411382408ba3060c15b8e328253174432d86a6822f045c0948026954b14a45524af3827605ea578c1f102f92b9e2ab8f7095cb0dc41b1837715792b8e0a2899295c30dc41b182e895bf25dc09f8a6e95bb0ae431f4adb857219347704ad98cf63e3a56ac2b7004d1a8e32d86a295a314a41fc8a79097d2af67358fb706f52ad615c837a955311447c88446954b0fe42354a9b8a3617a43624a998c1215ca549c22d1fd529fe3038fea825b0e740964a798a0e11aa340c6770d0215ca536c39d1c5129360e2822294670ed475e4a11877641aa4c6c39120ad25ee02b8b2a895b15e4256496f878e43ba4b2c39921f5252e043911a920b036454d48bd87364202446c05b1eb9176635985d88f6b1acc3da41e78536079a42fc3b72061110e1cf8442903f00ec7f6480580c240423f4c2a320ed1f5628d90a68f870e6454c479580723eaa38fc0631f3904b6296812c8e33149482c405f80be1f0a366ce651ddd063e1cb818e80e701cc402404f809e3cf20f3c3c90c12079c73f46c9891e406a33cc1e31e6d19ce29b83c70dd5169606090e88b2f030c7b9450f8cfa0c5217fc2ff0ef1131e1b5835f0552095223dc3c51d2911de32e905a8887195c3664439873610e221ec39b0692071421cd0472101102e33d86a487eb1c3c26b43738be60f7a186c67906190bc62c8887a84cf015c7cb41e1888a3e020b9c06301fe05cc0ad41438bb604e62dc860a820f003475f40f387f21142070c60b0cf64132065c2f703c1014603480da807b014401e8abc813f0d3410c403d984a2b4c042841d007a02ac21c846508d23afc5f88bd5083e302203ac58700e900f6006803d015501d601d813880a700ec2c38ef680a330940298051131a117c5084051813e02ac036805100ee03ca028c3ed01962c8c5bd80751746014c04f80ab00e201b461281070b66107458480510a0a142c070869909c6058a070cb4116562f0204fc053184a11a403a809f1fc22a9204fcc2507da032c591807506ee0db4141840b00a61074612846900ea03847f8809e81c33094018810717a22c0423d8be2813f0fb40658b231746014c612846914f2293442f898b013e10b423d8b00813f059459f405380ea014c04f843d00c9027e612807500a6041c22f80e117462f3453c80ab00a201ec38d87190f1a184c04f806b16ea393c5ff85db0b5e183c12f8fa303bd027e28280e109fa143c2858c2500ea014c22f8bcd14f22b7c5d181070156014403d871b1d8a405c5af87190c260dcc5ff8a7f1551014e02980e1184a027c2cb807707e61f52029c09f019630941f68b2308d2099c029814317aa0fb459181850306009c0da82f1006201ec38d878d1f4625920a1c05716f5014e1f680cb1646050c02b805315f5050e1b683ed01962c8c1bb8283174606140c18267004e06d45b5809f00ea309423485b30c1e050a133c09f00ea309423483ed01962c8c5d1837706da0144038806d0506102c1338143041a110c018807b0e361c643c6861307ea2b742a681df15f611ec5c34443966e2dc45f18bbb0b4e3c32205c5b31d99050e0a1862117a22b74018888c82872da40a18be285e32d545b88143805e1e5204fc0e11746032c055814300a2006c5f68b2300e201b404f4143815601dc0a1806d01e5050e055805101c22e8c03a8c2515be102c015807b0e32184c0288bff1c9e2dd40358ad081c303840158ae3184a0384083840500ee19ca083c45f08ca22f2070cc250b4a119407084051746032c083881f00d606140c181b7004e0fac20280770fa9041e02c8443020e2414034807b0e32184c77d8add081a11dc5c3900d1695)))) (q (q (ReplayFast.packedGroup 6 0x3852070c69518661a5434880091c36038420e84dd1a3a1a642e985b103c232246a18169036a3fd4254810f059a33b40b183eb0cea13640838572821f0bdc1938771021e184c2a740e18d321a5420e84dd1a3a0bdc2e982cb0b0a078407084030952043c58d8326821f1dcc3b887e10c261542083c45509750386014804d20163fa2004c695186d001e1f5841d0ba616c434a8461000e3f84087800906de0d9c35c83790d762c54070857318a206d40db845f04b62db45c8828d189608fc135887880131a54619841d000e0024003841d0b62041a087c4610d2a32ba004c0090ba61a442d8840308ba116425d8fe280131364826400788c21a643488695000e0024107821508be043c6598ca51932327c6588c9d059616142d6823b037e1cf4309888d01c63252087c00908be083c10a86950d221a64003810f1a9e34946b68035047207043a087230882038c65d410f8012117c10782150d2a365c6f98e151a8616b411f8035006602b60718cd8813b0b2c7f787430eea1c9a004c6950d221a64003846118a6043c6b48057195e00ac3c0810f0d2a118465786910d32314c0038d6900ae027400482f30cfa3d7c7c681db0b4e097c3088df6813b00ac6b480571c3610747fa8d4305de3fba004c10f0d2a1184657802b0d22174c34c8c53000e35a422f845900ae386c2d88401001201e438d871d0e423b143ba8fef1a8608246cb8727058207541198365088202b404e874d100a1f0468e8cd904be01423a6c057180e262c25d86e51cfa1a3430884db04be344417b81da801312a434a86911c361a6467680570056385403c82cd00561c6c7628fef1a8600241048d968e4f0f34195410f8d2a3222019c88d08821c8c3a64009806608f43908727021e00240564c538d2a314c34c400788c2080c0fc81fd1a86386c22f800718a705c4644400798a600bc7f787410e8a1c8c18c800700b201e2003c02f1b06329411c800700f1314e6358c53191a070411c80350e823fa439182f3088231547e0861b191d262e6c18d5d131637da806cc891be6109c701500b991205bc6764fe79fce37ca4bdc0311ad2365c4bd8d1ca01332246ea842d1c053fce0178fe89fdb32242118dd49fcf375420f8e029fcb030c2374fe39c82058a78bc5ad1e2d1a6634c86951b713f6e165823b037d154632385511fb53f763138d969fa734ec6d98e1100763fba7e4c40718f13f1e1658dd09f7f38ec56b4fb78a4640b27d6c72b03113eae2118d309f470a941ee4f9d8a0e13e425f4f978a5212fa66ec64301aa33727c9c0c50556095a380c42302d237cc26e8d1c8d9b0dfc14b85e90d991b3e38086ce82830ac40a043db87321c041ed4f918dfe43da7abc6571ead3e3e14b83ce9f0b0c741e741dd8dfe0772374c3c90dd13e062f58fea9e571abc1138f2b21e13dd63ea864321593ca61de819696270ccc5894b8b87063ca25c1c3b5170529fe19d8b8a894f08c453f4377857e129a1b2c377007a17941b282588e9301843a443b7876e41425efc3b71459206e0c18bde8b1706740d0881a83a7162c0e94f7187620eb41d58a309ecb31cc2158c7e9d93068c7644f5d82a23dd2794c38d1e513bce0d18ef296030d2c58042b782260ada7adc5c10ae53d663c283ce9e3312946398f1918fd3d5e1cf86d29e7b0da41af82e89e77047c0bf4f358a661b4a78dc3931e353ca61c88a189e4f10bc6e444a5894a372c2118de89e3b12946398f19884231e2252c429085e370a15bc4a5056d3c562c5858f05d13c462c684029e1b145c28a8a849e170edc84983069e07340c6db83011aa119461cf86510da511ae298846a9df306d479d4eed836a3bb277ac0bf004d0ade15b8fd29de7067442b4ef18a2e146428a89f09ddf0d7c3774eed836e0862775cddd1bf210a463e4791834606843c84687878e1a1c5f84ed787060e041c289ac9d970e041c2889495ab0e740c08e6b15aa0dea0c8c0c303213b260d088289d7b35bc6a882651b692806500838f14752b8e19f80950b9e2b8a75cc017001a04da5c1c145032d192e3258b828eaf43043ab90f0952f025454b4b71875a1abc14b837f044e43c4403880f1d32306438a8b7105860f3a74acb6f10153a4e757817e9cff06644af4e6f9cea1b1272dc2b1183107be0a681ef062d2b8e0f5822095bf2b8c56f4e398b123a12719c33d03c63c1c23d4d2b8b2a075265bc06f1d6d2f1e02781d50b2a11aa571c13d15c504765e38a5c818f031c08e818a98c70754025817e989b0d1c0e580910431311e1c4851d2055310629786ce819314c408e80c8971705245c547898f12217a61ec65d20d930e640390f096cb05141824359876e2d9211ac387046a0b2c16183588ea71a0c0ab41dd8732127a0c6c5a30b4e18b2064c0c9031906ce0d9875303b930be515831d145d30a63c18e3716e930961c286c4984319d425184de983b0ed41de8a749833089c1c387068d8f0e2c3634c158c22170a608ce3b0d820b1e74c8707058e09025ddce850bb62eea606c227071e1ab474c870705862bd21b9c3a306e530260e48252980719ec31c4bff8f6e19ba5fdc6f9209d2fde1ca82a720c11a2e345863897e30af41894bed8536078c1e28e7e894f129c31f4be3876e3ca41834bdf8d720afc1bd4bdb8ace15b43054bd18c86146c0858e6e8daf17dc36b4a57854e) (q (ReplayFast.packedGroup 6 0x141028ba500ae0024727807d08ba0024133825f1e6101f602b8e4f0a9e0024002820d00fa16dc615407d8c4a015c727854f019616e403e40cb88be311203ec54f04ce097c35b8c1480570b740274009800a08346114005800a002461140298cc21a9a004c5cf036a163c015820900521aec35c854f0ae62fd4281836f0d6e0dd42848bd908460024189807d0baa244c469866b09be241a03ecb8d176e0de41b785d501fa0a146278265114900a600284db036a2b14104858f0b9e153c55b802b0d761ae42b98ab1155e1aec35b80cb00fa00a2065c3f30e3900ae35d86b907da2e9a002c2db000a2f64217857b00560c643e8900116f900ae5e18b7d00ae05c402a40059786136c2e2822103820b6c1258005081a03fc5be8327005615dc2bc80cb189100ae015842920021fbc3e8816106321d247fb80691615092e20684bd04950c9e5e182db082a05c419344158aee15e4577846918910c9e0e082db16fa10a480083270fa110365be816f0852153c2ce86b7081a00b4590440d8fde1fc42bb860304be18440658c44849710142e284db1fea1254227416f82de2c820e0c4db0b8a088406583f30622185c61340fd8d6e2cc203ec37906de17dc13282850baa2292002cbc309d2082426d800505b6092c5c08b4700ae16ac04081690ea20c642068bdd006201f420e81c10fbe0b0407e82a92242075461f85571ffe19c207ec00d00962c9420a80fc881b08245c081690552013c16087de849713a4002840d0196092c30b8b848497032c16d805701021d4418c8617169205a43ef82c1049601545f0424b8196013c1258ae9005601e2206c00509d20b6c2cf80cb081a2e145978b890aee15d42e587cd1df6017c25c4575885212e609c8b76881b032c2cf805700fe184c3e6840d169a2d247a9842902722cf2065c6bb0d6a032a206c05700fe1d4418c8169000205a402b807f0ea20c6402a8429062104e635d86b702710c465fa8bd9185616e42a742db89b62b02065c24d16d100a63058aca800b13a410484db000a2b045be80290b7a30c202ac42f1ff100a61f686bb0d7206d42a785730aea00a4611805701962d0a014cc23085e2f62002c4e904120dd41b7831109b600a42a7871d00aa10340028ac5155e0b6c55b4005881a00142d8440d8d721adc5a38b51167a2ce425c868d099610347a880e0800b0bdc0b480050f823dac5fc40058d721adc3a787510e520c64002807d099600c43468be88b632e045978b7716e605a42bd900280532df426d84e9041200a42db8c43159e2d4460284291ed605a43a8832786320002014c59d09b60154274820906ea0dbc18885c300520bdc59e8b4d0e7e1f343098603100900a62ce8f8d0c261f343a787750aae082426d86bb0d6a2fd439f85b104be0a6c2fa802911d22b145658617159100a62ce84db00522b147a98ac88053155c2ce81690fe200a419348e989b605a4214832703820b040274029858200a40ea473f954e2d1c2148faf16a61a3c5a745b18d6e16c451885ff185516c63018c2a89d3136c11085cf036a0dd41b7831109b608842c785b10d761ae42a7857307da1c742ea85030a120fb4274837506de0c4435b88d3120e244c3358bcb171a0bdc5a8471d95822fd42118bd88b631aec35c85030d6e16c434688e90ae5136e0fb820704162b4c20e84db0e7e1c7480e837506de0c4435c85030d6e1424270868d0b6e262a38ec4db15a6081c58a871c8f231e4472b8b1b833e06644f0473f95a6107439f84dd162b0fb426d820b040e083c35d86b9036a1a9c2cc85730b72262e5d2897b8c3e30aa3a6c61f182d1cfe1038ad30e3a136a393c67f09bd1c7638d8bf5084a2e9431281e08e372fd42108bd88e03187c62846bf8c82179435f46cf8b7218522d3c61d173a16e45d845518b6e18522a7c6bb0d7206d41f5859b0ae5136e1078c2289b3311422f8c16897316842d18b7688cf187c600445d8c52305a0f0cc2708be302a0edcb7d174a3e2458541c197f22f742118ac482e715ec2bc8be6821f16b44468e4d00a5041e1cc86ce81c315ec2108f4080bb0e7c29290b2800f1a5402e800700c7080c6b44007800e107434c869500c637543808c8880c71a54003809d00ba018c0fe8d68813b3fb46f940638d2a1a4434c800700ba3fb480480631fc203840838c9118d6318401d809c81c300c466c8e1b1ad240540fc871b1a863b147f740639bb6355463b8dc703f23f846998cc7005e405439f8fee80bb1a543488699000e018c0eb841d1baa386c701805d1fda32246f980310e0213747f08d1d19b20bdc4bd8fe90412350a02ec20f042a350c6cb803b1fde1cf4309805d09ba37cc2d6888d015901767f7873d0c2634743e082f700ba37cc0ed8fe104c63362031c41d091240247f3820f042a080c26e8d691baa386c6a18d971a3a00ec17b805d1fde1cf43098e4f03b63864131900719b1001e34a800700c603846b44107841e07e463340e184063b1c8064063800e1a547018695000e0384619900d0ba6107402184030a52085410780090d321a4470d8df31a86365c1658585021e1cf43a186130eea3d7c3e082f31a3a041c2618e410942018c0b08726820f041c0b9410f837e3f7c11d8caf08d23852083c6950d22386c1078d430d320b2c10a84a9020e136c68e8167021d041e25c84671fba) (ReplayFast.packedGroup 6 0xfc4125407987d60fb418884a50d2a1a6c19380250036370c6e98dd100f234c40fc8d530ce2132c26781571a11092e204813480f30fac1f68311094a1a546e9869b1ba218d419382db005e015e7f782cb06321d0c35e87750e0a0f2c0b8832a80430fac1f68311094a117434d824b02c20fac1f68311094a117434a869b08260c9c16e82db00421c1435e8079065200c42118df11bde18d418c8d3503f2356402b878101010ca61f583ed0622129416f84891b86374c6e88635063234c40fc840d1aa60b3417c867111ae133428a8ee51ece12c218cc02f1fde161416587430fc6191203cc16107d60fb418884a508ba1a5434d8413064e0bcc03c8dd106323fcc698431987d605842ae801503f210341608e6703a901e6179816107d60fb418884a508ba1a5434d8413064e00c42118df11bde3fa469a820903f235fc6ac8f61010100860b083eb07da0c44252845d0d2a1a6c20983270796008417983290ee61dc4762861300f200c42118df11bde02047f78d5903f234d203cc3ed07d6370c6e88f5f1aa607e4698802f1fdd00860b0841302fe0f2c1f583ed062212942b2845d0d2a104c19380250036005401082ad1d2e04dc1608f1b06563adc06d8777063201e4206cdd30fbe354a03cc031084601e46ac805b19950b761f583ed0622129416e840d064f0c441f683eb1b56108c6d242dd87d60fb418884a5082a108c20e8dd305ba07f41048d531a620204017874b1d8a3fbc1938dd085bb0c4420a842307d6107416d83ed094a35e422e869b08ce101c16e446787d61be4598893b1b9d11761f583ed0139107618883eb07da001c252441587d60fb418884a5000e0fac1f68311094a10541938dee882b0fb46f8831107d6370c018831b05b6129416f86410d4a105437f88f91cce224c14b8d7f03fa08246ac8d3504f2020220ac6410aba15ac1f689350496246c32188c5082a17d444985e91bd5105618d856507da006c45e8e63056a3adc46f82f91ab1104e1f583ed06221294206c6a10139102625f852d025d0c461f683eb06223c741938c7e86230fb47e4831087ef0aa421e431187ee0fb463c8c850b06092c206891709560c4420486d505b6249428a881105be12241f583ed1e3a31fc55f83e1013a001c77286f90de2321c3de87bf11e624ac31a866d0f6638ec1c285d70d890c46497856b0aca0c42206c56507da321463c83f70ad60fc42068c8709be14e43058c830c6a16a42c183e10bfe20542fc866c881b0fac1f68f1d000e31fa1fbc3eb18e50c9e34d809c85bb0fb41f888f9124a0a5c26f88930a72399c38242db87d60fb438e82dd05be0b6c04e43118c1617fc64142df87da0fac16f8c7318f2107c63e42df87da0fac16f8427085a370a16fc3ed07d637242118ddc85bb0fb41f58a7685b70fbc1f8853f0a8214420fac3eb03e909e67268fee84cf1f743154265854a38b2125c52916f508161f683eb0baa026c22641f597b22f5472f41f39b2a133c67e41eb994e34dc11c8d8483830e3c2f485170d8905d63138e0a82e734340ca8cca82df035445341078dca182a07ec525020d038611d8ef68197031407a407b8a861c1202ac6bb06f20dbc35b860b0c2216ec141402d8d761adc13c8b2c805718c45ad87d8801310a45fa400597ea308c21281e0800300140fc800100562fe40f98b9d0012119a015c1b5000a00b42ca85c103e607e40158ba9175a1aec35b86170c162ec2015c1b5000a00b42ca85c10d761adc02a802a80bf189460940558c4a187c3058c44805b1aec35c83ed1eb5000626d8001000a07e456281f315621aec35b861f0f262b2a000c001005700140fc8c2280131aec35b8792800300140f986bb0d721684214800907d6166c78780011ea600ac016861f09b100b65d6845f174100ae314861d1761000601580050012153c2df81ed03d610a42d087cd1df6242426587d1063200b4000816102b603fc0b7402d9686017c618402b800a002435d86b90b360fac78781f503e62e5430f8bc8801310a4004803101c21f3c3c687c8801300245f38599000a07cc5cc86b90d6e18945f0861f17ca2cc443d40098852168400281f500123ebc3e88319000205c45de4009885201640188f210fa20c6403d400596fa0b6c0028009005a184c3e6802b085201540048f4100fb15e461640558d3a30da015c02d0c261f343a5878d00120014102802b00fa01542a7402b805601f603e8ba502e64004217861f062101f635c86b505be166433284a90d3a2fac2bd842f1ec500ae0158ba50d3a01f2015c45f0056032c21b8b9c819700ac21b862517f900ae1bc836709f614247fa846109860964015405580aa18a42d3405597422fbc2dc874c805b015c0048005040a00b4217842900a901f63808139180d01565d28e4f062100b6004800500fa00b434e8beb0062032a016c00900fa03f40e08057000a0814004807d00aa1f4418c87cd1df6393c7c485a31f1a0bcc133825f17ca2c0c1258413167201a41328bcf1e2e132c0ba807b005a2c62132c6bb0d6e1b3a125cbe50d761adc2a88be88383002403e80fd0fa20c64018855281fb05cc80040558b46015c5cc80310af6032c5d985cb0af61f3c3e8878d06323d8c3ca805509522c5c0b0804b05ba04d407f81651669032e2bd86b90d6a0b7c2cc866509520fdc745900080fb))) (q (q (ReplayFast.packedGroup 6 0x2dc77a4319802a02ec7bb4311833a068c4d142eb833a06844a0420786623f5a00dd0b91019005600d801483f71244030c06121e1009682e87bc802b081c01281fb00290b7e1c8818885bb1bfc83442db872a3a0a169c0c104a5081e74b801b004a081a13ec6ff088509e61508238840b0eec795401b840a006a11ec3790479098e28d849b02163dd20c9c5330caa04d40c94173872605ca125ce6f21d508f6000825484730e5c1ea420b867a44320fdc1a1034620b20fbc3c30df243120fac40708fd07ce3cd853c83bf0e740c840ad844e0a4c4c64015815a026400a890a815b0fb41f58015015a242a0b9c32d07ad056e29890fe82af0e7c1754107856a0f1c28740ad892a1122040c38505a501fe1c58e650fa901e671d87d480c70f1c58940619dbe14f202bc0d519bd014e14e8e90806f3a342fa40258036175401240338a6a137a012c01500ca0fb41f58493088d00860f98d7e8037019400ac17307d6005400d8021040600cc6a98061042e0094107807907da00dc7f383eb0d361a546e88dd3059601fc17c8ee9064900de1f5801502e6006c0108217004a08541e6808080670fac0b9801b002a008410b8025041e01e410183ed083e00ec6af80611fce001c34d8e0101c237fa012cda5083e36ba00dc033002a00941078d4302e6015c0298033002a006c1f58dd51c2a00dc056405780660054031802480a700cc00a8025042a365a019c015004a085c101820f042a05cc1f5869b0d2a00cc6bc8d6f1a52352c6c98d95007601840704033804a1a5434d8015042e080c1078215003605cc1f580330b5a018408381570e963b140298d311b4a37442c08fda80a7005401282150406085c34a81730036083c34d80330b5a015c03081570e963b141f5810700a6038c65a40538476014a0abc56b0aca393c0ef825f02ae01fc3078ebc82af15ac2b2860f1c2d041e6e68d3b1c2636cc708803b01c309e403f405782e6006c00a8025041e080c10b869b0d2a00cc2d683eb111a1d2c76280571fa6373202bc17300360054012820f0406085c34d8695006616b4446874b1d8a0fac23e80570b0208ec0df80371f8e369202bc17300360054012820f0406085c2b2869b0d2a00cc2d6888d0e9e1edc2b58d2d1a7e350417c8d3d0c6a19bc36a860a806f08ec087403387c20fac6a98d511a46358c6b28d670362161c01d80e1059618d42d4873d0e861c243f185e70c8900961f5801b02e6005401284211b9a18941254025804a05cc66a803308fa3832019c01b1c16009466a83eb1b9605cc00a856b0aca183c12f80e91952015c1258037047a35842d6803280af07fc0fd81f71b62363469c805700a61d9c3a0402581c6005200dc46504c60fbc23183f10bca082c00a81f504fa14442b58565004a006c04a80e3020e3834305853902ae345a083c01501da038c04a826307de118c1f885e5041607d413e851102e615ac2b2802500360fac1078203042e0b7416f82391956326c650878f020e182c7198cad0a72056c17c82db11b10b7e2b58565004a006c6b78d4b1b221e3c083860b1c66365429c815b05f207cc46c42398ad61594012801b07d608e469e860b032a14e40ab8cf2847300d411c84410e4a1d1477b80530a9a00cc6a942dd998a32f466b8c93196a32e43c7901704be2ed2131c1f502e600541f580e301da098c107820308fa331465e8c93196a32e480b80611111098e131817285b732b42678c9684fb15ac2ae86b506ce0de40008c230bea085412941f582e600541f585c50496118c0b9842103ea15ac2b283eb0c3e373c30586e11ba9098e23e8cd4841700541f683eb1572085401e42078b1620f20b9c01507da0fac6e181731ab207ec0fb82031afe34d46f4803b0856377410387410e46038c0748ccb194608e4220420787da0fac6e18587007615f4070820b194505ce1f683eb1b8605cc69a803b002a081c6ee842b1bd2085410b8d7f1b560f346f980070d3637c46f782f905963fbc7698324841711946f5420787da0fac6e181731a6a161c00a82071bd2085410b8d7f1b56038c0748ccb19460f3413182391fbe262414c420787da005410380ed1afd081e1f681731a6a005407180e91996328c7c48e4d0af905ce1f683eb1b8600542b58565004a006c105820f040e37a46bf842b1bba0254071861f1bda37cc0b9860b0c1e05541e3827c849700840768d8d084235e2040cd85083e35e203cc3ed07d6397202bcd390476382a010c0211b9210846fc4021884a107c6e5401587d60fb418884a508260c9c22e869b0d2a005436a802103f2015c03c82cb1bde108c6e8407986220fb41f58fab1a69015e1f583ed06221294209832708ba1a6c34a80150daa00840fe80570de21be403c83cd11fd01e616e82df0912145c83282dd07d60fb418884a508260c9c22e869b0d2a005436a802103fa015c16f86f903f20f3445c81c115c2221c73084650879015e18883ed07d600c66bc84231afd008618883ed07d600c46f88def1ab218d404082f90b560082018c4231ba637446a985a90c6a020417c802197fe1d3a00ac3eb07da0c44252845d0d2a1a6c209832705b6008403c8031084637c46f785830c6a00546ac81f900ae34d200ac3ed1bde18d404082f90fa61d2c3a78ce90fc21dd400a82c10c8a0c9435e83cb0e090056012801507d6) (ReplayFast.packedGroup 6 0xb2639b8196825f0d3c097836707a905b61a0857e825f06e40dd812f07320dec27e8413007904be1a782c907aa0e5c09783dd0e0602540b6412f87aa04bc1cb83dd0bd221c4381819d12610b362f488e08593152c1648f24825f00f4735812f0a960b261e88eec82db211c44781a7103904be01e8e6b07260e5c1a783dd0ada157c0098023036a05b42bf80950bea1a6c0978dbb1a5e339416788510332208a0b6c57f07ba15b42af85f50d3602540098023025e33ac0da816d10460b241668d44813f06dc0da809e8acb24c42f4888e88773bcc21d886a8abb3bcc43545538aa606ac0d388568aa721ac0d288f482d705ac636816d18ad05ae0b8816b19c515460b881651a05151e81281ae8a8b126479644d9818a094a0d7c1af033e136429389b70ada157c47d8a95110617d42f490bd12022f6c2ff8e0e89b306bc0cc84d8835f06bc41485450dee210c2a383b1035e26dc41f88230ada157c00980230ae206d42938a95103a17d425e82970aa2199409a88330c8601fc4f48cee8aa33d24244848d0a8620bc2808aa48a8b06bc4db883f0aa22a5440e85450a6e210c2a484891e9115460d785478336205a2a0c52320dd14260db81bb1efd110643885e9108d06be04a81af06a605fc22090bd136e106424b8f2d116a3bb4480909b051e0aa415183bd0a12201c4418c0d113d110600980230a81106681088fa835f11040d741d986a61daa0d7c9b7118e15b42b3855f036e004c00c802306a602542a6817d02fe3be414782a90546175444a85f5115a243411381af0992249c20c81d90a831484293813683b322b42b685670032007c85e893d0c1a036c300840701aa33320d7c13b075e0dfc4098019004623840af831d0996392c18e82b1075e0dfc0d781b50eda1de43dd83030d5e1ac43598bc516b207642c0866c8883151c0cd8551079a159c00c85530a4e2a5422088cb0a8221f440585e90bfe3d243ee8489091a18b47a388bb0b8a3aac04b844e8883066c2a8855317b615b42af89b7152a17d418d8019003e157444b854d0bd20a8c45780db0c0611022aec19b0aa2154c5ed831b152a26dc2af80190ae2007c04a854d02fe3be415181210baa036c33280650aba222c43c85ff19b915762468f488aa70c6c42888750a9a0a8c154884d108e17a45b845518dee0fb42068851063a214a2a3c19b075e154484f8385079e1e0c71b854100fe2dd42a34551851e153e1a9854d812a3bb22a3c8750b2e247a2a0cb75119514fe29a909c8a4b148485e450f86363cda286c33d0baa1a9a284c9010ada159c00c801f113e185406d860501aa330a27dc40700c913260a884c889d3203481144db8caa390226cc19f10ad133629c8c028987004c01181bb036a0ba4173865d026112fe2f488c68137026c58844bd8bd220fa25cc091038e0862256c5b31f0d12ae0f18ed484230a241088282894b0ad4855447d8d5a146c3bd4467880e1212118c2311f01118e1488efe88bb12c40828a6c888f1bdc206444387820a84717444181aa336a13cc34f04f110f6344868500a910ae16386c6883b14dc37d83c30dd5105629c86e6882717947c8440d8a4e439a204c4990a910fc629b861085f70bec17b8d4c812733fc17c8cf48113024c044802687df0284022801487db19f433943eb80da3b021f0c5db0b7201521efcdb91c3a0be46b443d78a46125c2a343d38732256a1bac149029a0c9200ac0151c850dbe00a8650865b0054749432b802a2b5208bc015022d0ca600a864a861b00541ef42f1802a2a62177c0150cb10b2e00a8abc847b0054572421d802a0c32108c01510f507fe00a82f083c3005434041db802a3aba09cc0151d6103b600a904a80f70054756405f802a3c7a02cc0151e1d015600a8572804f0054013402f8a7219ec373402d8936146c7ba4009973e1fd2002c065001200bc02a802f001218f42e280050c2e1894615802d1749015631e871a801300bc2e280090002087c01785c50012000410d8c370a0613ec35a86b700a900be611807b042a308c61b807b001200bc0fe80590d362b3202ccaaf00022aac55986bb0d720d9c1b783750c820b2c17480590d2a2b3a02cc0150cce0be418988b300bd00be0008b63184630dc00480ed0d3600bc5e18c2d17ea3fbc02c817105dd03b661185d30d7216cc35d832880f71ad461b800906de0d9c1ea850309f61adc83a870480bf173c7bd405581da0ab403d400980120cac611400980be0154004407d85d639fc4d54055827225ea004c05f00aa0024244862503c21c6a004c05f001201541958c370d3a1a5c03e81ff047a1f34309828f01c6076a0ffc28f00020872004c1ff158218f4004806480bf2e9402a806500be0844560405f885210bc5fa8bd9027230ac30b845f184d015661b805500be2e9211ed0010b96167c5c640758856019202fc50309f61ad435b83d300f50156195805500ea017c60786271875017e03a862900bd01d614780750d761ad42c985f480eb00041bc836704a611a411e40558656308c196828f186e18a43a68bd3000234dc35d86b500aa2aec21780750466164460d881f0f1a1f3c2568697183d01d6217800100ea34da02ac0550a1a13ec236405581ba0152196c32b184e18943138c0e86571a8461b43298ade3afa193c37106c60b9a188c3111222066c4d54325802a)) (q (ReplayFast.packedGroup 6 0x426c4038419059a23d220cc5830b0e0ef41478ef30d923a3444185e9220e23ea166c3d10a8e10641a5910b10ae0e4416645878b0e162c21d45878b16068c2b2ce8d0b062f6c2ff91070ada157c2fa87050aca388a2c1c9010b0e160c2c5c3d10a8e442c04045879202067c4214583834624da12dc1b9036a030412d457d9d9223d2220c565088215f40ce88831d2e211a220c5650bd216040ce88fb1d2e11022c0c1a3126115fe0d188a68afb068c447457b8a2e41943ea457985621c1a195c32b0a8d15de0678b8284b70e8412d452d865214b409c8e408aeb14bc36940418442010410d42bd8cee0af418a4573874a3cd22b8c2a920e515be29c867b0de20f24375456b812e05f22a6c5390a9909e61e0827882830c7c0a0454d82a21a2a295c2930a99132619f84c889b714ac26d41078666041a11ec36b04790fb637b83ec86af17b454942c7870e0b1a11ac23f046909ae1358b1c855f0d5c157455d8526303203dc2a300f515361c78af483a716240e94509869630f21bcc33f178108f61bc823c89fb14e476e82310879127e378849e89870f0c37c9118897f0aec0a48f3689570e8c2f9906687070e54255437b87920dea169c3a105a5069e76583832212069a255c1b9036a13621c1c3810706211a209c4791cf106fe209819b037d104e563885687bf195c733416d9eae05b21e8c05d0a8d0c2644f88f501aa180c2478cd086033a5487542ff8152311a17ac2270c063ce43c542e7865e12aa0dbc1b703720a3c0978bdb05090b3628f81b50e5638ec3618ad70c8217941768105031202a411bc4970a8102060cd8081037f067c40b41af818a0e6c12d4081810206fc4298871035e001c18041af85ce06bc430834b0d261a5c1668850810302040d7c1b516020f2c0d782368103157c2b880810cca0d2c17a81bf10a602042af85710cca0d2c17f43018baa216a17fc1b707bd02064388861037e214c04082cd10a20d2c35242cd863a190c1a98dbe81030d4c04083cb059a0bee0d78704859b21c4040887510c2146c0dd81b505d20e6c22090a518490206438886107960204320864310a20d2c35286f70ab9020643888610a36157c2b882cd0cca0d2c16681bf10a60eac43883850d861fd417a8081069606fc42983ab10e20e14356856d0abe06dc2a682a30552213442385f50882089c59f8d6c85eb1a6c173c0951df10b361a981bf10a60eac43883850d5a15b42af81b703761b0c3fa8081063a214445e8847059a17d42208d6a859b15b42af81b505ea0be46a387790bea274a040c081051e15320dfc871070a0f2c0da81a310d606bc1668b01037e2182166c1b7067e132443281bb036a06bc1cd8b0105ce0ba443081050c82146c24d90ad0d8506fe438851b037e08de0d1886a837f06dc19f83cb035e018c43a81bf0fea38dc73986670a1243c442641bf90e2110461241939e8a148481741318a9e0bec04f8131035e064a0d4c69b0d3a15fa0c9c553102e06a441c413185f60d242bf83010ada157c261839f0bea0df41af82c1036e004c01181b506121a6c34a82ed1daa04c41d784a9032635cc6b883cf1a4e35245c98d750b0a1e0c31a86470fca1c2c0df82cd046e0bfa0c9c56d0abe17d404f81931b1d0c262b6855f09860e7c2fa835f013e06dc00c80231aee367c0c98b290ea63b520c9c193059a0c8425e43018ada130c1af809f0ace06dc0dc812f050a182c3c883cd0dee14dc34c86ea85f7077c04f81af033e0c22168c2b117a10b3e0cf8838834f0dfc1c0887c8327220c40e8321110105b60098023032504be0978879052e227a097c293052a220a04fc1bb036a04bc1af809f068a0ba471a816c8127069c167809319f50b3e18082fb1a91069e6ba82fb19fd027e16882cf034e04bc1e083bf07860ea42a38413013e0a4c43e888f071643c428b9040813f04bc1e088a7013e15ba168c2cf034e04bc1e083bf07860ea42b685670a8e0d3c306857f0b8a175420983d110f2229c451851705a1104e49b88cb0826225a1e8c57f0c02368c34d8da085a312442f48e3c859f04bc1e182cf127a027c09783c3078222bc44b822711960e1c0d3829307860efc4728843063e04f4011801902aa0ac41d48b330ef21da41688199020a287443a42cf825e0f0416788ad05ba0f0441081a1136e229a04fc095013d0b3e61c86af059d0d9e30280d521c10b3e09783bf0752151c1e882cf20d21bfc44a8e5b11c10b3e1678e5b06cd0f462a388c711821bfc2b54367897e223a167c8db034220920d3c12f07820efc1e182cf034e225449e88c711c222b41c384fc834f0d9c09783c307a2069c83481a11085069e1e88367025e069c83483c10adf068441041a7a1e20f441b381a70ad741a40d08822834f1ab409783bf0ad641a44128e97034e214a2b5c807025e0ea41588c1920d212fe0d0881c87a304bc1b38517059e0f041e183d1112e21f443c838b21e2201c71d86c51d2e067422043d18ada157c16785f50ace04bc791836707820f0c1e888cb113612fc52a43d1825e0f041df83c307520f4420944fd85620812209c38f0d5a239445782b10382089c78043d18ada157c2fa8567025e3c8c1e083bf07a20b3452a889c87a3432c0e04367859e151c09783c1077e0f0c447893711b6229c460893105620e2c10242cf8c8204bc1af86ff1881) (ReplayFast.packedGroup 6 0xbec1f483e70dfa23f428d847d0872124c21b8409100e22dc09d866711a243c410388a082f704ec0a287a5086623442588077067e05ea085c5f70cce0d52084c36f0216216417d851d02120f8c1f484b10f4a0f9c18c88fd0d5a1eca18cc36f0216216417d851d02120f8c1f484b10f4a0c3438c8902861b0fa41f386af0f65042e17d836f07c60fa40c3810b061a1eac3d384b10a360cac47e430d8a7e0dbc18c88f08217149c17d836f020a042c53688b685f70bec1b783831206149447742fb87061034235848110ee12f4422870303ba3d3c49f86ad0a3e0bec18682a5116112f629f892d03ba24fc356851f027e0f42240c53720510d561f483e507ce11fc1aa84d0886f0fa41f2843688d70e0c49083d78df614dc1eb440d870611ac20690f512411036381818f072e0f941f3840d0a92211424483190f5e1c4424080d5206e22c2235c3830a7e43d4496438387060dbc0a1846b11d50e0e381854909120f941f38382893f1c44405909a89271abc1e8446b87ca0f9c24683828883115400f443b891a01921e8c3e907ca0f421f0c05700321004260436f82860dbc36c909f092e152437e814308d60f8421d885c87c30ec4220851f07c111ae0cd887686df067c1b744418876243a21ec6d109a50dbe24b8523028620c4845848d06de211221dc48d06df0f941f3836e88730f8c1f487d50c863c1221bc2fb1ff910667ec84b088131abc1f483e7207a217a1f0c6af07d20f9c1f04331856a0cc44b743d185f61eac269414382861bf4204436f86de2dd21c1d09b06df17fc3cf4143892615240a1836f0e06067c47e436f8e06050c37b819f0332216448185270932150c280838307d20f9c23e836f11dd0e9639b84368707201c84d43758a4e150a1b7c0c31dcd050e0a1836f125214d41ba838311fa10241f483e70df610621c1c36f028624a429a83a486df0dbc0a183d1087210ec21e910b08820e0c48a44418a4e1ab41f183e907ce146c27987a9096212bc08286431c5222fc1d08f47217a21fc2448f49119910f61f483e710c611f44038b7510ee1bdc204443b8876151442c443b8a4e124c7a385490e0623c221cc4390b2e219a21cc5350f8d0f460a1819b07a20fbe24985231e8d0f462a288f08707149c2498f4686df050c41b853508121c0c415819b070620620a1c36f10821ab41f483e507ce0f442698145104e0fb4422814307dd10de406909a828721141f183e50a3e146c40c883509261f1c1fc85ff0a02370c6e7814308d50f4635683e907ce1eac387877b1012144c85e909b10890dbe1f183e907ca0f9c1b783d10872134c3d5877b0d5e2fcc5eb893f086e39da21cc3d107d20f9c0a288e307da106649f86af07df0ef41f0c77d09d10f461f483e507ce1ab4279870f09a604ec04b828a86df0fa41f28513217a126404b85490a8613fc1e8851f0a360f84269870f1012426c196836e87c304ec0a2817d067e1a7442a87e711a90f461f483e5127e426c404870f09a604ec0a2817d067e238a1d2c19b10e60e0e2938eb486eb144c75a436f924214dc75a432d8b2e21da195d10710b10ca60cf87a707c60fa417d86ad123a23f42588199020a3ea44394325a07613ca18cc3e907ca04fc26940fd8c8203f2186c0d507ca0f9c3ce8481061312242a44157856a055a17dc3e707d21dea178c3c520f10bbe03687f8859f3cf459442cd853611ea0e9c5cf038a1cb40e98439045a193400f426787023e3a12dc3bf054219e488681e306e2199c36b8284843b099c3fe41e18b9a01920edcb090385004e009852c837f004c27e41bb80260fba044c013011106e60098374836f004c1f041b5802610f20d7c013063106a60098324802b004c00a416d80260dba0aac0130659045e00981168273004c194413180260c32097c01305e103b600982ee8103004c10e407b8026078202bc01303b501560098138804f004c0764023802601ea00fc01300a9006601380138026125c02b80190026149c84540138026015c040801e8027004c2a7401980ae020400981bb036a441c00c82fb073a0d240d482e88033157c2b6801300ae3a3488385f5010200640118131110623ec2f48d9f025e06dc2a783c510520554467813d1a41027e24a80f88103004c746809e80af004c02b854f037d015e0098383013d007e2be8ec9059d004e15681b9035e02040b6856d0ace006400f80130c1e227c06d86f700ad06e61e881ae8027020414f888302da0f240d785370d6e0a3c00981b90032007c47d825b0bee0cac42b908d0fd5096e0b686ed035f0a8c040843b1d1a220c47a848f051e15b42b38019003e183c44f80db01aa180c184870d01d63a2447d41a78bd206ba0b7c3a5093d015e3018056810302042c5816f220e10ea0b7c43b010215b42af8e8d034e17d4220858105460a3c2b685670032007c307857f01b6180c66d816f035f123c28b8e3e8103067c0d78081220e06fa040c25b010106be764883882db0a3c2c182cd02da0ec40d78e8d0832207412d85650d92441c25e441982da06bc0d5856504b7077c2a341af82da0b3445583d1010105b61668583051e20a42ff909b100e202c71d87dd035e23d4247862f0aa6179412d88830bd223ec1d285330ae6030c0b641af87a2151c47d81af03be215a0d7c1b9036a2b5c3c585e5035e220a166c5830b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x1606378802e88c70e04231457f804e39822bec293034d15ce595865b003d15b634b84e480bf017c12945678bb616bc3064565869a08822afc1691a2513d627a8f54896b3b3425a455b8a722c1a25ac4b50c1d13860f884e08aab16cc11045538b721c9a280c4f50a0211ca2a7cd870a8e381430f8e088a8f186c3128e068a6718ec5c3452d9d461a542da8cb709c9105627b8a78836b06d420a45158cc610ca27ec49d09be01c431c416d8a5e05b2279c12f037d13a629c86f11695138e28b851913c5132628c851513b9130627184df029e3b3a25ec18316a912d6116825886f71adc114837a896318f46af44af8aae199435344a384b2095c025805e89273d7431e84c8890313dc7ea447d8be217b400f42d780020b5a235c3b107762f7a22ec45d12f20c744b9445d86420c8c525443387fe3e5a14dc4a30c7d021e1a3829b038a021c88e43d9829e10ca13ec40509c909361a183d90cae09f416e824d1e7910e60a79084886f127429484768867052c00c441d829604440bc4089803202244f642d1863e0b4209ac017001a04d220cc5ff209110360f1833b17e110261ab801e87fb020437443e9857600621f3c6031e7d0f961e290ce87c7156c7ca402b8c0200aa063c3a1018d0f467a187d6870739d43ea41b38c8e1f8c1c1400b80161cf207ec0fd0365002e07e800a870703f42aa436f81fa1c221aac38f15350b1e71d86ad058e3bf20d3c38f034d0cde28c89f686570f0c37c90d686531e2c38b8266864b0ec40f943198df241a2186c6430d9908e61df833504710a7614e8fd085f70ff4259410b8656007a07ec10b033a03f2103c1ff062d07de33f8675003d03f607e832901fa07dc48c82fb01fa0c6449c86af02160fa41f3851f040e1df43fa880d21e243243c588a911ba2244152839520bd0bee0ee893283ef042c07e81f7066d081e07e8319061a24e20fbc10b01fa07dc461810d0a3a0c6449c86af07d20f9c103877d0c861d8449986ff05f507de07e83510216147418c89390d5e0fa41f383930efa203487681f6863303f419288f70786042c18c893312ca0cde0cc883a86670a8c476432d812e0fe424a84508657128c56e431981fa0c64194c8f7064b066c08543198216147c35683e907ce1be43be876105f7042c07e8199107641a414782a5055622a444882738c060ee4139420787c60fa418684b483ef43c445441f39852099a0d5c6ff21a905ee1fc84951f3a11b20abc31d00fd050e08f82b721d206bc0a7808302ed042e0ab8143021605ec0d0815b0d5e041474b81f3035607da0f9c12103e507de0d188ee82f707dc0a1810b02ae081c17d86af143a04140d0817b03ba20d217dc1f702160684420420782160c64883815683ef07dc0a1810b02ae081c09081050d5e05ec74b88ee840f28747d988fc83ef068c085c15701fa042c41d80fd220e081c499410b81fa042a0d5c3e907ce146c7ec83e307d2146c258414382ae050c07e910703560bec19281f71246130c47b41f7865223c40fb81a1106d0ca626185170d5a0fa41f387b30fea07047468884864b24a426188fc85f70bec07e81a312650bee0d180fd040e067c41d420781fa165c17d41ab81fa24e40ab9107127e081c1968e97108a06ac48142078a6203f449c851707c60fa449083250c86233410387fb0f521172192c92101fa24e428b83e307d212bc3d487fb040f03f449c81c11d1a22620abc157077a055c07e886d07ca0f9c2ff87c510161c44247847e82af050c4338877064a130c42c4143840e0ca442c815702860cac43b86af061a124c21b83510fea04ec0a2866710aa0efc18a8361077e03f443689651f7a21cc15581c110910cae103832910b20f0c0ab8143065604ec0a28855066e1f0c43986ad086e199c18a83610df23162195c207065221640ab83d10d5a21cc37a8c348653081c1924157840e055c42c832581fa068c4364157840e03f4436851502ae218a184c149029a06ba103c14301fa14c42cb8e970186396474483091266246410388c286130c2418cc1a311f90c260d188ef040e22da17dc919040e3f1446142078d5a0f8c1f483e70a36190c192417b87c60fa41f385150831050e07e8143107620640bd8517040d05ee0bd8207a20e21020f9c1a3105505ee0bd88270d5a0fa41f281f3028a134a0bdc17b108a03f441d81a310560e5c5fd41f387d20f9c3d6417b81fa20ec1f283e70bfe123c0f9847e828706840a141578a2e0774439414381fa21b4085c19f1d2e23da084c33302ad03f60a180fd070604240858e9710ed042e0bd810b021103f607e81438a7e04241c1892d210e24a439985f702f60bec1f483e507ce11f43ce847e81fb0e0c18480fd028604fc422414382120e0c18480fd028a239c1df813b05f61474103833718b243e41b0893f02860c5207ec2fb0a3a04241f183e907ca134c1e887ab0d5a1e9c49f80fd095d0c2617d851d021212a41f183e907ca421c20e866709a210dc3d586ad0f4e0ca442084b121e60434464410b8e66042c20e42078e0604220bdc1090e060c220a1c6ad0cce10da084c36f021220ac18c82070a7e23c484f89030d5e0bec0a188eb07c60fa41f283e70a920cac3bd8493061a1e640bd432b85f60dbc28e851b10b2440447e431986de050c24688ea840f0dbc84f89030a7e23c435781091056) (q (ReplayFast.packedGroup 6 0x437c1628b6b04810ffe2378ed907fe1102297c59712bd13a61638784884331ec645842118e90046008800d02bd01a60348ed100a112ae7b28c7c830f19ec354400f801e2bb2003c00714ae061a1efc1610f21061e2c0818683db05340f6422b829213c20f6c149004d061e0c383df000e399c3298649074603142f985b30daa18441ab801f06e61a6c34e8095055208840f68007055212ac11583a3018a17cc2d98a0684df0a5413743df800e0e8c06285f30b66061c36a861106e61bfc77183df130225a44b8898f0c0a0a540c88951026604341548ce0883f107c03243a580de05f20c3c3a5030e001c4cc8a8f090f0aac16e43a5830e001c35e8e9f06e50bf61558fbc830f0bf40c383cb000e0dcc37883a485fb001c17e89fd0de20dca17ed07b000d09de1de86af044e181406a870705fa09da1d2c631151d0d7615d811521110bfe0cf8a508463089c4dd415d83520572105c20b02e2059c62f420b98de0594682400783560bfc11885b10a5e001c5618a8f1eae17fc5618a8f21d6203439b8095068e082c06780d701b2183479442ff800e28e43018007142e28e411885b1220e27841c6852f012a2b0c5478f570bca089c1498e45019e2844243875684630d7400385b109d22a3c11885ff012a0d4c17f817d02fe04941d280d700290e9604a835302fe045430b820b03521fa477142ff86a602545288a65077a441c4f08a8305fe2a1c0be813b0296053c0d48617019e0e940cb420782f205f408a812501060064117820689e3025472a44e982620d72243c48922290d760038a3906ba2a3c3008a17044e166a1fec33f1ed10d760038a390772285c113829314a2441c4f0838d09d2299415883fd0c0603545438f3f06ba1d8427887370f42121c0cb8405027619ec27244e989d2001c51c83b9142e0a4c2d88a870c06035479f87610e6e1e840cb813b036e29ec04b8e548b63001c4c08581a20e2c6a2b7c2931ef113ce156905e84630a8c04a83530a5e078c4768ae30432174c02781d5017e10cc11885db0bbe11ca219c5b7003d06fe24e84330a7206fc27986850c9e0b222b1c49515a1158629785b088cf173c00f4007800e441c1e5831085cf025c24a80f0836f1234233418b892a0fe4259415d88de11c420084570031001e2978297220e2c141d7815d036e066c4fe800716ea203c38a83cf0636062c7ab8b2b0cae17ac2f7801f03ee173c353418b86360f2c3c8819b13960c7404a8f6913a9001e883819b13fa0f2c3c8852f13ea001c7ab85eb0bde062c4ea814510be203439b8f29019e082e54b84650c2d062e03d82e6800f0f2c3c886550316033c84d880d0e6e3ca409d85a1054602541058065000e23b20c5c3cb0f22185c0dc818a836f0574883819b13fa17344dd415da20e05742b781b685932d8426041b783360ebc14b89bb01aa26ec378867b0b021b2c2b191190bee0d7c79f81b70ec204ec16444338cbe10ca0aed107033627d40ae89d50ac204c44dd4561875e0a5c1fec0d50c062e0c8688f3e82bb04c4883819b07961e441d7829713760f1c29786f10cfa3b6c19f85f701aa3cfc3b08737032e04ec5d1815c82630f2437886cb07fa04c41b08561025e08c400f45618de2192477043fd8ac218241fe4207822a015c0d48f9a82bb0f1c378867d02ba0af476d82071d3505b62f7816c898f0e0426342b9929608ac2bf421186e20ae410845f1812a3cea2c3c385063a0b1c7ac418b854617c2089c353079a36f2043c347010d031e1d080c70182062c30b81110b45021e04381130b0d196e05a802707b241fa1acc3bb028a19ac1ac8be310160d6c82942ff86b2438440380cf0e560bfc30b465987621e22184c33f061119560cd89d5139627d4328c2b1063a2d92326c2430c6606f47c54309861205f2325c601052a368a323c1051f5919167b98121061205e231dc75b055e1de225cc34b0552025431d42cd853e078c53f82cd067612e231dc1d3149918d60cd89fa881b020c00c41cf867e19f40f78095054638cc0f18a7f0432103417880d7039e006225cc0d901ae12e400c4631833627f230dc0971ca1021e14f8229010d06de2728481036e3a6a30bc095054603ba30ac13b02f91836579857f8226048c00c4087810e15fa2f8c33b171d179e1c583911289175e2fb824a8b9b089c14885988b97066c4a144c7898e43022e1c6010495170614a829312b116fe11385998c0a1662263c84f08c50bf617e8f28868307141a08b0f098e1afc79e45bd82b234022ddc0cf01ed16de1e281e3067a01ec5f8432f865e058a2d9c29f1cd111ee151847a865f0fac19745a783ee1392197c5b90c7a0a1a193c38b0af1073e0e7812e83d308bc2d3411781820aa419781c51cc20c9c1158117010a07a475941098cae042211cc2ad047116c637f8b7884b70cd412d45ad813203e22d5d0dd12b116a685187bc8b4f0f14789412b825604642d1c0d701b200622d0c33d0546078c04c8b9a87d3035c06c83e88b3f1ee43b0457d8c0615f22cec2270c02166e149859981aa39122cac19d1289164e0ce89528b170ab471744e189c2137a2a3c5ff0c0625aa0bdc52902f5074e1a481d285c3189c2a342d785c20b5a206c3c50819161e1cd8a6a86570e4c19542cd84520b32173c3c505cd0bd614982f4846b1ab411a426b8d5e09aa2c1c0a70031) (ReplayFast.packedGroup 6 0xf4681189ce873f0024529860d14090dee0d1819d13850d96294851108ae0f82171c12508021312126c351012a0ab4578847083830dfc0e042438afa284a0f0c7051b11070618e865882db0a542cc400983be002429d87910582110c1a140098346135400485131cb23bc40d584c8811f02fc24a808f01e1009624580648013077c0d1819d001200944f1853b0622448c0e040098656077c0044109814e169c06c81a921520062004c1a3033a002429d8311004a278c1c790db13c900261608393068a04247e2839305820d140048109a1da0d0a004c025033a430c26a85090012269c4f985b713e1002616090c30a1209340128009072613ca004c19d021205b40f0800913b105b60ce82f113fe199403281c107a21fd4054872f0aee0b9a084c9af05e22682012cac303be14ec2b083110f22068c0ce89e509aa277401282f113a2042428482270cae0e7c1a582b505d206f42ba85e5012a43c430082931422201c72284891d32033c1214025834606744ee83bd0a761e441a589df02da12440128ee4845f07044f141f785460d1c15a81e314fe2cdc626801901ae08bc23d41e99512051453341e18382275a084c34b073e1ad40f4810882db2cac32b839f02da15d42f5801f03ee0782094cb2b0cf62b64094812e84bb145c28c89ac83d30ad459b857f030a07a2108c2e304b9074635b83c90ba20e6c14f80c503a20d941bd41d1873608a414f80c5014e074412c8c09042200622d2d09b13c9029e11780d708ae02dc0534559892a3b9a108c0d9042105b62ab855902d91676712860a8a2b109c6f444b99a26133c6ee443781ee119407741d1853e08a41cd81d0868716a421b81ab033a0cac0d084b912aa43c44038e3b0686254c0e08341128112e674b84378a7616c21a1c5170a32254a19bc5d50445093621b827d0b5206840ce8343055612e42d28e6d078627e487888071c76093419b834113ed0d0e0d0819d097206ac1a189a90afa27da1a1c3430be112e674b894e886f09f42d4851509862cac21b82ab097110de7e28437033a16744d78663134d16767e281ab033a1672332c60d13fd16762ce857d13fd169e07b80f5010606a228ac27d0b52067474b81a10cca253424e84c312aa43c4406873710161d7c1dc861101aa0f9c23786db05d604ec20283570a2a169a332ce97098606840ce89550cc743c440687b9091e3b92330ce27092a025c04f80f70cbf06ec0be465583f601921e8c22705260f440e044e19d46138213bd0f1100e202c406875f0e6e09da329c1a30ca509f613e81a30ca90cde28b83368cab077c329c19d13bd193e045801889730d2c04a84b90c6229342da847c84fb068c2d4819d0a7616c40ef84370992123c301827d00c2279213ec19d03be035429d85b1086e277433d8ee50f7a1cbc74e846f090a04ec13e45c3892a025c2b845b78bd20e3c2e14257818a095a2d4c509034628a40ce8e971361142628485b685e3217c335814505e1142632985a5033a193c1c982ab1cda0da428489b9065626fc062809f00ca12442d48ee4813f025c04f46538c9e0cac0ce86530a2e3f144ce89bf071e436a329c653033a3f144de46538356193e0d1819d1f8a26d2324c9bd03ba26e2318c0951d6507860f086a68c1b145c0e0849120c917be2bf817e8b6f16dc0d0819d1d2e250a2dbc1a10346258a2d8c1df0f21166e14b89568b330a5c4ce43e785260f9a048c0911d1d16464f1857d134516063dc87a11c6214f22b7c1c112b1120e27684828ad3023407c411b8cba128408d8f8289ab0d2c74042f1a03e1352022c045007e03ba11ac387077208d2080c1e3078a0cf433e86871c6644341788baf025e035c06c81010ba6010400c40b98192056c0c8811106c22cdc05c42c98a722b6433d860909fa004a076c53915b219ec07682c88a5f05143358f0a88e30d342b282190ba6318a237c3b920c508f611e828487c314a41f040e5855a0392121d11504850b0e161875c81cb0aa415180e5051e28e41dc8a17000e2a3452885e9044e0bfe17f844187161ab4608442b8f461ce43b1827086530f1c33e833f02922ee217fc75d05890b0e1c586ad1c7610aa090c3f905863b9a072c0e50242066c74689ca82430a8c072800714ba28240cd89cb0bd20ebc1c2828f14560bfc0ad89710242296428d86c50fee0b12118c19b139503961188329000e0aa451282a3148a089c1918997063a29cc18d828f01ca166455140e5800e0aa41e3867d033627ec06185310b2e03242c08191029205341b0836300322ebc22b8f9b03fa0394353856908e10ca6003823108820a3c1bf800704620ebc1e787830eb60ca41518a448653001c512828f058b03541f342c388aa11bc2c8817a84630a3c15482a3046206440ad836106be0414162831d06460b0c507895f0b2e212c50f802d14410b0e0ad810503220d7c1b082a3075e0dfc14782c3046a0c8c6178969109600b452142c3875e0dfc1618235844e17a43568234858b08c41d7837f00fe0f3c3c282c30a5e17a411382c6858729040cf859a84630ebc356837f062208c42f4819b1376089c11ac2c5058608d42b74231875e0dfc1e787850bd20ca411882c68b37165c4b442718c060354138819703ae425a05cc01901ae02e2297ca1f033e14ba2c0c33f062a0d840c8444183363a344fd42c58d5a))) (q (q (ReplayFast.packedGroup 6 0x12745ab84df08aa115c27e801300aa16e47778fc282f305bc33d85390186000c012853b057a441c746835f05ce1bbc2fb81a1000605e44ac818b034e019414782f1892a16b20b7c003004a0bc40b782e71d1a123c28b853d0f7e38ec0d0856e85e3000c012910702b6041417381a102f200b44bf42e78342260a16cc1a10b290a861508335218e417a090c49502410af60c88790845f06842c94011802208ba12ac41b089d07fe18b82bd062a07fc1b0837105b2095209cc55907f2115409c8f9c853313bc23f427d816216520bcc1a312f9020e0bc817d0106015a001c19d0005094e2358a3d076629a205ec6df0981024604a80ee803718f478c400380063a5c00d40618c9e055200dc0950036000c129829900c2145c1c582ab06a203147e685e50d8a1fd4048872f0179018600d800304fa0d441ca82ab06320a641ea83a913fe123c30180d5209213b403042998036000c15583510632094c14c827d137a26fc28b838b018a3f3416dc5e5215d094e14c85a9003609f4001839505560d4418c83d506d6031404f8253038a27344e785170ca90a6600d82db000509f600d8487000502f609d846e809b185c1a981d9051602f407f865a8007000c173801b1d1a01340d1848f136a180c06a827d05320e2c28b801b1d1a14f42c087bd0ffe3a7436286c30bca19040c285630ca60a7e0db8064853315ec4ee427d80363a340d18003009a145c4e1827d05321ef485b42999d1a26d406a86031d3a06dc2e189da830b1adc29c849d099a052c0a7802b830a0f82001c2e700363a3402680c50056097c14f81d1013e0dec03281a3031627740768653065e101c6518d7f00061c843b2829885cf006c746804d0a2e068c284415d8a520572137c3ad04dd0b1628d908e83630dfc0d841018546040212ec3470c6107761d7836483b70e5417e418f8b5228aa015c233005502c61608342815f16140ed40038162000c057404d833a013400d85f303460e8c1b98ee30de21462026c1a313c5009637c90d4803706740158025009a063c00d840d135d006e0158025009a063c173825d0036426a08ac48308dd00ae026802503ba00ac04b835102fa389c08a824d892a0fe4090844900e206a2015c025081a06740268025012a0d341738009055a11c4145806f02aa0764032824d04461714053818f0952124433282c5052600aa162c60d0c910936027802903f2137478c402983f200a2047ce7b03a901360128e97009a023c0ce89a6811f023c0ce8025058a130c02682e7049a0d444d689a90af600b424881051c4e2692162c04d05ce09340ce89af135a42943ea424d801206744cf41fb870e436a0a4c65f02fd023e74b8024809b009402684c3004a0524047804d00120d4411c9027055a025423881d9049a14b4014822282930094026835105ce3bc415680950516198409d814b029e06a407c80ef0912033c29e87bd02921cbc7944149833a1994032409186a205f2047c3971d0501360128e9705ce009400482c505e21034778804d033a0d4404789f30b6e106422589b8811f0d443ea87f50e5e02447138097020a05f4016813b029227e47948137019e023a048c18b00c901360ce83511de227fc0fd8e27012e12540be8149026e013404841fb877a0efc4f5849103f614f44de87bd054a43b43978e3706c20d8c80c87c5019e17dc81942f1804a00241cf840d05e21066306806485e306744fb89d713fe0bc44f842c5804a1034778802500120b1420c819d06a2273c2db860d0b522714225c2a5012e100404f4419833a2732162c009033a0b12206c6f9204d0e7e1a88e27012e3ae40be80ff02bd0b9e0d58024858b273c4e389c905e22702121c15109e106c61d58f8480730cfc322400b807206c4005886e8317122c2bd4025831603240ad8111018606441b185970346009450991071432002450287d50ffe1ee420c840d0b46123c271402589b6062c883859703463c340ad8111020a0324061853105ce0b14121839f0992190c3ea87fb0f52138c25b83f31fca11b422b8455003217d4041806d0b12112c01244e38316165c0d184e2873f122424a80650af60e7a173c4db0346062c0c8836302b6044406491070186165c173840d00ca12241cf82c509c715ec121c24314690b1678682c51475136e0c5815b0222032406185a30c2d13262be85a888331224772440d9f3610340784365877a0ee451e418b833a062a117c0ff026d081e1518a7f0211062e0d189a306ca068c2478207019e036411784ed0992138c0df818b13c906fe1de84188317123c0df81cf0ca6062c4e88a3300c908be0d1822f100e169426d83b5039e274226dc22f0e62081c06784c5832e120e09d828b812a0a2a117c1a3134638ec11781310a110d760a4835c8317025c0c54333812a0cca200c1b902f9081e0d1819d0a760c441038365936a089c1dc8293091e180c16280d50905081e0d1819d0a760c44262819d034627941de84f3091e14242d2840109da138c2ff880b00ca4124388819508fe10142038653014e136c09283d9040e15b468e4185830a0d92076c49d01d913ce0ce81a309e61b5428cc4c90a13006c2d242c587720a4c85b859f058913ce0d1819d09e626d44f2859101aa1bc466c44f3834606744f2853b0622131609889e30c1a1004032447b852609ca200c495152d) (ReplayFast.packedGroup 6 0xc12544cd8a36092a264c55716b9131675d859c88cf1a9c7dc85d308cd130606a844a83db07b409241cd833608a2085c1cd021512de1b284ab8336106a170c2e10a9e18843148e1e89530d8458f449f875e12661c29094892317a4138448f82c601cc2aa448b888a010c201400380062efa072c00301c9001e0018006890f000c56f44838006307223fc003185d11c60018a6e88d7000c4af44558006280a225c00312d110ae0018a448837000c4fd4419800628ba209c00313a910460018a48881b000c5324407800629ca1f6c00314e90f9e001898e87c3000c54143d1800629021d1c00314410e7e00189f4872f000c543438780062a721bdc003153d0dce001898086cb000c546435d800628221a1c00312e10c560018a58861b000c52842fd80062972175c00314bd06b600181ac85cf000c4c942d9800625da163c00313310b0e00189508573000c4cb42ab8006283a14cc003144909c60018a1684ab000c4d5424d80062782118c00313f908be00188688453000c4e54207800627ba0fac003137507ce0018a4283d3000c51c41cf80062a3a0dbc003154506760018a4682f7000c513416f869229320a0c003028229f4246817b1512101c546816f130604fc24b8ddd18b6344a0b7c003151a05bc84f8a9082df000c0a08a7d091a05ec5448407151a17fc1de81890cce19ac533833f093e06dc06a8497147605bc6ee41898dba2024405870f0e220a64268417b800614fc54641798d122bf20a0c003151a148c0018a8d09323d1c54485430a6e2a442ff90eb101a000c3d887370daa2a3424c8141150a126c0bc8983027e06642698f2913c62a542ff84791bfa39ec74280c30a8105e60018141150a126c54684990f621c4c39b809702f23ca406780f701e20a3c0bd8a670cd6135c202844f0b8a104a0bdc0a906120cfc4f1817d02fe14740f68105171606220bcc4cb02f5050639b84cb0282025c0bc817b827639540f4417980062a3424c846f1e5228ec0678a9682831cdc4c1813f033211bc4f18a3b025a294c0a085a114cd053635c86bb003d04960e2839b1cc20ae47dd40f386be3f2a03fc003002229444f08a3900fe000c50b82270772001c546851f01aa0a4c2f482c307cd01fe0018a87000628e406a83b901ca180c062809f14f606dc3d187390989015e001801114722a1c4f08007151a147c5288a8f0c0243c42db88071016285c71d8711018a394c3ea8641150605ec53d80d5036d00460018011000e18d400ac003002208c4001807f0022015c07280f30792066c00183af13ea275418e82b1029a0c4411481130fea1f544f7809506a6029c062817f02fa185c092801482270514089414d828a0ac418e82970bd2161c13382250f06044e397876d02f103ce001801100fe0ebc1c2819b13ea27544dd80d5063a2e0c14a819c80ff000c008823100ae073c00180570cfa0cfc00880e5075e01fc0cd89f51376180c06a8295018a027c032842b036d01fe001819b137607044d540578006004400386350006004402b82310336000c4fa89fd0ca2275202bc00301ca08c400180070e0a015c001833f033627f45ba88071c761f544f780a7012a391c0aa405780062efc30881131b45004602b90bd0a420fb40084057936e05b40cd805701e627dc7a4848903e5015e4e789ff052e0ebc24b81c1137e015c4f9807f063a081c4ec4057814e148c24b854309fe05344ec831d0d9a19047c1890500ad053619f814c83830ebc2f48297044e09cc163875c81e70a5c24b80f3038207d424b81f3040e275a0f9cb75100e38ec1d881f3063617fc14b83810bd23d2418086c1091a171432080650d4e025c12a817c83eb08cc2e68b75137a26cc4038f491c76123404a828b04561f54032824d137103ce14b8381139a17a47a485ff091a092c18089c50a36171404b80f3138d053624b835d1e8a020c27f814d07c105b60cd816c80230764008828a82db05b453089a882db26dc24b81f502da08bc4d6416d892e05b413884970ca2298410389a082db125c0b68271845e26ba0b6c4970a92148c2a184ff075e1944530899d02da268430080d521e20cfc403880b101a38ec3af87110e6e1f540db8271134e01943478b5e83eb0ebc4cf89cf139a0f4406283850bfe201c40582371c761c442f28c250d8213b428d8641138e05ec4e2848d03e909f60368fb0845f02542b841ab8006282451287d5143d069e0018a09144a01fc50f41a38956068c6fc842d1b95068e2188f2681130f6400c808909ca05f42088416823b000c08e41a187560c320cec72f1c9505e65c18b97060505be0f78ec081632c8c3614009945a217c51e4003834606740d38003035605e4058816f05b20a74004416f834205bc4aa838b0a2e08bc0b78955071602c428b82db00a508be86d894081630684058894304fa179c0b789550776145c35690f10c0216dc403824b05d6179406282ab072a3f3412c8339044a15e44a3417982f206ae11782790342000c74681ab0b56069a117ce971d1a000c0d581a70a2e06844b185b712b106ae0b781a11309069e0d381ab000608ba0d5c1ab02f2069e74b910700060b9a029c0c500a5062e1d085b282df05bc012853b000616c20b7c1a3000605bc01281a112d905be0b7802502f314ec001879082df068c0b78179002719ec29c81810d6e)) (q (ReplayFast.packedGroup 6 0x1482094c49f024f0c740e640e38a36147c10340bd800203940038013017a038c015819b1d1a104a08ac1850179038e33d83c70ab6054419f854d092607fc28640bd8986004c74687908057004c0008539098619ec35b802b06e60664126809d87420af2015c30d03d200ac1f087d50fea1cbc08a40138986004c0f48271044e0ee4000830d000e0d9421785e905fd004e071802701c6027400083af0522089c09180bd05e617a42c383430646004a05ec0e3017a067c16c40bd875e0004003809d01c6048c3568227052219ec1e3855b067a02f42f481270eaa1fd429587d71dfa00d40cf8fe8824f17dc505863a8247001c075c19f0571038e003809501d60a6407183fd080d03ae261842f06a6000407280eb06ba090c6b7831d055503ae04e80e305220004075811f846a0aba075c09507fa1042071c09d044e0a441a98001000e282c07285390cf60bcc6b7831d01c6165c0e640e386a6001c0718ea309c230842728f6f09ee142c0a784211d6e14b425740e3812a0d4c00380e504320c542b781bd20a90276261802f0002001c215809d08fe115450583af0986072421785e9212902f6000809d00260d0c157846a80270ebc2618335079e1e1471d8007000202f41ae83150026118a05ec00700020abc0d281a7002605b204ec1db031d00c6868846e804f067c23540018692052c01890b50296130c33d80010252027408f82b7012e103c27c8027033607d414a856b092a06a409d80f908de0aa439a816d0ebe09ca013c11f000e0d940f4824d01aa0bd428b82710e620e6c15480271c76420c251409d829600c626187910296130c1ce82bc8003000429c817915b2181c2b98b2b025e19ec2e986a68003052c26180010b6100be2b6844a803700746d740018002048c093802f0cf6006c34d83310a5a052c0328539098619ec2e9825d080610bc01886ef1e7a08242468d84806314e405e878f0829006e3538fa1012a068a000c0650cf6000435382e51f42025400d821e8003052c0178127023e0cc429c84c30cf614b434d809d0dde0db479e800100ca097404a8209085e05dc018409d866200bc2968123024e0adc29c86e3017a2b9c2d7878f0c1e141c28584030bc2038c16b8af701d60862017c06502962cac29c84c30cf61adc017911906d20d7c1b6849d030e16bc00f85df16ae0af408f840b012a3e840bb809c893b3c54351414b8dee3eda015c49d09fa18e40a5802a8a67129c0f3801e89b317042cd42e185c2153c2ba854f0c3a188c6ce448f837605aa22cc6fd000d059668c81651905017e013805e803b157c63e4017803a005c06d4431829203e20d1c1a30f9510967cf848e800300047fa845916ad03a60be813b01d205b467b8447084a286a1c1c6fd21360e0c0a04425892e030c0788105819e15c2074c17d027605fc08284971e5a152473b8a1b0dfa15c484d8b8b0282033c403851f01e21cac82140e3811a021407180e90b050eb616c831d06850a9622782a4855f17a41d642058c0243c4102829310161d7c15744218d4a14cc35443d18332277a00cc2a300310a96152806486130394156812d0a41076e0cf844b033607d401c83d10faa1fd439782c101ca0ebc04a84f1061204ec84c80ee8393147c0fa851b0b2e0f4205ac0b5055239b41b582a905d102d61a88ea707860e5487680030c2241c4212809506d60da40ed82a91d1a071c0e484310aca3a8c05a8495018a096422f842100c902d615480f901ee02d457544318b9e1a540bf817d01fe04dc13a8408884b0d44753836b072a0aa426c43c58336050219ac385071e09c2143c203050d0ba60628e60847b0f24097823c821715cc08582e885970d8482f426384c60d920a6c70302990a967758431084a31e2150c34d0ed5099604690048033029c48281a90ad200620a6c2a50a95023e0a682ca8083023c1508040811f0cd47d14041866a078c1e2826507820a941ea8e7106c6433c34a821b0082023a2bacd990c32366a1e2c339078915c651f909a8adf17a417e43c5878a43b41b08af882d334346d5816918f10c8e190832308210b46186836507c20b4420644e98d5e1ab40db407980f20f82226c5d507f21132231c5e9034a07d41148323075b0eb411384e908c511de38280030c2211da10ec21d15ad14562f28f92884b109463f443188621452031c0630e0915b60cf81e88ac7067c27945619b6a059c68c455989ee3f3a2abc2d5046d15566ac8d67099e33e229ec97f0336253a277cb7509dd14ee1dc80d5161a065a290c1e90a33066c0fa45178c2a11ba0bbc7471fe2005c006817d02ee0d2c09b45098006388227cc3af077207a2279c5ff0c0628f2277c19b137d07760ee819689c713e47a544df8a462dfc84e442f885e09c414a8454831319ac0c444dd88960a4c23544db86ca0a5421544d386ca106c0d282b888ef368c217845502f6192c138442f85260a5c0f44429a1921032211c5ff04611086210842f0852108c6eb442f9bea10bc6e24031806231a21aac34b0bdd0956003829882db134c1aa894104aa1c0c37b86fd134626bc4d68ed716ea17fc40687370a46427424b84ff0a6a26a40b6834b08ee269c28d824b0bca150426b8a97133a0d9c23789a1027613c226bc0dd0291134e848825486ab09540cf902513450c5617e835506290cae19580e489a3) (ReplayFast.packedGroup 6 0x106c1c590f10d5e0ecc4038809101a1c1c3b78737060609a4794411382260da411882350826020c0fa83b3000e106c1a283dd21e2202471b876f029a02d4161821f0606075c0e288bd0d36086a0a6c35f06d205b40bb82468227044c71782288227044c003841b058608d40ff84128227020c0fa80b51cda05b4114834d07aa0e6412940838106095c1184083835a08d4209844304520ac40a6808310021ab41da877f044a1fd415683c10df200041ee839f0636044a12bc1ad029a429404141ad829a0e2c0bb829d0451053615683c107a6106a041c23508261ab4041816d016a40d4161829d0df208a40a68230810717a436086c50c8213ac07182ad1fa21ab412f82ad046a104c11480a7010608c418c81ff0585020e11a841305620f2c0a682c3035a0d44171873b0106184c09d83d9073e217c335852f101220141fa4235800e08d402081f4846b039411a825704b3094c0b64257872a039482f4253844e0a4c20d85e907720bfa123c5e90eaa1fd42958afb0d8108d67168228825f04bc0d38372843f04f420941ff8f221ab41c58199029a0094118414d876a04f418f82b101ca408c2b888071012033c06a87070ede07d4112830307822eaa065cd7b1b062c9c6354053a04a032c16c80070572014c2358e970586047e8668130819704c4029846b000e0ae406588071c763a5c3c582c2819743c422580cb04b5014e0298a570571014e1ca82e703620ab4029905f05b1014e74b82c30722031415682c7072a217c4038e3b15ae1794029825901e6112c1128605076e38bc1a140cb823e032c173411f83fe087c1568497029a047a10fd0d9055a0f5c0ac8013077e01041ed895d132a259c4a7851f0b6d07fe0ff87030195047e062806901e9032e08f813b055a12540ac804100d2112c01880cb08d507fe08f813b02b20efc0ff8495055a3a840208007058601a422584c1057211bc6608cd30e62189c7df41ff8a8a047e0ff84fb18b610ec09d81590082047c24b86fb0c22151c6f141ff89f6056462d843b0276379c24b811f823e010426085708383170426c896283631b54098c013213e047e00981c108d604c422583b9000e039415c811f0df20f0c75082c309820bd208fc0070572112c1b982910362047c1a141b18336077c1614131804a0dcc0cd82c303be11ac14b8131057217a407283c900020b9c1a181b102020b620d8c3af05620c7401581b1044a044c3c141c1802602765fb837303360274161401383fe2614163801312c22a540cd89548027087c4cd81ff130a0ebc16385230bd2066c14b89550382264428d84990636125c0ef819102b625cc09a845d06c2004c4b58f471e6619e20e0c1ff130a087c4cd819b12aa0b1c24b80c303be3e944b98119038200644b5421f83fe26140cd910712a907fe16384970a921c0c16341db98d22c9c6bc41cd86be3db20d3c12f081a0c7c18641a5897238020d0cccf19962d9c66a418f9f3e0fac07b40af844e180487588071c763a641dd86af071e16dc220852b0fae1c1c360851b006a18dc0574031806211ea0c5c60106b1062624d814509f610f45c1418589f606220abcd031b56133c6db40e5855a001c0ab80e5030a3f1425b4185800e055c07282b9030a077c00384d2830b001c0ab8e970332106a0abc2a902ae17a40bc82ad04e1055e0bc818f055206140bb81570a361b143fa8e37031609c4878832b02f5062e0c78185055205dc0ab851b030f062c3624179830a0aa40bc85e9031e0f2c154818502ee055c28d86c50fea061c188418f831e06140cd82a303e9063e15682a303d106160ef80e482af0394156818507c2077c0ab4185855a0394003812d030a12da0c5c7f5030f1d6c23d4185851e0aa415182ad01ca04b418483110f220d1c30d860301aa10ec3864179833605b20bbc391071e05b20abc19b040d053e6f78dff083e37420a5c55701d9017e154805e80cb10d40324127885a0192092c42700c904562e480648213171c0324063800e018a076c49709bd03061a38124802b0f2c00a40118796004204dc353013502f61548256817703040c540b39ee2094a044c2a905a501762c6848a808b0174003402b8756161a011c00d05f5004e14982348003052c26180230f22090c26180230f2200ac009800101ca130c07680a701120c3420683e1076a1f543fa81d905161cbc09d83d9032e033c0224089802603b401180010112049c0cd8412811302541a9802b004600040e6819b040e104c59d82c4804700ac0098001098602f40848115011202ec01140898002004c05e84c30056042408a867b06a6107404480b30045045600381151d1a067c097834308d60f9c0d082d8825f0c8c1d64129a176088a08ac2d106e5042656c86070a7219ec2cb863909fa392416440bd8202004a015c013020200ac003801309860d9400082fd075e2b642fb85390792039433d86b7023a101c0cf82b10572031c14c82670f061cbc74e876d017a065c18180cf03ae0a0c1b18190817b04ec0ca84e5048e120420284bd090a1224084402b800e130c25b4013800e130c015836509563a34009402b8026000407285390cf604a4377802b0742030406684b509ee154a015c001022a02f401583af0a320a540cd822902ae081a094c0010026045405e802b0986039406280f30bca3a340718129052a)))) (q (q (ReplayFast.packedGroup 6 0x28542df82a3146d002604d806900120ab40578009033e039401a8527217a026c03482ad150201a4156809b151617fc1548a150282025c1c784cc815f067c1e8409b8a7e0392038cd0d1a26049462e40698012067c15180690136002415682a9051e01c204dd09f01c901c60cc816d136a16fc4f2406985460024038819f027e132c0348097013501a60728527055a0aa426484970186056c8458bbb09e601a404c8215082e1c7c68f8d0f16ce3452034c009055a03c40b084f300d2059204dc0e5088e0a8c004819f055a13cc3088e0e812f03942f280c3046d022e061812080e326dc0724045833e002201ac0e50dfa439474440238a4a0392004c00901ca008c84f8013006a125c06185410552077c88384c90bca0dd429a815b051e42c42ff843b060204842e281351d560264152403581ca008c1568497220e152406185410012179484f801303be0aa4147896d077a17fc1c18803006a25f2011c00901ca025c00482ad0046252403881410a3e0aa44ac804503f625b2038c0090046039424b86f300260ab415489592136202c3af847b0546258a011c0230012039424b819b220a254a011c6bd0552066c0b685e9004501160458009055a0aa404d8959008a01c204dc0090116066c154816d0bd201144a9408b80120ab415480e5011601140cd814112b20a8c28f89630b6e025e84f801281170114011c0090546250c154816d051e254c05781308013008c0ef800880e317a40a0400981ca125c84e800909ea025c05b80bf09aa022c06082a50baa3c42004c0e5092e427c2a484d50116025c23481a30b120aa434d82090b8a179406f80a90a463d1c147834b008a01c40be8f3d15c23a140fe81b9051a002440587dd087618ca004c2ad02fa04ec154809b0e5e11bc004409b855a02cc0be813b05521d5400480d508de434407282ad05520a3c06c816d033603a2004c4ef1402002404d40d99e7e445c279409781ca125c26a808b0a463d1c15480d88117039424b84e30a46039c04b808b08da0b542a040d98a8203c406c800f02961754022844f09923e1a06cc0e5092e03c405380d906a9038e7be817c818342d41a390a10afd026e5318a8b142a09dc51b4071889212cc22880710d4205f2011c0e50a46125c15484e30182025c7a38023178e17541528ea50135030607284970a92427c84e85231e8e0ab415486d9002203042e280950546084c27983f102fa05fc09d80ff01c602fc09b869b0dfa03a40c9814108d217a470740e3855a039484f84f3092e0a3c2a080f10bca033c0ee8b6f0e69030604a80e50a46125c7a382a518b60a2a043cc811b9a2c9c6f5408381ba123a030c2ad1ff501366bc8d85024e31a2016c1730f2100ae5938c70804b1e44012802b020207a4083833f027603940f6803104e100ae0008025072e001c1b28015061a00ac1f0810d005900ae33e8791000201fc194833f03de029c030402583360056012802b02da020c00a80e5009a03043c84083802a001c20d80e5045201340718177000208c484d88071c761f54103849315c604e2026c02b018a05b200ac01502760094126819f05160b0a00ac413010608c400a853b03e90056209808304620414012824d0826067c1618015073e00ac026816c802b020c1188025049a001c20d819f058600ac0b684cb06ce005404381f48107009412680070836067c16180e5005605b4000839f002a07441a581f501aa071404a8b01066e0624103402b810608a4015841302ee07dc012814d0462044c1264177804a1e420a6c0250f22020c114802b082605340fb81f4829b020c114802b0826041c09d8030822717340fa4083804a093414b8233000e039420d85e901c6000404140e3858200941268011033e0b0a041c0250e0a108c6cf8e871b4500ae0158007083500ae012824d00560c74114832105860c6c2f482970702039404a84d501c61b143fe87590fba020c0fa811301b2035c2f74113812a2a5c077848901521932041c5e9070213540718186805717a4012824d052e1ab41d58381045e099c24c87830f0a038c28d875b1d3238ec360802b010607d415782270a561de41378585056617ec2fe81b28107009412683ab04ce1e1c3ee87831c6e0a5c0898025049a0eac13387831c6e05343e2808304610536211808395b20094126819f0586009412684d5002100ae012824d0bd20eac13387870fba1e0c71b82970932038c11781d7010607d40158225022605dc21181d7029905de012824d0f8a08c40a6c3c902f20a12089c5f70c5e1f14316848904621714304800108760fe45544035824210ea015c22f004a093414b85e90756099c3c387dd031a0e043c28e3b0d823a643c184990a3613b4356824500561de412080350566161408985f90365044e0c687b506de11d2041c2970bd20eac13387870fba06341c087851c761b0474c849909da1e0c35684c7055e089c29580350ef2161415981c30e7a0dbc2fd85d8804b0ab4012811306360f74118808303ea1bfc20d90f1100e38dc71d8177045238bc1b4814d117a0d0432e80e282ef08d4209808303ea0ecc18f855d058602d40b64113846208d4209808303ea044c1588229000e106c1a28e2f21e20dac71b82e90299044e0898229010607d40bb80b505ba09620bbc113045208c411a8413010607d4161821f000e) (q (ReplayFast.packedGroup 6 0x18e34a800d042e00240318087077e0b2c1894087800e00943824063802a003404a806300fa0664003811f0571018e00a819905b10136004800708ed00de00384b68057340c3508d1c801b01340064017800e0954149842a801b00ac00686a1002e10bc0754017801a001c00b814106a6048a00bc00d0d4200ac18d80370bca005c00a8ad70fea38dc03181e921e2073c2c4879104ba01fc3c783570369018e28f849f052a033200bc589041a005a01bc20d017900ae006802b041a02f4006820d00560024003803704aa01340a082971a521a846cf823f096e030c64f404d869e003201bc00d006e0d4c1a7846b033e09c201bc00d005617a470a86a1001900ae2c48009041a00ac1e4803703ce08f406284a90d421a7c77040378012001c26483e3047900ae2c48009000e00ac71c85f50bba43f4026402b80560d3c013402b9e9a2fb2006c02b006e002410c800d0b12173c03182510492093c0e380ef0b4617b423e843310360f2401340638012001c5a28b6907c6177411e804d87ca009a015c037001208640068007009a1754015825108ed00ae2b380070e0a002407c80ef1fc2117c052802b01ca07a430081ce809b00dc0268eb300a1013601b80090432003421784370baa0004177804d01f2117c00780cb13ce077c03180e30f210136004846508d20132040c311015a033201bc0090432003400383dd006e2d145b485dd21fa1be40038e97002a002421b8b450bca17142ea8003008a122407c84690292013426e808304150116003862b043a1f645ad81b6806f002410c800d0bca17147388ea704a23acc5fb8bcd0752175407c80ef08be159c2448fe10006001c27480091b2218ac6e787d90fb6011471b9023036e0bac0ce83ed04c20c9a00bc007006e08b4044400d80120864004800d03a6003400480c501de03e424a80171f9a03cc746858f038e173c04385b30b460d8405b84a70a663b840408275028e140437540b7804e12fc3c8408780a2009c30880b108110146746800100a1005e00480c51f9a3a342c780070e0a1a5434d800107ee071c00b805180fe1e4200bc5a306ee14ca006c5d5001a077c004801701f203dc05b814900a23c6c3c840518012036c028806d0f220f7471786950225005e00681df0012001c2448101002e021c23b804f00021092043c009000e0f741c98e2d0d2a0f541b4836b07520f0c00186111fd6173c0858163010e364407482930bd210aa00bc0091fea118472880ef1fc2005c3c883dd1c5a38bc34a8b4102270f0c27280030c22082c0294101801a00240e581011fea1184077811b0b45040600681df00123c6c0278ec31fe20cbc25280f18002009a027c007010e12dc2f48310801b163c0048007009e0754078800d04ca1254761816b02fe021c15c85e908d5039e15582930831031e00480f681770bb438f82ce816319dc5f84091801219e41f48b8e8117001c1b980e7072d00be24981510ad5009e05c802f070a009c00480070e0a024423b86110116000c14a819d0392092c2f28625017a14240e2820d08fe36f2048c0070e0a02e4017802701220024003819b002a031c05885e91b3e1324064819102b63aec1af83630222168c14440b1816205ea048c02f004e0a5c048802f052e009c058c0072136201c71d819b002a031c06190e91ee606aa048c17b0336031c00a402f805e073c01380b9002a103400490cd04e20314048828b019e04ec2b8402f804e00bc2cb83e0805f00bc01381cf0172050c18687d502421fd2017c027039e103405c839706ce07a40638335005e0f8428d80b10c86077c186402f8b2e009e0138373023a073c206848300121e4408085711012033c06a876f005e077c097830d05620c0c0eb81cd057901c600485bb21c1009e05c838502260a5414b812d005e04044038e3b004e1e4405d85e500e104b60e7819f058d048671b8100823b04f42064113800e1c14075c0091b2d037e00484870b7902e600381410226005405c8fc501d502e608e80070282067c15c82fd01be044c00a83af036e0024382833b02420f3405c808a8243408c4078715000e050419283cf05320b3426d411d800e05040cf82b9022600540db8009023a0c943828299018e136c0454113800e0f12086d09b039d041e78880498012010c0244105819e0e2415883050cd6217c785880703ae09ac71d828308561e2c22a410196ea10a2078c2190442012c4f3408b8c22022a024c04901f103a60bd82ab08aa0e8c3028184819b066c0f4407b845a01ec78340718d8a144c066402b9b5a00ac6d3401b82d201c400d812502ce31b2073c3e104c60c32072c3cd0195037e1bf838b06c903666b7817118d103060cc80148167002407c40a59bb237dc5938c8e81430a9c822409b814a028423940979b9231f45938ddc8117000c6d1406983b635fa022cc65164e356a01ccf3d0b15008e0118e9701860024848849701ea033c29380cd142a441c0a085e903be293c0c8837d088e2a2c1de83830fe62a04045843a8047125c29380cd00d209b40458527019a111c034812d04da008c36c819f0089008e5508a2314b60c9418e8023007229c2034c0090186056c07c803f006a052a022c13112ba10ec7a440358012030c1784023833e2652004c04500d2026c1568009006a008c545403580d20ab404d828f0552) (ReplayFast.packedGroup 6 0x11e46c040258b96258a00bc009050d005600085230b5e1312008c001092e002407c844501d9003e3818000801b00cc000400780ce3ec2001c55118d90006008800302c21e447468015001e0034003800104f20502000c00104f2003a000c00302c20af41b1815b03be003c0538335001a005c00480070fd2015404582d107c200041f2851b0bae073a00bc00d000e005474b84910281005600a81990005003e007800d000600440f4804d00020e5c09f8030802300bc001400f801a000c0b082711d2e01f2006c19f00070024003800f00060dcc008800d08d60a5c09886d503c10036746800c80230034746800700060ae4007837308d60a5c2f481310daa002400387051cf63a146cf4003801a056c08880c31d1a14c40648fc50b2e002404f8003012a0d4c07782230442168c5758d2b1fea026a007ce97001b000c0048007001a003c19f8017010e00941bc8011066611da008c0b9002a000c0138011021a201c71d86aa804f000c004809502dd005e19f801500060024003804104860c6405a8017036e06740bd80ad037a444a00bc0b50082001c0138255002e16fc21540278a3e00247de837d00c202d418c8041004e11542f484d0804f000c00385b70c0243c41d18807101638ec38881ab065a035414f400f801a005400382b90262147c3c883bf00820ce422585b71d4e11aa006c00d001e04c402986d5004d003e00a800300120d4c04a82210446075c0de800f00520c6405a802b005a039c01b829302f60d9c1d1403788aa43340ce402d805600b40f9845508320674297835b131900b605682ab02f6062c1d1402b800e101c0db8387002e062c2154029801e00241a98003012a088c0de807f02de00dc0408014801f00540078029006e00b4008830d072e00ac062800900060d4c04a822103ca185c06780d71706055403c87308057003c1cb8145061a0ac41da800900060d4c04a822103ae088c138802b0f1500b600a800f005200dc0cd800f00120254001816f0a3e0d4c1cb82710f161fd43ff872f0e262e0c067861701522cec16f4029802a066c206400f8012000c1a980950442075c18c80b5218643b41be80290a3e003c15590db07d9003e004800306a6025411081d70632430c01480b5001e0e8c866837a801f00240018353012a08840eb8319218600a48768363078202d4111800f02f60bac24181450f160ac4015c7f50e5e1db45c18307019e199c30b8047025100a60038407036e0e1c17e82b10a5d003e004800710be201c4068e3b0e6e1e2c031835d020a2e0a006c00d0002009c1a88009016a000c04a82a10872003c0158223014e3cbc014402b86a2000c004809505420a2c111804b07b1003e0018009012a1592006c01502620b64007800d08d5003e00390cd0571003600382b90a3e0e4409882db018a0004013800901e60d3c7534003800e003400181f9001e00b4015803905720b641a181311d2e0e2c00a851f219a17fc2358515049500e6015802f9d2e0302015c00f004e000c016812f0002121c0ac802a805b00b40ef802e805b00340fc820100120f7434d8038801f00240078e2d001e00340f180030012011401680eb022e10ba022c00f056a00340fc82010d3638ac043400f801a078c0078045085e03ac00682030402000c00480070e0a03640d840459d1a003c017c0030f21003e00782390181003e86a869504720efc00681e30402000c00382b90262112c2f38205179a01f2001c05f001a078c02f833f005e003403782030baa01cc00285d300d6171400484f103b2135c18581f1015603e400780db08ae028c02280031d523a340f6805100ad011622f8fa108061a9423384bb1e123faa001c009067e135c07c800f09120764115804f0bca000c21780688007002411c8319002a000c022404f813614c4294804f00c204da037c05f067e0254004840101dd017e00681d9051603fc03781a9001a017c2da807b0ba61a6c145806f03b203fc0af86951d6e3a0c1b0829b003e09e400a83630276002418c820301de033c1408feb0bca022456b87f50e5e120c0cb4089800e15c40db407ba04e017a031c2ab028a0e8a02fc00d00be0794078806302be03fc0ec4063801a0804031405f801a080402f4063840605f202fc2030b6a0e9475b400d80c6003404a805f013a2fdc74683de80bf0034046820f010a018c2e9821700f6009c1ca805f0012173c1ee80a10d361a541bb847c80f7025403d8089179a1e42031c06321aa003410b8095012602940468009000e023c0488476811f003410b8095012602940468009011e054c341804d0b4638ca047c093001a025438f8f9903060aec047835f1f861e42047c00d042e025404980a50b9e174c1078007062602c434880bb009a023c0ad83a6814b19f41e38001014a0c5a049c063001a02542e782170ba6002404980270daa000409880df090e05642178d07079208f456d81a681274354031c0631d2e003410b869500c602dc34d8085012a173c2e98009000e1c14000843f02b2024c217823d06ee06bc1e480cb0199024e0048093004211c2066c6950d36001c1f182750c7e017457b40cb801a085c34a8063016e025400387050002056424381810b9e174c1b0837101962ad40978d028197002411e842f19f902de04a8007062e08e438283c70002029618982bb1f31))) (q (q (ReplayFast.packedGroup 5 0x15431e8d6080ab033c02787ed00a7007c0634051809e18f46a9404f803e00f4024804f0406354a027c04f003e012401e841f04063562027c01f009200f41018d5e804b3314665841f199d005e00f8009002e00940c7404d9bd6012e27d80ae800300040574049812e0124639841f18f1012604b8125024e370a023cf0305ee0be468d40458c5205d2020ce0d1bfa2d9c6f6403f9b5636bc20f8da4807b00f46e48dc316ce372a01ec03d1bba2ab46fc403d883e01d46f440239a6e107c69a40018046000201cd09f000100de1f78000806b052c0004033a04a0002018c0ed000100be2ac8000805b4274000402ba1160002014c5410001009629a8000803f125c00040198a92000200bc5430001004e2918000802309f407b400b8c3e37f2002c0050baa002a002c005004d002e000853f0002125c004801f0022063c0058ddc800b02640008015003e004424b80091f3e001400981150212189430f8001003e004424b85230012005c0058de11bc6379c845813108b2176c4c386111cf639f475d84c91bca097c02c80c50cd619a46ab80f501fa033c22981be800b000400a8f9f00a6007c0088497000a179400c800b1bbe085c1078da91a6e02f41e6823b12b10066000801f0022125c00480139afa002e27d8016800b0004004803d002a3e7c029801f0022125c00b84fb1bbe378400280250f1e180c6f14005800200547cf84970022007c00b84fb1bbe001403b85230012002c1f9804908d2017422d806501ea1e5c06785a31d3a128424285110bfe14dc009400b8002007c00a801709f63e7c00884971b82002c06e80ec8017000400884971992083c69b80850032085c06880d3032a03ec6d4800b1a163ccc673401f8002125c00480c301f2056c01f80f51d2e2a5400880ed046e00d416a8d8502560702008c01f0022009e0008497001203e407b82a5213a068c036853508d23ec4170401f813210ea00ac53f0001004600a8011087500560008497001202fc06180c5002a03dc2ac84e30a92427484f85030a0a14d4009843b095a17fc224844d07f611a401485a3004e16d413d828104fe178c00f82bf0056040c0ac830f0d360dda015c001026608447da83768053000429a805303823c246c840278002030c84e8535002e125c004801501ee12b421d844d213e004c2ff80530ab2033c06280bf0152168c013894912b225f428e8071213615c41c68975100e04ec3238fa6804f00045ba880d0e6e0ec42ff8009092e03dc067819b00e2065c0b6894702760c9415d850e802f014c29e4015818a03740008497001210ec3f683ef088a014c84f80130bfe005400b81c1197e) (ReplayFast.packedGroup 4 0x10c01a802901ea006400a8f9f012a003c0028013009637746bf86291bd1004e0068095000a007c00c800f08b200e400a8f9f0002002c746815b1b1604ac2b180408003002c006801300ba007c00085af00563aec73e83ff01ba003400085af0016007c009802b1d76017473e8017010a057408c820f017a18440198217012a001400a871f087e080c0048cf1171e2bfc00d815700421554023804d079a08ec506401b800200340058017003e004c0158015012a16bc75d805d010a057408c8033015e0012000c00d002a005c38f800d012a001400a801f0032003c34a86a10ac200040068015087e007c00481a50c42008200bc00b001a017401684ff1f06007c34d8018801b007c00480f70016007c0598013002e0a94083802f00320024350869b08623e0c00281bb0035002e00f800b001a0122005c031003e008c00587ed004900c606e80308017002c011c01f007a00360098016801701443f6800b001a11e46e1400d803e0144107800b009e016c20f80230076006434d86950d42053c6f880e1007d002e005801f001236146e48051012a0014027820f1a6e014c6ee810f03d600640178695001e0034061804a80a7002c3f680508017007c028803d082e007c0048d851bf216e40054051819e014a027c01f009e12c4027805100ea)) (q (ReplayFast.packedGroup 2 0x3c0014011801a009a003c01f0012001c008400f803e002407b808301f1003604c800080170d4c00486610003003400a8f9f0002002c00f8009001e11a40098ddd008a35fa009c001003e003400a8f9f001e03740d0800b08d2004c23c8df88027007c0048b671b0a18946fd400f8012000400f800b001a) (ReplayFast.packedGroup 1 0x1006e00340018007003e139a001c00d0016007c0048011000a006435080d9001e059400186210039000e0058005001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25490 : (runProg 6 (evenMask 217) (s25490,get4 s25490 0) p25490).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [27, 53] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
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
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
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
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h16 h39 h44 h56 h64 h72 h79 h80 h84 h102 h103 h108 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s25490 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3879,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1024 84),Z5420,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u102 Z1756 102),Z6588,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u56 Z2796 56),(R (R Z7801 u44 44) u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4322,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1193,Z5732,Z1193,Z1193⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R Z6864 u44 44) u108 108),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u65 Z446 65),Z4550,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,Z6130,Z1380,Z1380⟩,⟨(R u109 Z2319 109),(R Z7342 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3306⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5007,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1502 29),Z6428,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2529 49),Z7656,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4066,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1040 84),Z5494,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1821,(R (R Z6630 u44 44) u108 108),Z1821,Z1821⟩,⟨(R u56 Z2850 56),(R Z7839 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u65 Z221 65),Z4379,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1232 84),Z5862,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 Z2116 109),(R (R Z6985 u44 44) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3096 124)⟩,⟨⟨Z498,Z4671,Z498,Z498⟩,⟨Z1419,(R (R Z6208 u44 44) u108 108),Z1419,Z1419⟩,⟨(R u109 Z2356 109),(R Z7391 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3373⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z5090,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u93 Z1534 93),Z6464,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2578 49),Z7682,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4115,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1117,Z5567,Z1117,Z1117⟩,⟨Z1856,Z6666,Z1856,Z1856⟩,Z2946⟩,⟨⟨(R u72 Z287 72),Z4450,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1307,(R (R Z6004 u44 44) u108 108),Z1307,Z1307⟩,⟨(R Z2184 u108 108),(R Z7117 u64 64),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3180 u64 64)⟩,⟨⟨Z522,Z4906,Z522,Z522⟩,⟨(R u84 Z1450 84),(R (R Z6266 u44 44) u108 108),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2475,(R (R Z7550 u44 44) u108 108),Z2475,Z2475⟩,Z3491⟩,⟨⟨(R Z906 u20 20),Z5115,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1581 93),(R (R Z6506 u44 44) u108 108),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2617 113),Z7733,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4162,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1149,Z5653,Z1149,Z1149⟩,⟨(R u102 Z1963 102),(R Z6805 u64 64),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2990⟩,⟨⟨(R u72 Z383 72),Z4506,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1350,Z6070,Z1350,Z1350⟩,⟨(R Z2237 u108 108),Z7234,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3245⟩,⟨⟨Z565,Z4965,Z565,Z565⟩,⟨(R u93 Z1485 93),(R (R Z6374 u44 44) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),(R (R Z7612 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3542⟩,⟨⟨(R Z960 u20 20),Z5143,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1659,Z6552,Z1659,Z1659⟩,⟨(R u113 Z2720 113),Z7771,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1028 84),Z5438,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u39 Z1771 39),(R (R Z6602 u44 44) u108 108),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨Z2831,Z7808,Z2831,Z2831⟩⟩,⟨⟨Z176,Z4330,Z176,Z176⟩,⟨Z1198,Z5741,Z1198,Z1198⟩,⟨Z2030,(R (R (R Z6868 u44 44) u64 64) u108 108),Z2030,Z2030⟩,Z3042⟩,⟨⟨Z472,Z4570,Z472,Z472⟩,⟨Z1401,(R (R Z6142 u44 44) u108 108),Z1401,Z1401⟩,⟨(R u109 Z2323 109),(R (R Z7355 u44 44) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3318⟩,⟨⟨(R Z696 u13 13),Z5016,(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u29 Z1506 29),Z6436,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2549 113),Z7662,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩⟩,⟨⟨⟨Z35,Z4078,Z35,Z35⟩,⟨(R u93 Z1070 93),Z5510,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,(R (R Z6638 u44 44) u108 108),Z1828,Z1828⟩,(R u56 Z2859 56)⟩,⟨⟨Z247,Z4403,Z247,Z247⟩,⟨(R u84 (R u72 Z1239 72) 84),Z5974,(R u84 (R u72 Z1239 72) 84),(R u84 (R u72 Z1239 72) 84)⟩,⟨Z2136,(R (R Z7016 u44 44) u108 108),Z2136,Z2136⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z502,Z4687,Z502,Z502⟩,⟨(R (R Z1438 u20 20) u60 60),Z6218,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7505 u44 44) u108 108),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3427⟩,⟨⟨(R u16 Z793 16),Z5096,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1553,Z6472,Z1553,Z1553⟩,⟨(R u49 Z2589 49),Z7697,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4131,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1128,Z5593,Z1128,Z1128⟩,⟨(R Z1866 u108 108),Z6680,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u124 Z2973 124)⟩,⟨⟨(R u102 Z291 102),Z4463,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1321,Z6012,Z1321,Z1321⟩,⟨(R Z2188 u108 108),Z7137,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3195⟩,⟨⟨Z541,Z4910,Z541,Z541⟩,⟨(R u124 (R u84 Z1454 84) 124),Z6276,(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7567,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3498⟩,⟨⟨(R u84 Z922 84),Z5121,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1594 93),Z6520,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u56 Z2640 56),(R (R Z7741 u44 44) u108 108),(R u56 Z2640 56),(R u56 Z2640 56)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4169,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1160,Z5662,Z1160,Z1160⟩,⟨(R u102 Z1969 102),(R (R Z6822 u44 44) u108 108),(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z3011⟩,⟨⟨(R u72 Z392 72),Z4514,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1355,Z6084,Z1355,Z1355⟩,⟨Z2241,(R (R Z7258 u44 44) u108 108),Z2241,Z2241⟩,Z3259⟩,⟨⟨Z573,Z4974,Z573,Z573⟩,⟨(R u93 Z1489 93),Z6386,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z7617 u44 44) u64 64) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3563⟩,⟨⟨(R u84 Z970 84),Z5152,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6564,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u56 Z2749 56),(R (R Z7776 u44 44) u108 108),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3950,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1032 84),Z5454,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1811,Z6610,Z1811,Z1811⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7824 u44 44) u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u84 Z181 84),Z4351,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1203,Z5752,Z1203,Z1203⟩,⟨(R u56 Z2047 56),(R Z6882 u64 64),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u124 Z3080 124)⟩,⟨⟨Z486,Z4584,Z486,Z486⟩,⟨Z1407,Z6154,Z1407,Z1407⟩,⟨(R u109 Z2328 109),(R Z7369 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3335⟩,⟨⟨(R Z721 u80 80),Z5041,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1510 29),(R Z6448 u64 64),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2553 113),(R (R Z7669 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4083,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),Z5531,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,(R (R Z6648 u44 44) u108 108),Z1837,Z1837⟩,(R (R u56 Z2865 56) u64 64)⟩,⟨⟨(R (R Z273 u8 8) u38 38),Z4419,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨(R u29 Z1255 29),Z5984,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2158 u44 44),(R Z7030 u64 64),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z507,Z4702,Z507,Z507⟩,⟨Z1442,Z6246,Z1442,Z1442⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z7524 u44 44) u108 108),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3462⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5102,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),Z6480,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2603 113),(R (R Z7712 u44 44) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3722⟩⟩,⟨⟨⟨Z88,Z4138,Z88,Z88⟩,⟨Z1140,Z5603,Z1140,Z1140⟩,⟨(R Z1870 u108 108),(R Z6700 u64 64),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2979⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4471,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1330,Z6030,Z1330,Z1330⟩,⟨(R (R Z2210 u44 44) u47 47),Z7148,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,Z3208⟩,⟨⟨Z548,Z4916,Z548,Z548⟩,⟨(R u124 Z1458 124),Z6288,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2496 49),(R (R Z7581 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3505⟩,⟨⟨Z926,Z5127,Z926,Z926⟩,⟨Z1645,Z6538,Z1645,Z1645⟩,⟨(R u124 Z2668 124),(R (R Z7751 u44 44) u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4182,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1171,Z5696,Z1171,Z1171⟩,⟨(R u102 Z1974 102),(R Z6838 u64 64),(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R Z3023 u60 60)⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4531,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1359,Z6094,Z1359,Z1359⟩,⟨(R u45 Z2309 45),Z7311,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u16 Z582 16),Z4986,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1493 93),Z6410,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2519 113),Z7638,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3581⟩,⟨⟨Z988,Z5176,Z988,Z988⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6574 u44 44) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2779 102),(R (R Z7780 u44 44) u108 108),(R u102 Z2779 102),(R u102 Z2779 102)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4051,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1036 84),Z5462,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1815,Z6618,Z1815,Z1815⟩,⟨(R u56 Z2843 56),(R (R (R Z7829 u44 44) u64 64) u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),Z4367,(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5782,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u72 Z2074 72),(R Z6958 u64 64),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u124 Z3087 124)⟩,⟨⟨Z492,Z4655,Z492,Z492⟩,⟨Z1411,Z6196,Z1411,Z1411⟩,⟨(R u45 Z2333 45),(R (R Z7379 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3351⟩,⟨⟨(R u16 (R u15 Z778 15) 16),Z5050,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨(R u93 Z1530 93),Z6456,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2557 113),Z7673,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4102,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1107,Z5537,Z1107,Z1107⟩,⟨Z1847,Z6654,Z1847,Z1847⟩,(R u113 Z2921 113)⟩,⟨⟨(R u102 Z282 102),Z4428,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u93 Z1287 93),Z5994,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2171,(R (R Z7100 u44 44) u108 108),Z2171,Z2171⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z511,Z4707,Z511,Z511⟩,⟨(R u124 Z1446 124),Z6256,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2420 109),(R (R Z7546 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5108,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z6490 u64 64),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2613 113),(R (R (R Z7717 u44 44) u64 64) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4147,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1145,Z5633,Z1145,Z1145⟩,⟨(R u102 Z1951 102),Z6766,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u72 Z332 72),Z4492,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1342,Z6050,Z1342,Z1342⟩,⟨Z2232,(R (R (R Z7157 u44 44) u64 64) u108 108),Z2232,Z2232⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R Z561 u79 79),Z4955,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1474 29),Z6359,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2507 113),(R (R Z7598 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3531⟩,⟨⟨Z954,Z5137,Z954,Z954⟩,⟨(R Z1655 u80 80),(R (R Z6544 u44 44) u108 108),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2705,(R Z7765 u64 64),Z2705,Z2705⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z4314,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1181,Z5711,Z1181,Z1181⟩,⟨(R u39 Z1984 39),(R (R Z6849 u44 44) u108 108),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z3030 124)⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z4536,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨Z1369,Z6114,Z1369,Z1369⟩,⟨(R u109 Z2315 109),(R (R Z7325 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u124 Z3297 124)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5001,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1497 93),Z6418,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2524 49),(R (R Z7645 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3589⟩,⟨⟨(R u84 Z1019 84),Z5182,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 Z1749 102),Z6580,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R (R Z7797 u44 44) u108 108),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3880,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1025 84),Z5426,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1762,Z6594,Z1762,Z1762⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u72 Z172 72),Z4326,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1195,Z5733,Z1195,Z1195⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z6865 u44 44) u108 108),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,(R u124 Z3035 124)⟩,⟨⟨Z455,Z4551,Z455,Z455⟩,⟨Z1381,Z6132,Z1381,Z1381⟩,⟨(R u109 Z2320 109),(R (R Z7346 u44 44) u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 Z3309 124)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5010,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),Z6430,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2530 49),(R Z7659 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4070,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1041 84),Z5497,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1822,(R (R Z6632 u44 44) u108 108),Z1822,Z1822⟩,⟨(R u56 Z2852 56),(R Z7845 u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4382,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u84 (R u72 Z1233 72) 84),Z5868,(R u84 (R u72 Z1233 72) 84),(R u84 (R u72 Z1233 72) 84)⟩,⟨(R u109 Z2121 109),(R (R Z7002 u44 44) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3100 124)⟩,⟨⟨Z499,Z4675,Z499,Z499⟩,⟨Z1425,Z6210,Z1425,Z1425⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7494 u44 44) u108 108),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3375⟩,⟨⟨(R u16 (R u15 Z787 15) 16),Z5091,(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u93 Z1535 93),(R (R Z6466 u44 44) u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2579 49),(R Z7684 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4118,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1118,Z5572,Z1118,Z1118⟩,⟨Z1857,Z6668,Z1857,Z1857⟩,Z2965⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z4451,(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨Z1309,Z6006,Z1309,Z1309⟩,⟨(R Z2185 u108 108),Z7124,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u15 Z524 15),Z4907,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1451,(R (R Z6268 u44 44) u108 108),Z1451,Z1451⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R Z7551 u44 44) u64 64) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3493⟩,⟨⟨(R Z907 u20 20),Z5116,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1583 93),(R (R Z6508 u44 44) u108 108),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2626,(R (R Z7734 u44 44) u108 108),Z2626,Z2626⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4163,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1154,Z5657,Z1154,Z1154⟩,⟨(R u102 Z1964 102),Z6809,(R u102 Z1964 102),(R u102 Z1964 102)⟩,Z2992⟩,⟨⟨(R u72 Z386 72),Z4507,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1352,(R (R Z6074 u44 44) u108 108),Z1352,Z1352⟩,⟨(R Z2238 u108 108),(R (R Z7241 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3246⟩,⟨⟨Z568,Z4968,Z568,Z568⟩,⟨(R u93 Z1486 93),(R (R Z6376 u44 44) u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),(R (R Z7613 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3543⟩,⟨⟨(R u84 Z967 84),Z5146,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6554,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2731,Z7772,Z2731,Z2731⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1029 84),Z5441,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u39 Z1772 39),(R (R Z6604 u44 44) u108 108),(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7818 u44 44) u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z178 72),Z4342,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1199,Z5742,Z1199,Z1199⟩,⟨(R u39 Z2035 39),Z6870,(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3044⟩,⟨⟨Z475,Z4572,Z475,Z475⟩,⟨Z1403,(R (R Z6144 u44 44) u108 108),Z1403,Z1403⟩,⟨(R u109 Z2324 109),Z7362,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3328⟩,⟨⟨(R Z718 u80 80),Z5019,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1507 29),Z6442,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2550 113),Z7663,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4079,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),Z5516,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1830,(R (R Z6640 u44 44) u108 108),Z1830,Z1830⟩,(R (R u56 Z2861 56) u64 64)⟩,⟨⟨(R Z268 u8 8),Z4404,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u72 Z1241 72),Z5976,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2144,(R (R Z7018 u44 44) u108 108),Z2144,Z2144⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z503,Z4688,Z503,Z503⟩,⟨(R (R Z1439 u20 20) u60 60),Z6222,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2361 109),Z7508,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3452⟩,⟨⟨(R u16 Z796 16),Z5097,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1554 29),Z6474,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2590 49),(R (R Z7698 u44 44) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4132,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1133,Z5597,Z1133,Z1133⟩,⟨Z1867,(R Z6688 u64 64),Z1867,Z1867⟩,(R u124 Z2975 124)⟩,⟨⟨(R u102 Z292 102),Z4466,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1322,Z6016,Z1322,Z1322⟩,⟨Z2189,(R (R Z7138 u44 44) u108 108),Z2189,Z2189⟩,Z3205⟩,⟨⟨Z542,Z4911,Z542,Z542⟩,⟨(R u124 Z1455 124),Z6278,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7571 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3500⟩,⟨⟨(R u84 Z923 84),Z5122,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1606,Z6528,Z1606,Z1606⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7748 u44 44) u108 108),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4170,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,Z5667,Z1167,Z1167⟩,⟨(R u102 Z1971 102),(R Z6828 u64 64),(R u102 Z1971 102),(R u102 Z1971 102)⟩,Z3018⟩,⟨⟨(R u72 Z395 72),Z4515,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1356,Z6086,Z1356,Z1356⟩,⟨(R u45 Z2298 45),(R (R Z7273 u44 44) u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3260⟩,⟨⟨(R u16 Z576 16),Z4978,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1490 93),(R Z6398 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2516 113),Z7624,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3566⟩,⟨⟨(R u84 Z971 84),Z5155,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6568 u64 64),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u102 Z2768 102),(R (R Z7777 u44 44) u108 108),(R u102 Z2768 102),(R u102 Z2768 102)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3967,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1033 84),Z5457,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R Z1812 u103 103),Z6612,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7825 u44 44) u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z182,Z4352,Z182,Z182⟩,⟨(R u56 Z1205 56),Z5769,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u102 Z2067 102),(R (R Z6894 u44 44) u108 108),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u124 Z3082 124)⟩,⟨⟨Z488,Z4588,Z488,Z488⟩,⟨Z1408,Z6156,Z1408,Z1408⟩,⟨Z2329,(R (R Z7370 u44 44) u108 108),Z2329,Z2329⟩,Z3337⟩,⟨⟨Z722,Z5042,Z722,Z722⟩,⟨(R u93 Z1527 93),Z6451,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2554 113),(R (R Z7670 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4094,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,Z5532,Z1095,Z1095⟩,⟨(R Z1840 u44 44),(R (R (R Z6650 u44 44) u64 64) u108 108),(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R (R u56 Z2866 56) u64 64)⟩,⟨⟨(R u72 Z275 72),Z4422,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u29 Z1267 29),Z5988,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2159 u44 44),(R Z7035 u64 64),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z508,Z4703,Z508,Z508⟩,⟨(R u124 Z1443 124),Z6247,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2365 109),(R Z7530 u64 64),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3463⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5103,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),Z6484,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2604 113),(R (R Z7713 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4142,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1142,Z5606,Z1142,Z1142⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z6730 u64 64),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4476,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1332,Z6034,Z1332,Z1332⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z7151 u64 64),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,Z3209⟩,⟨⟨Z554,Z4919,Z554,Z554⟩,⟨(R u124 (R u84 Z1459 84) 124),(R Z6292 u64 64),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u49 Z2497 49),(R (R Z7590 u44 44) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3506⟩,⟨⟨Z927,Z5128,Z927,Z927⟩,⟨Z1650,Z6540,Z1650,Z1650⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z7752 u44 44) u108 108),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4183,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1172,Z5700,Z1172,Z1172⟩,⟨(R u102 Z1975 102),(R (R Z6841 u44 44) u108 108),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u124 Z3026 124)⟩,⟨⟨(R u72 Z402 72),Z4532,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1360,(R Z6098 u64 64),Z1360,Z1360⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R Z7313 u44 44) u108 108),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,Z3293⟩,⟨⟨Z593,Z4990,Z593,Z593⟩,⟨(R u93 Z1494 93),Z6412,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2521 113),Z7640,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3582⟩,⟨⟨(R u84 Z1016 84),Z5177,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1712,(R (R Z6575 u44 44) u108 108),Z1712,Z1712⟩,⟨(R u102 Z2780 102),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u102 Z2780 102),(R u102 Z2780 102)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4052,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1037 84),Z5463,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1817 u103 103),Z6620,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2844 56),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u84 Z187 84),Z4370,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1228 84),Z5788,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u45 Z2084 45),(R (R Z6964 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3089 124)⟩,⟨⟨Z495,Z4656,Z495,Z495⟩,⟨Z1413,Z6198,Z1413,Z1413⟩,⟨(R u45 Z2335 45),(R (R Z7381 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3352⟩,⟨⟨(R u16 (R u15 Z780 15) 16),Z5056,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R u93 Z1531 93),Z6458,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2558 113),Z7674,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4103,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1108,Z5540,Z1108,Z1108⟩,⟨Z1848,Z6656,Z1848,Z1848⟩,(R u113 Z2927 113)⟩,⟨⟨(R u72 Z284 72),Z4430,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u93 Z1292 93),Z6000,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2180,(R Z7106 u64 64),Z2180,Z2180⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z512,Z4708,Z512,Z512⟩,⟨(R u84 Z1447 84),Z6258,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2435,(R (R Z7547 u44 44) u108 108),Z2435,Z2435⟩,Z3469⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5110,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1568 29),Z6494,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2614 113),Z7724,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4150,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1146,Z5641,Z1146,Z1146⟩,⟨(R u102 Z1956 102),Z6770,(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u124 Z2987 124)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4494,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1343,Z6054,Z1343,Z1343⟩,⟨Z2234,Z7163,Z2234,Z2234⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z562,Z4956,Z562,Z562⟩,⟨(R u29 Z1477 29),Z6362,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),Z7601,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3536⟩,⟨⟨(R Z957 u20 20),Z5138,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1656 u80 80),Z6546,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2708 113),(R Z7767 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3827⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z4316,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1186,Z5712,Z1186,Z1186⟩,⟨(R u39 Z1987 39),Z6852,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 Z3031 124)⟩,⟨⟨Z406,Z4546,Z406,Z406⟩,⟨Z1370,Z6118,Z1370,Z1370⟩,⟨(R u109 Z2316 109),Z7332,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3300⟩,⟨⟨(R Z615 u108 108),Z5002,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1499 93),(R (R Z6422 u44 44) u108 108),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2525 49),(R Z7651 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3591⟩,⟨⟨(R u84 Z1021 84),Z5185,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u102 Z1750 102),Z6582,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u56 Z2791 56),(R (R Z7798 u44 44) u108 108),(R u56 Z2791 56),(R u56 Z2791 56)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1026 84),Z5432,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1765,Z6596,Z1765,Z1765⟩,⟨(R u39 Z2807 39),Z7803,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u84 (R u72 Z173 72) 84),Z4327,(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1196,Z5736,Z1196,Z1196⟩,⟨(R (R u39 Z2002 39) u47 47),(R (R Z6866 u44 44) u108 108),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,Z3037⟩,⟨⟨Z459,Z4564,Z459,Z459⟩,⟨Z1383,Z6134,Z1383,Z1383⟩,⟨(R u109 Z2321 109),Z7349,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5011,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1504 29),Z6432,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2531 49),(R (R Z7660 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4074,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1042,Z5501,Z1042,Z1042⟩,⟨Z1824,(R (R Z6634 u44 44) u108 108),Z1824,Z1824⟩,(R u56 Z2853 56)⟩,⟨⟨(R u65 Z233 65),Z4384,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u72 Z1235 72),Z5954,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u109 Z2122 109),(R Z7008 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z500,Z4676,Z500,Z500⟩,⟨(R (R Z1435 u20 20) u60 60),Z6212,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 Z2358 109),(R Z7500 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3378⟩,⟨⟨(R u16 Z789 16),Z5092,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1536 93),(R (R Z6468 u44 44) u108 108),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2587 49),(R (R Z7690 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4119,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,Z5579,Z1119,Z1119⟩,⟨Z1860,Z6676,Z1860,Z1860⟩,(R Z2968 u60 60)⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z4452,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨Z1311,Z6008,Z1311,Z1311⟩,⟨(R Z2186 u108 108),(R (R Z7130 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u15 Z531 15),Z4908,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u124 Z1452 124),Z6270,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R Z2484 u80 80) u108 108),Z7558,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3495⟩,⟨⟨(R u84 Z920 84),Z5117,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1590 93),Z6515,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2628,Z7737,Z2628,Z2628⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4166,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1155,Z5658,Z1155,Z1155⟩,⟨(R u102 Z1966 102),Z6814,(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z2997⟩,⟨⟨(R u72 Z389 72),Z4510,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1353,Z6078,Z1353,Z1353⟩,⟨(R Z2239 u108 108),Z7243,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3254⟩,⟨⟨(R u16 Z570 16),Z4969,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1487 93),Z6378,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2513 113),(R (R Z7615 u44 44) u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3546⟩,⟨⟨(R u84 Z968 84),Z5147,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6556,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2734,Z7774,Z2734,Z2734⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1030 84),Z5443,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1789,Z6606,Z1789,Z1789⟩,⟨(R Z2835 u120 120),(R (R Z7819 u44 44) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),Z4346,(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1200,Z5745,Z1200,Z1200⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z6877 u64 64),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,Z3051⟩,⟨⟨Z478,Z4582,Z478,Z478⟩,⟨Z1404,Z6146,Z1404,Z1404⟩,⟨(R u109 Z2325 109),(R (R Z7363 u44 44) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3331⟩,⟨⟨(R Z719 u80 80),Z5020,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1508 29),Z6444,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2551 113),(R (R Z7667 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4080,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),Z5521,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1831,(R (R Z6644 u44 44) u108 108),Z1831,Z1831⟩,(R (R u56 Z2862 56) u64 64)⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4414,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u84 (R u72 Z1244 72) 84),Z5978,(R u84 (R u72 Z1244 72) 84),(R u84 (R u72 Z1244 72) 84)⟩,⟨Z2156,(R (R Z7020 u44 44) u108 108),Z2156,Z2156⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z504,Z4691,Z504,Z504⟩,⟨Z1440,Z6242,Z1440,Z1440⟩,⟨(R u109 Z2362 109),(R (R Z7515 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3456⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5100,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u29 Z1555 29),Z6476,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2591 49),(R Z7704 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4134,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1134,Z5598,Z1134,Z1134⟩,⟨(R Z1868 u108 108),Z6694,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u102 Z293 102),Z4467,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1323,Z6020,Z1323,Z1323⟩,⟨Z2203,Z7141,Z2203,Z2203⟩,Z3206⟩,⟨⟨Z546,Z4914,Z546,Z546⟩,⟨(R u84 Z1456 84),Z6280,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u49 Z2490 49),Z7576,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3501⟩,⟨⟨(R u84 Z924 84),Z5125,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u16 Z1623 16),Z6534,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u124 Z2662 124),(R (R Z7749 u44 44) u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4171,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1169,Z5671,Z1169,Z1169⟩,⟨(R u102 Z1972 102),(R (R Z6832 u44 44) u108 108),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R Z3020 u60 60)⟩,⟨⟨(R u72 Z398 72),Z4516,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨Z1357,Z6090,Z1357,Z1357⟩,⟨(R u45 Z2299 45),(R (R (R Z7277 u44 44) u64 64) u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3261⟩,⟨⟨(R u16 Z577 16),Z4980,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1491 93),(R Z6400 u64 64),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2517 113),(R Z7626 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3572⟩,⟨⟨(R u84 Z972 84),Z5156,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6570,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u102 Z2770 102),(R (R Z7778 u44 44) u108 108),(R u102 Z2770 102),(R u102 Z2770 102)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3970,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1034 84),Z5458,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1813 u103 103),Z6614,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2839 u103 103),(R (R (R Z7826 u44 44) u64 64) u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),Z4362,(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨(R u56 Z1210 56),Z5773,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u102 (R u72 Z2069 72) 102),(R Z6900 u64 64),(R u102 (R u72 Z2069 72) 102),(R u102 (R u72 Z2069 72) 102)⟩,(R u124 Z3083 124)⟩,⟨⟨Z489,Z4651,Z489,Z489⟩,⟨Z1409,(R Z6168 u64 64),Z1409,Z1409⟩,⟨(R u45 Z2330 45),Z7373,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3339⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z5045,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u93 Z1528 93),Z6452,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2555 113),(R (R Z7671 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4095,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1101,Z5535,Z1101,Z1101⟩,⟨Z1841,(R (R (R Z6651 u44 44) u64 64) u108 108),Z1841,Z1841⟩,(R u49 Z2895 49)⟩,⟨⟨(R u72 Z276 72),Z4426,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1281 93),Z5990,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2161,(R (R Z7088 u44 44) u108 108),Z2161,Z2161⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z509,Z4704,Z509,Z509⟩,⟨(R u84 Z1444 84),Z6248,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2409 109),(R (R Z7532 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3464⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5104,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z6486,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2605 113),(R (R Z7714 u44 44) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4143,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1143,Z5612,Z1143,Z1143⟩,⟨(R u109 (R u102 Z1905 102) 109),(R Z6747 u64 64),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4487,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1333,Z6038,Z1333,Z1333⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z7152 u44 44) u108 108),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3211⟩,⟨⟨(R Z559 u79 79),Z4920,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1470 29),Z6350,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2505 49),(R Z7596 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3527⟩,⟨⟨Z934,Z5133,Z934,Z934⟩,⟨(R Z1653 u80 80),(R (R Z6542 u44 44) u108 108),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,Z3806⟩⟩,⟨⟨⟨Z139,Z4186,Z139,Z139⟩,⟨Z1173,Z5701,Z1173,Z1173⟩,⟨(R u102 Z1976 102),Z6844,(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u124 Z3028 124)⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z4534,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨Z1362,Z6102,Z1362,Z1362⟩,⟨(R u109 Z2313 109),Z7320,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3294⟩,⟨⟨Z594,Z4991,Z594,Z594⟩,⟨(R u93 Z1495 93),Z6414,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2522,Z7641,Z2522,Z2522⟩,Z3585⟩,⟨⟨(R u84 Z1017 84),Z5178,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1735 u38 38),(R (R Z6576 u44 44) u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2782 u120 120),Z7783,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4062,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1038 84),Z5468,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1818,Z6622,Z1818,Z1818⟩,⟨(R u56 Z2846 56),(R (R (R Z7832 u44 44) u64 64) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z194,Z4374,Z194,Z194⟩,⟨Z1229,Z5855,Z1229,Z1229⟩,⟨(R u109 Z2110 109),(R Z6970 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3091 124)⟩,⟨⟨Z496,Z4667,Z496,Z496⟩,⟨Z1414,Z6202,Z1414,Z1414⟩,⟨(R u45 Z2336 45),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3355⟩,⟨⟨(R u16 (R u15 Z781 15) 16),Z5088,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R u93 Z1532 93),Z6460,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2575,Z7678,Z2575,Z2575⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4104,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1111,Z5541,Z1111,Z1111⟩,⟨Z1850,Z6658,Z1850,Z1850⟩,(R u113 Z2928 113)⟩,⟨⟨(R u72 Z285 72),Z4432,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1293 93),(R (R Z6002 u44 44) u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2182,(R (R Z7111 u44 44) u108 108),Z2182,Z2182⟩,Z3158⟩,⟨⟨(R u15 Z518 15),Z4730,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6260,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R Z7548 u44 44) u108 108),(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,Z3488⟩,⟨⟨Z883,Z5113,Z883,Z883⟩,⟨(R u29 (R u15 Z1569 15) 29),Z6496,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2615 113),(R Z7729 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4151,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1147,Z5645,Z1147,Z1147⟩,⟨(R u102 Z1961 102),(R (R Z6772 u44 44) u108 108),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u72 Z380 72),Z4495,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1347,Z6062,Z1347,Z1347⟩,⟨Z2235,Z7167,Z2235,Z2235⟩,(R Z3237 u47 47)⟩,⟨⟨(R Z563 u79 79),Z4960,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6366,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2509 113),(R Z7604 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3538⟩,⟨⟨(R Z958 u20 20),Z5141,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1657 u80 80),Z6548,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2714 113),(R (R Z7769 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3829⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4318,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1187,Z5715,Z1187,Z1187⟩,⟨(R u39 Z1996 39),(R (R Z6856 u44 44) u108 108),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u1 Z408 1),Z4547,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1374,Z6122,Z1374,Z1374⟩,⟨(R u109 Z2317 109),(R (R Z7336 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 Z3302 124)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5005,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1500,(R (R Z6424 u44 44) u108 108),Z1500,Z1500⟩,⟨(R u49 Z2526 49),Z7652,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3594⟩,⟨⟨(R u84 Z1022 84),Z5186,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u102 Z1751 102),Z6584,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u56 Z2794 56),(R (R Z7799 u44 44) u108 108),(R u56 Z2794 56),(R u56 Z2794 56)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3882,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1027 84),Z5436,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u39 Z1770 39),(R Z6600 u64 64),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2828,Z7804,Z2828,Z2828⟩⟩,⟨⟨(R u84 Z175 84),Z4328,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1197,Z5738,Z1197,Z1197⟩,⟨(R (R u39 Z2003 39) u47 47),(R (R Z6867 u44 44) u108 108),(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,Z3038⟩,⟨⟨Z460,Z4568,Z460,Z460⟩,⟨Z1386,Z6138,Z1386,Z1386⟩,⟨(R u109 Z2322 109),(R Z7352 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3317⟩,⟨⟨Z671,Z5014,Z671,Z671⟩,⟨(R u29 Z1505 29),Z6434,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2532 49),Z7661,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4075,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),Z5502,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,(R (R Z6636 u44 44) u108 108),Z1825,Z1825⟩,(R u56 Z2856 56)⟩,⟨⟨Z244,Z4402,Z244,Z244⟩,⟨(R u84 Z1238 84),Z5968,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2128 109),(R (R Z7009 u44 44) u108 108),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z501,Z4686,Z501,Z501⟩,⟨(R (R Z1437 u20 20) u60 60),Z6214,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2359 109),Z7501,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3413⟩,⟨⟨(R u16 Z790 16),Z5095,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1552,Z6470,Z1552,Z1552⟩,⟨(R u49 Z2588 49),(R Z7696 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4130,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,Z5580,Z1121,Z1121⟩,⟨(R Z1865 u108 108),Z6678,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2970 u60 60)⟩,⟨⟨Z290,Z4462,Z290,Z290⟩,⟨Z1316,Z6010,Z1316,Z1316⟩,⟨Z2187,(R Z7136 u64 64),Z2187,Z2187⟩,Z3183⟩,⟨⟨Z536,Z4909,Z536,Z536⟩,⟨(R u84 Z1453 84),Z6272,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R Z2485 u80 80),Z7564,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3496⟩,⟨⟨(R u84 Z921 84),Z5120,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1592 93),Z6518,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u56 Z2634 56),(R Z7740 u64 64),(R u56 Z2634 56),(R u56 Z2634 56)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4167,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1158,Z5661,Z1158,Z1158⟩,⟨(R u102 Z1967 102),(R Z6817 u64 64),(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z2999⟩,⟨⟨(R u72 Z391 72),Z4511,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1354,Z6082,Z1354,Z1354⟩,⟨(R Z2240 u108 108),Z7257,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3258⟩,⟨⟨(R u16 Z571 16),Z4973,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1488 93),Z6382,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2514 113),(R (R Z7616 u44 44) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3547⟩,⟨⟨(R u84 Z969 84),Z5150,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6560,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u56 Z2736 56),(R Z7775 u64 64),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1031 84),Z5449,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1800,Z6608,Z1800,Z1800⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7823 u44 44) u108 108),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z180 72),Z4350,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1201,Z5746,Z1201,Z1201⟩,⟨(R u56 (R u39 Z2038 39) 56),(R Z6880 u64 64),(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,(R u124 Z3079 124)⟩,⟨⟨Z483,Z4583,Z483,Z483⟩,⟨Z1406,Z6150,Z1406,Z1406⟩,⟨(R u109 Z2326 109),Z7366,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3333⟩,⟨⟨(R Z720 u80 80),Z5037,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1509 29),(R Z6446 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2552 113),(R (R Z7668 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4082,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),Z5527,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,(R (R Z6646 u44 44) u108 108),Z1834,Z1834⟩,(R (R u56 Z2864 56) u64 64)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4418,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1254,Z5980,Z1254,Z1254⟩,⟨(R Z2157 u44 44),(R (R (R Z7021 u44 44) u64 64) u108 108),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z506,Z4692,Z506,Z506⟩,⟨(R u84 Z1441 84),Z6244,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 (R u102 Z2363 102) 109),Z7517,(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3460⟩,⟨⟨Z830,Z5101,Z830,Z830⟩,⟨(R u29 (R u15 Z1556 15) 29),Z6478,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2602 113),(R (R Z7705 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4136,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1139,Z5602,Z1139,Z1139⟩,⟨(R Z1869 u108 108),Z6696,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2978⟩,⟨⟨Z300,Z4470,Z300,Z300⟩,⟨Z1327,Z6024,Z1327,Z1327⟩,⟨Z2209,(R (R Z7145 u44 44) u108 108),Z2209,Z2209⟩,Z3207⟩,⟨⟨Z547,Z4915,Z547,Z547⟩,⟨(R u124 (R u84 Z1457 84) 124),Z6284,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u49 Z2494 49),(R Z7577 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3503⟩,⟨⟨(R u84 Z925 84),Z5126,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R Z1628 u64 64),Z6536,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7750 u44 44) u108 108),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4172,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1170,Z5693,Z1170,Z1170⟩,⟨(R u102 Z1973 102),Z6835,(R u102 Z1973 102),(R u102 Z1973 102)⟩,(R Z3021 u60 60)⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z4527,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨Z1358,Z6092,Z1358,Z1358⟩,⟨(R u45 Z2306 45),Z7284,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3263⟩,⟨⟨Z579,Z4981,Z579,Z579⟩,⟨(R u93 Z1492 93),Z6402,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2518 113),(R (R Z7636 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3575⟩,⟨⟨Z979,Z5173,Z979,Z979⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6572,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 Z2777 102),(R (R Z7779 u44 44) u108 108),(R u102 Z2777 102),(R u102 Z2777 102)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4050,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1035 84),Z5459,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1814 u103 103),Z6616,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2841 56),(R (R Z7828 u44 44) u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u72 Z185 72),Z4366,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u56 Z1216 56),Z5781,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u102 (R u72 Z2071 72) 102),(R (R Z6925 u44 44) u108 108),(R u102 (R u72 Z2071 72) 102),(R u102 (R u72 Z2071 72) 102)⟩,(R u124 Z3085 124)⟩,⟨⟨Z491,Z4652,Z491,Z491⟩,⟨Z1410,Z6188,Z1410,Z1410⟩,⟨(R u45 Z2332 45),(R (R Z7377 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3341⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z5049,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1529 93),Z6454,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2556 113),(R (R (R Z7672 u44 44) u64 64) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4099,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1102,Z5536,Z1102,Z1102⟩,⟨Z1845,(R (R (R Z6652 u44 44) u64 64) u108 108),Z1845,Z1845⟩,(R u49 Z2902 49)⟩,⟨⟨(R u102 (R u72 Z277 72) 102),Z4427,(R u102 (R u72 Z277 72) 102),(R u102 (R u72 Z277 72) 102)⟩,⟨(R u93 Z1286 93),Z5992,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2162 u44 44),Z7091,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z510,Z4706,Z510,Z510⟩,⟨Z1445,Z6254,Z1445,Z1445⟩,⟨(R u109 Z2411 109),(R (R Z7539 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5105,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1566 29),Z6488,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2612 113),(R (R Z7716 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4146,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1144,Z5616,Z1144,Z1144⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z6757 u44 44) u108 108),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,(R u124 Z2985 124)⟩,⟨⟨(R u72 Z329 72),Z4488,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1341,Z6046,Z1341,Z1341⟩,⟨(R Z2215 u47 47),(R (R Z7154 u44 44) u108 108),(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R Z560 u79 79),Z4952,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1473 29),Z6354,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2506 113),Z7597,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3528⟩,⟨⟨Z936,Z5136,Z936,Z936⟩,⟨Z1654,(R (R Z6543 u44 44) u108 108),Z1654,Z1654⟩,⟨(R u49 Z2687 49),Z7755,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3823⟩⟩,⟨⟨⟨Z141,Z4187,Z141,Z141⟩,⟨Z1174,Z5710,Z1174,Z1174⟩,⟨(R u39 Z1983 39),(R Z6847 u64 64),(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z3029 124)⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4535,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1368,Z6106,Z1368,Z1368⟩,⟨(R u109 Z2314 109),Z7323,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4997,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1496 93),Z6416,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2523 49),(R Z7642 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3586⟩,⟨⟨(R u84 Z1018 84),Z5181,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1736,Z6578,Z1736,Z1736⟩,⟨Z2787,(R Z7793 u64 64),Z2787,Z2787⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4064,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1039 84),Z5489,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1819,Z6624,Z1819,Z1819⟩,⟨(R u56 Z2847 56),Z7833,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4378,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u72 Z1230 72),Z5856,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u109 Z2115 109),(R Z6981 u64 64),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3093 124)⟩,⟨⟨Z497,Z4670,Z497,Z497⟩,⟨Z1416,(R (R Z6206 u44 44) u108 108),Z1416,Z1416⟩,⟨(R u45 Z2339 45),Z7384,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3357⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z5089,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u93 Z1533 93),Z6462,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2577 49),(R Z7681 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4114,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,Z5546,Z1114,Z1114⟩,⟨Z1854,Z6664,Z1854,Z1854⟩,Z2942⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4447,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨(R u93 Z1299 93),(R (R Z6003 u44 44) u108 108),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2183 u108 108),Z7114,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u15 Z519 15),Z4731,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u124 Z1449 124),Z6262,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2469,(R (R Z7549 u44 44) u108 108),Z2469,Z2469⟩,Z3489⟩,⟨⟨(R Z905 u20 20),Z5114,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1580 93),Z6498,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2616 113),(R Z7731 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4152,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1148,Z5646,Z1148,Z1148⟩,⟨(R u102 Z1962 102),Z6775,(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2989⟩,⟨⟨(R u72 Z382 72),Z4496,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1348,Z6066,Z1348,Z1348⟩,⟨(R Z2236 u108 108),(R Z7169 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3242⟩,⟨⟨(R Z564 u79 79),Z4961,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1484 93),Z6368,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),(R (R Z7605 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3540⟩,⟨⟨(R Z959 u20 20),Z5142,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1658 u80 80),Z6550,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2719 113),Z7770,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z4319,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1191,Z5716,Z1191,Z1191⟩,⟨(R (R u39 Z1998 39) u47 47),(R (R Z6863 u44 44) u108 108),(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u65 Z434 65),Z4548,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,Z6126,Z1375,Z1375⟩,⟨(R u109 Z2318 109),Z7341,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3303 124)⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5006,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1501 29),Z6426,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2528 49),(R (R Z7653 u44 44) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3596⟩,⟨⟨(R u84 Z1023 84),Z5192,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u102 Z1755 102),Z6586,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z7800 u44 44) u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25490 ok25490)
