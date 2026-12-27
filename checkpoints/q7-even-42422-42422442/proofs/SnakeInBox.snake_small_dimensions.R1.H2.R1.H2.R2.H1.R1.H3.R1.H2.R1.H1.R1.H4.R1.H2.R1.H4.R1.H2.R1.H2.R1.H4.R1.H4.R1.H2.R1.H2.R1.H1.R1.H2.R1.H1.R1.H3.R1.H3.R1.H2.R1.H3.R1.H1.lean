import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s33193 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 16509747232) (lf 57349)) (node (lf 99517145063557) (lf 123158389325908) (lf 99517145063557) (lf 99517145063557)) (node (lf 1441187619047702560) (lf 7379508371979579588652) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1892547) (lf 1130512367248523272) (lf 1892547) (lf 1892547))) (node (node (lf 9740205143286557491204) (lf 3449251) (lf 130853024677926) (lf 9740205143286557491204)) (node (lf 59926403915789) (lf 783709906368053272) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047094345) (lf 864786791201767470) (lf 7047094345) (lf 7047094345)) (node (lf 1080992019110461608) (lf 1130512370469748792) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 114358739894408) (lf 1008895937332641822) (lf 1153055657374416952) (lf 114358739894408)) (node (lf 134702591025317) (lf 8855193846986918133790) (lf 134702591025317) (lf 134702591025317)) (node (lf 101553901350691461298487368) (lf 1080962874132250676) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1153054011597586640) (lf 135249057988616) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1677910025) (lf 900827140072210486) (lf 1677910025) (lf 1677910025)) (node (lf 106115288719513) (lf 8855446048566051340318) (lf 106115288719513) (lf 106115288719513)) (node (lf 794649) (lf 1008911877969543232) (lf 794649) (lf 794649)) (node (lf 141303352131776) (lf 7674728318260832927758) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1597579) (lf 3260743) (lf 1044949469739221024) (lf 1597579)) (node (lf 100616656707719) (lf 6198817661073102192664) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 864785691690139692) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 140754333827084) (lf 7852564549) (lf 7852564549))) (node (node (lf 13490135177) (lf 3539327) (lf 17181376568) (lf 13490135177)) (node (lf 61026049810471) (lf 7896026202248525037592) (lf 61026049810471) (lf 61026049810471)) (node (lf 1044945627757707400) (lf 8855355985369596788782) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 110016824881924623630630988) (lf 1130531063107223622) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 46732801155093) (lf 918826688060915747) (lf 8560226107782356140102) (lf 46732801155093)) (node (lf 65424633258007) (lf 783713202218582046) (lf 65424633258007) (lf 65424633258007)) (node (lf 5839167571) (lf 900819986267308086) (lf 5839167571) (lf 5839167571)) (node (lf 16443654372) (lf 1153030365385375752) (lf 16443654372) (lf 16443654372))) (node (node (lf 101165338640532) (lf 105558753960000) (lf 101165338640532) (lf 101165338640532)) (node (lf 516139) (lf 7527082322370501181480) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 109959484964936) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 891795194289324054) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 114360215797796) (lf 11074084997)) (node (lf 57727112241161) (lf 6715371531134182948888) (lf 57727112241161) (lf 57727112241161)) (node (lf 1026932878448541828) (lf 8855355984270085161004) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 262171) (lf 7047274535) (lf 7047274535))) (node (node (lf 11610988683) (lf 107212584894488) (lf 127557308317776) (lf 11610988683)) (node (lf 1071961176664260774) (lf 8265042148516679974936) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939109294114947084) (lf 7084369478396991160372) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110620845065368920025317422) (lf 1130537662727225452) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84023517546408279848181778) (lf 900814488306475052) (lf 1153055660595642472) (lf 84023517546408279848181778)) (node (lf 135801968320663) (lf 7896026205547059920926) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986667543) (lf 1080963973643927606) (lf 7986667543) (lf 7986667543)) (node (lf 135805928128694) (lf 9002749775282748817420) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 86441664369572614550798358) (lf 109964249645128) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362575917) (lf 7896107275837910876200) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 8265105227498765598796) (lf 6510338135) (lf 6510338135)) (node (lf 3244321) (lf 134150485868566) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2617434119) (lf 3195235) (lf 8560172045895129923620) (lf 2617434119)) (node (lf 828755251310133384) (lf 774702704026288152) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535120453701) (lf 7379508373079091216430) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 1130534359494672422) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961593105864873598986) (lf 810737553727979550) (lf 135255903092846) (lf 9961593105864873598986)) (node (lf 29140480991253) (lf 1080947480969510936) (lf 29140480991253) (lf 29140480991253)) (node (lf 44535523106831) (lf 7527172400960118521908) (lf 44535523106831) (lf 44535523106831)) (node (lf 1657386792662171728) (lf 90169080578056) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118208171532423) (lf 878301994975412276) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655849) (lf 8855337962174994251806) (lf 3825655849) (lf 3825655849)) (node (lf 712789) (lf 7896125303430559924288) (lf 712789) (lf 712789)) (node (lf 2056427) (lf 6789140487533087719438) (lf 2056427) (lf 2056427))) (node (node (lf 319523) (lf 112163272949836) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 92367298920488) (lf 4228309039) (lf 4228309039)) (node (lf 141302345490641) (lf 1008923970718318676) (lf 141302345490641) (lf 141302345490641)) (node (lf 3457325) (lf 891802890870751264) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 140749836845088) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 13087244372) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 141300197728441) (lf 7896017206044386557996) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925283) (lf 1130534357481406472) (lf 1925283) (lf 1925283))) (node (node (lf 9740205152083657170948) (lf 3391869) (lf 1153022670817132582) (lf 9740205152083657170948)) (node (lf 11068532865973856010252) (lf 7527082313574408159256) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614661) (lf 864786794288775214) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992018976014504) (lf 1130534360702631992) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1204243) (lf 1080971123556745246) (lf 8707755023276515573828) (lf 1204243)) (node (lf 6936804533563976614036) (lf 7379472335485979164702) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12396716473473078755400) (lf 1080962874132299828) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16443662515) (lf 7674674271766769500168) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759285257) (lf 963877534855512118) (lf 31337759285257) (lf 31337759285257)) (node (lf 101716973658265) (lf 7379472340983537303592) (lf 101716973658265) (lf 101716973658265)) (node (lf 761931) (lf 7896125307828606435400) (lf 761931) (lf 761931)) (node (lf 3326211) (lf 140747420729364) (lf 3326211) (lf 3326211)))) (node (node (node (lf 872488965) (lf 3391821) (lf 140751447654432) (lf 872488965)) (node (lf 127005338427527) (lf 6715326495137909162008) (lf 127005338427527) (lf 127005338427527)) (node (lf 46734412161093) (lf 8855301941074556616748) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 16845537300) (lf 16443580645) (lf 16443580645))) (node (node (lf 1006739467) (lf 878294296514854936) (lf 129755526299716) (lf 1006739467)) (node (lf 11142328842320922066958) (lf 7379562404179991855128) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5302231115) (lf 1008901980485697582) (lf 5302231115) (lf 5302231115)) (node (lf 1080994218402152652) (lf 140754334302278) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12147925139) (lf 92369916166184) (lf 1153049061244076102) (lf 12147925139)) (node (lf 93696104730989123407855638) (lf 7084360459103108497438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704933397) (lf 8855337975369133785142) (lf 5704933397) (lf 5704933397)) (node (lf 16443539636) (lf 1153035862943596552) (lf 16443539636) (lf 16443539636))) (node (node (lf 253979) (lf 963877535526600768) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 810740300225347624) (lf 1548467) (lf 1548467)) (node (lf 1126021967398977738) (lf 8855446071655795523656) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3260687) (lf 140747554947094) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 134151425392676) (lf 13221601413)) (node (lf 57728185999369) (lf 756688305516773400) (lf 57728185999369) (lf 57728185999369)) (node (lf 98530627489893313900199942) (lf 963864884029325356) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986798663) (lf 138004279394336) (lf 7986798663) (lf 7986798663))) (node (node (lf 13758472325) (lf 963859940656201752) (lf 135253889826896) (lf 13758472325)) (node (lf 1466419) (lf 918817892505059352) (lf 1466419) (lf 1466419)) (node (lf 130305886871693) (lf 7896026217641687826484) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080995317913796782) (lf 140754334695542) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 100615582834835) (lf 963864889196724268) (lf 1153056760912593012) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 7527136360068471586846) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116164807) (lf 8855446061760190873654) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913385) (lf 114358605185036) (lf 7986913385) (lf 7986913385))) (node (node (lf 122056462221454) (lf 963880277192015939) (lf 122056462221454) (lf 122056462221454)) (node (lf 8389107757) (lf 918826688195428392) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 1008918475039309900) (lf 6376054863) (lf 6376054863)) (node (lf 3227941) (lf 7305739397988488773654) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10134560903) (lf 3178857) (lf 9076689887159191650340) (lf 10134560903)) (node (lf 1044936279962452104) (lf 8855211858086892765208) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5436416071) (lf 7896017207143898185774) (lf 5436416071) (lf 5436416071)) (node (lf 7584161833) (lf 16845832248) (lf 7584161833) (lf 7584161833))) (node (node (lf 10671480967) (lf 900806791725080606) (lf 17181884534) (lf 10671480967)) (node (lf 93091568025198314593337380) (lf 963853891463200792) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100948774286038799349235726) (lf 8265042163909842763828) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 141303419363565) (lf 91268592222216) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7895918115861830975622) (lf 900827139937992756) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 8855355976573503766558) (lf 4362543157) (lf 4362543157)) (node (lf 6510272537) (lf 105558754050112) (lf 6510272537) (lf 6510272537)) (node (lf 1711436585126035516) (lf 8781388847497343172622) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1400995) (lf 1008918479804039244) (lf 1400995) (lf 1400995)) (node (lf 516143) (lf 8855446054063609479208) (lf 516143) (lf 516143)) (node (lf 1153045214564942032) (lf 123153624596564) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522863) (lf 1107975676205760544) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335429) (lf 3195205) (lf 1071964470836232224) (lf 1335429)) (node (lf 1368103) (lf 117656066375747) (lf 1368103) (lf 1368103)) (node (lf 140750441922748) (lf 7379517379178834346028) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876069) (lf 1130484879725854732) (lf 1876069) (lf 1876069))) (node (node (lf 92919001325703) (lf 3506557) (lf 107764488110136) (lf 92919001325703)) (node (lf 130303739076749) (lf 8264952076524132401176) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 7896107279136445759534) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726059) (lf 1130512371275055172) (lf 15906726059) (lf 15906726059))) (node (node (lf 5570453523) (lf 774711505823563816) (lf 8781587035567761784900) (lf 5570453523)) (node (lf 9002857884217955877012) (lf 7895981169550786134046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101206733) (lf 963869284625989684) (lf 15101206733) (lf 15101206733)) (node (lf 8389566579) (lf 8560172030501967134728) (lf 8389566579) (lf 8389566579))) (node (node (lf 3825475609) (lf 1080963977066709046) (lf 3825475609) (lf 3825475609)) (node (lf 864792845495992472) (lf 774711503206318120) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 614427) (lf 109956800561224) (lf 614427) (lf 614427)) (node (lf 3482023) (lf 107762072190996) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3408207) (lf 140753326932000) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 711652309242986520) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 900814489111822380) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1130533258775068692) (lf 15906676933) (lf 15906676933))) (node (node (lf 909820592747806859) (lf 819744752580083736) (lf 17181474884) (lf 909820592747806859)) (node (lf 96218744414351) (lf 7896071238244798824472) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535388921869) (lf 1008901980485746734) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080994217999302828) (lf 1130537660848177232) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 12147925125) (lf 1080956280485314600) (lf 1153049061915164752) (lf 12147925125)) (node (lf 135802102669491) (lf 810734799982854174) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852433477) (lf 8855355989767643299894) (lf 7852433477) (lf 7852433477)) (node (lf 974935) (lf 1153051256106614792) (lf 974935) (lf 974935))) (node (node (lf 14832607373) (lf 1080969471201927232) (lf 14832607373) (lf 14832607373)) (node (lf 1564843) (lf 7896026211044618059816) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 963882476215320652) (lf 8389402717) (lf 8389402717)) (node (lf 3359007) (lf 8560027923010472411158) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3539291) (lf 7305739405685070168100) (lf 1105927)) (node (lf 128104447402149) (lf 8855193843688383250456) (lf 128104447402149) (lf 128104447402149)) (node (lf 118210990497927) (lf 8265105209906579554348) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 11006148635) (lf 16577798375) (lf 16577798375))) (node (node (lf 11610988677) (lf 1008889885857701912) (lf 134155988795496) (lf 11610988677)) (node (lf 12148170899) (lf 918817895189413912) (lf 12148170899) (lf 12148170899)) (node (lf 130305886822541) (lf 7379562419573154644020) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 1153002877594271752) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118208171548823) (lf 1080958476085649452) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558581) (lf 8265006123018195828766) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 900825483825446976) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986815033) (lf 1153022669072302092) (lf 7986815033) (lf 7986815033))) (node (node (lf 35736342749209) (lf 1008916274136809539) (lf 35736342749209) (lf 35736342749209)) (node (lf 12685058221) (lf 8855355982071061905448) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 131948912214094) (lf 6375989279) (lf 6375989279)) (node (lf 3211559) (lf 1153022669743390742) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208351879) (lf 3285391) (lf 9003074047650059616292) (lf 11208351879)) (node (lf 11611234443) (lf 7084333434206809341976) (lf 11611234443) (lf 11611234443)) (node (lf 4899528713) (lf 7379517380278345973806) (lf 4899528713) (lf 4899528713)) (node (lf 132506789404873) (lf 16846225512) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96217938911367) (lf 86866653634590) (lf 7674737348549831868472) (lf 96217938911367)) (node (lf 101716973740197) (lf 6346436652957855711262) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750412365) (lf 918833285667848244) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419347177) (lf 101164197019656) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7896026205551422750854) (lf 107214463991860) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953443865) (lf 86869740732446) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510256201) (lf 963875879145603136) (lf 6510256201) (lf 6510256201)) (node (lf 210014640521278) (lf 107761669537806) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 55528357437477) (lf 5637783619) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575583) (lf 6715398563727063498796) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 1080981566635507798) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424565) (lf 12348489760) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 1044943972181000224) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 123153624596547) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 8855256905078282829868) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 1130531059214909452) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001325701) (lf 3408255) (lf 129754720993336) (lf 92919001325701)) (node (lf 1062952877763674252) (lf 7379517368183718068248) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107132035209) (lf 918829986730311726) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727060930605) (lf 1130537660042870852) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013723795) (lf 878301994170105896) (lf 1153049061109858372) (lf 12013723795)) (node (lf 65424767508531) (lf 7084333437505344225310) (lf 65424767508531) (lf 65424767508531)) (node (lf 16174948553) (lf 7379562420672666271798) (lf 16174948553) (lf 16174948553)) (node (lf 8389566517) (lf 1153029265873731592) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715094462601) (lf 918839882200670272) (lf 101715094462601) (lf 101715094462601)) (node (lf 516157) (lf 8264925063722461151272) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 109959484915784) (lf 1810635) (lf 1810635)) (node (lf 3227913) (lf 1153022669609173012) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630683653) (lf 3211601) (lf 1153012775078117412) (lf 4630683653)) (node (lf 22542605918217) (lf 8855148807692109463576) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026932878649893058) (lf 900814491796176940) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15369543845) (lf 1130504671606538262) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797121270128132100) (lf 900803493190197272) (lf 130855172161606) (lf 9887797121270128132100)) (node (lf 131404458746023) (lf 7527172385566955733016) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 8855401021365870575662) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856700463) (lf 1130534363923857512) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47830836387863) (lf 878301994438541356) (lf 1153055658985029712) (lf 47830836387863)) (node (lf 135802102669479) (lf 810734802667208734) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726246480931749908) (lf 1008906378532208694) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986667575) (lf 1153056753664835592) (lf 7986667575) (lf 7986667575))) (node (node (lf 14765490316) (lf 918844280247222339) (lf 14765490316) (lf 14765490316)) (node (lf 2056363) (lf 8265006128515753967656) (lf 2056363) (lf 2056363)) (node (lf 15101305037) (lf 963882476215369804) (lf 15101305037) (lf 15101305037)) (node (lf 3490079) (lf 9076536757075279380502) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 9002839860469435924516) (lf 4764803079)) (node (lf 101716168319113) (lf 6715389545532692463640) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035937878814244998) (lf 1008900882853265452) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 1130511269750145062) (lf 16040911047) (lf 16040911047))) (node (node (lf 25840603750411) (lf 107212585271320) (lf 134156257230956) (lf 25840603750411)) (node (lf 16308920467) (lf 1080947480969461784) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898132620) (lf 7896071253637961613364) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856913489) (lf 9127067656) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488019) (lf 900815593925050414) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558569) (lf 900806792127774750) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553853078) (lf 8855337980866691924032) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 958521) (lf 738668406630514702) (lf 958521) (lf 958521))) (node (node (lf 1297089471455674392) (lf 109959484866627) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 4362592311) (lf 1080956277062484008) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 117656066375758) (lf 14967038111) (lf 14967038111)) (node (lf 3424553) (lf 9076897045045469675542) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 108862791794726) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 783709903683698712) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 7896026214343152943150) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388457) (lf 16509747227) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14026924169) (lf 107212987596830) (lf 1153049060304551992) (lf 14026924169)) (node (lf 134702322573477) (lf 756691604051656734) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192783) (lf 918833288352202804) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731837160) (lf 127552476479496) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 18143619768329) (lf 98966986260532) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288719541) (lf 86869740781598) (lf 106115288719541) (lf 106115288719541)) (node (lf 5704851481) (lf 8265105220901695832128) (lf 5704851481) (lf 5704851481)) (node (lf 17248944352) (lf 129751902421006) (lf 17248944352) (lf 17248944352))) (node (node (lf 88255274414894044026257412) (lf 117658683621460) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 864796144030826654) (lf 7895990184446622285868) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876163) (lf 1130494775062216712) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 15570108448) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90119) (lf 3375425) (lf 2097184) (lf 90119)) (node (lf 99517413499013) (lf 131948912214083) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047669792) (lf 7527082324569524437036) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1892515) (lf 1130517864806744072) (lf 1892515) (lf 1892515))) (node (node (lf 9740205152082650513412) (lf 3187075) (lf 134151559610406) (lf 9740205152082650513412)) (node (lf 11068532865973856059428) (lf 6715425574329711493144) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5436416009) (lf 864786791604420654) (lf 5436416009) (lf 5436416009)) (node (lf 8855486620552901755048) (lf 1130517868027969592) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13959807116) (lf 1008893184392585246) (lf 1153056756886061112) (lf 13959807116)) (node (lf 134702591025301) (lf 756691607138664478) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396644407632502292552) (lf 98964368638004) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1990771) (lf 17180983304) (lf 1990771) (lf 1990771))) (node (node (lf 18143619751945) (lf 100066497560630) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107875993) (lf 1008893186271871006) (lf 101717107875993) (lf 101717107875993)) (node (lf 598041) (lf 1080969472007602240) (lf 598041) (lf 598041)) (node (lf 141303352131776) (lf 8781587005880947834894) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1335443) (lf 3293511) (lf 1071971067906097184) (lf 1335443)) (node (lf 127005875314855) (lf 6346391613663047041048) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663171) (lf 864785692092792876) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 16845488142) (lf 7852564517) (lf 7852564517))) (node (node (lf 13490266249) (lf 734173610880778264) (lf 108864805060676) (lf 13490266249)) (node (lf 61026049777679) (lf 8264961083723387158552) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044949476249747592) (lf 918829989817319470) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507057873069) (lf 1130534361642156102) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 83418980840614172431630340) (lf 918826693899681832) (lf 9002947965552190685254) (lf 83418980840614172431630340)) (node (lf 65424633159703) (lf 8264925058224903012382) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 900819986669961270) (lf 16309215443) (lf 16309215443)) (node (lf 134706416615604) (lf 8560226073697495678984) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 828746454143238280) (lf 107215269298240) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 417835) (lf 810740297540993064) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 8265105225299742343240) (lf 1728715) (lf 1728715)) (node (lf 3244301) (lf 1044917583901622294) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3211609) (lf 127554355527716) (lf 13221568645)) (node (lf 31338833158153) (lf 7084306412609045069848) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630279) (lf 963864884029276204) (lf 1630279) (lf 1630279)) (node (lf 7986864231) (lf 2056224) (lf 7986864231) (lf 7986864231))) (node (node (lf 13758472331) (lf 89620398899224) (lf 129756331606096) (lf 13758472331)) (node (lf 1071952929991475342) (lf 8855337958876459368472) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939107644646129676) (lf 7379517383576880857140) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192090799) (lf 1130537662861443182) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 84023517546404981246148614) (lf 900827139401121836) (lf 1153056760107286632) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 8264961087021922041886) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 8265105215404137693238) (lf 47834326425623) (lf 47834326425623)) (node (lf 1112522164304265398) (lf 101164465455116) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 86441664369572614550798350) (lf 109956800512067) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8389140541) (lf 8265042157312772997160) (lf 8389140541) (lf 8389140541)) (node (lf 6510338127) (lf 8855401037858544992332) (lf 6510338127) (lf 6510338127)) (node (lf 3277089) (lf 135249997512726) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4764917767) (lf 3260771) (lf 8560181053094384680996) (lf 4764917767)) (node (lf 1044936279962468516) (lf 774702704428941336) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 4899528773) (lf 7527082325669036064814) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266164902) (lf 1130537658029604902) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961593105864873598982) (lf 819744752982736926) (lf 17181818990) (lf 9961593105864873598982)) (node (lf 64324987412517) (lf 83571205898264) (lf 64324987412517) (lf 64324987412517)) (node (lf 61028331806735) (lf 900818886755680308) (lf 61028331806735) (lf 61028331806735)) (node (lf 1657386792662138960) (lf 8781388844198808289288) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 118209782210711) (lf 864790095440904244) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825655833) (lf 900806795214782494) (lf 3825655833) (lf 3825655833)) (node (lf 5839167513) (lf 8265060184905422045248) (lf 5839167513) (lf 5839167513)) (node (lf 1711436585663037532) (lf 7231862345302922264590) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 417827) (lf 963882481382768716) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 8265105207707556298792) (lf 4228309023) (lf 4228309023)) (node (lf 141302345474257) (lf 1080981565829988436) (lf 141302345474257) (lf 141302345474257)) (node (lf 3359023) (lf 1044925280483049504) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 891820483057057824) (lf 1106053)) (node (lf 8412490009117514285188) (lf 1008923970718318659) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115624304824) (lf 8264952087519248678956) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990851) (lf 1130537656016338952) (lf 1990851) (lf 1990851))) (node (node (lf 10268778631) (lf 3416479) (lf 7674728331454972461094) (lf 10268778631)) (node (lf 130303739125925) (lf 810731501045317656) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 7527172397661583638574) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 1130537659237564472) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 89620801880094) (lf 9002902928456405270596) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 7527046288075924013086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709085556937) (lf 98964368687156) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577880275) (lf 1153022668803866632) (lf 16577880275) (lf 16577880275))) (node (node (lf 1677893641) (lf 1008906383028650038) (lf 1677893641) (lf 1677893641)) (node (lf 106115288604825) (lf 7527046293573482151976) (lf 106115288604825) (lf 106115288604825)) (node (lf 761883) (lf 8265060189303468556360) (lf 761883) (lf 761883)) (node (lf 3350935) (lf 90169885884436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 1099005860212703264) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 7084261376612771282968) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734412128261) (lf 864785694777147436) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241477) (lf 1130511268542185492) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 774708756306296856) (lf 130855037943876) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 7527136356769936703512) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13758980235) (lf 1080959575597367342) (lf 13758980235) (lf 13758980235)) (node (lf 1080994218402152620) (lf 1130531063778312272) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10268876933) (lf 107213658685480) (lf 1153052359779008582) (lf 10268876933)) (node (lf 93696104703966975552176150) (lf 7379508364282998194206) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135158341) (lf 900819989354315830) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 8707908112678497615880) (lf 2023543) (lf 2023543))) (node (node (lf 221195) (lf 1008911880586788928) (lf 221195) (lf 221195)) (node (lf 1548459) (lf 7084369471799921393704) (lf 1548459) (lf 1548459)) (node (lf 1810525) (lf 1008916276016054344) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 90170020102166) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3391835) (lf 135250937036836) (lf 11074183301)) (node (lf 10920724715757726105608) (lf 756688305919426584) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 98531217785703672605851654) (lf 1008900880974118956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798631) (lf 130849265942555) (lf 7986798631) (lf 7986798631))) (node (node (lf 1417357) (lf 963877532842246168) (lf 17181573200) (lf 1417357)) (node (lf 3691421747) (lf 7896125281440327368728) (lf 3691421747) (lf 3691421747)) (node (lf 130306155323589) (lf 8264961099116549947444) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080995317913796782) (lf 76974940848136) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118207768879251) (lf 1008900885470511148) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 864777995108745246) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 1008906380411404342) (lf 118211661586583) (lf 118211661586583)) (node (lf 974965) (lf 127552744914956) (lf 974965) (lf 974965))) (node (node (lf 122058542669974) (lf 963880284506996808) (lf 122058542669974) (lf 122058542669974)) (node (lf 12953559221) (lf 918826688598081576) (lf 12953559221) (lf 12953559221)) (node (lf 778327) (lf 1080976069077368908) (lf 778327) (lf 778327)) (node (lf 3309861) (lf 7674674279463350894614) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3211625) (lf 8707908128071660404772) (lf 11208302727)) (node (lf 1400875) (lf 774702707113295896) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 8264952088618760306734) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 16845930564) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11745222791) (lf 900827138461597726) (lf 7305793459875714990136) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 8855446045267516456984) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644900102929465358) (lf 8855337974269622157364) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419363561) (lf 7674593206973476683784) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7896026205551489900690) (lf 918833290969448500) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339638497305) (lf 918821193724297246) (lf 31339638497305) (lf 31339638497305)) (node (lf 712777) (lf 963875879145553984) (lf 712777) (lf 712777)) (node (lf 14020088509751603462204) (lf 9002749776382260445198) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1466531) (lf 1080976071694614604) (lf 1466531) (lf 1466531)) (node (lf 516127) (lf 1008898683830009896) (lf 516127) (lf 516127)) (node (lf 140752589668560) (lf 131949717749844) (lf 140752589668560) (lf 140752589668560)) (node (lf 3277107) (lf 140748494503968) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597573) (lf 3227973) (lf 1107993268392067104) (lf 1597573)) (node (lf 30239724216359) (lf 1080987066810892384) (lf 30239724216359) (lf 30239724216359)) (node (lf 140750441922744) (lf 7527091331768779194412) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315726437) (lf 1130494775330652172) (lf 7315726437) (lf 7315726437))) (node (node (lf 10268778629) (lf 3539325) (lf 108863999754296) (lf 10268778629)) (node (lf 846771849111306380) (lf 8855247886883911794712) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595147913) (lf 8265042160611307880494) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 1130517868833275972) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 783718705078321192) (lf 9002947964452679057476) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 8264916051025648255006) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16174948557) (lf 8855446060660679245876) (lf 16174948557) (lf 16174948557)) (node (lf 7852679221) (lf 8707745983091911983112) (lf 7852679221) (lf 7852679221))) (node (node (lf 3825410057) (lf 100066497888310) (lf 3825410057) (lf 3825410057)) (node (lf 833265998702641304) (lf 7084333443002902364200) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12765570287955020955674) (lf 963880277192065096) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3547567) (lf 129752305074196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3457359) (lf 140753461166112) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 711652309645639704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 7896107278036934131756) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 1130534358286712852) (lf 15906676901) (lf 15906676901))) (node (node (lf 1155085) (lf 864774695634100248) (lf 114362497499206) (lf 1155085)) (node (lf 131403384971431) (lf 8265006119719660945432) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 1080959575597416494) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 1130538760359821392) (lf 1957999) (lf 1957999))) (node (node (lf 810731505810817156) (lf 92369916493864) (lf 9003074071839315427408) (lf 810731505810817156)) (node (lf 105015777091735) (lf 7896017198347805163550) (lf 105015777091735) (lf 105015777091735)) (node (lf 5704818709) (lf 918834387863830582) (lf 5704818709) (lf 5704818709)) (node (lf 974903) (lf 9076870015751124008968) (lf 974903) (lf 974903))) (node (node (lf 12617678988) (lf 105564056027200) (lf 12617678988) (lf 12617678988)) (node (lf 2056383) (lf 8264961092519480180776) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 1008918473160114252) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 8707601875600417259542) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 8560118002699601379364) (lf 1006706695)) (node (lf 101716168335497) (lf 756688308603781144) (lf 101716168335497) (lf 101716168335497)) (node (lf 127008023044231) (lf 8855401020266358947884) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257863) (lf 16845668388) (lf 15638257863) (lf 15638257863))) (node (node (lf 13758472325) (lf 1008913529116033048) (lf 135255500439656) (lf 13758472325)) (node (lf 16308936883) (lf 83568521494552) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132676) (lf 7527136372163099492404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 82472499068936) (lf 1974385) (lf 1974385))) (node (node (lf 100615582834823) (lf 94568939749420) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772813353) (lf 8855301933377975222302) (lf 31339772813353) (lf 31339772813353)) (node (lf 999917328870719638) (lf 900825484228100160) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 974905) (lf 6051198666989325418510) (lf 974905) (lf 974905))) (node (node (lf 53328528793625) (lf 1008916280780783688) (lf 53328528793625) (lf 53328528793625)) (node (lf 1548469) (lf 918826691282436136) (lf 1548469) (lf 1548469)) (node (lf 778271) (lf 8322187342) (lf 778271) (lf 778271)) (node (lf 3309863) (lf 7305793441184017317910) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355835527) (lf 3342703) (lf 9076870031144286797860) (lf 13355835527)) (node (lf 15772000427) (lf 7379481339386699038744) (lf 15772000427) (lf 15772000427)) (node (lf 57729259986953) (lf 7527091332868290822190) (lf 57729259986953) (lf 57729259986953)) (node (lf 132506789404841) (lf 16846258284) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 783713206178758790) (lf 107212987547678) (lf 9076689898154307928120) (lf 783713206178758790)) (node (lf 101716973740181) (lf 6641584558137745408030) (lf 101716973740181) (lf 101716973740181)) (node (lf 62127843434573) (lf 7896125296833490157620) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057856721) (lf 107761266884616) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1253401) (lf 1008905279020367907) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 963857187447930910) (lf 4362543145) (lf 4362543145)) (node (lf 794709) (lf 1008911876090396736) (lf 794709) (lf 794709)) (node (lf 210014103650366) (lf 108861181181966) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 88255274414894044227608610) (lf 117660831105102) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819292335) (lf 7084333445201925619756) (lf 12819292335) (lf 12819292335)) (node (lf 1892581) (lf 1080987064193646688) (lf 1892581) (lf 1892581)) (node (lf 3359031) (lf 13153894432) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 1071965570347876384) (lf 1597575)) (node (lf 100617059377319) (lf 123158389555296) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 819749698503360556) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1130533258238197772) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370117) (lf 3441023) (lf 130854232637496) (lf 110511187370117)) (node (lf 1062952877763625100) (lf 7527091320773662916632) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044949476249747652) (lf 918829987132964910) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129722466349) (lf 1130538759554515012) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161207443) (lf 864783498371137576) (lf 1153051260133146692) (lf 14161207443)) (node (lf 31339772698647) (lf 7379481342685233922078) (lf 31339772698647) (lf 31339772698647)) (node (lf 16175079633) (lf 8265006136212335362102) (lf 16175079633) (lf 16175079633)) (node (lf 7852564533) (lf 7674737322161552801800) (lf 7852564533) (lf 7852564533))) (node (node (lf 101715094446217) (lf 918841539252813888) (lf 101715094446217) (lf 101715094446217)) (node (lf 499763) (lf 8855220874082240544808) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 963880277192114248) (lf 2056413) (lf 2056413)) (node (lf 3260681) (lf 7305793440084505690132) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3244369) (lf 101166076067876) (lf 4630814725)) (node (lf 57727112241189) (lf 711652312329994264) (lf 57727112241189) (lf 57727112241189)) (node (lf 918844288368394372) (lf 918828887621337132) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 1130511268676403222) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 900827138058944536) (lf 134153707094086) (lf 1155211)) (node (lf 131403384938639) (lf 900803493592891416) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 8855446057362144362542) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960495) (lf 1130537662458789992) (lf 7449960495) (lf 7449960495))) (node (node (lf 47832447000599) (lf 864785697394393132) (lf 9003074085033454960744) (lf 47832447000599)) (node (lf 135802102669463) (lf 7379517371482252951582) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 1080963973643878454) (lf 1761367) (lf 1761367)) (node (lf 135805189939383) (lf 7231763265011608305676) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 120958896734348) (lf 918844288233209928) (lf 120958896734348) (lf 120958896734348)) (node (lf 1126004373065187498) (lf 7527172394363048755240) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1843421) (lf 1008918473160163404) (lf 1843421) (lf 1843421)) (node (lf 3522847) (lf 101165136543766) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543626759) (lf 3514795) (lf 9076626836764408348708) (lf 1543626759)) (node (lf 128105521160357) (lf 7084324427007554584600) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466154191170060422) (lf 1080958476891324460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 1130512369261789222) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603750407) (lf 756694358199435294) (lf 135255768875116) (lf 25840603750407)) (node (lf 8929043885775664726162) (lf 83571205849112) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707854109071898083468) (lf 8265006135112823734324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129722695761) (lf 882780298318970888) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532435) (lf 900827139535339566) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953558553) (lf 900806792530427934) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 900825486912454720) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 860217) (lf 9529720846) (lf 860217) (lf 860217))) (node (node (lf 10625756967207516225560) (lf 109964250021960) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4362592303) (lf 963862685006069800) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1080987063388209230) (lf 1843297) (lf 1843297)) (node (lf 3457321) (lf 1153056754604359702) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122313) (lf 3482023) (lf 114360350015526) (lf 1122313)) (node (lf 1417261) (lf 7895990173451506008088) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 8264961095818015064110) (lf 7047028805) (lf 7047028805)) (node (lf 128108474212521) (lf 16846340214) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 14026907785) (lf 963859941058854942) (lf 8781713129760258621496) (lf 14026907785)) (node (lf 103916265447589) (lf 756691604454309918) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750395977) (lf 98961684283444) (lf 53331750395977) (lf 53331750395977)) (node (lf 1085498367919587536) (lf 129751499767816) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 31338296188951) (lf 107214464319540) (lf 31338296188951) (lf 31338296188951)) (node (lf 101717107974313) (lf 8265105202209998159902) (lf 101717107974313) (lf 101717107974313)) (node (lf 696345) (lf 8855401031261475225664) (lf 696345) (lf 696345)) (node (lf 17248944320) (lf 135249460641806) (lf 17248944320) (lf 17248944320))) (node (node (lf 99517413531813) (lf 117653516222531) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 8264925065921484406828) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 16845438984) (lf 1876131) (lf 1876131)) (node (lf 3391803) (lf 15838576672) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155655) (lf 3408193) (lf 1071957873766367264) (lf 155655)) (node (lf 125906229502117) (lf 10939760724) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187618913452064) (lf 810742496161595436) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1990891) (lf 1130531058946473992) (lf 1990891) (lf 1990891))) (node (node (lf 79791760605869319544422404) (lf 3219847) (lf 135251071254566) (lf 79791760605869319544422404)) (node (lf 11068532865973856059404) (lf 7084360455804573614104) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729796874249) (lf 7896071250339426730030) (lf 57729796874249) (lf 57729796874249)) (node (lf 1049465172316979368) (lf 1130531062167699512) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13959807112) (lf 1008913529518686238) (lf 7674737355146901635140) (lf 13959807112)) (node (lf 103915996881045) (lf 6641602572536254922782) (lf 103915996881045) (lf 103915996881045)) (node (lf 12396716465226540220488) (lf 963869282075836468) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7986913395) (lf 7231952413996934955016) (lf 7986913395) (lf 7986913395))) (node (node (lf 31338296188949) (lf 100061195821110) (lf 31338296188949) (lf 31338296188949)) (node (lf 106115288703145) (lf 1080950780309930014) (lf 106115288703145) (lf 106115288703145)) (node (lf 12691792315561036808216) (lf 918844280381472840) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3187075) (lf 9002947934765865107470) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3342663) (lf 1098992666072973344) (lf 1597587)) (node (lf 100617059360903) (lf 6420178589958019465240) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 7896071249239915102252) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1130531059349127182) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261243017) (lf 878288798956634136) (lf 114362363281476) (lf 110512261243017)) (node (lf 11142112669538808283150) (lf 8855256894083166552088) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044949476249731208) (lf 95663149400110) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507057823917) (lf 1130537660177088582) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268876947) (lf 918841537642201128) (lf 1153035867104346182) (lf 10268876947)) (node (lf 93694038668630720082395158) (lf 8855220868584682405918) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14430134419) (lf 7896107283534492270646) (lf 14430134419) (lf 14430134419)) (node (lf 16443654324) (lf 8781587002582412951560) (lf 16443654324) (lf 16443654324))) (node (node (lf 101165338640520) (lf 963875884313002048) (lf 101165338640520) (lf 101165338640520)) (node (lf 11584834534455200006170) (lf 7896017203845363302440) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056403) (lf 8855401035659521736776) (lf 2056403) (lf 2056403)) (node (lf 3162383) (lf 1098960780235374614) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 129753378816036) (lf 10000375941)) (node (lf 57728185999397) (lf 7379454317788934766616) (lf 57728185999397) (lf 57728185999397)) (node (lf 47834058006599) (lf 1008900880974069804) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927751) (lf 138001863180320) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155205) (lf 83568521404440) (lf 130855843250256) (lf 1155205)) (node (lf 1071961176664260750) (lf 900803496679899160) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939109294114897932) (lf 7527091336166825705524) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192058031) (lf 1130538762373087342) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517546408279848181766) (lf 918828892922937388) (lf 1153052362329145452) (lf 84023517546408279848181766)) (node (lf 9076653869361651925158) (lf 8855256897381701435422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426781003799) (lf 8855401025763917086774) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805122822326) (lf 107761535320076) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 86441664369572064459407374) (lf 109964249694280) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4094074925) (lf 8855337967672552390696) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 963882478765523020) (lf 794719) (lf 794719)) (node (lf 3178789) (lf 17181098006) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 8781541981979301953572) (lf 4765048839)) (node (lf 1044928033423917192) (lf 7895981166252251250712) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259987013) (lf 810743595673223214) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 1130538757541249062) (lf 1908841) (lf 1908841))) (node (node (lf 10671480971) (lf 864780749256523806) (lf 135256305746036) (lf 10671480971)) (node (lf 64325255864357) (lf 8265105198911463276568) (lf 64325255864357) (lf 64325255864357)) (node (lf 61028197523471) (lf 900818887158333492) (lf 61028197523471) (lf 61028197523471)) (node (lf 1657386792527921232) (lf 9002749773083725561864) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 118209782145159) (lf 878307492533633076) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953542185) (lf 918821191039942686) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510272585) (lf 8855355995265201438784) (lf 6510272585) (lf 6510272585)) (node (lf 1711436585663037500) (lf 7305649321597894688782) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1351843) (lf 963882476215304259) (lf 1351843) (lf 1351843)) (node (lf 516151) (lf 8855401018067335692328) (lf 516151) (lf 516151)) (node (lf 123709958095056) (lf 117656066375764) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457327) (lf 1071946878649925664) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 936856480001851424) (lf 1138821)) (node (lf 8412526037914533249156) (lf 1008923977362178134) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231151800) (lf 8855247897879028072492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 1130538755527983112) (lf 1990819) (lf 1990819))) (node (node (lf 11342520455) (lf 3441021) (lf 1153052357631524902) (lf 11342520455)) (node (lf 130303739125901) (lf 810731501447970840) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 900815588220796974) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 1130538758749208632) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422740499) (lf 86869740642334) (lf 1153030369411907652) (lf 3422740499)) (node (lf 9002857885867424759956) (lf 774706002561171486) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14027432137) (lf 8265105214304626065460) (lf 14027432137) (lf 14027432137)) (node (lf 9224480056519836713138) (lf 7305793433487435923464) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31338296188937) (lf 1008906378532118582) (lf 31338296188937) (lf 31338296188937)) (node (lf 7084382990303170461848) (lf 8264916056523206393896) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 778315) (lf 8855355999663247949896) (lf 778315) (lf 778315)) (node (lf 3416479) (lf 6789140490831622602772) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 1071986461069115424) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 7379409281792660979736) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681115943860034904130) (lf 7527172396562072010796) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241445) (lf 1130517865612050452) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 783715955561054232) (lf 134153572876356) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 864774696573861912) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1053954476615417994) (lf 95665833754670) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080994218401956012) (lf 1130533262801600592) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 12147957909) (lf 963862690173468712) (lf 1153055658313941062) (lf 12147957909)) (node (lf 93696104730989123407757334) (lf 7527082316872943042590) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 46734814781461) (lf 918834384776822838) (lf 46734814781461) (lf 46734814781461)) (node (lf 974963) (lf 1153049057083326472) (lf 974963) (lf 974963))) (node (node (lf 12684796045) (lf 1008911876090257472) (lf 12684796045) (lf 12684796045)) (node (lf 2056381) (lf 7379517376979811090472) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 1080973870054113352) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 6789140491931134230550) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 17181212708) (lf 13221666949)) (node (lf 10920940896786378440712) (lf 7895963151853741735960) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 98531217821732469624815622) (lf 1080958476085788716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 138004682096672) (lf 6912794663) (lf 6912794663))) (node (node (lf 1679501) (lf 1008889885857439768) (lf 129757942218856) (lf 1679501)) (node (lf 92487031301390908245950482) (lf 8265060162915189489688) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912724033677) (lf 8855256909476329340980) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957436268718) (lf 78074452492296) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 87421443301511) (lf 1008913530458210348) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653868811560468630) (lf 864777995511398430) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 1080963974449463350) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986913337) (lf 134149814779916) (lf 7986913337) (lf 7986913337))) (node (node (lf 122058542669966) (lf 1008916274136809507) (lf 122058542669966) (lf 122058542669966)) (node (lf 12953559213) (lf 7896125290236420390952) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 117653516222542) (lf 6376054815) (lf 6376054815)) (node (lf 3326245) (lf 8707691947592964833302) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 8781695104366632828964) (lf 13355786375)) (node (lf 3154485291) (lf 6641611576436974796824) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453641) (lf 8855247898978539700270) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047028777) (lf 16845946950) (lf 7047028777) (lf 7047028777))) (node (node (lf 11745353871) (lf 918821190502998046) (lf 7674728341350577111096) (lf 11745353871)) (node (lf 93091568025196665124454420) (lf 1008889887736987672) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1712209) (lf 900818889842688052) (lf 1712209) (lf 1712209)) (node (lf 132507192074449) (lf 8781397851398063046664) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7896026202252887867526) (lf 98966985932852) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825639465) (lf 86867056377886) (lf 3825639465) (lf 3825639465)) (node (lf 5839069209) (lf 1008911876090347584) (lf 5839069209) (lf 5839069209)) (node (lf 210014640652382) (lf 9076536752677232869390) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1351717) (lf 112161125793868) (lf 1351717) (lf 1351717)) (node (lf 12953575607) (lf 1080956277868068904) (lf 12953575607) (lf 12953575607)) (node (lf 140752589652176) (lf 8855446079352376918102) (lf 140752589652176) (lf 140752589652176)) (node (lf 3375413) (lf 11140382752) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138823) (lf 3260741) (lf 140750642249760) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1080987068958376032) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140750441906360) (lf 819749695819005996) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852597349) (lf 16845471756) (lf 7852597349) (lf 7852597349))) (node (node (lf 11342520453) (lf 3359103) (lf 114361557975096) (lf 11342520453)) (node (lf 1062952877763674276) (lf 810731504132325400) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035269) (lf 8855337970971087274030) (lf 128107132035269) (lf 128107132035269)) (node (lf 68727060930667) (lf 1130531062973005892) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013707411) (lf 810740302842593320) (lf 1153035866970128452) (lf 12013707411)) (node (lf 1499191) (lf 8855211861385427648542) (lf 1499191) (lf 1499191)) (node (lf 132506252353737) (lf 1008905280899776564) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389566565) (lf 8781532959386884407304) (lf 8389566565) (lf 8389566565))) (node (node (lf 84122774184073) (lf 900827140743299136) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845495894168) (lf 783718699374067752) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1827037) (lf 1008916274136858696) (lf 1827037) (lf 1827037)) (node (lf 3178761) (lf 134150351650836) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630618117) (lf 3539279) (lf 140753863868448) (lf 4630618117)) (node (lf 1384489) (lf 7895918115857467949080) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 8265042159511796252716) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 1130537656821645332) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217674763) (lf 864780748853870616) (lf 127556637229126) (lf 42334217674763)) (node (lf 131403384971407) (lf 8855301930079440338968) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 95665833803822) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211023) (lf 140754334384208) (lf 7584211023) (lf 7584211023))) (node (node (lf 1237015) (lf 810742501865848876) (lf 1153051260938453072) (lf 1237015)) (node (lf 135802505339063) (lf 8264952079822667284510) (lf 135802505339063) (lf 135802505339063)) (node (lf 7852433429) (lf 100061195911222) (lf 7852433429) (lf 7852433429)) (node (lf 7986667575) (lf 1153052355618258952) (lf 7986667575) (lf 7986667575))) (node (node (lf 14765162636) (lf 105561438314560) (lf 14765162636) (lf 14765162636)) (node (lf 1466539) (lf 7379562412976084877352) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 1080976068271784012) (lf 8389369941) (lf 8389369941)) (node (lf 3440927) (lf 8781388851895389683734) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543577607) (lf 3375457) (lf 8707691955289546227748) (lf 1543577607)) (node (lf 128105521160359) (lf 6420241640352802766872) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035945575462789314) (lf 963864886579478572) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 16845684774) (lf 15638257831) (lf 15638257831))) (node (node (lf 13758734477) (lf 89620399226904) (lf 17181769832) (lf 13758734477)) (node (lf 12282388627) (lf 963853888912998424) (lf 12282388627) (lf 12282388627)) (node (lf 8117504253868195217548) (lf 864790089736650804) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946281) (lf 8707538817509052563464) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118207768879239) (lf 94566322036780) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813337) (lf 864777998195752990) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108007568553951382) (lf 7896107289032050409536) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 958569) (lf 6051207674188580175886) (lf 958569) (lf 958569))) (node (node (lf 53330676293663) (lf 1080973872671359048) (lf 53330676293663) (lf 53330676293663)) (node (lf 1548461) (lf 963862685006020648) (lf 1548461) (lf 1548461)) (node (lf 15101321431) (lf 1008923970718318670) (lf 15101321431) (lf 15101321431)) (node (lf 3326247) (lf 8781713111068560949270) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208417415) (lf 3375473) (lf 101166210285606) (lf 11208417415)) (node (lf 11745452171) (lf 7527055291976643887128) (lf 11745452171) (lf 11745452171)) (node (lf 5436416069) (lf 819750794927980590) (lf 5436416069) (lf 5436416069)) (node (lf 128108608430249) (lf 16846274670) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9597722761) (lf 89620801552414) (lf 1153030368606601272) (lf 9597722761)) (node (lf 134702591025331) (lf 7084306415907579953182) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750412361) (lf 8265060178308352278580) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419347153) (lf 108860778528776) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 18143619768341) (lf 1008905283517022260) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362543129) (lf 1008893184392724510) (lf 4362543129) (lf 4362543129)) (node (lf 6510256153) (lf 1080969471202066496) (lf 6510256153) (lf 6510256153)) (node (lf 1720439936224313406) (lf 114358739402766) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 88255274378863047984037892) (lf 123158389325902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 7379481350381815316524) (lf 12819292319) (lf 12819292319)) (node (lf 1925349) (lf 2056219) (lf 1925349) (lf 1925349)) (node (lf 3408183) (lf 13288128544) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204363) (lf 3211591) (lf 1107994367903711264) (lf 1204363)) (node (lf 96218610196615) (lf 131952335093872) (lf 96218610196615) (lf 96218610196615)) (node (lf 680003) (lf 7379562415175108132908) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1130537656284774412) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261111941) (lf 3473791) (lf 134152767569976) (lf 110512261111941)) (node (lf 1433647) (lf 819738700300075032) (lf 1433647) (lf 1433647)) (node (lf 936859236700815496) (lf 7896125293534955274286) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792429613) (lf 140754334285892) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 945853788350218387) (lf 878307491728326696) (lf 1153052359644790852) (lf 945853788350218387)) (node (lf 65424767508519) (lf 7527055295275178770462) (lf 65424767508519) (lf 65424767508519)) (node (lf 1080987069898653896) (lf 8855301946572114755638) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 7852433461) (lf 8560181037701221892104) (lf 7852433461) (lf 7852433461))) (node (node (lf 828746454143238280) (lf 105558351306816) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499755) (lf 7084360464600666636328) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 1008916274136907848) (lf 1827027) (lf 1827027)) (node (lf 3293449) (lf 1153055654958497812) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3260753) (lf 107763145932836) (lf 9463472261)) (node (lf 31338833174537) (lf 6346436649659320827928) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 7896125292435443646508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 1130533258909286422) (lf 7449944167) (lf 7449944167))) (node (node (lf 11610988683) (lf 918823944382414872) (lf 135253218738246) (lf 11610988683)) (node (lf 131404458745999) (lf 900803493995544600) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344237589254090412032012) (lf 1008901982364893230) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449927727) (lf 1130538761970434152) (lf 7449927727) (lf 7449927727))) (node (node (lf 47832447049751) (lf 864785690951942188) (lf 1153051262549065832) (lf 47832447049751)) (node (lf 100617327796375) (lf 819741998834958366) (lf 100617327796375) (lf 100617327796375)) (node (lf 7986667591) (lf 963870381587464246) (lf 7986667591) (lf 7986667591)) (node (lf 135805928259798) (lf 8559928838321111941132) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 1302559) (lf 109962102161480) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 900812289685913640) (lf 1548349) (lf 1548349)) (node (lf 1810637) (lf 1080976068271833164) (lf 1810637) (lf 1810637)) (node (lf 3178785) (lf 107762206408726) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2617368583) (lf 3539297) (lf 1153022670682914852) (lf 2617368583)) (node (lf 128104447385737) (lf 7379472332187444281368) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575395639430) (lf 6715425586424339398702) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 1130531060959739942) (lf 16577781959) (lf 16577781959))) (node (node (lf 43433863667727) (lf 878296495940796446) (lf 17181802604) (lf 43433863667727)) (node (lf 1482805) (lf 963853888913047576) (lf 1482805) (lf 1482805)) (node (lf 44535523139655) (lf 8855301945472603127860) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577312605488510992464) (lf 1098953083653980168) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118209782145171) (lf 95668451377198) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543159) (lf 7896107270340352737310) (lf 4362543159) (lf 4362543159)) (node (lf 6510272597) (lf 918839882334961728) (lf 6510272597) (lf 6510272597)) (node (lf 1693418338862825528) (lf 6125057700878335901710) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1297089473536073752) (lf 112163272900684) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 4362592287) (lf 1008898681950863400) (lf 4362592287) (lf 4362592287)) (node (lf 6510223393) (lf 123153624596558) (lf 6510223393) (lf 6510223393)) (node (lf 3375405) (lf 11006148640) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40134926082057) (lf 3252619) (lf 127554489745446) (lf 40134926082057)) (node (lf 24741897609229) (lf 8264925054926368129048) (lf 24741897609229) (lf 24741897609229)) (node (lf 4899512329) (lf 8855256906177794457646) (lf 4899512329) (lf 4899512329)) (node (lf 132506789159081) (lf 2097403) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9530605704) (lf 963857187447791646) (lf 9003074058645175894072) (lf 9530605704)) (node (lf 103916265447573) (lf 7895963155152276619294) (lf 103916265447573) (lf 103916265447573)) (node (lf 62127843418185) (lf 963869282075787316) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153054011731837136) (lf 130851011411976) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 2214797335) (lf 864791194952532022) (lf 2214797335) (lf 2214797335)) (node (lf 101717107974297) (lf 8855401012569777553438) (lf 101717107974297) (lf 101717107974297)) (node (lf 794697) (lf 963875881695756352) (lf 794697) (lf 794697)) (node (lf 17248813248) (lf 17181032462) (lf 17248813248) (lf 17248813248))) (node (node (lf 95119098552453) (lf 117660831105108) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702584) (lf 783720901484331052) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 1130504670667014152) (lf 1925351) (lf 1925351)) (node (lf 3440955) (lf 15972810784) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155659) (lf 3473729) (lf 1098979471933243424) (lf 155659)) (node (lf 6641602578041397330052) (lf 8322187331) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744825) (lf 810742496564248620) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925315) (lf 1130533257969762312) (lf 1925315) (lf 1925315))) (node (node (lf 9740205152083657170950) (lf 3375485) (lf 17181229094) (lf 9740205152083657170950)) (node (lf 90673421238057828838834188) (lf 7379508360984463310872) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028745) (lf 8265006131814288850990) (lf 7047028745) (lf 7047028745)) (node (lf 1080992019110232232) (lf 1130533261190987832) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 13959790728) (lf 1080950779504255006) (lf 8560181070686570725444) (lf 13959790728)) (node (lf 134702322458773) (lf 7084324430306089467934) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396716473473078771784) (lf 1008905279020630068) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16577896691) (lf 7305739390291907379208) (lf 16577896691) (lf 16577896691))) (node (node (lf 2214797333) (lf 963870386754863158) (lf 2214797333) (lf 2214797333)) (node (lf 106115288703129) (lf 7084324435803647606824) (lf 106115288703129) (lf 106115288703129)) (node (lf 778333) (lf 918844280784126024) (lf 778333) (lf 778333)) (node (lf 3260675) (lf 1153052356020912142) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 1107999865461932064) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 6641539518842936737816) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 8265006130714777223212) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1130494775867523092) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379454317793297612932) (lf 756694357796782104) (lf 127556503011396) (lf 7379454317793297612932)) (node (lf 11142328850567594852390) (lf 819738703387082776) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1663051) (lf 963865983540903982) (lf 1663051) (lf 1663051)) (node (lf 132507057627309) (lf 1130538759688732742) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 99516071190675) (lf 92369916117032) (lf 8707908146763358076998) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 783713204902936606) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5704933445) (lf 8265042165009354391606) (lf 5704933445) (lf 5704933445)) (node (lf 134706416615604) (lf 9002947931467330224136) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 101165338624136) (lf 963875879145463872) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564861) (lf 8264952085320225423400) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 963880279742267464) (lf 2056395) (lf 2056395)) (node (lf 3244303) (lf 1107967979624333334) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074117765) (lf 3342681) (lf 130852890460196) (lf 11074117765)) (node (lf 57727112224777) (lf 7527028270378879615000) (lf 57727112224777) (lf 57727112224777)) (node (lf 98531217821735768226848834) (lf 1080958476085739564) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449927719) (lf 138001997414432) (lf 7449927719) (lf 7449927719))) (node (node (lf 11610988677) (lf 107212584943640) (lf 134154378182736) (lf 11610988677)) (node (lf 1071961176664227982) (lf 918817892102406168) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724082829) (lf 819754093865517108) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436268774) (lf 1130538762775740532) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 87421443301523) (lf 94563235029036) (lf 1153055660864077932) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 7379562407478526738462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 963870384137617462) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 108861046964236) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 104464276177038) (lf 963880282359513160) (lf 104464276177038) (lf 104464276177038)) (node (lf 8389107765) (lf 900812292772921384) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 8855446073854818779212) (lf 6510338079) (lf 6510338079)) (node (lf 3195173) (lf 7231952421693516349462) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9597689991) (lf 3342691) (lf 9002902910864219226148) (lf 9597689991)) (node (lf 1044936279962468488) (lf 8264916047727113371672) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 40136939708425) (lf 810743596075876398) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161865) (lf 140754334040102) (lf 7584161865) (lf 7584161865))) (node (node (lf 11745222795) (lf 878307491057238046) (lf 17181868148) (lf 11745222795)) (node (lf 93089501971846011145191444) (lf 8855401009271242670104) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 100949364644900102929465414) (lf 7896107282434980642868) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192107241) (lf 1153011673687425032) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6715326495144419672198) (lf 900818886352986164) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953542169) (lf 8265060166213724373022) (lf 35737953542169) (lf 35737953542169)) (node (lf 794711) (lf 918839885421969472) (lf 794711) (lf 794711)) (node (lf 1711436585662906428) (lf 8560027918612425900046) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1368227) (lf 1008918477656555596) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 963862687556223016) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668572) (lf 1080987063388209236) (lf 140752589668572) (lf 140752589668572)) (node (lf 3506479) (lf 1098968476816801824) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 1044942872669356064) (lf 1204357)) (node (lf 8412526040113556504708) (lf 117658683932758) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 810742499248603180) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 140754333794312) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490004103) (lf 3473789) (lf 1153055656166457382) (lf 13490004103)) (node (lf 130304812884133) (lf 7896017195049270280216) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035271) (lf 900815588623450158) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 140754334187576) (lf 15906726091) (lf 15906726091))) (node (node (lf 5570224147) (lf 107212987924510) (lf 8560226106682844512324) (lf 5570224147)) (node (lf 9002839869819446395028) (lf 774706002963824670) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 132506252353741) (lf 8855401024664405458996) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007157) (lf 7674728314962298044424) (lf 2007157) (lf 2007157))) (node (node (lf 2214797321) (lf 1008913531129298998) (lf 2214797321) (lf 2214797321)) (node (lf 864792845495992488) (lf 8855211866882985787432) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 778267) (lf 918844283468480584) (lf 778267) (lf 778267)) (node (lf 3449251) (lf 101165002326036) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 1099008059235991584) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 7526983234382605828120) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926090784102505085681668) (lf 900814488709169196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443613413) (lf 1130531059751780372) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 810737553325326360) (lf 135253084520516) (lf 13624270987)) (node (lf 91277957943849737030778894) (lf 864774696976515096) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1679437) (lf 963865983540953134) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 1071971067906097179) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516071190661) (lf 1008898686447255592) (lf 1153056757825585222) (lf 99516071190661)) (node (lf 101717107957927) (lf 810734799580200990) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820693) (lf 8265060179407863906358) (lf 6241820693) (lf 6241820693)) (node (lf 7986896951) (lf 8781713103371979554824) (lf 7986896951) (lf 7986896951))) (node (node (lf 14832279693) (lf 1008913531800387648) (lf 14832279693) (lf 14832279693)) (node (lf 1564851) (lf 819747496795750440) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 112155823816780) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 7305649325995941199894) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 7231952429390097743908) (lf 13221798021)) (node (lf 101716168335525) (lf 8264898033328603856920) (lf 101716168335525) (lf 101716168335525)) (node (lf 127008023060679) (lf 94566322176044) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 17180131355) (lf 16040927463) (lf 16040927463))) (node (node (lf 13758734477) (lf 1008895936929988632) (lf 130857453863016) (lf 13758734477)) (node (lf 12282405043) (lf 8855355973274968883224) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323533) (lf 819754096549871668) (lf 130306155323533) (lf 130306155323533)) (node (lf 131957436235950) (lf 81372987424776) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 100615985504407) (lf 1080958479508570156) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 7896071241543333707806) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 7527172407557188288576) (lf 135804116066455) (lf 135804116066455)) (node (lf 974953) (lf 17181016076) (lf 974953) (lf 974953))) (node (node (lf 999903581552427150) (lf 1008916278633300040) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1581245) (lf 8265060171711282511912) (lf 1581245) (lf 1581245)) (node (lf 778319) (lf 123151745450062) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 9076626829067826954262) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134610055) (lf 3195245) (lf 9076843009546522525732) (lf 10134610055)) (node (lf 11745468587) (lf 6715398552731947221016) (lf 11745468587) (lf 11745468587)) (node (lf 7047028807) (lf 7084369475098456277038) (lf 7047028807) (lf 7047028807)) (node (lf 108807456308923179341512744) (lf 16846028880) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 96217938911371) (lf 918841536971112478) (lf 1153029269094957112) (lf 96217938911371)) (node (lf 93091568025198314593222676) (lf 1080947481775046680) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 44535523156041) (lf 918833285265195060) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303419363537) (lf 1153012773199069192) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 7896026205551489900678) (lf 98961684193332) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825639449) (lf 1008893184392675358) (lf 3825639449) (lf 3825639449)) (node (lf 712729) (lf 105561438404672) (lf 712729) (lf 712729)) (node (lf 210014640652350) (lf 101164599672846) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 29140078370853) (lf 112158508154947) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575599) (lf 6641611587432091074604) (lf 12953575599) (lf 12953575599)) (node (lf 843877) (lf 1008923972597448790) (lf 843877) (lf 843877)) (node (lf 3391797) (lf 140748628738080) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 936857579513495584) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 123156242071648) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 8264961094718503436332) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1130504670935449612) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490004101) (lf 3383707) (lf 127555697705016) (lf 13490004101)) (node (lf 1062944631225090188) (lf 7084369463003828371480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595131529) (lf 900815591307804718) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930637) (lf 1130534361507938372) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161191059) (lf 819747502097350696) (lf 8707908145663846449220) (lf 14161191059)) (node (lf 31339772796967) (lf 774706005648179230) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206729) (lf 1080962874937835572) (lf 15101206729) (lf 15101206729)) (node (lf 8389566549) (lf 9002893888271801679880) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715094462613) (lf 918839888039215168) (lf 101715094462613) (lf 101715094462613)) (node (lf 864792845361676440) (lf 7895990182247599030312) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810643) (lf 1080973869248528456) (lf 1810643) (lf 1810643)) (node (lf 3211529) (lf 17181081620) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3178833) (lf 91270471270436) (lf 2483200005)) (node (lf 31338833174565) (lf 8264852997332330070040) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907571875973) (lf 8855337969871575646252) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 16845553686) (lf 16443547813) (lf 16443547813))) (node (node (lf 42334217674757) (lf 878307490654584856) (lf 129755660517446) (lf 42334217674757)) (node (lf 105015105872015) (lf 864774699660869656) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162573) (lf 8265105211006091182126) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584210991) (lf 1130533264412213352) (lf 7584210991) (lf 7584210991))) (node (node (lf 30238650343447) (lf 819749701120606252) (lf 1153052360450097232) (lf 30238650343447)) (node (lf 101717107859607) (lf 8855247890182446678046) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135043605) (lf 963870381587415094) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896951) (lf 1153055654153191432) (lf 7986896951) (lf 7986896951))) (node (node (lf 14765490324) (lf 107215269625920) (lf 14765490324) (lf 14765490324)) (node (lf 2056371) (lf 864783493069537320) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 112158508171340) (lf 8389369933) (lf 8389369933)) (node (lf 3473695) (lf 9002749780780306956310) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 8781478931584518651940) (lf 2617319431)) (node (lf 128104447402121) (lf 6641602569237720039448) (lf 128104447402121) (lf 128104447402121)) (node (lf 963880284776317062) (lf 8855446056262632734764) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577847527) (lf 1130504672680280102) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 83571205759000) (lf 130857722298476) (lf 1171471)) (node (lf 16308953267) (lf 1008889885857792024) (lf 16308953267) (lf 16308953267)) (node (lf 8707800064226900869260) (lf 864790090139303988) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856946257) (lf 1153003977105915912) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782161559) (lf 864786796906020910) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655861) (lf 7527172388865490616350) (lf 3825655861) (lf 3825655861)) (node (lf 1108003719927611542) (lf 8265042170506912530496) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7852597305) (lf 7674521152677973508110) (lf 7852597305) (lf 7852597305))) (node (node (lf 53330676293657) (lf 1080973874818842696) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 1008898681950814248) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1080981565829988430) (lf 15101321375) (lf 15101321375)) (node (lf 3375401) (lf 9003074039953478221846) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13355901063) (lf 3408241) (lf 107763280150566) (lf 13355901063)) (node (lf 15772016811) (lf 783709903281045528) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874309) (lf 819750795330633774) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 16846323828) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14026924173) (lf 86867056287774) (lf 1153035866164822072) (lf 14026924173)) (node (lf 99517816152213) (lf 7379454321087469649950) (lf 99517816152213) (lf 99517816152213)) (node (lf 62127843434569) (lf 8855355988668131672116) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419314385) (lf 114358336749576) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1677910037) (lf 1008913530995081268) (lf 1677910037) (lf 1677910037)) (node (lf 3825541145) (lf 1080950779504394270) (lf 3825541145) (lf 3825541145)) (node (lf 696393) (lf 105561438453824) (lf 696393) (lf 696393)) (node (lf 141303419248833) (lf 127552879132686) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 88255274414891845003001860) (lf 8322138179) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 783720898799976492) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 1130484879457419272) (lf 1990885) (lf 1990885)) (node (lf 3424567) (lf 13959299104) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335435) (lf 3227975) (lf 140750776483872) (lf 1335435)) (node (lf 127005338443943) (lf 131949717749827) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 7527136367765052981292) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 1130538755796418572) (lf 7315693605) (lf 7315693605))) (node (node (lf 11342651529) (lf 3506559) (lf 135252279214136) (lf 11342651529)) (node (lf 25841409253391) (lf 819738700702728216) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560226109437932765320) (lf 8265060175009817395246) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792233005) (lf 1130517868967493702) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1220629) (lf 900827139132686376) (lf 1153055658179723332) (lf 1220629)) (node (lf 65424633258023) (lf 783713201815928862) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728595) (lf 7527172402059630149686) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 9002902895471056437256) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84122707067016) (lf 105564055699520) (lf 84122707067016) (lf 84122707067016)) (node (lf 516147) (lf 7379508369780556333096) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 1080973869248577608) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 738672804677025814) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 108862657576996) (lf 10000343173)) (node (lf 57728185999399) (lf 6641584554839210524696) (lf 57728185999399) (lf 57728185999399)) (node (lf 1026930679425286276) (lf 8265060173910305767468) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 1130538756467507222) (lf 7047274567) (lf 7047274567))) (node (node (lf 13758472331) (lf 918841536568459288) (lf 17181491270) (lf 13758472331)) (node (lf 855780147877691534) (lf 7896107267041817853976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827885064449117683724) (lf 1080959576402952238) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449731119) (lf 1071986461069115419) (lf 7449731119) (lf 7449731119))) (node (node (lf 84023517438318590189256710) (lf 878307491996762156) (lf 1153052362060709992) (lf 84023517438318590189256710)) (node (lf 105015642742935) (lf 819741999237611550) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839052823) (lf 1008906378532257846) (lf 5839052823) (lf 5839052823)) (node (lf 135805928259766) (lf 9395503116) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 18144022421519) (lf 109956397858883) (lf 18144022421519) (lf 18144022421519)) (node (lf 4362575925) (lf 900812290088566824) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 112158508220492) (lf 1826911) (lf 1826911)) (node (lf 3211553) (lf 129752439291926) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4764852231) (lf 3162467) (lf 7305793448880598712356) (lf 4764852231)) (node (lf 128105521160329) (lf 7527046284777389129752) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 7084360467899201519662) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1130533259983028262) (lf 16577781927) (lf 16577781927))) (node (node (lf 9961448981879698046982) (lf 783715955963707422) (lf 134156391448686) (lf 9961448981879698046982)) (node (lf 31339638579237) (lf 1008889885857841176) (lf 31339638579237) (lf 31339638579237)) (node (lf 61028331806791) (lf 864790092823658548) (lf 61028331806791) (lf 61028331806791)) (node (lf 1657386792662171752) (lf 140746615422984) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 100615985488007) (lf 819754099167117364) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772715033) (lf 8265042151815214858270) (lf 31339772715033) (lf 31339772715033)) (node (lf 5839167561) (lf 918839882737614912) (lf 5839167561) (lf 5839167561)) (node (lf 2056435) (lf 90169483231246) (lf 2056435) (lf 2056435))) (node (node (lf 303139) (lf 112155823800387) (lf 303139) (lf 303139)) (node (lf 532543) (lf 1080956277062533160) (lf 532543) (lf 532543)) (node (lf 12986944728738600452128) (lf 131949717749838) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391789) (lf 828752495148040224) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9740061028098481635332) (lf 3424633) (lf 129753513033766) (lf 9740061028098481635332)) (node (lf 59926403964965) (lf 8855220865286147522584) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259970569) (lf 7379562416274619760686) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080992019110461640) (lf 1130511270958104632) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 114358739894408) (lf 963877533244899358) (lf 1153051259327840312) (lf 114358739894408)) (node (lf 101716973625493) (lf 8264898036627138740254) (lf 101716973625493) (lf 101716973625493)) (node (lf 62128917192781) (lf 1008905279020580916) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153054011731804368) (lf 134149546344456) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 31337759301641) (lf 900819985864613942) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719529) (lf 963857189998084126) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510157849) (lf 8855446067257749012544) (lf 6510157849) (lf 6510157849)) (node (lf 141303352131776) (lf 7674674275065304383502) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 125905692598437) (lf 123151745450051) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806208975238779568160) (lf 7084360466799689891884) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990887) (lf 1130511267736879112) (lf 1990887) (lf 1990887)) (node (lf 3522875) (lf 16375513120) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p33193 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4a965c59f09a51b2632b88890c0a1b22964d23f10d1492e30287208c43105c310853108651566210848d2495155e2ab859d0ab14b1e03c91faa58b1c1c31a860ea58714cc219413f8832113409f92b510414b0629f8abea57f19242a3844c8697214c3ce434986920ebc1a552bd8c521a1295dc72105a61ac295cc87d0f4d4ade007800b02cd11562108454a56b21c43d7431380e61162187c31307520c3a959c5d50bc9476603c91d8a56305442ec8554a55f1254315867e82df0f0c1df83c1181d05ae0b7801702d54ab60f28047040d1ca61b5835306ca2a5a392c37706e62a12358c7290bee1c92356c6b10bea1ab2955c2852553223c3f0c87b0fc14a9e38c871d1aed4a960da811323054a8e3bd85eaa54318e4107529f86820cec131529d8d1a1b2294dc7070e454a661d392978bae073219ac33506620eea94ac5bb244908ce1fa83f704654a4e1f98342a523044c0b4528d9052222c41847dfa51a1f7a0fac1df00660a040fa528f8e0e22223a2c11302651d063a085ff0e89430686190c50daa4302946c88b11314a2e0f392898cbe08ca943c6b924594a162dd85e4a5070ec414a528187aa0a522f6c3ab076210422f5c5ed0b2a17aa93fc8a10fff0e9440687fea4fb0ca444d87f791021fda93dc41f0c6a110293cc5f30d9149de20f8639088149d639f873d0682154a939c33b0aa549c61f786c8a44b175c2f250d3a44a434a937c1e904e2009a92ac05924a949b632786c6a4d70c7410b526987de102a933c64d089710642255265805200cc77252638cb21b1a930c41900ca113292fc1e70cb6183a92ec6cf0f29496e129865b00d608ba3e3c0830f8e22143cb52598d9e21a292bd23f106d495620c844b24a7020c40dc81b11061e52928ce770e9239ea927c7491d65493638b8e34a497010c21f470b8c1e1d7c38585a8a493193c340524786c60dd468c41f983be1f2c0fc524587b60ff243fca510cda2b0a3c7c78f10fd490e1e18764a48316c43b14431882e10c2223c419088d48fe441881aa47b3f747fc823b1fd948ee6ac8b6103a22b0a91cc1df03e945a615f86ca85eb0f1c3b2428d8dd218bc35586a90ef61de41e685b92472179414685a10d9a46dc8b491ab0e460bd41dd47c9882e185c23b84308f471e8c3e452398ef60f3436691b722d246ac137872306020a4a91bc4a90b5e12f291ac1510bb2073a8bfc3f522fd48ce0d483e3026e0702918c1a907ce03740e1521187b64842917c3c90d3e1da2404c5df0802131642c885b101112fe25f8589098948b62db869722c910560f280410c6e0c0412c820c882710541d38412a457013421d445d80ee1172914c5df0ee6489e8ad885488bb10842a7865d08b9487e2a7921ea1a7425c3a990d2a44b1d6c3a7909ea44718ac21c522183ce0cdc12a8230a43f0d04903521d8c521a0290dc65d24331c1c90bc33b0e85485616b83baa4270b3c1a2521187861002907c11302d948361378292a41718e4027843ca41322143e352078e0e1d0a902c351147d480e24791d38ca6480208ac11507751f36089804b060e04ca3c5c78b0f99211643888448f63474c3d844578842115a900c42108b147ee21091faa3ff07f401351eda3da1ec28bbc6b305891ede3c887b6906745dc41951fd8d1a1b1a8fdc66108b147e632f8230a3ef079c11951f58232059a8f9c11302cd47c628585e4a3df16ec20251ed912e21528f5c6050e4547a613782c4a3cf19748f2c42108b9478e8ea85dea3c31084330845ca3bf079c3308232a3bb0f3c20847a390fa1e8a417c897105d1eae43887aaa3b71c1c3904811910a20428ecc66104611e463c88832a3af222c3ef51d5a2c6215a8e9c897110d47462de8817879e06e23e5c81710a61f2a421c811110a210a8a6c5bd2299473e408888510d5473638c83c70ecd472e1a791c9879e102a8e3c66903de410a8e2c68d0d55470e8ad8770a383225437051bf8fe2220444651bd84de0b028ddc6510cfd46e62f9873e8d1315ec6cf46878d0e17cc34451b78bfe181436351b58be617d436351b38b9e45aa444c6570e7d1e3644486990f1a21dc3724895912a225c43a48798f2221e28d8c771235f456c44351ad8b9e1ad43b651ab879a102a8d4c38b0815469e1c39156a34b07a40f583baa347173c1ef86b5233f467c1ff51a184de0a628cfd14f0ee5454e35a91528dc719a4371519da3160ffa8cdd18b07f946660fd83d10525465e1e183c118711fbe44587eea32b108c21285a8a3270b2c175519187860f7434c918ca31f0b3c13783d1077546361b4871907fa1d948c5d163100946261ba8369150d461e1e99185825a06da8c1c1b9036a0f4c0995181870606928bfc14f039545f6314867e8f9f1f14367c8830f9d1b3636685fd0d9d45ee450880b87fa1e4e3c9880a8fd31e4c3f451798d6e1ccc3b7485f8d6a173c399876c8f0b1e1442f85f0a2ef21ec44e51758ee645ce1559171913a1f9643d87e4a2df1adc8b6c5d30ee545ae35a8772a2d30fbc3bd47e3912e1f8a8b3c113004d4596370876910ee458e4458888a2c3200c8afc8970f61457644f87b990b61ee28adc897112945661c291578796102a8aac3d10529454e1ef85cf0ee64546200914f912a225c401514d81aa10161ea81b8880713e42e185de873310141cc8402a29706a42e383dd0381) (ReplayFast.packedGroup 6 0x6647b090511fbe177423484e11b2a17ac9ad9057263a1a1c40f90558da64d62827c25f20753e3603484571116410494f80a7033206544388f6120a641447ef8f8d0bba017c31f84e10896207440f8811107620342838503209e1b6c257935120a94a7e03490411116115c9a6809f26c24a7c1298f6109c2414294fc457208240fc270929ea5e34d5c30b803910d62044219529f9eb2098c82085dd253e061c7c5920f25e20cec9878da2a53f2afc29e929f1ed94d86034809f1fba2aec2ee81871b2a4bc47c5529fa53e1d029afc3ab036d4d7631f844aa6b320ec28353578c2e19ba9aad2cd25ad222e4458fdca6a712d43e453518c6210f2837c75320dd4c3e29e8f6c91170d3c034904108ae4c3c9a9888b26a217ac9ac935726b64d529acd3450d0d4d4622b935926a240fa9adc6eb0d0d4d662ee8d94a0bf0fbc8e4488ba082417c6c98bbd110a47e4445903ea6af2ef41b98d50a6ab225c7b284e320c941be3ad906ea6a74104234903ea61f01a4820930f013e115c81f819115764d462708f5ea4eb02ec013505fa4ea417a987d30f04ae4d36034845710e24102987c069269a027c987834f04c641042ee819115822aec55f85eb112e138429e86eb0c9e3db48db873ca69f46dc99d534da08201a4234930ea68b1ddc209530f88ae40fa978c113261d4b1632791fca5872aec6a881d706ce365467192bf8b760f4c0dc5277887e18d47b5527589c248de3ad8f66a0bf1d6c8314f698b7606d244bc4e109be3da2445c53d20952216821823f206d220632d822e90fb11d4234905e90f70c540b547ab8f560022360c68b0d8121c6240846920c5219e329845a90cb197c93a486380ea4d1242dc04f24ed0a36346828c899b107c2664859883e4b12429c06525e1214620c92be909f13c491b41c38352070a0f9c1df03e507de0ef81f6885b105c216442f882e10ba21ac417086907160d481c4838306a40e0421983c20862226c419089908560f0821488931064224480d88f64b0a3ddc80d0f751fee42d87fa905b216c42c480190b620b23cfc8010f3d208e4298822905721ec41547db90f61f6a3f8c8810fe11f6644087d88fd7222c3f5478791161e1a414c88b10511ff644b87fc8fe7225c3f942cd90e20b323e1c8710f8520ee43e883a8f8321f43e047a1910a1e822f8c8670be1213643285f09097218c2f8459390a2164a424c84d0b251ff642485928ff7213c2c947eb9096164a1d2c7fd07491e1e3fd83a4859b1fac16640098f0e00229a5c64d00ca1384225531d80be4c7296bc06525ad4bae23892ea8627108418952a183ca4a820fac61f03e9499e0329266a4631744918522b883e48aa9a4c3ef2355488e20f92228e1b1d7c386427983d209e2117c1e7045d08b60f3822c895b108c256514b83aa452a107c1e5041d08360f2820c84130794104420b83ca082a115c1e7045510ee20f843a8883107c220445b8842116a16dc1eb05b5081e0f28206887b107c21e4439883e10e28fcc07523f1220e32e8882a44301d491051df80f2477a905c41f24151336266843ca68f0ed41d88344a68b079c0b580ed04554d0e15d86cca683051c013454f81ca009a14dc54f24350a5e14b83ab05351ebe3d788710f514cfe03691e4a5df197490052c380724b0a92dc06d23f71964900518f80da47ea15cc63125dd0ace1f9918e8463094c03581e724b6196c15982b904614cf6035825325c11f5640087d4846308c419783baa677195c39e5259a4b219ba914c5c5245147e60f3834123f108ce0f38233038d4b26964866ea673079c19c865f04594b860f392e0a587105c30b92c2a5fb106497e53378cbe0ce4903533580f24782999c1e105460852219c4170865085e0f08216a6630cec3a0528980ea079c1a09288a65f18bc8ed532d83ce4cb28ecc1e706724762996c33723b14cae03991e4a6531c1c993c63524d54b8632f92e0a64b1c1c991c65f0e791e7643688530f3a020a439c19b10e5220e21080770a9e116a22cc42100da1162437c88510dd1e9644187a4a64300740794873807e029a360c6c10faa200443947f9912e1fe41d2531f8f5e21c43cd52e38ca64b8a003c17d000d4c7632284e508954c6e1f881c6a6330c5498bc7070e7d4c56210865309261162989c1e723b1021e0328086a6230f3414952cf8c521bac92447898012113496787888f4f176409fc3f10399001e02f84190a7e06fc226813f103e001c43e87a701bd10fe20f843ea61f4a440b6930d87ea4a5a985d2b9103d4c2631493078ca21a02982c5a30b3e1542981c3cf03654c061da82bea5ff1a0430782770d860b1297ec53f08994bee2fb873ca5f30fb41a183a908154bde32a825725cb125c97247ad91061eb297ac33b02d94bbe20f804925dd0bce17e82f30775021e96a92cd03c2021a979c603004d4bc620c8323257e4b5c966d2cd10454bbe268843ca5c718ac97152ed90360002975c05925a9218644288610be14ba60f38230a5cf194c24592e58c561a12935c3030e4d02260f08057010f192c9354001810e000404452e3891619fa970c3390461483e0cb920e8d971b9c32786caa5bf09dc1dd52dd805e188296dc1e10c960c8c10b52d98e0e1cf296bc1e10c9a085a910c65524414b5620c86490a7a1132969c53b0e814b46408881ca59f200441252cd90a6)) (q (ReplayFast.packedGroup 6 0x103a9c2c05708e21934042881b08994e0e0ca9290a70318b49bfc0410415459e03791669083193410a45398ffa210429c4f5d80e23d72990c06f264205c29bec07323f54dee0238106910301c444053798ff21f741425377808e082a9bad2d124cd4dce37692aea617012c985536f80fe1e5c408847d0c414d9603a833725d10c1e0258637060e08329b1c4a524014d6656c84f115d54d2e024843aa65b0fb48d3532582260bfc099531d849e4cb298ac639009e10fa832c63d0db2137c83244cd8c56125402484cca617096c31692ff85fe083295cc2e525714bf603b91d2a593189421851e18ca6478295cc62303ed4a76322802909be495293bc2cf068d486e3298312a3cf191c02b82a30106497410a51e1891e0c4a834c661045d112e32280590052137c225906790360202832d2c90895418e030831b042d415e2ca8554a0ab17cc900505382960472827c0690332029a7f4c62d04153f8e1f791588b3b16742f24fe18a7e11a42264fdf8c9e4dba3e5c62524721f2c2194fb98c7208327dac3cd08163ec61d882989f5b49fc3b74f9f8c72082a7c6c041040d3d9e90481f69ecb01b498a4f63825a1fd61e985bd036d0b863cb879524121b3c0fb9239042a085c1e282e104da0f843c384db8fea0ca226bc4d70b32136a7aec2bb0cb647da2a7c1130a9e4a42440c2bb1101222e827888a90e3018c97e4007800e3d7a41bc381081517be29f8fac881b0fb42064233806a12d42828839106e204491f85ee84331b6482340e3859e0c22070c2770c1d016e071800301c1001e7ee8219000e4cf4129823320821384035887108be016c32a9221045e0a747b147af8e622b5202dc2191eba410a003c23320821384221821900d6079c0038fdf00b6095c32a822f25d21d643a983f31fce3fa4314870723f24bfc7cf89f280b73f7c7f187510eae3fa49928fe6800f4104119821900d621c422f8f65000e195411792e9053a0c547d8872b23f23d9c35984e12076017c3ac81911f7206fc29f805b0f5e05127b3c29d208213842ee8f8d1ece189c40f90550d013ec681d8faf8ea6412a7c6c4e10bba3d9c40f92b91076016c2838fb50dae3eca7b3c05f263a112429f8fb4800f3d94119821900d621c422f90530cbe47e4117829d208618fc3ad80071f593d8e02f904b1f56016c98588508f531f0c3d44f598bfa1aa2119c2191ec63d64831937304663d9c82842338caa3f840359221267a08ca7b3c7590ea6419c96c90689ec708643328f5926b21d3c99e906884673ebc11981bf02fa3e3451a405b80b649da7aec75b0e9e40ec99e904a9eb3086403591e090f70fc420842199ebe40dc820887b26e621c422f8f59092e4d2c41287d5103e20ec95c84e11fba40f42ee93630a0e12cc369904504324d947d542198c9a017c10c829d0546411c327929c843308640714f59a0863f74438845f10f641049a5881f1076138422185dd09364d8c28384af0da61b6c36c9045208e18c434686a89eab1d54824487b90e221ec249903e90f721c443d8f5d093601b4821874f23ce412a43dcf55207e410c3a787552096486c8244219837a21ec10c4f55a0824dcc7b2936d20ca17749ac8f551eb23d9c82b8fad02fa3d8a7b3c75b1ece3ec29b9c0a110e14dc632786270dce1a0293bc1bf01c53ee693b8fb89eab01b47aa47c989661f22839c8130a093d562718f5523ca1d3c32e865920e54d9629f817d15a941967f1875b1fbd3d764389041091a418c7f08faf0e9e1d540df906920ce221483280a11eb94d8e93392570a054d6e3138680a6a746dc3a352c1875606e293bcfb5110a3eda836c65923c93d9605188709eb311748294f5589c6479432c906c977b495c282488b806a4d4a442c707267521c65de888b1eaa21c44428f5920b63d940be92c11ea948de2a0904aa0df010c7b6c62b08793d9e0bd8a489ec728849b08a4e9ec319443424f5da0de05f456b93611461225e1e781b6910b416c5de8f6511163d5429f888510e241047ac85dd1b4617ac6c9935b112d3d4e01c8620910b416c4388103007a05cc4459041110a3d4c7aa8f671eca18fc29f8063089a2084422936324ee16147b185310e9e1d6c7b58f6d266e3d827a9c88520b621c444590411ea64cf47ae84e11b264d9429e8fb89ebb3ebc7f0906f1f1a06fc6d1936116b93d4e8208fab26ca4d62442d05b10e2040c01e888b110a066c5de8f551ea63d9c7ae8f650c82019429f844d103a204440692771ec52ef682d88711116410481f93651f55221644292371ec1221682d88711116410404f8885207e13845de4885a07e22149b28fac9f3f3e7c7f0487d85a20472438d04110e221f29b7c6eb0cfd4b6632892d890e3416c081803d20824d34438536d910a40ea9b5d2d108994d6e04f935aa6d316e426a93678b3e17929b2c4e10a7e364a7c6c53f0a8241a2409c83b102521f643e806d10ce3e329b1c5dd1eb11eee3dd8592a4ef1d5493b53618bae07227cfc53f1f3d4d66831875b20a141be2ee8fe0a0cb138c2709064a0b701b422b5053a0de416c3a79052a69b18ac21f530f895602c294fc3b50699415e7d681bf1fbd17be21885ef0895222e82b80691116003c0b6816907ea00f401f81cd20c316540da50578126222a827d1cf26ad3e36240847520c1222e03490411116115c7c6904f014e) (ReplayFast.packedGroup 6 0x173c8e0548d8af62d6aa45c3fd1006456ca1a5481844a4a4a847d08f29011a8e35286a30c1d52260498106a90f0f7ca42c5cb2869520e1ef8770a9034e84a3cd47916b551fe1b29244906f0fb441b547d878e1c7c3b3547b86fe102aa3cc57316bd51de8ad93cd8b8a4ec2847d08f279a4e84a3ad4311aad51ce1ea80cb03660494095808b013e49bca14547187d650d2a37c4a91aa1519628885b90bc9031e0639464a8db456c8b5c5d107d645aaa35c36507f951a60fd8308a8cf1adc3b95465817a009aa31c1fb04c15186167830ca8bf167c26c543b8e5650ea255c4ab28bb1364a2dc4d5286718c421f53e78ff622429e6d433211e4f9c9d083d503aa0f740d4942f01962b040dc81b30b3616ac6d5811f025a04ac0928d9d078633a438f8767110e22348af915b0fc61fc4a23836506a22f0c693809f01fa035ca2d87f905da09ac9e6545b87aa0e8c164945b07760fcc64982a50ba61dc410881c50e5604d41a4545b876249bc0a982210685511e1e1919b0ecd50ce9f3834f2866511c0ea93a101962b041ea81b9036636742d58dab023e04b4674945985961c7ca0c5457910e456ca2ac5d3276150de38b9436a8a70ff4401915b275d46162dd9184a8a30ff4a27d18b0ed1200640084baa89b033c083544b895212eaa23d08f27ce2aa4a23941d2802356aa0ec3d1283951262dd91ef036e01140608125004d511e84793e7155250cc1a783d5229a353c6a985b3019606cc6ad811f025a3344a22c2cb2831510e1088326a8330f1ca0c544187c6173409e8735038a0ca4a1fc7f70f6950f606580fca77f1ccc3b893bf0eb94e861ea93a0a8670f54a19543b82ae1552a19d3e7211e4e84a195439847241f2a1bd1630ecd50d63988770a8670f54a198aa903aa2b02a19d4331a4e355c065837d07ba45340d98ce91b3a362c3588dab24560efc38b8f4d215a12e48c6543383aa50c62b98d52a85f26540ea89d2a853032ca14542d835216c41e387f92857221c8e6542983660a64149812b2849509e2e880dd03895096319820ca8330bac3f8888d0ecd5046096830ca7ff07ec18553e3879a21fa847d3e327fe0f34a08840f0822104c1d883ef070e0e2c1a785d307d6423c6958ced178e505464b508f869e423c6938cc30b62032c1e38719239a06cc149888d023e07b43f882eea11f174c39993b11132458c358940118c2452499c9419211e084c5e154198b6247342b98ce4a8234f8c9ff83cd0ef250641c0838707161ac406581b3032e066c095810701fa1bd414c91a1052e09c410680f30bee17cc039873f0aae5044a00941321c950463589410a8335064a10cdab0ae63682a0cd4210ba60fac1e6840b07da4d246309419110e456c3b993b128471afc6905419a80250646ce93f119d15066a0c9240a8430f34a0e541f84260c9aa0ec12d2837032c0d954198d26505e0658fb4a82b0b2c3998213064e1fdc44d93b0897f146c25f54138e621ccc69254119a5633b46d38da10e6604f438e8fd8a81f19a444d878f0e661d74a06c71d1b41502e25484eaa8134d9c26c54078cd21d72630cc9718c2323c638906b27e1501635b91c0a8071adc35a8c8ca8031c5c38c8ce4a7ff4f9c9f193f6a7fb019c07953fb8eee4fe628d85eaa7ef2b049fac57315794fbe9d887171132458c92053e783a2074c9f793e6a7e71a9c0678298a7e316d48e653efa7c64faa9d0c5bb27414fb638b8762a7d715ec6ce53e986061ac29f3d3df0b76355a9f2c07723e54f8e065938ea38347043b953e18f6e13aa9a9c65726a54f7e1ea93a0a7bb175c8bf53dba5520a0a9ecc3e907d62c6a9d6c3f727594f5e1f5877127ab45740e153d39066139a9e8c5cf279f12a49e344bf8b7612fa9e6c1ed05254f2e35f8772a79322648b191cc897f12fc1e693a097372f6435f8b9aa78f1dcc41984eaa78b0ed414a53c38b6a4e7638b8766897f16ec28b84bf079606dc096939ca78346bc3b353bf8f1e226a835d1af276131063fd889e90ff0fbc20844bf90fe144462084bf1a6236d467b8dcb0b9e41aa9dad3b50fd94ef608f93bb8b76225a835c3e5078a0b2c1ab8719276222643f7916305d21d9c3b2858b04fe1e1a25fcc4110fe12fc8358d4d1a2e0b2c1e285cf0b760f3c0db811f276a1fb41ab82eb27731c746f553b78e721dc29dad15b276141ae62084bf0d3e16dc25484ed0b760f3c83581b8a767173c9d8c3e5275f1ccc3b844bf9882145c2768d971a02377c1e285b70d3e3744214871f0ed6223c41584bf01664e3a9d6c0ed252d311e1c58412988321fc2888c411832311c62d8c0d0b6e173c1f28733236247329d5c0ed05894ea632a822c8fd31fa441a487f87da21fc8e453a3813e03f29c9c65d08b121fe28b851127264e942f1915709da0e041bf8409274221fc2c18d8d1b2e30dc6d681b90b6e1a7c254906b81664e8c91748019002224243fc6ad15262b3c5288aef10fe29a438c81ef0d3e44ec83593a78c6e08229d2c3ed23b94e8e447882b09814e8606581b8a73f09cc354539da73a2b0c2bb8ae0a73b160c344515787da0de48ab539b978a0db467553998096081a9c9c3ed0a2e4e4c8e45397826a1cac1a3539584360afa9c9c37f0d0d4e463168208a71f16ec40b538d8412081c2f9800b045d4e2e06e8b9aa71316ec0dc538780ee115a207c3ed0702))) (q (q (ReplayFast.packedGroup 6 0x1a7c5dd542d9a4e2f0c649873306c2084c84f9075045b197c11653b5906e102c8d3834f28460f1413f8dab1a4e2f0c38c85d3059607bc9da82e884ff0f14a06827f1a562eb48e885b103de347c3b3869f111a223c3f887e1294909fea0685c7078a0f8c16594c905d207bc5e38bbf285a09fc9f754c9a9921fb2a46c5b12399503638c940ca30b36a42b98d9e8ebb0e2c3ae8c37268a53323aec75d230a0f3c1c58837281e508e6748ced1986171c1e485b1276250049e0540f825a4ebe04f81a6a30b0e2c9a2918519d51d760d4875d188e1ddc1f585d3078a0b741e791a9106e3184a078d288ebb52341e791a9071620dc1f585c7078a06a4a1193af24fe226444d826d0fde1fdc3c7875d192d508e6958c710b624734443915b284645b2a60c525023952360d483eb0ba60f3c1e291a9106e324c693940f84da49fa8d4c3ef2351500e3569146a77f19a45e34bf58b76179a5c4c5d307d61ce4a6041dd846228b4847948d03ba30e49df8bf50d6e45b444c889b113a1fbc3fb878f10f2500c5c486690dbe1a5c8e88c2ca8070e2c41e8c11280630048c2c3cb2309500e1e3875ca77f174c1f593bf0716417a9dfcc3913aa300438c8b890cd20db49df8c11107b0f3c41b47c380e208aa0eec3cf291a500c44e88791132458c2ed817307f6503c34c83c927861da43b281dd0b6e1c3c38c87c3107a53445df838b08160ebc8e8941119e1534633486df0dca1ad4281540fa81e534464b540f906e34ac4ea926919da0d3c1c5940f178d500ea0183810ba645ac9d88d20a8070f3c934940322db0fac8b654d38d36363aa68c5d307d609b435b8773113a1f9415580dd1b3152361e7948ca99f1de4209548da91a533661a857318615236a46869b29995236a4694cda3a2532e6c385731b1553268ad93aea91b5234a6480b3299636ac67685c709fe275464b83e72809532e1e485b7245e223c3f094a3299615cc67289d5191d532e64989d519d153260d9812d298f33942b98ce8a91b12bc36982dd0d5a1ac4a468da1297b1c6486c548d85ba1ac425786d30d5a1c748a3926b8da61de28dbc779228d45be1f3916ea2770f140f7836d05dd43ee5df857317853f566498573191d3cbe09681b29dab13fc8e04e3d81ba1fa615587e909d527561f791a6846328b484789d5297a074c9f5938f04624744a468c2d0d2e30e26c8c5b70ed108c68e8908f13aa1b4c51694bd03a64fac1e785bb271e06dca6386ad008a06440be818f0af608c4a0186cd21f63f547978069014e0dfc8f94231879e16ec0db85d307d61b4c1f7840b1b221dcc44f87b9038a035ca6491b7236a3f7c11882bf04ee1b1c32b90db0e961d3c935913a8463530c71e82311da953267ea94c3058d364635a8d90a98f1b4c43f94030d9a1ab48a2537984da4de293fc733059649fc3b854c5843a08941c954c3866e01d48f954bd94ba2b148e88ab90b6e174ca5e54c1827a1dd4a5bd15d038927568478a2d296e0f3c4ea8a5d15861ddc43f8abb14e6174406e83eb0d7e09b48b98777157621fc9e58a7293ab423c51694b7271e02ec8e893fb186e36346d686ad0d3e16dc6d683c913aa275c9c783cf0b7606dc022811f07d6174c3b48887111a456c3f893b10ee234a439583ed29820de41678129068e0d1403a8026a98336b46cf8717079233ac358836f05de43f40f7837f178952dea608c35079e47446c585d31b560f2434f85b70ed2221c446888f22b61fc43f093b11a4e0fb48ab840b19d20d3c1bf8719296e2f0aa60c5c703a629748e88ab90b5e2b14a5ec69f07920f3c3b48887111a223c8ad87f10fc24ec454c83ed22ae102c543834f06fe1c6452294b783de529617782e9023e0e8c0d980b3050d45de06b9176a92f1f9c155548d8d321a6c0668d8ea7b301d4115506b8c6608223f3c7b90fcd0a9610982a4945b525c5a393d916c228b41a7906a96bf46bc9e14a2da7b22d848478b0916c6525c5a3948d145a52945af94bd0b8a52dc443915b27622ceca5fc3ed239152de8478b0916c60f24a5b54bd8b620f241c3838b07022cac57b8b3b059607bc38c91cd297746fc17454a5945a2c241e48777268a0e1c1c5838116562bdc59d82cb03de1c6417487ed0fe2456c446949f16ae143c2dc85e90b7e4ec2835d06b268a2d7a835d08f16122d8c1e49497168e16c4a528b57079e1a7c20583ed0b8a1da48358b3aa96f4f0c5ad53d9a11e2c245b183c9292e2d1c34c93d9069e52dc5958379070a2cec57b873329721e3ca03871716b552e644d888d2762161c3b454b7869e1a641e487190eca223444787f10fc252d457b838b06fe28b459d919302422d6aa5ac1ef29670a0ca58c3a305d152ae08f81b2a7b32d8c8478b090d320f24a4b8b472962102c1f783ed16764f6444c916329561da29ecc73327b152c6a4b83cf168d4f6658d93d90d6e1dbaa57c21b05811d7616583e50e320d5c39982e90eba0c9c0f686650422098aa56c2cb06ae0ba2a55c5ab0b6e06e40668b56a9531c6417a54a7870e104aa52d497168e474606691d0a75f17149d754a384da0a12a50c1ef05d1527e34f85b70ed552762db922ea92f525ca3c549b87fa0e7c175549989521302a4bc5bb211e2c24a4b85e50baa2d742b08b5aa92f2d6427685110a362d5c5b094958d365242a49c5d50bd152461ef86b5291f) (ReplayFast.packedGroup 6 0x2afc2ea85bb0dca48ec61ac51b0bc927462f985fd0d5e1bea4e6c21b072d10ae92e8216858f077405a8aa90af6354a118c1d303aa2aa2087cd5703a22b0205ac1dd145a423c118947503aa02d461a810f0d610a2640283fc821f1c3c1e083dd07a604b479781b7016603346ce85ab1b1636ac34f949f110e223c44987e110561e4c6ca8d99021d06be0968389275d043e1e082891f260ff40f6862f069e4aec18440b5a8ea075461a83dd285e02d40d7810f1b5246446d541af9b5630d46d480cd1b161a6c05983c10b6e1ab43b4888f11261f843c9828907fa07b41a781af19d20b9486c41af825a0c3a05ac1d5186a0f0405a80b3019a362c2158dab0b6e1a7ca4f8887111e20ac16381af13990b1e0ea80b3017603142158dab019a362c4e881b7058e04b467449d183aa02cc0668d8b085636ac34f83c1293e223c41588870b6e06b44e6cd951b3a36647ca483f8782528a163c3c1293e223c3f0888d0fe21a7c4e781b71b3a047c0928f41058e009c5e181ed0116150c6938351232510ae0ea8dab03aa1c5c6ce40b5986a0f044e889cd07ba36ac6ce85b5107e362c34f90591786027ca1180fd09da035c6ca80b5293e1c7c087cf2f19d102d625485d10352221c447915f105e1ff441584bb098210ac05a810ea0b336ac34f8d9d07823d040d983d319d21c7c1b281ef293e223444787f10fc252ca7a0c3c1023e04b4674871f06ca07bca4f91bf05dd20fe6ce8dab0da630d40b984af0b7a144c0da9423025604b41038bc319d20d940f7871f20b23d048208197033614247db8ee524ca20fc02a879f0101508e04f8106a28f1dfc8a347898c6e083a2a1c38304420982163c28707460bb2161c2c707620b0a087c1c509d213ac087854300c619143c44f2f87a63cba6ccc1a90ba212a43fe852d0985149e05980fe894f1734a38423183ba28b40d4908f0b7631841188c1d19a20f146ad94231aa61c7c2938d550b9a1484a1a942d1a9e366425387fb112251f2a16cd5b19a2354c38f83c5293e50b444854358a22353c6a8949f09524f9a293cd5b19a2354c38f8c1d078a06a495984ed0a3614446a88d591a9e1d9c2e884a90d32223c44887fb1056149c25d542d9aa606a42e6852128de1feaa11c5b51aa548be9f3922ea76b0fcc8d8c21b231f4d1c1604d998b7603346cc8f689803149c3fe43a58d325242118c3a50ac2423c51683dd0ba608c43b888a118020efc1b4880a8463423c516823107ba30041d283bf06d21cac39991b1231e4ed41fe54158c5a083a9dac80522c64f0c6d3518f8b764acc2768511231e347c28d8d21292a34a28d8cc111866463e0ab8557034a463c1a443a58b760e9428880cd0bca3da42cf8d998256517261bc69b0dcb13cca4843a5a11e28b40ee83dd0ba630041df85bb19c217546d08d8718621b94a0683a4980331846728c610b76158467392b309da146c2888c01186d338e3c9859299c317942f38cc38a361dea118c23118c316ec8c34c01980233ac34d8ce0986f33aca488ce284ff51b44134231869e08c41c1827f03ba423c60e8cd11ab62ed41e485bb186e4f0c6a94c3783de1c641e4888d111e1fc43f0913b05d2047c1d181b501660a1c34f80cd1a9d1fb638c83c90d321d94446888f0fe21f84a5a427f869e28b484783dd02de09fc2dd87ed1b5a146c9598da70ba6522a3f6ca2d07ba0ff440291632786339440291632786200c8ad8a2d07ba47342c38d9f0b76146c95986e5a86a366a13fd08f145a0f741188383069e0774369816f04fe4efc61c83fd100e21e495184ed0a22534c372427f8da605bc1fe880522c609fc60091cd0b6e2f14616427f82de30da118c1dd145a423c118827f0fda05bc1ee85bb069e4a8c276851118c2330c6088c01185a30bc16587190d2e16dc25482f52832223c08f882b036a02cc2604cc389da1a641fe8805100e458c43c87650eaa1b92630cc391b1e52546cc4c378d320ff4402916328021d923f6d08f145a0774118827f02de0f7461b8ceb1b5a1fb46c68bc58a224a8a3aec0cd036909fe1188c1d19a2346416583e31ab2356c34c83c90b760d3c0d4871905ea221c446888f0ff21fc443c826b04da0bac9518c7f023e13b40db86e1074e1acc16280d7288235542ea877b0bcd08c61a7838f0b76027c28d8105020e035c066875d02de4acc13f8bc519da369c1188d2a978b0f745e28ce71986173409e94b727612f161ee8719178a349468f85cd0e6246c4a4f4bc587ba0b2ca208d890fdb1a7c8c6475d983a33446ad8d191a9e0f2438c85d327620e968d7949e83bb0f3c0ee427f982230046198231859651020eed08f145a08c40ee827f0eba16ec0db811f025a31841a7838127f606a461b8bc51b3e33ac69483eb0ba60f1438e913b0e660b2c3f687f1074a456c3f9826b04da1dd41938c9527371acc1088c9387de0b02630c5bb036e04b49a2840b106e2f149cd8ceb07ae0fbc69485d3282a318213fc3cf299a1d7441b93b5082610441a7838707ae0fbc13f8d271786324c67485d3282909fe13f9422a76b20dc9da83ef080e50b42e383af299253441b094a4a9a334ac5d68c7123a20f242d8836d04da347ca11922f0d3e04b444783090fc207b414154c9906e4ed41f78407285a0ebc13f9423282304b4a0881b30612031431b820aa94b2f1c5df91d127de)) (q (ReplayFast.packedGroup 6 0x56be35b83e922e6150a964c4b325910aae1f486b7055556b62c38772a92f1ae4a4b55ab87e2469aac7c24520f90d1eac78346ab4f0dd44695439ab4e410ca1c8ef8ab4f569c1208247206d4f1e2e793c6a903054ca4042f9876a0be414a554baa962ee41bb8ab2a2f30f848bc55a99e06421c11c904cab4f3b8411d8ee8ab4b180430386c6aac71cac09a9562aac30fac2e9956122d9568e35a9032ab43166ca6c559f8e62350aacec4651e35566e0e5806f039956661e8813101a206caacbc88722b64eda7adcfed1eb60a8c7fe55959bf639a41248e70ab271c8418543179cd2395411e8dfa853f0c5c14f55918e420c42ac7c65f00e208baac6c6510e7d40e61f494849f5b1afc6ed42f785ee0eea14fc3e1063a0a7c7d64eefa1123bbc1219038ab1701a40b6558986c62aca9e2c7f70655081610293c4ab0f01ac97455859e06547c84355838b96150aac0c137065155fe09a834caafb174c919557b8b6e12dc3b4557987b20d6c1ff557787861d9aabac77d201155ce2c7877085430a843b755718e561acc3ba556f8d4e0a5aab6c1ed061555ae0978308a797173c9e555698efa400aab3c06700de067aab2d5191141558ea809561a2ba07029cbd501272e0702aafc1eb2a65557611391bca2ef45b48bb94dca8bf1654a2f555b8ec209cc1dd431f863e0a9a9a0c14d268154be1e1952f0801556634c826d05053f863878fe085430e8c150832681e3458c3b440ef81e203baaabc203025e0c3aaaac075045d554e0948131004d55461ba835d1545553e1b9835d176555361ee837529ae1732aa5c37306ea293aaa4c3db07ba2c8aaa3d1bf03955516059883eaa87084c1ac9074aa830d745a140e1876a0eac070553f95ca04f451b553d876a0eac18540ef81de009aa9dc127004d54e65518d4302722d0aa9bc94b129a183a50aca13142a183aa9ac699187d54ce1688026a92f48c41f39496aa570b04a9582c481c3469407083baaa63011c7f4552f900a458ca7b552d80e24b82a95c07125d150fea1f832aaa5307ec13255278bee17cc3a15525840a0a5aa91d4d7246554860248440a67f129499f849aaa3f01ac11542f185e20eeaa8ec6991ff5546e17f8296aa331e4c1ff551787ba070aa8ac7930801544e1fa83baaa231f8441f550f826a06826c8c6971b21543613a9394a9b30f4c0db547384de0a52361c6c30d8a183aa02c3e9280951bea0e947284671184119432d88ca0cb292cc46b24b1519e32094d8a5770f0c95d53ff80ae51ba929c47124a54fbe2e293eea0cb11ac832454387d2519a048c0910a85464627891908fdb0db43f653d78ba64f5a7f0c3d127fd112e236844a8f97018c7f042cd80761f2a0f1c1e3059954062e99500a76f0f949db52c980764b22420c06510814b7623e92dca987065ca61538380d24e0aa4fc3c9293d21460318850aa170fc494b5509878646329b5c63326d553ce31a94f29f3f013c7cf538184ba4e02837c49720dd4a8602792a0aa0b0fac8af915b2a09541e1f88d8aaa0b174ca8081c10e5604d42aa550391261e4c908550187d61dc2a7fc21b25254ede2e593b6a8930f54a24421f843e1b148de42b387a2032c159859b03750c7e8ad87730ede163c18f87f882470ec41d38294806302a401881228b9b173409c81c0a9fb032ca115227a44e1dc29cac3f3272953ee0a783f5068553e60e680b4a78b0f449e2830aa9ef0f0c9e154f58b7a06e29b5c0470522083a196c02f0c2e18fc19680850f2e1e54408923f08661584a59432d8c7e00bc30b857b0ade4dac219432b865a0e7c19554f3809a1102a78c03b0c4a10caa77c069022606540b654ed8b0616042b78da2a4b301948324215a4b20852a75c06f01e553a61c58260a8e31254a38525589be4952a73c8190f3e00028f1d1e30ed1539602394e48d97189c36554e58c660a4410554e38ca24b92a70c7cf24711f1e3e39238a9bf08e4041488b8c8e1b6423b823b111553762e981c2a9b7002c0794813902610c2a6cc613048219baa6bd16107fd41a603c9068a53b174ca2a915d24651eae236929c82471eac09154d5830214fc9c247a181421a12001c4b500051b2e378868081731a34365400388c200d428282331072000c3d080b8a9a7195434054c98caa5322a68c40328da215292ac64524a9532612a86808f471e8c05c525380b2494c97554b784a21a02a5ac0f301f952ce02c844ca94b1a3492f548b883e108425054718c6251c2a3ec3390e7d419e8338850a8e3132c21e546f847a064c042545d8bfa1aba9b9c64f26e55106051867d093d50d61ee83fea85f028c132542d84360e0c13352bb8b6246743b4526583d2079c15f523b875a06e28dfc15b02c2009a111c22304c9464e13a82c4a32316bca4c416387ea17640b181caa11f17fc82cc5f30e4d3e56252849d0ca647927a0c3f5029e071a6ccc5d902a207226c5c5d902a2072a516c3e90d7e45d2163c3f502be071a118c21b2526099c1da86eb058107768878f2308ce4482087c1d5114902d605a8a2d058e07440ee8d8b157203345628abd0b6a08c4087938907a62a1ca3e88930f26423c52e83c107ba46241fe4d8b945a0b1c0e880b5157a15846cc8a2d058e074405a8d8b157536ae10d82c29b3302d48478a2d058e074452e869f1589362e51681dd016a08c408782c703a2) (q (ReplayFast.packedGroup 6 0x5b1e0f296c6ad9f50e41788e711bf65b361208e54ad970f7c91455579db23fe41208fec85f3109430586010e7e1542101c3d10406555c17c8308ad93109430586010e7e156ab63c1e905295b1631986ae85a314941684ab98b022ae2925c62f24961abab61c5b10b5a35dab60d6c115c615a46f256c18aea157457456bf8ace15cc5b942f987a20be24f0c5af0b5a2782b5ec5bd09a55aee9448550ad6b0794b5a56b98192009a5c9c3e717255ade2fd86090d5d414e319937e85a30b44829545d8be65172a9dc0452a755ad60f38260ad6718c421c55218c625482b58c03f2a76029a17dc5810ace15cc56e42f185f60bc2b57ca4106ba290ab56c5670ae635c2b55c2d1024e0472b54c1510aa55a9e11b8fdcad4b0f041e18952aa670f4c8d2953307755a8e0368104ad4317fc2f98720ad3f07940f59592ad3b19dc220569b8b025a662b98a32ad2f15cc5bc55b1878656c4abb54f5819a53d2ac9c60d0bf6564ab4ac1d311694676a7b83c323395a4e2b98a4aad23171c1ee91ed8bbe47b40e1568f8b025a1a46ec8ef11ba527448754318afa50c2a0fc3e1283d5a362d885af0b5a36fab45c57316c95a262cb811cad0f15cc55756858b620f0ca7b876914c61a7c5645177a2b6457c13783f322ed5a0e1ef917b29091c9e30585f90e4d1f7ea5187df0a855a0604f8104abeb0744afa55e3abc62272a12c29900965092b3fc26d054d59f67cf906b255a135ab3dc543235e3642b3cd1af0ed159de35882df21cd59d69569399036554fe1dd832f057d54e6a9f9538ac77189c8e255eb8c6e1c8a16fc2df2c76345216fc71905bd54feaf5953eac0358045d98ba706a22ee2b17d62f1a2959ce0689671825606cab37d17f072d02661c4820101320982b36c1ef1771594e3a090e8a857594ca1540d38b7a04ac069561182925842b35d17b276d4f3e2e786b5279d59a61e1835127e2599e8c59244accb515c9f856638702104ab30c13d29f5551e2ec9546acbf0904843565d872e42820a2c3e502890ab61f982aca72f2fa40f78c5685bf1c5c683427d878a09f417282df272d593634c964cacb70a8c8435659877e0baab2bc6992a11034e06981b4acab0f0c3b45653878e05068ad81410b1e4ec282cd10322024c5c3839058aca30b041dc85a8ac4f3be42378ef48e17197438555818be6589aabed57d0f6a1fdcac0478784da0f143c355818e665602b27c5b72399593638c8764ab030b2c1aa9580ac970f1c3b545cd87d61734a425649801a0074099556387e6086c1f585d329fe558c1a256478eca0b8e8eb878705c60a0ab22d1c50d1a49e2af9c3cf10f554d6a9a8dc918b21a6c6f95535abe61a5ca9a55f3abe6315a0ffc1ff052d590e149868d2c8318cc354563f80f6067ab1ec88d05e958ee38e8de8ac2f58ecb0b8cdaac770da41ab8d1aabeb0facafa563985960ba2b1bc21b2c6b0fcc8de519f87be467a16cc75f05b20eeab19d15f22b645dab18c71f0b6a0484a0c547b8b96173c6ea53e38ef24f8a3bac3bf2c390a861f6947a828b172c3ba414185960a82002c145000a0502b17c3511a9558b61e38d90ac5707f404c8268ac5307940f38262ac4f17d436856258d9a438a7d6cfad1976588e35a8ca89f5b1adc7d6413b827653eab10c3f12c3f0f3420842a18e660a82b0ec3df2c25586e401915b2909510e39994428f13098c3c48266a8870f941ab82cb0352174ca8093d724fe226c06b826b0fee510c15f471b8a7e0702389c7130e3617c2b0cc6530c1d585e1ae8ccaac2b0b041c183b529fd584e1b483feac230b54a7f560f86fe104a3c4c0410f1153ee1f2873924fa4eda9cbc7ff11261d921a3cf41029e0d1ca7d42ada2be456c9cb83b522ed0aa615683a1055158368d79484ac1718a434085ff0e4558263d891ccac0f0f641ff517787d645dab02c2cb1132226c3f787f705d605dc1944fb9a7925152027c04f1f71580e3148722ac03580466583651a3558061a9835919b5567e399959eabff0f7c8d955fd87820a12ab5c2012ad557e62e983eb038153761f594dcab135624afc55fb87a65042af0d5e100820c229f5d5fb0b064faaafdcadf0aee2b02ac4d5512b1157e6aa88d1aabef47cc0db55f587fe4584abe55f38d3e371aaf8c44f0945030e13a80c3261d0c3e3168629061d57be27090beabdb0f7c2e783ff229e4ec2af5c13b026e2deaaf4c6b32bcf035c16147438c0a17f43a155d9abb2221aaf2c0750585578e43c86dea5534aa43b24f43a13240ec1408f42a7ab45b41f585d327a9578618495c10415577e31986aa8eeb1ce43ba52df8ec24b7aaeec6270d02576e2fe86aaabb3456caec86b322d957661f181a922be456ca6e832101ae1fe413582c482bf057c0ac802686430f942e9950106420702aebc2c5057e575632d92e8aba715ec6f055d18e0e46e439055cf8a4a16a2ae6c3c10801572e38b95b8ab93279c4f48026ab8f46542de89e8ab8b46bc81c556d8e1e55b29cbc5d307d64e5aae1c88727854e5e8af915b272d57061848637061956fe1fa8344ab7b0f4c098830f008e06caaddc07702d956e61e4828525521daaa89c2cf2a25525e1369496ab6f0f249e14f799ef20a047af45cd913e1ee42e655b58c664712ad6d5ad0ed10c7e1f487e3063d0a861f0915b0fe60a843fc55b38caa47daad8d18b0801) (ReplayFast.packedGroup 6 0x79401880fb01f202c4013855905a2416a2acc08707720eb4103820d0c660a62018c45f006221940c98dff2e6a21940c986390ab137fe043804100da029c0bf8e951f3e50740274865890e18860bf8e70832700c40448dfe806311ec0bf845f08fa38140369055010e05fc23e8e0508be01b4020842103ca1f341068e5d006211d4755403183c20b740538173082e0ee42d380f901f6389470c80b100ba009cb5881091c5e14cc018417f83ca18b47534087810e05fc22f92c710c905fe0bf81931cd90cb63b086d30daa1b1c73a4193846a021c128824f1d5207943e68637065a382c0178e851d76064ca7386209c171d6c6fec7551d150cb66fe817f010e093c12881e51d2239fc74a87cd0c6e0cb26fec17f010e093c12881e50c72186c3e6865f1d025cbc7504df989da198403c936290cb05fc7364851805e1f223e6c7610ebe1084b6f432d8eae3a620bfc17f2e56021c1288e05049e37f43af832d0eae1c84705432d810e0944b95817f1c0a093c6fe86371c7105fe0438251049e05fc742832d0c6e1d6475d432d810e0944127817f1d0a110c3af85a10b4a38fc75d874d10ca3af20bfc08702fe186c32f832d0eae1d4472d8ec68f3b1b6473a432d810e05fc30d865f049e3834746417f88e618fc02c8087049e08d40bf8e7f065a37e49ab432d805e1e720bfc235065a05fa0c4c75f2e6105fe9238e9910a205cc0c4817f1c561f3471d485188e618fc11a92ed296614ec043847310a238ecb91875f0cbe0d043a348518a761d7c42893231d35491e043824f248e1d5c73f5247846a021c127847300b200bc3ce863f26ae1d5c6fcc6d31bf13b2602593249ccb10843b085a70b42166c0f2874f1cca1c2c31b8ec89cc7168420f81e50c72166c3b085a70e1639942ad87491cc53b263aa8e629d4b1d8486d8e1f0522577a242c61b0c72107c3b085a70b42166c0f284850c2a3a94385874f1d8d399e3aa8ea4890b399c24297270cdd399e3b085a70b42166c74f8eb10e16493a33ac7551ced156e3af8674810f156c0438d258ebe1d5433a8e7695331e5491f92d324c119d618095ea8ab7021c12d8e708113117c98a4087810e5cac1334087ae5616841d983b70b4a07943168ea7010e19cc3288675068a02242a897390ab634943988ec88ab71ccc7644323a48e2a641ae8aa8811307943168ea7262a156a043c1e50c5a3a9c7548e6906465cac3b0875f0c36183c736808908ce4b3473d83b707660d1411a80871cce19f439989809ccf5ce473352cd8112119c11a875f075a0ecc39e873f0a76055c18a8e59032622ec33e97371ccd39669aa9260811308d43af8e590c9a022474d873d0e7e14ec18a8e0125ae4b34a5940899cb2193411a80890fa6208c02c87311d3a1134b9c846d0dee3a4a754d72b1bf53a9e3b0875f08425862747c0290056384272dc6391c7f1d7c3904e398eae382a706c7492d423a2a6fcd7391d1d325635a8c9490a712e421843438ec2498a191c3b707660d0cb9582672b1a0c8c33988532e723b22429c7531cd1156eb9c8ea91d3a119c707432383ca0edc1d983432e56099c316958d0ec21d7c30d860f04ce16842d284210ab60edc1d9834310a638fc6fc83231c1a3a9c2338e9a8647262418e83231c7137e66fc8e5b08ce3962429c421076e0ecc1a1823508be19f442997391cce16842d284210ab63b2418e89898e622622b9cc3ad07665cde205877a90a7395c71c8e8110a63a3271fc5a10b4a10842ad83b707660d0c4c089cb0e723a34732831b1c7d38067008dff08e23a42700c46308fa3802ac6c75f2b195cd623d84811d255cce75987511d055cc631b8720ae5f1d44753470f8e1e1a4c3b1572d8eb639a2b95c25904ba39c473487571cee18dc3a891db1cf55ca673a86d91cdd5c9e36c8e6d0cb239d2b92c5f30e79186e3b0875f03ca107c31c860e885b186c29884b308595c8e3a88e9aae431d5c760571f8eb61d3c746571d8eb63a02409c4b30c3a204c28455a189fe1a5cad0571b8c9e196c13257198c9e1bac34157178ca61a1210ac64104295c569d09196ae271adc914571187ba171c404549781ba525ab87c3c90d325682b86c1cb0169581e1ae96069ddf175c1f881ca83f318940fc4ee79dde08f411b8ee6ae1742fc23190b0ae13033426b5707846e421ab82c3150d9e4b5aa6fc02d29bd49863269260ae0719143c2570185ca444a9cbd3971a255bfe35a8adaadfb3bcc2318ef4a44f313434f8dbc886b171491341f983f210d2035c06b045d5bee067829697231a6c5c8554787e2551a09dc2cb02755be61e68836adef0f0c34c944f2b995bd61a883fcade7194c22a56f186d25a0ab09c3bf2c255bbe1f581c4adb75b6c23f847321450cb602c832cac230e0cb08547b8b8a51ea9e5c3e92795532631494c885c300b48204037806e0b8293fc3e524fd50a61ea94288a9f01bc2a755a18b62478a118c3f304610bc617f95a105e1557e1e995532abe0c42b76c3e518dd08163148204add7074c47356e98b02288ab73c3c90ecd5b960eb88a2ad2b0754b4a40f1878603c2b71c73d06910b4609382d0adc33bdc11c907aaa7b53cca9e56df8cc2183aa90c4d12a415b768fc8550adb7429c23390b4adb33be477984651de9489e91385deadaf1714a4156d5875e0e9c18556d3825a069ab68c3df1011))))) (q (q (q (ReplayFast.packedGroup 6 0x196430786371d7614c427685a10b3639242f285dd1b750c3621087610ebe079473a86590c1e18dc33a42499bf600e42768dff061a18dc36b86b30d2613b473586fb1cee12cc124430d808200e436b86b30d2613b46ff8087076607943e6820b1cd61bec8de84b319421afc6da42498a6236f201cc43102fe39c401c800304920c347488e9706861bbc74e430d849200e41868003065a5c743b08414865b1d841968415882a382432c86c70dde383a20ac0310b420ecc248925b01f253e4726432d8ab6000c733430d8862092411f8613061a156c19687551d850cb63b086590da21b1c14e86d3082a5b340188e6500ae0852186c42104921d843af81e5061a18ec30786371c150c36332807b2b2a08fc3098031061a2044435866f065a0ede32e90d2861b10843b0875f03ca39d432c92dd0c1e18dc73b4249807208fc309866500621b5431e830d086234947358dfb1cd2565401782490cde2044436834b0eaa20349ff8e77010e079431b8307076d092631e86d50c2600c40f2886b0cde519c1248e570f9a18dc6fe4431800639b2186c0031cda00c42d083b30619105604385a10b4a19849898079263a0ce42aa91e4876f1f34713423f800639b40bf823f1ce10c3624880f9011108fe21087610b4e16842cd81e51ce618cc385874f1cf500e60018e9f02fe3aac01c80031d3e05fc75584210ec2169c2d0859b03ca18dc385855b2e6508ce3b096c480731d54758400397421d8400180390c9e1b1c3758e7c8073000c7358233096612d401c8087047e53943748e20847f39ac11984b31ce500e67008dff006a3adc01c823e846739c47008dff046600d400184430062021c1dc83ad047e00e40598299061a01048da820a861b39cc24f86db1b1908fe3b083b907661b1c366865b057d08ce738800304661b4c0188039047e388a01cc0871102385472a8039048203d46fd423f89c22ef41864233800639ac01c83b70da608cc01880870ebe39cc7388e230c3a214c440880f1caa48fc120823f24c237ec734853b082a4cec92843b780061ba473e423380be138411940039cea38046ff8e6b08860edc26f8003006214dc01a8eb70db2126c6cb40358ec25902001ce011bfe39ac1db86d30ab239ac04394e5000612d470a40039cd6137c04394e51c0237fc3b086330d5e09ec0018617006200d421888110a09000e0018e18806b021ca7280351c29141626f8031107214122acce011bfe39ac37d83b78c5a137c3b083b70d5239cc29bc4b30dae36d21dbc62d00621d843af81e50da60edc25984b51ce6021ca728df6876f36d46c289dd0ce2183a01cc0391cd50c3602f84e126b900e67008dff083200c404387610ebe07942ac8039061a18741db862d0a6e12cc5dd8bd3124a2484218860f101e18ec32786510ce22f4436b86951d8a1cb43c24537876e18b418685591c0237fc018808703ca38fc3b0875f1d621d5c29b8e1117c224ac34b860f0ce22f7a1dbc30d0ab200e47008dff0062021c1db86370e6e18fc3e48eb10a6e2f845e5869725e11f263e491cf1c351cde7558ebb096614dc5e543b7861a18742ac80391c0237fc20c8031010e1d843af81e5076e2f2475584b317a62494490843117a21a54307880f0dae18ec3678eb90f0a497c32b8e5d1d7a1cdc96b4bc9876e0c347008dff010e2e8425986db17a12e867008e6e876f0c3430e855900723804018875f0da639c431f866f25e221ac29b88110f920eda186c5591c0237fc01887610ebe0c3475686330d521b4c5d08eab0c7e4bc429b83b78e423ac2186c5591c0237fc018808703120c341db8b9f0a6e2efc4958e73010e1d843af81e529ca18cc70c860f0ce21aa21dbc087096a2f2c29b8ec117924dc475d430d9c0237fc0c48559010e0c3425a8bcb0a6e39da186c5591c0237fc0c4863f023e00c404383ad076e2e7c7a985370e92203c5f08bcb25e248fc38c86d309e62e8c7529267061a389472a4e1b8c7e1b6c9ab4b9f810e3b04a728e1c8eaf2efc38b8bc68ab31d5c2ac8b9e9c232f4c38b8bca8ab3012c0438e1105fe4e6406585589c23380404383071d621d647414853806a214a5d0c6f11d691d5e0438b9f1c0237fc3b08ba1096612d43ab862d1ce653943548df78de238823abc4b50966021c1838df70eae021c18394e51d0e5c8475b47579c2e38743ab8e189bef021c70682ff0c664e640658e1a974338046ff808717422f2a5e4cec309be2f225d0c0871c0237fc49280311776110c3b0875f0b4216940f2849b0c5a183c32885510ac22f325cfce011bfe021c7168ba1173e2f2c0438bd30ab649325d0c087096612d471894e51c212e7e7008dff1c5a2e843af87211c0238b42218031010e1d843af83ad076e079471a830d173e08340098041008e183c6fb849f1c221eac3278e329743021c1d683b70c6618dcae08e311c6a12cc5e58bd30e3e2e82715d70d1c8538963af865f28f92e7e5e38bbf0e3e2e7a706c04b25fd380670085190a2e1de473e4e058e9639da700c3ad0b36380407b81b89c071afc35b8d969c0316841d98031011353e4721403188be4c5404480311c0137fe04385a70b361354a7284d2832711c42348e02811300c443280890325219607d859b2475064e0c9847508c63a7a0c9ce9108d23a4a018c45f10ca064c043804100da029c21083b90b4e) (ReplayFast.packedGroup 6 0x16ec41c92250f5520e628d844a8f9b0974106444b831218042fc8421083e112c33f47c98a2e19fa225c517089612723e3d14d0d5519c60528680831319c40c48421083e1f1c28b849a8f8f18e44ca89d713b605fc05a93ad12b65c543bd86b70bd613b4288922d137519c60c486390ce226544ed817f016a4eb44e0895b138a4f2c8d794f68ce3108420f8515093506260c493450312104c31c8421083e19c42dc8511244a126c3d5c0b502fd19c60c487ab0f8e102c1d986708f8f0eb433847ab8c0e17e435486390842182c20f849b13ae276c4dd8697138a1c8438b90d8831318e430385f90842182c20f8189093617ac3bb89db13ae05fc05a92250b72271439089bb0d521c5c34b90d88313145c0c44757859659821f1c5d50aa5062631c86010bf2006c009818907160e1c1c0891f041a4ba491e80b52a0e272c2b089c4831318e445d84bf271e03dca8588eb016a06241c2837f12d226041f1957c831318e405a86010bf2108400d8013123e1d5c106923d26ca4b840c4855713951d5e05a88eb1176009400d91571302059c09b86691f4515962b288d30ada28322b2c5650afe232a39bd0b7207e0a047a346398f5611a431c8737083e429239bc7ab08de18e43ab841f0e6e3a543e3473788be1cdc3ab47c78ce215f42bb8a008f57107c31c8421214518e63ab846308f611d422f86010bf21084859863921691d5e210841f2e151d462eb8bf48e6f18042fc86388e370fdc6c5470b919626a40e888fe8ceb191c831465b88c611bc78841f9807607e231dca090e3a25ea30ac6070c0217e43058a1513d21a5c50d44d98e2e40ba20ac3f7039905fe2dd865b082a05fc2f285d50c2905fe0bf86070c02275c2dd863b09b21b1c4e086b5204518ee4eb86070c02108436389c10d6a406a26cc17f13ae108c21284d90c7616a226cc5d709b1105632d84150bd513664e088eb09c2137c9ea44159c86196c0bf84210846107c2128777082a1c2c2dd85a90baa272c26c87312026409c33a901c882b196c72184150842107c24e849b27424e0220ac7770da605fc2ed8421083e1054385849b0de21bac8119011205a3f9401d88128e1705fc2108423084a26542dd929507be16a447585bf0baa45b44e584d9113e1cc43dc871b203910562108ff50846107c212870b082a137c2dd85a90baa13644f9873120251c2e0bf8ff70ceb108c20f84df138219d434984b32d7a277233ac4210846107c21285bb0b52175424d84d913e61bc4331c73121b5196e28d851702fe181c30089d70cb619c44e086c72b45196e28b817f13ae18ee4e086070c021b1c35a8e4c82ff196c0bf84211c8e1194230863b1c9105fe331865b0ce2108423a863b02fd19c621184250bc2178c2d446638cb61084231901e8cb71054210841f08d2402a31dc45f0c0217e4210863b202e18e480f463b88c6117c30085f9083e405480686398dee19fa31bc47f2b39188623a84631e35186e16783d128d1185e8ad93ca8c2b18042fc801b083e4cfc2258f948ab7028424e45598842107ca2045058dea1de220ac505082a107c2f085e31c8a465229bc4a91001141620f900c89b31804305873c890b0f2c208444b81461a02219c56713f910c62788581014222fa20ac41f20290d0e26f80d4865b016401687c6861b1864337430780aa419a180c3cf10fd0926b6d96d8847f0f2434c85b10ed108ce317929a831306247d085412039062629f853d1f4d05fe0bf902108de405a0bfc48108d2406206ac46126ea4b22043c68d24f21aa2041c08317d2199c5e140838cd219b46d44039807610ca001c003174100d6751853d1d8900c6736853d1cf5000e001863900621d7c3908674806300c40018039092e39c2018c1890492062473681e5000618e43e6823f1cc6000c30d8087009e08cc0f286390f9a199406a85a1083e166c3b085a70e1608fc1808189006a13b431d803100ae05fc041834b10da121211fc189047e09263108e6c847f062473680030c72107c3b085a70b42166c0f2870b2e3d062611980030c36062432f8761083e1d7c31c925f0caa0924aca830d047e3b143a88e88847f0c343ce84ed000600c404384df047e49545ec83071d1e0c5ea9086fa861b00d40438eb71d7253943d58e188493021c00186391c1a013c18082330ec2107c3af818924be186c32f865524a200d40438eb71d7238bc72494e50306112c70c423f80b200d43d590650c2a2e7a119c4ed006a021c70394e5020d062601a80030c36021c0c48dfb1ce639c4a72864f1c2a39d422587ab062e4c2c0c58e28831306246fd86650886000c30d8663006a021c027803100b20354119823f010600a470a94e51ce508fe3ca9705153108ce01a80871cbe3984a7287ab1c250626001861b0cae39ec3a88d251cd105fe33280030c72021c015817f29ca436c71887511c1a3a1a0bfc0030c72021c0148e8f1c1a386470f87511c2d035603d83b907665b3caca4039a62a000a01ac00310b6021c7cf85a70b361a4c27680d509b1000e218803502fe000c03d8df9007100d67358039047e00c4001843102fe39c436d8851102221aca338e648007000c01a817f1cd900d621882491ce2108401c84ed1bfe1d7c0f281890eaa1d3c7608ec7006a08cc32e86a28493108401c84ed1bfe1d843af81e504920c3474a8eb90966)) (q (ReplayFast.packedGroup 6 0x15640bf84330849107e0bf84250cc6004c0ea841e831306242ac46638ab210ce4b48432802705fc21280130ae6268a31dc0ed1e81181e07683f723d117e61fb93aa8843176420a42f987be1084a41872b0aae04d48a588f3236624220eec133036d006e2dd85e880270be400d81dd0c0e17e406591d10d52004a31bc0d71eb5004e0ee85f900263ed414b838b070e08321bcc3ed06f1182e2e285428c030fa4b8940259efa596c871402187de46f200dc2f903ba0f340128601106e006c1f7826f235254aa00dc6010c1607741e682f9106e1cfc00d83f12a0e469c4bb87270c76439200dc63705f2077400d802101e6032c981810301fa1bd40cd8fb48c6f0be40ee8569879a311ca538411076250a226ac0cb05250be60bf842503ba032c40b84d522ae165421082f886f30de493b41dd83ba15660bf88c708490be617c88ca89f71de4af9410fa6da043c11b958e889705fc21284338ae610ca20fc57311f1077620f85f90026077404f8c470716112c37b826909f6275410744fb83ba0e2c04f86010bf2006c009826904ce083c99691f6889707742ac8c4683bb07742fc8601089602844b0444ba3a2077420f817f0a39077620f84ed02fe109428985190b8a2784225950703ba215c8b18639128626eca4e89da8897107c28c85130c72181c2fc86af0c02182c39e844b0cc6272a20fd1d102fe109420f84fb0ad2430c30385f90d5d15a620f8639089515961bf94be8ab305fc3bc441f82fe109420f80a1118d107e210841f0939112e4dd89430d3e276a218c7c70d51108e2799404857b5b8482042b5a35e5272012c02502fe1092087d0750476425a012c0250862108c2ed95a50d66278415a899b021e0fdc4ca85d913a615942b4410f821e5b2c91483eb11cd0ad630386010da256942118025086217144d786b30bf20fbc18086eb0dd225ec15e80ed05690af64f08421083e237424d81dc856b1e9c46541dd9382177a012c431135e108cad286b30c0e180436888c101ae03b415a82bd0c6e3fdc22580250ab2027c0ee80b48897469c22540258c0217e4009860b28520834820891d23920f3c1c080250e7e24641dd87331d6518de2e283df0ee6227c3dc86372d9653742d788ee8c6f0f7c1fd863703aa4f4447948c18c02181c36889af020a5a0446080a10862275a48ec965123a07bc49f49d79fee270631c80b49183006c1fb89951e8236640e385952bae53bc9af4431884610c427dc8c113ba13ec4e048c189e213d44dd4431935e108cad28421083e12740c484310b0223024e9c18911950776ad28421083e07743759115224a119c794440d879610324e2d2832c3d26de8a0874f229126bead286390a3226a62b989c49337181c30086d093033c644c08f20882b03b420a499581da0732211c4232b49263e1e48989acf245b2385c3dd2b9918ee385863a930311947964025804a182c41b91a705b525ee1ea80cb0366041c14b91c904b238324bbc73313112586340948a8a5714ac3f548dd90aa215c8ad916322da237249cc00307720eb414a46718842107c24e86010bf2108420f8671093522ee050851c916f0f0c6c845698ad222ea087c939021e22da49cc1d72dd515a62b489ca9233258448c81ef127125c62d883c32e2118de4cd81d511dd0776210841f0c6e077423284731e1d18de210841f220a18dc890492b888a139a262c4c507fd241627885de91b314640508104918f16042b988c691a7170c2e388f2919716042b388ca884b10944d788d314020f3c4958561141a541c482888722b62362495ca0114361c5c21289af11a6280400980250042006c1e794f52b92181c30085f90c16527ca9b941d27e225da475c73321b510961ef88eb125625dc1fd84250bf2182c50d877d0786280439094f71f3a224c09687932b4e0ff24b4c4210bb205440b196c891d723ac50d495b8196040a4a6c0cb234124ae50d8a010e3e16d4212836928320e7c452492583de40ea469ca010af6234a490c3690e320f0c8e6941911260e7ca8c44d5804a004c1ea89208847108c20f85bd0a26033426a49218196247e09981b2921f546c7da48ff89e65262475c7171401236641b9455131d21ae1f888398ef21042212c839084a061c4694839884a234c08f85f90c1621ac2ca859b0b7a571c50d8a01024225dc1e987210e2e20e245fd18b286920e630385f90366032c41c86af205d22a61c2841290d7047c21288d314020484435452d87be14b2206c379081921aea6c89768ebb16f43ae45598a32156230ac717288d14b61df961b2c39109608f8425079e06dc2ca88371402108417c886a884b18e44e9841f1402109448281a90c0e18042fc84210c1626bc50d8189014216d41e18a15093a13b428689e90c2a27d46c885d10952223c44887fb105614b425d48a5878e466c9f8442594021084212886b0bb25aa2440c0a1034d21ae2b08a0c8e171c5c3854853878655e241cca1b0d3e25323d5c69f22351c2e38c89708ab7215c8b193f08897268c0bf8573135d0626210841f0a32156a0bfc5bb08961eac28a8421083e12742f292250baa05fc47f80a10ade22920bfc44b0f5614542f592250bca17540bf87ab0842107c2258515093a1ddc41c81890cfa028438588530ade22da429c3c303a222a4428c3732d0520e64db890f03a2028446c47ab8c72) (q (ReplayFast.packedGroup 6 0x254a4eec8af0e3223524e0c9c11fe1276e48a87191265275e1408fdc93a725e438e8a0492db1c5c4b649cb879e46924e0c1e703ca5a9c7f6442587e609bc16283d507760b5416b80c7084926a6279940a9347194c995499b8bb6266c9ac8ace933713e427f8ac68cb75b6c310865b1e192646a6b81c092f7005400589a292ef16d43f548c78bae231a4b0cd3b12c225ec5528f2f199a35346a093f1110e456c4bb93cb18f925de4cd8d1d135235244c881d5168a35042108976932325844bd8aa51e5e33346a08d4d27e2224441689a91a9216c469d85c30bbe15c42768d290142041a4bdcd41135215d46a4422984520b0a4b0c9a91a9203346988d3b09e225845a2899b1a3a26a46a489c10176075c5528991018a1f344e38c7d12f603dc69d86cd0d7e43124bdc9a91a9236644bd49c787ee03b40e349c1935235244cd8d1d1a76170c0658c190782033469885af09e25b424dec5af03aa0f744b2c69f080125864d48d49133634740ea89610b7a353469880cb18321a7c4b28d3a92c34f7c0668d311336347460c89a91a9207541ee896110ba1e4cae64961935235242d785c7133634740ea89609377458491849af877e5bc24d4cd410b7615846a292b30a2e15dc69449a38bae1f3407481c8933735044cd8d490b7612fc95985611a89266e2b98d40932b18a48ed4969879e16ec9c48969036d25ee6a089778aba351226ec4dd09be1fac44c876c92d33bbc484950a88030f0ca27840092cb16ac2dd85bd1a92353469884f10b860f0c8f1442584de0afc8d08425052525862ef84f11a7525662eb92970026072a4a1c5d517e924fe8af9230923b145c2f54919866e547a145c02d0472015ca70821680ff0a2c14783ba80a7014c0c6807e88d711ac280925726b924260558045002523e60e688f3874e06e2477cf9f20a6135a01cc6250a6600e2473c07308ad00a6029802900fd237626b92a12081234e1e193c32316214a463c5b90a2217a2347c6f70d0d02b634780ad0959004e00991669183004caa3488b8026557a436c0132a65219e009953a90cb004caa9415f8026057a3e6c013268103be00980ee81c3004c07047c780265122351c0130d451b0e00986c28f3b004c8df40c78026031a3a4c01328dd153e009854e8e4f004c93746418026497a307c0130c1d009e00980268c331064b814307805e119c183461780821f322d3c04308750a3630b8886806300c4b96828c8b4b4e4c2a945558aaa169460186971819169634f869919ed155667c8c0f0d36345a146ce711cfa00c414644cf808610fa1a1c35b2be90c3601f8744851b0ecc1d6840b0b42166c3bd877d0dee179210ac3431cd900de37886aa806300c401b8e708113015ca6f4037811200c401b84cf1ca900de001821110ca099414688651bf600b402b823b0c8237d410a834f0b420ecc7218487031e5c340428a450e9e04d40cb80371c510a360018e52842b000c10a408980060c3404482158c32394a044c2151cfa15540188089051a0c34b668e550b4a21b41a580570006537c72945a58c825ca433742159bf60c341468e7d0062155404485a5000639547378e531cea388c3ce861904760a8c02e82148b4b0ecc2d08e2b000603d472a8e6f1ca639d470a86190476222c92c8e6b1cda010c2d280b51c851696009806701ca416c900815b25e50c360188e70851b00c473884811cdd02267388e6f090239c40018e531caa08ec3208e6f0ebe022473685a525ae3964367853b10d24cec1868e7b0db61d24739828d1ced16963af831511121ccc73d40898b420ecc9be80888aab00c473884cf8e9e389473d442b8dd25912018c0131cfa00c432a82550d961a1c37b859b0b4e1d7c3b081e70c1e18ac26986eb258e39bc73a8e6d0f8e39cc73584df09663612018ce7d0ec20ee42d083b30062194c267842b0dee47849578687039a097c7358e431bf611f405a44cf8ca64df437591688857194c2d3859b08564b9c36592bd09a639bc7398e6b1cee12cc23a85311b0d10ae001876107720eb42d0859b099e097c11a80031caa39bc7298e751bf639cc3238057090600b4345861f23ce388c03988670856220c73d85550e66078410b897f0fa21cb443045558ebe0decb018e048857000c729802d00ae16842d285551c6e56340c08315085602121a1ce551cde39cc73a83431cd500d60018e551ca608e46fd40319cfa1d844608e7d0e4e39b4463825f0b420ee473a83b3058216942a880350062232e46586bf0d6a32e2465cca70d6e375a0c9ce03192a323201ac0130b4a16842a887610ebe1bdc33986790326183c4e389bd12b21afc01a48c78d0e1bac37b85a50b4215440188e6f1cea11a426f8d92899f189c37887790d561aa414984cf0bc92306375926c8e4f16842d287268f8f39ac2308e6e8e4f5634939875f0ca21cf2338d40d280233b214ac01305320a5405591fe8c7309bc1f983ba8ab30ed41d58308817f004c05f96b88897004c0629274886710cc5218369147d10ce1b783751739109600986332949107e6d185611b3905fe1b28398802705fc21280130c7226a217cd3cb22ba48c20c4c34f0559004e0c4801305f21564286867085f305fc4f08424802705fc21280130866234c20f872709da177c42a915f22b60be422547278ce21562331c3bf28d513161b484c48867) (ReplayFast.packedGroup 6 0x3ffa3a3c1e903ca1d1c26a891b1016236c0e883dd0b76229c6308c03122a237c48883691266595c498851b25665a0c496480b8e8e135448d85d70bf6183440583d3122a1c8c4ed8369142e4272405c74709aa246c9c480b31266202c48883c1126a53d4489892304da3882405d3a10e8f1d1c71384d589aa00da3a3c1e903ca1d1c06b880b123624d460189131222249c48bc26d07b62782405c747125e0fc44e58e2f006e033c07b8927124613c473747478e8e246c1f889cb0b4207323a3ce2d125e180c0f3860d03ae0f7c45380cb126a5a947a08d991226245c3a3892d0e724edc7bd8e79210a228414f880a9c5b38bc48d8e2d01f938be0f481e5262200da716c92f03ae229c4798e2f032a4182712c1ef05dd27869e586bf22e5252e4a581d713c222ac34f88bc9203389471689009c5f07340e483a7032a06ca50bd66f071d279e49d899793661a7c4cb494b942e279c4a54e2d93565a540e888ce93cf1a7c4f34e2b87a653d24ddc9bb242138a634c8e288b1313e435c80dd0b123472714c4f90b6245923d1c26d055502a605487a29c4f246c46d81d5125d3896b4a96e493572394b4a89aa94273b9c844905d04723c2a504ca091425388e4ab893b1366265c13683c91c431a7c955949c9c3f0f24a4e869f27b525ae4b589169c3b0dcc30a42158c06183439f82152001386e301860d141e1cf439890009c3353dc70bc88722b6521a70ad3c1094d27e64cf968313f1384e44688930fe21e4ca4d4e1183de3f9a606c3d31819383e1b494469c1716c42004e0987a65a7a703c1e703ca2852702d3132db91a3637f868d0e01380e1ef917b23650cfe133804104c50cf619f833d077538063298dff80ee47926fed2c704cd37ee16a94c09bf312cc96486d720e537de31584408b2716dc25485929beb0e043a048f38392071c2ca88f29b5300bc9b74641801e002c0b6442587e6499413782bf044a19042124835906a50d249cc04f09ad19061f9826f057e47a43af87611272190435291b49b0b5074a14407f800601fa310c47d0c4110b623a842c82770d5409d46e78dce58ea6a6c1971d9113262e996ee81c30ec407040ad899202b230bc62d0c2d3506248925a85c70f14171427d850209f269dc3572c090a7e151829e9a4b0fcca9f4203825e080a68ec1d52d21345e1e2964c999b0f24aac42058c4e08121dcc3892ad503861dc80e0906b0ab440147e98b6216b45f0458987b6161c2c484eb0fd220d41ce951497270f745c9493f927e215264ac2d502924a4a646c0cf2add13561e681e903ca135260cc3d52d8d303e01694d4981b0e24b4f4c0387aa135250eca1d28691f2630185fb0a361f223d1c0330f4648e25e8c51724492f2e1bd838912fa4a7445a4bc98d72438a50dc1e71436421c11d90d497870d441659658977b0c0c1c84bbb8d6a13cc8e04ba1abc645b25cfd6c70d96253a5c4c6ed04c927f628889fc968b175c0e548b18e6622c251fc1d12a992876401915f22b6260a506d45729ed27ae2d881d5117f0f0c1b488bf2399275e4eb8f3e93c323540eb8a1693830b2cb1849938b6255da4c1d4dd2bd245b2469c8d311e925e64c1919d132524de151907a926b079c0f483f7147d237e1df83c1126922b62e287728617127412f849a806f183401b83ed0c061cfc185893707de0fc400c802312f20e141c3816713821ccc0f390851f86084c46f81371159270646d88a713171ccc09b8fc292f300dc49b83a72d3d0c2e49b803707da0e9c0f581e50616245c1c2959292bf079c0f2904d12a75c1c850430b87da0e9c301860d03d6079439f897912be0c2c4a98407130f1d2c874497987da1834301873f03ca412c82684070ea640ea4afc3ed0c1a180c39f823507e2079c00c802303ca257c11d823712f256a485090e921aa0e1c39892bd02ce261c249855692f308d41f686030bf6079c0f28407021e270434086f70eee42542ee898a92bf18341f686030e7e079c8439085080e1d4c83a4953874e07ac0f2830b080e439a49bc03707da17ec30681e512a625e439189e1126e257c48b81ef209125e601b83ed13c2257c4a985fb0c1a1c8c8738407213a0dbc4bc88b093c3254c01b83ed0c0617ec306873f0e461ccc8724979813e28324b5c73f0e6640024aec6bf01ba2e224a9c03713c2254c8e896b692a70fc41f683ef23a21834301873f12a6257434f90db0e321ccc4af495d8e3225aa4a9c9791216264c4ae83c50352174c136927e806f00dc2fd860d13961c8c4b68e76806f45644e583ad081627ac1c3803712a508563998992806f272c01ac6030bf61a14340860903ce079472980351cfa4b942498a1d0dd600dc10a49eb968a27ac4e54b45870a58a24f5c94f075a5a7c4a9c3871689253e0f381e51ce2394c11d8e54928b27ac4a9894f0d2e25125a2c9290af6229a50ec0110032146405349ed8c0617ec34049eb93d6287434d89ec93d71a7c34c89ea93a73d34140904892db274c38c896c9533412484182391dfd28fe07682be943707948264a15a0763bc411c9074941b079c0f294e89413285c34c894a92eb25d438c8a16940b079c00c802303d605a4adf816c8743223c44987e10f2657f41d083fc94034f2c8a7924493fb16e4a0449f58c1217ec8a683d50d525b1a4f9c09f2d6927a630181e70c1a5b8a4f0c9350e32)))) (q (q (ReplayFast.packedGroup 6 0x444334215802221920afc01102bd07ae00887cc81df004407741e980221a8a0f3c0110d850796008879c818f004406341dd80221f1a01bc0110a9d00d60088858804f004430740238022009a00fc06125b500662dc85e50b3e0334a2d89fc80230044011803703ba08d40f586030d9607940f484d5072e455401a8019082217ec342845f13da1bac37b8fdd066a3fdc7fd8ffd092e124c7f982f31fe900660088023006e077411a81eb0c061b2c0f281e909aa0e5c8aa803513da1bdc184834f0e8e0064a8985bb25660854b5289f907fa20148b1801f11ca22aa00fd4f71c35006601b84d503ba08d40f583d3072d004601b84d503d6077411a839707a607744a7803703d608d426a860d072e0c240f48019002207940f39439014e145c1a786090bf6007c60185bb10da4acca7a81b907e61abc059823b1c46239446f460d83ba08d40f281e703d6253c01b84d5072e48f4208c309006e13540f5801103d2006400f88e307ea21b2184c03709aa07ac0ee8235072908ee0ee81e703ca4334822823b20fd00de0f381dd03ca043c0118603046a17ec34086f103d607a4184837306da0ddc457803711690c260ee82351c0e079c0f2810f0c0617ec3428493092e117c01186810dd61bdc378903b2132425484d909108220bce26f8df8806f455401b41eb83ba07ac1b981e703ba0794179810f046a180c2fd87a11c0d07ae0f381dd03ca0bcc08780230c1217ec30681eb006e38bcb6380cf0de21aa20f5c8bd0c1a079417981eb025a0c22306c1e703ba0794179810f046a180c2fd860d074e0eb44e5868501421c844058a98917b258c0f381dd03ca0bcc08782350c0617ec34280a106da381a405c9b30e2e267a179c2f30bf618340f581e507a604b4ac842f385e6135601181dd046a180c01b83cd173e1352179c0230bf6183439182f303ba08d430181e903ca26cc4b188bd0d96202c82481ef250224ea45ec2f3136617ec3068723101607740f381e50f934124841823b21a11356011840713950bce0ee85fb03ce18340f282f30e4625b454c433583ba079c0f28fdd1fda08e476c4333836606d41d382fd8b2a072a179c3fb03ba08d41c7819903360fec011860303ce18340f5877d0b7606d40db83a7069a1cf407d92b2804713540ee82350c0617ec0f381e903ca008c46187c9117a0e5c1ca82fd1cfa286cad4833505e61a1424983330aad230e01181dd046a180c30687c9117a0e5c18190e70e7a261a45ec02303ba079c0f2819b2b5121c628a85ea8f93257c0ee441183ba079c0f2903f20f208dc84940398a7a42fa011cf9703ba079c0f295a912be286c843904d046a180c2fd801900461a14972845f092642c485f803900ca1934407923f10e2113496a8fc50a7643a40cc92f483bb07742ed84d50efa17ec306841103ba1f242ed84d503d2079460186090bf622f446488c307a653d435790dd1296279a461c5fb0c1a1c8c46190e69193176c26a877c918727740eb880b136522f62ed84d52ad117a61f49174842b22d42b789a483bb104410a81dd0bd222c628d92948bd3077426a89f50bae16ec3bd85fb0c121aac46d85e8842b135430485fb042a27d43558a090c431e0c86e421589aa17ec3068215181a1df4391897521cd08560f381e5042a19f4a174215919e160c4e741dd8bf61044469821503ba188430687c9981a1c8c4b690e68c4313549fc88e283bb234c10a841109aa079c0f281dd04c61bdc4f988e30c421f22455c8c903a223ea3e4c8e3274216ec2fd8011004618343908e0912da460c06688ab116118862dd92b30c06183439e8a0513d1077620884d5042a234c30185fb03ce004400c860d03ca07741c4877d0e4616ec4b687c9036e066c132867d0dee02d421f92b308b6188485647c989aa07743be85bb07060064011809f0a361f2495981ad02e2067a0eec34f09aa17ec00880230c1a238c3a385bb274207741e9872312da460c06688b1117a242c47088a511e922f60e888d5115e229446148b1927618242fd86af132e43620eec4d511c64e8430486030bf61834a7a86af03ba1cfc455897d12761ccc4cb90da9157180c306873f115607442bd88f4915717ec30486af11aa22c445588bd0d3e436a0eec4d506f6008c00888e30b760772472d6a52d05237e50789e30d3e2522469c4d50ef6104426a821503ce07944698265013e238c46f85ea91c724044d548df8bf618244fa86ab11b714444a290dc91a7104430185fb0cfe028c2fd860913ea1aac86e8945114f0334451c50d020d085620884d50c0618344538c0d1c120dec39f82152002236c47288a311a6238a46dce0906f60d3c1f5873312f22f2a453c5fb0c1a1c8c4b68ffe90171c644b147e98b764aca3e4c1e703ca027c13287c9020d1cd639a90008e8f0f7c1f583e911ca24d44ab441189aa246c208874703d2079449a87e912260f6c601891104da5734720880522c624cca4e892329ea03341e989d72c8e24523f4c1e903ca0f046018910882324cc46d8411125e1fa440584d51235202e3a381e507ba202c4888401137a275c066892290171d1c20086931831104649987470c1217ec208893113ea2444355951c88231d1c301860d1016246c01b8777079a10441f6896a9017236c40588a712660f743a38375233a24a2405c7470bf61834630872313b6) (ReplayFast.packedGroup 6 0x52748ea890486430fac0d4915f22b60c843fc484f859e0decab1482787864ec48a796068a7307bcb3a8fdc89d31ddc18044a78f662264a8095f90e5604d41bc441d866a59c220dc6530916115220cc74b0ecd070625381c10832240c4ff857b0ac223441998a0a8833070425385d30836234450c8419135a23242da89fe88370704253857b13fd10660e084a7083a106c4ff85611416541c48181a90ba614e44bb811f1132225ca2a95010b2e1654a1d898c839f17640f281ce882f0efcb0341c18b8a070420e841b140e16b42ba85710aba235c4ec8a110666028448681a911161ff43d98831104e27dc20b89ef019a14348e880ff136a035c0ea94dc882f105c42784f1083213a405986b501ae287c28c80fe838307042b388c48ff71d7406685bd01a604943fd48c58ae627ea0e0c57303811fae09682d11e5e0cd40aa808b033d070646285c50b62107420d857d138607043f589a12a0e23dc0d487fd110e02848e6896f070e5b4a3f5c1d511ee0cce1998d990256049445a41c18b8a16c4253841d083607044d0877d0d46393c67141c1883a106ca8388f703520fac0e087fd0fd604d44438899239a1dc4a2a896f0e560de44c248c58b02231247dc26d0bd123162b988c491eb0f54a0d433382a2362c6cc8333075e0e9c07481b72d120cd2479c0cb052d106620c841b0b86139a478d667293921f6292815b025221f2476c3c32c0d13a620c841b0b8613a20a9c14902a60cd246dc8b511e51fee0dc83a7116a071c47c814d0ff607aa45ac0e9116923067a082c7116b039401142c781d20b1a3fdc59f10d90bf61f882fd112d12f6109832a894f1fec25e84a7116a15dc4e448b58ac21fee25e89fb094e15ac4e14775a2da138ca6e44bd897a1dd2287c5b90a1e179225ec5bb082217545fa85e5097e13b43bb938f01661fec9d084bd11b623c225ec8c1097a27da3fdc5d508221feca3288ec8ff716ec44b811f0352174c3fd89ef0a72277a3bac5d50b76179427687fb0eea26649d0851b127a26c434d89b5082e106c2db880129391fee2ea94648eeb22d42bb88b50eea1fec4f8477591ea22d42bb87750ad623ec501850f13bd23ee2dd8775094e4acc00c89e491eb22d42bb88c50b0622d62538775137222d405a88e98bae519245ac4a70eea26e4a3284a70baa27242b7852d11e9006606980188ff713dc3fd4849806216a23fdc5cf0832106c45a44bd8b6e129c20b841d083606a42e987fb10922244415949d097a2504277894691cb154c45cc65d06251dd63ba88e50bae129c2bb89d9117245fca7b897f110e456c9d989be91cb1dd42eb88e5094e280c4e1851b244a165c2c1856b118a27ec26a92b102a24bbc2a947758eea23dc4728a03094e270c2b589fb0ba6146c9598a070b56232245cc5770af622e23bac41b083a23a40d485b30ba61ff440184a70aee02d42bd877511eb22e4630896691d3129c2bb88e88e6b0c5439a48e591ca129c4ec84fd13ee4e84a4a895491cb129c20b841b0d2e16dc1e18d91111e20ac25d84fd09e626fa471c3c309e64a1a253c5170b764acc25347358e821cd2253c4a7252a23f42b088f691871fac46148e189e64f1a46fc5172529236e20b84190836243448385b70d2e1ad42e784bb251a139a460c5d30832106c46048b5916a57fa460c4f322d622d635a93d2894f145c25385ea838306a420e841b0381129e25388b5118215bc50848c18a2e22d44fb88b511b626d446085ab2565145628a92b291b70fec3bd85150fd122d62e984a70b7622d446a856f035214e44fd48d58a2e4aca461c899290922f628587e8916b06a420e841b023e05dc9de88b52bf21ecc4bb89a107860f741ba8990916b06a420e841b03a216ec0da93a1019a24f44cc85b7245d1eee1e1943489870dd48ce44a7894e130c28a85eb0eee26842b087e9134d14e620b841d083616d438b853889871eec25384c323a21eec25384c30a164a8a261c1a9083a106c2e988b50b2a17542618999136222f44ce44c38352205c9d080b3098627942b088c28987105c20e841b0b6e1ff441388870986527434b8950917b16dc45e44a7923a174c25348d38ffa570a467c5b923e1129e1fd87bb0ef6145446485ab0b6e16d495985e5119e234c3499243110e456c25389fa91a714544ef80cd28bd233e38c88c518c225ba464c1a9083a106c3fe87eb110e2264abb874b2a01230e06689de8f7722d42ea8a110ac2281a0e0c7bb038123062e881a9083a106c3bb8a1f117b0fac62091b2849707bc125474d878655dc3a69434916b16ec28b85e4915f0b3ca30831106f64dda455c3f304360b0450e83b5069e558a239c4732232119c894447388fe11cc886488b883610743f5487787aa253243ac35d06c60d5c542486d866a4b040584867824a0cd2432c06508c64b5496894f090b3175c405c15f03951f3637991ba8f8f132cb5947a187820ff23cec5b127924f323a3c2dd0e321ac480346c387e60dfc8d846a387be0f0c2d883ff0ea61d649e096d68d0b1afc914460f9e0608f4843460d8c82413a2a0c5410a7a3f22304c0ed0585180e43a887722b6458cad645fb8d6a34822a7cfc90a7a3f3a008c01112111356008897a889700444ac4411802225a214ac01105290cd6008844a817f004405f40138022004a184c01111810bce008888a8477)) (q (ReplayFast.packedGroup 6 0x38b40f285db09f6303471685af0c02160451c4e338b0225c2718c5db12b1303671681bd181938b671689ee9c5f025c06281069c5b14647fb4e298d4a5492713c09503fa267e4cf8106926f431449b8f749c4729a4a4e8aee9c431a5c34d8a6a9c371a5c34d8b1698371a5c34d8c1a8aa7154c2a84c0d8b0216bc70d8e21181a2154182c5c3060938868ad8e1b2796303270dca2514ee534453f49ef8b0215f49fa46e189e61b824bbc72713dd240e1f48902920b0f944bb458983aa162220ec00f083918360cc860c860b16bc48242f7860a0bda464c5c3119121661fa88589c1f0f048a947cd8c4e1f3239ac53b0e692466129891889bb0e1435842f1a69209bc1f783cd05e10e862e784dc861b0f041d04195832a0c32705c1d52e21382606b85e897eb0f6c1ee8b1c93930f6c1ee8b248d0b023c8f941e597ea079434289c903ae075451749c98d0a2724703c581158d272634281e517ea37ec2c083dd14ea2b444e492309bf728bc2ba8b648d0b1a144ecc4f1132d07965fa81e513b2075c0b18a9b10fa2a243ce8ad083cb2fd434284f113b2075c0f28a769bf325846ef8d0112f2374247ec8fd29392fd63428581155613c45564bcb8d2e5952342c5810d0a25c62b98a7891a328942ba8b208a57512c29592408d0b16043428bf5179623444b885af05f22b1a4b8cbcb17ea1a144b888d1945e16bc4688a3092e3347406e897115b5338e1ed8ce29bef1a5c70549e587ce27926c5c35b11e135162c08a7483cb0f6c2d781e499c71a7c7054c1987b65732606c60115b130061e0960697eb2f2c4ecc5db0efa21f44ec46e18d721a6c3704685955a29c45558bcb0b5e0fa4342499d86ba4f348a78bd483cb058c43e8bf510fa058c2ec8c0101ae07340e483a702b6058419a899d0366079401f80fc94030f0c5004c019802240c54e8351151530064788903153a2a2c5698a610e3e0b2c1ea80cb295650625facadb154e2a541a883bf14012f561e0924497975a3c0ea81d72d325a3c0eb85db02c621f443a83910efa2d045cfc6b122021c6438b8a8c968315cc57148f1878623c243ec5d910fa2d0406280bb116a07940e44b418bb221f450f88db03ca22d44ce4a1f87a604c40d94a1b8e662a5a50cd3cd14b126760e683b1133a23e2307c60f2141091e123904c93c716bc4f14a17a3be5aea16cc21f04de093c10e920d28e6031c16c81e8889f113c3404a11a79a2a722f6c2590bda0a4a4e2c3cd1389283e38e8b7885e30bc41494a0b8b025a4a227c44f0ca2155a504c5952595216e42d953c87270fc4a8381630726102a503c5f7237102c613880b08aa74a242a94a05a58e4e4c1a44a03893a128c024867b088127fe0ae8dfa93b7099c4ed8260852b1c9c14a49fb84ca5c6c8fb49f98be63d624fbd1df2516155a4fac5b10b5e2b42346c6ff0d1a1b424f9d521094927c62cb89a727ca1542319c2990c660a4a4f7c023018e02c24f6d4bb2c9527a6243847b1e1d279e2b98d7493cb03744d949e389fe180249fc93f0805278632e86510945277e9f891d50805277698a829691cb05442ec88e52561276e316867e93b3058c4ebc39110ea40224e7d1310daa44d24e5c043009a067a4e4d15f078623124e1c4a31bee12724e0c3dd2c2526fe14c829700961c9a4dac06f23e526ce2e391ec90eb26d443a89b2937b15cc64149b590ea26d24dcc16502ba008a4dac37506d22a0a4d9ca9706de33024d8d2a719be1c5c66b49ad86c62eaa4d5c3d50776556c13786d0934f165c82b49a58b8a24524d0c2cf06990bde00182f693030f7c1f496ec88e711cc4c0499f8dea0a5a4cec59901611c36963937d2379148e291870c818303044c3c155130d26662b98d68898b0efc26285de932f16042b98ad281df17641fb81cd0396056c07749938ae62d324c8c361283d1b26364909a931b12a460084ba930f052c011498588a212724bfc3e701ba240a4bec293052e189c9cf497b82664c0a4bcc35513811e2e2b98d768be31e2c2f849778e6649f49e64975802e002c099496f95ce1ad456a496d85f6574c572496b86ea0da4547416d82da0afa4b4c11f178500260a192b50011259e35c89a892c70fcca57495f8e6635124acc77923b9255e3998bb092ab4f1444d49518b7217842858848929f0d748bd93b2929b16d42db8db89297221c8ad93cb1ad5252638c87171a09251e1ea9672928b46bc9f849418b62177c8ea949c8f631ec4918493d8d2e1a6461e40d182560344981493b8e660d8c7e749358b9e467a499c75f242924c608e8022925f4f2c6e64713a796375a0e0c1c10e2500260e08008909b07044264861838221822f8c1c10be1212e0e0884a8f0b07043c2492d81ae04d49b04929a796310a0c0c1811f51249e9a5922b1ed1248e1e9804485c7458cb2a92430b160b8a48ec5c315a9246e1e48e28922b0f1cad0491398862f540f78cfc92230d6ca914839879e0fbc41c490d8e662d02485c3591c05242638c8e0e808b16ec9c481b7008a241e1fa885901564a5a481c6bf09e24f42480d3c311fb46bc9e647b78ba21ae406e92310f6e26a247bc5c509e212a491880dd0d7e4f822a1c3df22a2150a0b6c11902d9235e1ef83c122a24f2a445c5b1111520261ed880882db01d40b648d189e21afcb6548c989f25c3a462c803110e0ffc3ac89929117) (q (ReplayFast.packedGroup 6 0x2592200ca1108022bb455b93a114d6383c56d4401942210045598aab2742296ca4e8887111e456c43c93a114b6215451593ad14e2285e3708aac880328442008acd2742297c7078ac688030f7c2db8697080128465678ab515d62bbc1ef85b72742259453449ff94164edc4ff8aa294172b949d68a7a93ff4eb453749f5adfe2bba4f2caeb15da22dc55949d984ea008a0ddc2150375260e1ea80cb080a287c0d993df0252165445a8982933f0f6c6fb499b8ae62c3a2acc4f113c9101606583d52b3210140d982c70b3604a439395128443032c1bd81fb233215641388215011a0884a31499781da23124acc3ed12b1260e0e48901a9de03f2462c3f5039a071c2ca88c489eb0f3c934887f01da10544e38595118a225ca7784f5241d17e64e385f90c120eac19b9268918b0b1c0ac8335230603f401f81b489eb01d427a81048d470fc48e495f301964f7c9818595027e072c07280131a9a00fc4cf441987860f7c35188c5100a456c8b184192dad23b635a956090ef0f2448041d383a616042b98ac88ffb1a6c6c1451f8a3e1ff2100c20104d10a1e1b783c51c49074e14385d9082a074a414c3c32b4113ee28c82ad8146041a143d69b050e0ab40ea858109f62adc55a8aaf10522ab2435c88722b621568b58aac89f7074c1f782871c6110d60f79044850f0ab40ea968f03a60fbc21a858109f613c456d8a61293a1a7c1e4888d111e1fc43f08a112392455c2b2834f15160a1c52444fb886a0ab42c084fb10d62d04a4e8573110e51dc54f44fb879e455c2b2967509f621aa3a6c57d016913ee2b9857d016a14648208a0b03de2a3221ac2ad03aa16040e982d9156e18cc43b8a970d264fbc55742f794d623b452c42ad85ee16044cd84350b020bdc27d885522b6540442e87930e9a074c1568a190e16286a21ac58105ee13ec42a874d0b5e074c8bb84348e9b0bdc0e983ef1c6113ee2e385af1336177a17bc1d309f616042d789d90b8e177c17b843587d6171c2ef885d0f26215c8b1843514361d343998aa689f7074c2c082d9130627641e783eb0b8e16bc21a89410e662a9c2b2915714a659d454a86b115c607bc27d498385b221aa4bfcb150d3e2e124b8c6fd0dfe189c35749338b862dc248dc26f180518ce1f983d504de032c8d08633126607a40f3955c91fb039c075802291a3086c94f939485ef0ab442a42b385660bdc60142ada2b65404395916d0d66457cafc813529ba035c4c183f3055a089410d963323260e5c1d5821513fe0cd44d381ba909b10cc1b587248dd3455c2b2857584de213216cc26f05e221341f791c923ba0f3c43b82d90dd2008227dc71d1fcd0bc606582f089eb1bbc16142cd8d72246a0f2c3e111a1074e27a82cd03ca29d40e98b1d10fa058c6518c6318e625e464d41e58aea07942ed8ab909f52346109967e8aeb25c416681e515a227d42ba8a5f15920f242bf93c28aeb032c9818ac90aea15fe443915b27962b1a2bad3f115120ba6487869327d90b3616682e909ea07942bf84ff11a2058c3d380d70aea29bc47e8a768aeb1e9c06b816312fe171435a89a90f22227442f857518ed25fe2ba8ca491fb0f949e748d191a20b3454084f5144a0ba42bf8a7914ee20a634b81a909fe17142d784a922d62264295c82922c614aa468c4f503a60b34468457f94fe074c592816310fa32fc63e8cb312f231b2166c2e903ca0b342bf87a701ae1714481887d15b22b6c47e8a8a8c1709b41f384a90d7238f22bfd69b12fe265a166c1e509ea0ba44b887a701ae240c1f885d90396056c0b1959b10fa0cd445a86cd1bf24c0c40b803f0096013430586b70b2e22743f287a3031e15fc2ba8a171e2a3bb47718d3504260b324b8cdfb09e923f61e3967a85d323f40f28ab9145225c2143c1ef0e320ba417783a3023e0a1c0599302981b55fc0e24ab982c638bcaf94a2989ea074c46888fd83ca23f451495f291fb303447e4a2983ca28a40b18e2e9453389c47ecab903ca351447e8e07147523f67038a2311fa28a2703c97f14213516703897f15b6381c4bf91570aca38b45248d451515389e0f28e27181a38be1f885d90396056cacd813f079e21f445a833507264c0c40b80950096165c08386f7142e0992606ce2709ea2ae40e98c0d03a60fa42e296e9293a221c8ad93cb0ee21ccc59e4e2789ea074c55c81e51c0f058c60691570aca058c70393cb056a5ba2703ce2d15f22cbc6a2c26d03de387a508ca6115b60ad45084ab983ca0f346a296212c3e104c1d880cb18064c0c319804b05fe2ae47064d4583ca0f3471393df019616549818d451c0e5a6c06593031c5e243c349897f15b62a749f78ad29c5f25fc56d8a9d0f3a2a2a713c1e509ea0f349ef80cb0b2a4c0c6fd8e0787e221f40e583931c4e1d126fdc1d32d3535160659303079a0fb40b191570aca102c4ba884d04e203cc08180fd0a3221ca696c09504c92ae64ba813304b20074a5a484d879e032c60194252605208e411884c8c0359d491e44f589ea18042c08ad089eb18046a281e50c0237ec1f885d902c6072c3d3815b116a16c469684ed1c0e13d47178ab89a5b0fa42e285df2452215435f915b279a34b26fdc6011bf60be4703460193b21802716c58114c130362c08a3a90d716042b98a628c0307947168c0d0c020f3c71a85db10d538d62b98b208c03) (ReplayFast.packedGroup 6 0x29a44e4869f0be32424b2a8a93111e0f4c3f095452711147e28f8a5b0b9352744478879142d147e2db83db07862f2c44788930fc221e43c9924511c638842dd8a310352298413ed4a3199a1b84059827d03720f4c54544bd95a22bbc55b83a39c421b9456d42af8b6603620f9c6b7095213cc22241bf8d7e03742f4412394d2296c3728a60810f021c0f981230d4607cc0918a6715da2b340df8a7d08422b94a3d8731293a221c8ad89ff0eda1acc2fc41bf83e6048c56b8a6715da2b340df8aa3056a4eca0dfc16322ae2b9454887192b8a527a091ca3703e6021c0048aed0a3e2b342db85c91546515444c9163239a2a4409185f11546293c1b08a3728aa22743f2889b0fee1ccc1f58213097a26440df83a30d720aba2f8c2d914f9048e0fd838522b2048c38796d48b9328dc8ab8a91239a221c8ad916d15ae1afc3748a7c8a3f2b340f98a6718fa2a4438c949f110e456c4138719293e22343f8888722b60f2434f85b70a3e0e8c1368a7d13125404359872b0d86293c1b694a08a3f527c44787e107921a7c14181ef0aca293a27ac5c9095213bc49541f389ea147c5668aed0b6e22cc5598aed15460f6413d83c3119a1df4ac4873312124284508944707fa5a0c1ca87150e22200c572823503f6456c210904d0ede29f40f986bd0d7617c2459caed159a16dc28f84f502c62b9455983df07865a0ca428909069e552c44c8a9122c60b3c7f0957689eb147c56f8ab3146e0f745768acd0b6e13d235cc6bf15ad13d655984f50c29147e5768acd14ce1ae434f8ab3078616dc28f8a7d08421da4443915b132e27fa28fc69f0a3e2aca413d45515451e0610882c28dc736ac16080d7076a55fc26446b995da2b34533869f0b6e2acc1e1876911261e4c51b83dd07fa1ae453e9551146e1a7c2db8ab307861da4443915b2a021cac4c486b3069e4ed4aa546b98d3e147e2db83c30ed231cc44341dba2f6520a043c0871072021c28f8aeb159a002456b84a909e6076a222c0dd278d076e5758a7d15ae0f3436685cf07d21ae41fd8773278e227406b80dd0f2221e451b81db09ce1e9c3e08ae50f321cc422286e31582293c00080a305421d04799451f8a3e20e4043451f94ce2bac53e8acd0d6e2bb41e4851f2459182e27985d10c15021e3c0808715662bac56693df13ca1654443841522b628dc1ee8b1c8f032bac53e87810969147e2798ad689eb2accaa8954b12120884548408795662bac5668a670d361b9456b4009801213d49fd80868313174c0d4851f2a0902de05b8359240902de52083651505002627a93a109ea021c00480b7275a28bc2e98aab07be2b444138a9b159253dc8ce8189110d02de28d80b714b62adc9d68a2b07d6527444385bb22b652149598ab0816f02dc459445594521152459ca6b0b6e4eb451185d307be22fc4138a5714b2213c5318a3d05ef0dcc8ce40b785ee16dc05b473587a65364094833503710bde9d680db9476174c0d483df0b76146c56d84a915c616cc06c92b315d1036629088c2801300245558a5f14ea235c563400989ea2abc00485b701b229c452a83c30d3e0f7c3b488871126456c3c994852c0e282c0b18a6e81b3036452d83c314b6036c532816310fa0bdc52c887514ae04360a0880281b714b439a8a571246296206cc855293a221c8ad93cb155900262db800914e2295405bc3df12c900260048a5b2a0653dc531400987921a7c1368855116628ac0d483e7293a221c447915f22b60c843fc87e12bf25374a428285021a036c06c80b700112abe55b8a6b1502235c56d453983de290a27ac087168213d416c8b41010e13d43518b2489eb2d045668a670a7213d45488aed22ae2a8c6a28a3708422aba6a2c3c907de34d6aec949c89eb021c5a085391a6a108427a4d35946e2bb453383c505ba0fbc1e7871928862a8c2b28a4f2cea1ac4708453994ce2d0453e8539146e0fc469a8a9115ae455c8ac86bf0b9e2a8c52781e522e24ec269ac539146e299c5a08acd010e2bb453e8719293e221c8ad8ab920722b9229cca7d14ce2d045668aed0a722a4463ed157154631b615a94548a73299c1e483e7035209b416e8719293e221c1e787f905962a8c2b28539149d260e43e898290ab16dc42a4b41959a021c5598b4118fa09bc57683c31a6a03b430386b315ae0f7c2e78c6d233e4e54aa54d3595662bb451b83dd0c6631b263ecb411566299c1e08aed293a221c44987932c0e2a8c4cb8a3703121eea631d56529052d065598a7d07b62d045338aed0b6e31b455988f518c6047c4908a9098e7456c9e58ad696832acc53e83db16812c965928a7c98db2accac4919d15bd318e559822115be552c8ce4b25964a28da5a0caed0b6e2592592c2f915ad2c768d98ad6955f1cd45724aa7a0021d2c3a7902a953f443c23e8f2294a7480418996a29453239c50fc659258e0b0a50cca710dca29da392c4a50ca61272219c43306da1c92508c87509b30e4485044b58d9a100635b90e286f343bc7a884b521ed021e04383790ef1021e1bc8acd15da2bac34b8401060229f435b808686f328649d086ad06f2297ca8e8ace86f310049d086ad143228445348e230d3e221c8af915b082228e4afc94552a0204d4552872b06f22b8435884d894371c5c5314087a062021c8194a1995a22bbc508d3a10d5a38847fd485587b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdf40a78347058e1a8a48ec73112bd0e6e1cd85c183a60bea1cdd14d1c5616040e985c113fe0e6c44c91632d0917062e0891c93ff21f4b60411da30e3cbc06280bb023908ee11d812f04760544049819e927324e454a45c38b8613e440449398b621062353c513019e1a9c49c8c8c93eb47444bb87878d5a411226dc2cb07c21e1c26d49e98a26033408148c1833a049409588c093cb0f9ca1349918a26263e066942292df0f14a58896e92ef0f3cb3a49318126066c49848dda08241ac46e40c381ce030a405c3f5101525be954828292cf003c005817092cb25944f48a9e92cb11d424084831e2124b6791846f1e3521e658988791669003600694da8d5f025c04780228c5f18bc8f586ae92570b7c88048b182e622c2488c08b0a3226120f9c3eb03e508ee6cc82d1116904760f585970b2a072c0e483af01d222d411d811c91cb067404f95e091c3287c90048db81ce464a116d087045a43a2469c0d70a3d04361e2810d17a9182610d80ed0c120b1c4e3939502b209d4011809501fa04140238b88904f0fac8af915b29ba57e406b81351b5655c441348d1990e2d4417c8d6c919b194436547dfa55a3e3407e46c98d92427a2f4cd3b0ee1149e13685e901ae501429387de9187027c8c0452789da149a45fc5cf11f5135e28684d691671adcb1148b18ade25b244ac3d903a2244243cc1ef15fd21ae050850d01fd020622f8080907f1d2c89d42af86d20aba419c0bf01fd209e1f988d08fbb4c041a647bf812209c409344f5814206920a2c145106613d23d7c8e51b311db6117834c8d47039404f812703390b8e1be86a285130f0c1a882e305111c568bf8f410b7e3822387c0cb116a236c0a689768dcb09bc6c283d5128e032c0d993a3024a23f2371c12b036914862908c4102891b861ef966a8dbf035c10e444f889e1a1a36ec36511491b0e57f835916851af60d9811f28891ae604580228d470b3cafd466381ba259a301c79306d21e82093c127025e008a222c12700450abe1b98ba682470d5ca1540db8d6a262200dc5d50035021e34f898880671afc2224009810e00cc9fd8033010e00242088acf15c228e456c93a115de1c5c2d98a691c460f2434f8887111a26248ad87f10d661afca8093b314fe1cac55286c322ae294454993bd2275002601980870822021c0048a2f158e180c9d08a5e8013021c06d8009274238843f48517016a048c71085b70aee0aba091c9f515b628ec8b5889502450abe5198ad3055e298a06dc087274200cc043841101b62b3c52f8a2f158e180e8b5889922c62b441e4866281b71ab406d42af8d6a263a06dc2af01b62b9c3018a3881b70abc2db8e2101b629944b7898f1469036e2db85cb0e62180c86d8a23146228cc9a783c909521ad475f80da855f2b6c5748a3b15c612a42e781a907d60aba331d3c31591180e1f5857f0ac2298a18ed60d063912f61f5857e81b71484469403381b600cc25e80868bf31acc4c4457f856a521225ec51b15562adc3f48ab10afe28ac9d68a7107d212f22bfc3eb15562adc55884bda742296c1e494851132458c25e44b1aaf612c49f3431d8b6e52748e68a5681b7021c06d831d15922b449d68a750afe53da18ec31d145d147e1368a2c863b2b242e993a114be0f041ee8ac715a253dc506888711262a6c8af915b0f264f2ca418773074629d439586b3148e0fcc10d86e281b7021c9d08033010e22c406d428d851a5272155c69f063a527206dc2ab01b60f0c25e888711261e4c28f85f18baa17262dd8c348a3f456c8af83c307be521451a8a7b0ba654048b694550e561acc55083f30746293410d8dab0582035c1da8c0c87470dcc1fe42ab87460f0c25e8887111e456c3f093cb14c21a7c41f82ab01664afc54544bd8b6e527450d8766874729ac51d8adb037f09b42e981be87374f2c3d79482863f565ca4e431daa22223a155c5b704fb0f6c484424586ba45e44508793113a1f9444d87f70e6649141ce839b055624b41944033810e4e84019421d89521ad4470412389fa199c36e4033810e087418e8033156a4eb453f83db159e29a434f85b70be100ce043821d275a0c740198aab14b617245384033810e08749d68009063a06f41e1812314be29d434c83db04da1adc1d1860315361b7c18f87dd1006221c41f8ccd17aa1d94019824503b24ae490487be8247021c10e831d0d5a1a5c09183c31b22223c43c87e10d2e4eb42dd86cd14320f6c47886b71d7e09f218ecaef275a0c745558a5f14ea0f041ed826d0d6e0e8c54d831f10060d743d043a3a75a29d40b183f515964a5c2e58e08863b0e8c9d68a710d6e0fa452d869b155a13cca47421d897a021c10e8acf1556297c517869907ba0c72260c6b713110c762dd950915120f4c39a9389159202cc2da94f70e2e56e4186826b04da0dcc1ae8a75148e2a6c0759394843b12f4043821d14d228e42dd8ab507ba1a7c1e185b7293a223c4158ad909524a8c27684c1016606e41e9918d1525087625e821d1456296c435949c843b12f42db8bcb110e456c043851f0d5a57fc51885b71796221c8ad95ff1c4229842db8bcb110e456ca80872b0786262435995ff07be16ec44987930f420d3c53b85f9153a0d6418e835114922a2c39a821d20fd17e62fc8a8b0cc64ed452445f987e61cd411292128a3f0a742db851f156a) (ReplayFast.packedGroup 6 0x4bc5948b07169a2d545a58a110d7223f458c82cd16a6264457a81ef0bba237211fd4f507561d7409280d3019a16f415a83a3047e0f741cd85ad152a035c47e89b309da228c083808b095603ca1cdd4f507561d7409280d3019a0f742e38a9501ae070c8af88030e1508fe1d1875d023e0ad40978a19047e2c144908b16847f0ad450c83a329ea0eac1de875d024a047c06980cd025e08fc28986b911fa5a5c4908b31063a3064a1b8804847f0ad450c83a329ea0ef43ae812501a60334549823f16e22e142e18b26847f04bc11f8877153e224438f882d073656c2549c0c311fa2a4a1d1d4f507560ef43ae8125023e034c06682b5025e075454d851313221ae447e83a3160a2c5c5878af10e3e4fc41b28e1287470ad40ea8a19154a0e8c0ea82b5025e2cc413e8b2087470e8c38f8aa127e10e8e0ea812f063a2bcc1ed939d0746224a552c1d5056a04bc59c8b79164e2c0c0f7836517aa20143f7871d05dd2a6e0ea82b513360ad40ea8a1929ea0eac1de875d024a047c06980cd025e2a5447e8a9b047e21dc54f871f15430da47094a9f966e2cbc166831c942314345084a9b83aa5a5a54ad30f1527008c04580fc90ef2ddc5b682cd16411ae698786b901fd08fe097823f0ece21dc38f8b36950735dc5418c22951715cc6034a5f813e50b22accd670ab23222528d15f22b61dd2524cb2d060a2cba520cd6f292e3222464c8c91ab5180e1ef91b30c06228249fc31d127e3352492c365124927262b38d0487370f6c1cd89c893ff308c5db81ef11b9275e165835129f5255632e932a920b0d5c1658904925f308c6b482cd1ae90ad619987fb0b3e15cc4978567056a3122497c567195d1b8e35f8714856b379449782b51b71167e20a89c701da16542cf814d028e0cd443686e30045217638f95b089f322841d1c793074504be715812f0b810326064850d012e03fa097c11d025d074e27c83a4825f074c42e409b825e026c0d343a387820e8a17bc955276d074e0e982f71c5607544eb96ac8abb030c52880eb017e522401142f78aba47442e041d385ba0bdc0e949bd87ca087243ac389059e086cb0894810132008c073950c85ef297c17b887510bb1facb5f42f794be23940d78a4907ba27fc42e85671a8e34f417b8bb090bb171c2b389ff14be461c2d5812d0eba21742ef89bd09e2290242ec85710ba458c3c98c011515292652f89d514912a36629893d18a92a2e62494f718a923961be88e48b5b16c42d68c4e919335444648d589513279c4648998950735d44648d6894ff4c4c9748655094529d62b98bae94b34c4c52c92e880df01bcaf24a6d938e05340a3863b01da0fdc049809f0d8929a62b98c228483420c77f824121a10ace1f9826f056510662b9841915c529862d885ad15c5268611389a0930b1abc4c24a5f9c56170252cc65f0aad23fe34b88fe94af13440814247a1aa091c78143119e06597c86a4201812a0802105c20b0621276686595ef1ef91b164ec95d684531b141144039807243a20b6c3b502d9295610a81b2945728ac5198e19147521de5bb823f161d074e2b381d28557074c29d82fa83a70aac0e98877283a455c1e580cb0b022ba40d98aa115ba243c34993ee90ef15748ab858114ca2ba4550887715b91e36334878c949f19f425141d38556293c0e94a51820a040c04580be949f0e1c5234a4d8ae615f46cf4a4785a204b479780bb018a0cd44c3808b0339074e15591d103a51e363c6823e946b024c35c46a380220692190c321110d0aae4ff8e2b063a0b6c5238a49146a0aac0ea85af0ab250743518dd8855750747978b1105562dfa51ac5af0b0228d40ea855915a929264ff96ac948f27fc7158a418ae636e2155c0b30555154e8ef8552947b15cc2be8d86945f15cc6af42a584da0a923f3c7e703c928b62b98c4e9453040c9fe81069437543c8a54a198b6216b45bc4a118ae202d2260c699079213024ffc3d329ea275e3f581d2937b15cc6e6431d863a15cc63348a38142228a4cec09f28c5239616783d3025a3cbc201c15311c90c7618e8403283a15768d383af070e0f2ca07941088070b6c20189bd03aa38d2201c4030b6210644de44038ae632d218ec31d14350e6e2018b1e85b70e6c16d899d023a317ca838a28863b38ac0e989fe85b70b6c4ce831d10ea15743879507142228644eb83e914160b3467c4a198ace343a508c3e91a0230145058cee933b21d450c855da3a20b6e43a839b0aba0b6a18ec31d10ea2674a8385670ae634124cec31d10ea0e6c2aec33319b2157466b431d85b621d418e899d07e20f3420581d30726144c646825928990c7616d887523a22ae42c08a8914222a3c1f4831c85b721d41cd8581150901fe16d807e9273497496b4875823a21f417d439b873624e443a83331453159c6344a1b8b0229b250cc1d3133b16042b38a8e92730e6c43a89390ff60ccc35f899d0e1e275e2b38c08933b0f6c136899d0e2a333c662857f199124e63fd8cef06660f6c6818cfd0afe1c3c602487587360fec2ed877d10ea24e40eb8a8f0ac22a3249cc581127121d61fd816310ea0e444eb81d7173e2a52387c8f527be251c09285990e1d285e28980cf28461a9a508c5811529282e2e286b70d363b521cdc39b023a38ca4ffc5810ace29ea351cc4319c636c21cdc11d07350d1e1fa82cf1e82)) (q (ReplayFast.packedGroup 6 0x1a408242ab85560b6c51344c582a2067a18ec6df1b310c160f594ea80e31cc44ab4005800a01c43a480cb020e13b49ef85ab098a171c18285df10ae458c37280fd01ae26cc1f3831d0a3215f4a468c96898b00140388749019603f406b81070a320f54a7a86e50e1e15f45ac8b1b12062d5a182c00500e21d2406581070a321c3c3a6427d877e51fa038c0050bb601c43bc856880e3001413e870f27be5074372914d0b5601c418289e70b8e24fc51789150ab235ba182cb2916a62d544d28b4880e3001406593df0b564534372941d0e9209f429584ff0b1216c418288f71bbe01c42624305995632fc659855b060916c66508dcb1b7a36d43d893f08b130c7467b88f71a0113fe2d885db0b1213fc68e80d70ff916261ee86630b1236dc42e8dae8cc7328c64d89df193116c62e3831d0b12340c4148cee8a57001406583d50366047c9ef85ab283a1c3c13e852b166e24845c2452b800a4f7c2d5914d0dca5074387852b077e21b427f8e3507b620246fb89328a570c7459c899f165913162d884c484fb1e343ce827d105a279c2e381a9000a507437293df0b5614ac51788310f1658b4443882f0cc62662418c4ff1912320c34b962d110e223c415898d190120b63ce827d132514ae6698b2919be337466b831d19aa1a5c2e381a909fe12a4331852b106109f63ce878d000a5074372882d03aa4f7c2d58e3504fa5a5a436cb6b17ea2422416c1d5165a2cdc59c831d11c62cba3fec0fd1176040a3cec70f00091e368a6800485ef1ce417b470b87e6463a086c36902191ae62da94588d474e844ac412f802a04ba2eec3bf0e1516be1c4899c854b0f8415245758b3e265a2b9c2f10ae9159e4f793ea8983507447243478c760d1a176c31d18d50aae16e82aa856b16544f8412f803a21b200cc511003101c62768106800b01c42b9812f180e0014627883d0f3a305211fcd0b03de2f82038c005025e08fc8e8883d0ae61304050851911b2149c08389c9056a0e2c4bb807105da159c5ed44c18ae6001441e812f119215f4691879d1b41103e35181a685db07bc15e85dd1fb90ad605086a3110108fe002812f23a21ac435682b5071625dc11f85731bd6342491382ec847f04bc00282b5071647442b9840f23a21ab4358823f17c21a64a5e423fa3a208fc3f6869b1b7d103e6788d0b174613fc3c642b5800a474409782b50d5a1ac405081a5081e15cc6f58d09244e1c642b390fd1bc60d5c0ab8960881f15cc00282b50142069409a83cf24d204bc8e885db0ef2171435c8c47081e25dc9ec8905142629d215ac00523a204bc51e8a4d0d3615cc46482b5071608fc2d742b5825e0ad400291d1149a15cc46483cf24d215f426046b9825e1554678831d09fe5012260c0b52d1a1ae41f584c1192e282c6c744c18b8e24542608c8a8d7302d45ab89e3163516be2be8bbe8b5b1fb457d45278142146446c8107015603144c3819f10ce244422884410cee128a038c07114fd13c61e4949d278633c2116c733042608b21d1cdbd0aee3632176cbdf0e3207bc838423f83de27d20e1c6b70a4d00160028a690386001415a899305da171c3c5888b1331070e002823f025e176c0e182ed0d3e50c405086b1136217744c88519226644e437889f3020d0bb6002823f145d070e002878a82ff1a7c3fe4155878a07bc176400582aa00141d189eb1459055600282b51335001643b80050b8e07541ee817f293a1ae44a0888709da457c0e180d702aa041220bc4ed2d0105fe2d783c11c1613c42b98dd282ab040c0458866800b21dc2d6853b047e0ad40b9812f02aa2374b4b949d1122224c4168793060a05fc20b88a30d622be404f8b6d0e2e15c47d28edd00024c7c00248a382ae2cf20aac877056a228c497949d111a1fc44b7809f02aa27fc38c88c3033e25a459f49ff825e055435882b510ee228c497896f013e5274447882b0d3e16bc11f89ff0166464446181a5033e0d3c08f94591679055609782b50b5a21dc451892f12de527444987930d3e0f0411f814b02ae055419a86b113fe1c2c59f49ff8bb61c5c2b880b509f62646356914692df527444687f10d3e15cc57d83690e3207bc4b7492f856a5a5a46ecb39293a22444168a48898b0f740ea85c7098923262be8ce4914704bc15a8573166121de09782b5047e5a2c43b857313d636fa43bc57319e11ae61ee81d50d711c2e1ec96f48d73527434f88872576457c1a78a1a8b5b16b409785db0ace1df43589035129215cc6f245c38d3e37c22d6c1d5056a5afa255c69921b90e8e0978a8a87372944443435394a2200a176c3532c7108fe15a812f0eba049411f85c52d860e6c1768b0717fe30846158c2327e2221c448915f105a48c42ef8bf309da1572176c39b047e5b0c15a85c529ea0eac1de875d024a047c06980cd025e0e8c28989910d72035c47e878b0956264c1768d691906582491842ed8e3e4fc4443888d22be1fc40e1839f172607bc17644ab8ae6335a1d1c39b047e0ad41d18a8916aa29046c143a3847e0e6c541875d024a034c06688fd10d615c4464439b847e29a41cd823f025e0e8c2558513132216b42ee823f019a04bc2b989fe8b5b33540df831c89570e8c11f878b047e12ac15a80cd0ae2228c05a44ab925e320a1d1c75d024a034c0668a92873708fc15a94f507561d7409280d3019a) (q (ReplayFast.packedGroup 6 0xb7c1a24a9d8efa1ac416f903495370dbc00489ff06d238ac4f345598efa156a1b7c173153a0dbc0b18375158e288a1b7c375141e0dbc4e4817315362a740c8884f0ab12b1e2b08a3c958329a4a5694c68c6318ac318870095731d043be81d71fb52ade1b08a649263230c1098a649087092405a955721f521060cc89308c470f0ca2844db8d32261a196ca2d085229da044c471005a08e4044862324a60cb43cb879524121b3c0fb884109b64b5a267c497099d204e23c8812901b11ec40688430b0926861f9873b13412ace659895d12c1245e06b8916800b0014aa442af800a0aba557c0051f5922ce00288b28d8700143614aad800a5502004c005001111ae002846a883f001420f4083800a020a409c00510252aae0029396954b0014a9c4aa3800a580216fc00505bd2a860029534953f0014b0b4a9d800a562254dc0052a952a56002954e952700146a14a37800a28da533c00514cd2a460028bfa951700145914a7d800a29f2544c0051979140e0028502950700146f94a81800a372253fc0051b65161600285848a1300142844507800a141a53bc0051bc129d60028c7a94df00146654a6b800a34ba534c0051a4d29960028d1a94c700146a54a61800a3672528c0051b7529360028b749493001456f4a41800a34fa51ec0051ae528ee0028cb0947300146f44a31800a3142517c0051ba928b60028da2944f00145bd4a25800a3702511c0051af128860028dec943700146f741d9800a076250cc00516cd284e0028b429423001459a4a0f800a2d42505c005170127fe0028ab293eb00146c049f3800a358a4f8c0051afd25ce002897293df001460549eb800a33d24f3c0051521278e0028d0693bf001468649c9800a336a4d9c0051a2926c60028ae49357001455149a5800a2baa4cfc00515d926760028c169337001462c4999800a2c4a4c9c005188926460028c3e930f0014613496f800a315a4b4c0051895255e0028be2928f00145d34945800a2e624a0c005171924fe0028afe926700145d9492f800a2ee2495c00517d524860028bdc922b00145e74911800a2fa2280c0050a0124160028ddc920700146ed48f7800a373a475c0051a7123960028bd691bb001464f48d3800a32da468c005197523260028ca89187001464348bb800a371a456c0051bcd228e0028d489123001456b488b800a2dba3dfc00519fd1a960028b828bcf00146ca452b8a56001468985bb0baa179c3bd80051a2616ec2ea84bf0bc914ae2958d0e8bdf03ec0cf42d7940e46ea10fc00b002e247a0ffc5ef20a1079e065963703ce0f543df41e7819658dc1f9821f03fe079c01382d7135507fe35281fe91031dec9dd87788303060476f487983a228723dfc26f2c864682339c673000a36042ea85bb19c103860f380e1058919ce3398d7c8ec3001494a8d808ebf1c9499f46738ac235da013c75f0ec2009a1dcc62d296d0b4e4ed868681c707ec1e891990f7e038a101c3a71f6107a61e883892c56080c1dc867305a607a243bc5bb29b121b60028c170e72314213ed3cb229e09f2385c64f0e152176ac191b3276e31d242bc07320d920c6050868688ef11dc05a482f96be4f2a416c0c7020d20a60028c0b18b24fc462547d98ba6545a3d8c7b116621c5c59c47b18e32283a3c6d1b311421e4c3d0478b8d3623aa3c4c005181631644528c4a8e130014358892a8dc30014613966d19b5198e002887886db00141578cdb06da2ee22efc0051aae0da467445c587aa1c9c06382928b032514a8040c1928e0f540db81b30182269a2b8c0052c5d156e00296768ab3001446842e390ea0b8a295c5611a1113c62788c0689ff00142b08de8883300145d9831f179d0d161f9821b07061df48738789068a1c2433c872285f7086cb0a42cdab2e1d9a155c3c30dc1092e91386990d2e30ea0a0c3570281021622f808483af0014acf41d58d321a5c60f41d39ada001617d84ff000a10642c081d703aa38ac0e982ab0f62289a0e9c559083213fc8a682fb000a16040eb81d5059a1e2c12584210ab629940e9878c849710642c081d503ae0014519841909fe45342c083fb03ae001429582cd03aa0bec3c5855929ea0eac1d380cd07be4fc42b88887111a02d48ad87d90a1a46cc4568a390d6613ec16081071442084403d836504950b362ac82cd1052198c27f85bd0832453406685c505f600142c081d714f22b7453185d90bbd198e00284190b02075c9f8871f110e22348ad87f12796198a414c2cd0ab2106417d80050b02075c53b8ad502c62b4cb348a9c859b156420c84ff229a1714002858103ae07541fd852b144a28c428f82cd01ae27a451c455989fe16f420c914d019a171417d80050b02075c1fd855915d229ac21085d915b62a042efc8d311f116062ef8581000a5a1a404c3a703951ff601f81068f631084547479d999e15945d444198b0210623c6ca3908422b9a3c5ca3108422b5220cc5df000a298420c968e8e9b474c37d4117822e04ca331c2fb09fe29ec3ae8163023e2f0c53745dfa3a213fa2edc65506910d161c1821b29fe0d143c4815725b1171e0348168836b4ab49cc81b48b834c840ce45b188ae4e1c03981c68b13416c22b857d80e603f22aec75d024a15722adc0ed13d1156655b81d514750bee29d800505f514ae51181d514b513fe00285c085b7) (ReplayFast.packedGroup 6 0x103443f8ab31ba10e8e6de83a30af600221d1c8bb07461486630852a874714841d184231b850e8e45d85bb2566145c1d145219aca1484a838b691b9636f42da8fb9107a34c2290cdc30ac236f2211c56f084613544d7852a8a3b14742b08dea8a3b108c26a93a107f614ac5e2856107ba092ca8444d598c2121671580088847158445643f187f61dec3a8839d8ac622b216bc3df18c504ce2928132858f27bc5338a3102762672144c0130da61dfc14488b32c490a26369877f01da0fdc0a881610842186c46281c705121d74066890085131b4c144424587e207763bc848482a31b4c0b081dd048a541c38d81511b321ebc3bf88b30d9a03a40728525146a008c79a89cb08fa4472122c6d303ba0b1c3bc8c472cc6104c6fa808304890b1e369816103ba1dfc38787fb05132a84356851d226a13dc27e8a7e848b075c343914283bb1b4c0b0801300be077435b84d50476115c9d686cd219e1a1c04f90b908e23bf20e4d6fd08fa11c485141abac4e11c424390b482c305840d5828900be0f6c00986d30ef6231c211824483570a240b081c9275a1b4c0ac819305120fd494b80d7058e058c9ee805f002606ac6c985cb2b0656bc47d88a1073a30bc3c98543248a031c96141ab85120fd494b80d700be173c28f816327ba4e846188c330ac629720b0c16105120fd494b80d70026354402f83e9236622743f287a30aa5058600981c905ae2aa40d581611aaa158c6a941ab8512004c6a8805f07d216e4211416182c2056c14480131aa2017c0d58d4f0c820cd42904641a2f23462290c5cf0512017c35b85d7113a1e444d480d711f10b5e00981c902a235542b08d5283930b5c14485d70392035c0e583f507ae017c122821d2bfe173c45095af0f260e741fe81ab06ba347a0d5c2890da6004c0d54245848a348216bc2890bae072406b81cb07ae1b4c0098d51043a06ac6a7423b82c64eb426a8d9902a208ec3d780e513ee165c2928023244a28d426281a500960e3c69691e105ae155a144c2891faa1484a66861b882a16549ef45218a42004ca3a45218bce0f7c1fd82891faa1484534863b0c0b2a6c3c64521a8421a641448fd501da0fdc00994750a424fdc91a8a6d138e28b42f38147029a524418f84ed1066532a290c01328ea0f64a1083c906b60ff4401915b10be179a144d4210a4229a41f0801328ea1814a66826d0d320a24a63811d1c564fdc6c594ca8c0b508400994750786148453483e127be453438785ab29964fdc34b835b28a114860b1841e8847017c00985cf0a42356c6a786970845154e9d08c1c8a43017c29082451a3d148602f88e3048a34aa273c4d50bae16ec433812b116a23e218ec3c31c0507769ee801300be199c33481dd176a2eb41ed824483bb199c04f86d3275a064c33481730d9a06f47fe8efd00021e643e081d8828b31549e18c488243012408340dfad66277202fc01300be4eb436980df028a29e46418caf07be048463b83f5252e329406b821d193606ae3bd88c682430f7c1ad93b711421e4c3d08120828b037c9d68c8300be037c0a293ad14f105169d6816318ee4eb41ad83df194a1e34090d3a117ed037e02f80df11d2002206fc0df0ac204840b193ad274221f40a2835b06ce31720a2c3df028a31d43c68bf0828b05144bc8c650f1a2fba0a2ccad0f1a2ff2090c05f275a29ec1ef93a117f204843c68ca682430d6c1b38c79124631a206fc0df02c64eb42b08c8481bf037c9d6805f14e221f42b18c8481bf017c9d68a7118be048463783550d7219ca02fc7fb00be4eb406f83331939037e9d685530abe237c645405f89aa4f749d6805f18ea004c6378c3703ba2fc202fd3ad0da61b3402f80df0666329a06fd3ad0da61b3402f801319020f949ee885d1132458c45b8cac80bf0f9402f81450dbe542a02fc4a90b9e1ad427983e50aa616cc0b981bd2bfe30dc10e889d01ae1e446cc84e700be0c7429081ab1c9607643d480de863b13549d681dd17f1051635a84f307ca154c9d68145063a32120a2c4a90b9e16cc0a2852118fe145c7574553a75a32949d6855327ba31dc1f2856b195e366447480d7043a326a2a9c553275a323a2a9d3dd275a175c3698517119e326c63b85eb07ca1deca8580d7043a3292222c6ad0efe2a8481844118a3630a2207c0f5081d0e4e38c8717180d0bf608f86b884f3004c49f41e98be6576a05ece1b16161a645b5403d92fe2da2009c0bd00260fc42ec81cb02b6566c3d38163079e108443e88b5066a477401e81b30372041c02585970dee0e4c2a9826482bf3e4c7fd81831df504665448a7512f20bb2071c717133502f6af984110ef100f601f803d260500de2b08a4880270f3c00980bd006e06e42ca917f01c5004e009815f26360bf407488670231057e00980bb018a07ac08c40e381c657ca09fc9570832250208cd1d100121044458401387e20f3c0d981b90b2a04fc0e580e5002604ac320403787e20f3c05e81b3037216548bf813f03961ff401b40bd858e15d41e782a107e2031419a80cb0176057c05e82d504f218142fe873d0ed9038e208877923a2002428c94ec817b0fc41e780bd027e072c08c80130776166c44b40bd87e20f3c2ca85a1022a225a048c0e303f607a430d80bd01221112201c2cf1e5e04b4a0e83d308050d1631982e2855f2a6c31982e3055e)))) (q (q (ReplayFast.packedGroup 6 0x1f219fc9ef293a27aa073d60f06fe086c018915707de102c9a492f907564e54a5780e70cae0b6c131833f041e26e497d42db8dd61de2164c3ef239505d68e8883d022a002203ec60127ae1bacaf3403180fa00c446f8381133e04562bd8a3880fb237c1c0803100fa0454274857b1bd501f646f838100fa04568e8800880fb0fbc01888df275a01f428b817522ae0e04374837f0fd20f3c9dd938f0b764a4419a82d5069a0454164423f8ade344208ac0410bca168408a82b1020a001c2bd823e859315bc62a41178da61ab459c8117162d01f646f837f00620e048ab82db05921b4c34386b1086a2ea4676807d23a215cc9dd86ad0aaa25d44398f2a886b0b249d684350b061c7405a902a886b2f841e785732cea471c62742db958a15dc57142c98cce4efa125d0cd0dae433a103c52b160207bc58a417581d60b6c48040e1820a1bb4123403180620384180877711be4eb41bf838122ae15cc9c791d1110216ec35680c5001205d429583a3078e1c642db8207007a385412542078d621d14103424b87461a7c9598a8c82eb237c1c091d100120dfc2b980e106021ddc0ba857b049505d60ba8719078e0384180877711be220408f91d106fe15cc356803108120d3c8ab83f321b61d943988887111a456c3f882eb05de0b241cf92df236610d49c780c5017616ec8e88573020a23f425689130d62175476095ce886b237c1c091d100121ddc1bf85730d5a22049d69157250a17549c186b1040f40bc0be8fd682eb038446f8175110e456c1c091d100124eb48ab82070af62cc2103c38123a200248ab916b0af633ea0bad15701c20c0401888df06fe15cc8e887770aaa1ab486d87310e964a143b285d50792302208bc0bd086900c646f838101c21444180851700621ddc2f085e30812455c9c788810176031407b8d2504ee12b408b85a88083081c9568041020d040e84792bc81c30c0493588df06fe455c070852b0ae647444bb871915562a8435686b120e1038646f837f0702455c08180e10ae647444bb800905be1ac411381750af6278a0bac00902ea0cbe2bd892082eb07bc7b58fe702f205d4772828701ea1fc44e9963c844f15ec4b440e191be04d406b87dd065e089c1c0915707e6474400486b11162148c0708557258e05f433b8aa68207237c1c085750c5e474400488b101ae237c47d833702ca057416183350dde040a47dd15705be1ac47e0462f91be0dfc8ab88fb0ae647444bb82df0c5d240646f838122ae531407587dc8c5f240433184c90f66458c31789ef2c9e2642317c62f13d607bc48a49018d623eda317c69f293e221c8af84c90cc63ecc3178fb691f70e048e8800906fe15cc204915711f609e4508899914321c642b7949f144e22340b2815d0fe20cd4a55828691f7474426487b322c6238e16f88292dce52742da8a5091bf0fcc8e448c795f21fb458648bb9176231c5c88bd2918f1a6434b8b8a91770e8c5c7869f17d91f761f987dc873327d41b88a83120a231c35288bb073251b440148c780b62a0a45dc1d100b61a92435c65313a1203632393328ff7363c34d8c388c8319044e786d70db244f23dec35b06ce29ba3d2c9c913ea28f44bc8a648c0b0f7c1f488c2896b531c38c9420888b1ccc534411994fa046451d42ad8a662032144c77d0e11016e009805b03b31b4c0e3c77f01ff2abcb1240c98a1a0ab205fc77f2c49016e25a80bf0786016c144861b132657fc44c9163116e26442ba899d0192299c1ad8e028193030c07689c7019207aa05fc05b0026186c4c3405b802603b425a8421138e0a2402d8a23017e27fc07f899714c903fe25a8013063e04ec4f98e2b139102fe7a0814d028e299418f80bf13e5016e21084b50d320f24009805b01fe28bc70b87690b6a23da07fc3df0c09016e0e389c7096a004c369877f01da0a740de817314da05340a381d90f7a1e9402d83a509da0cd407f405b80b63df205fc0bf10d5071e13d80130da60fdc07681c7088a0a243fd875d1c5603243a244b580261b4c3c188bb096a2a2245dc42109fe286a459c99b186e2a02448c0a10a2e041a392c6810e4a1a1a42fc85f17b121fe35a86b71729217e9c58b00906720cc241848108d23c7242ec8c311922a245458a750786174444a4833925a121c23891208ffb05848c2431d934a27fc18e88908b3b165c2ce47e7a86627f23e0c37513591ea605b8729150915062a090f28f4f174cb3d40838d0e0dbc04190f88edb16d470e46df88463692320d145227e1b6c89b4599916a4d822a9d47928ea50847ea89bb0bcd11de81a9139228211dc88f45438b324d9a25ec9a725650cf619e93d886c719042a18363097a074425f89431af5150e1b181d1097a150c2068961026e0f2c43f88a90aa628845f28cb92742375c4658c530fce27922a9c36303a212f42a183cb10fe154c2dd86418af622b22a9c3a3102e4f7c0599493150623444568aa112de16dc13695ca8a8727c400d8d7a86c707441b1857b1ae90d8e0b981bd0ef212fc8ab83630fd205aa1b1c363097a1de48ab8961026e12fc9dd83030fd2257c6f887411bc61c5c7ec43638ef2455c4b08137097e150c49d8a072ba20e8c1b18fcb274256f435684411f9a12cc7e34543897e16ec9dd938f0e6a004416d44bd8746150c3bc85611bd64e8425e8c4c8a8707442b18d750796) (ReplayFast.packedGroup 6 0x6641299587123205acaea860d10c6181c9d6849b00b602fc37d8a5728b909d6910833708be20cc129860c82930fcc17d40e181c201f43be40e181c20d140a440e18a32115413a821b0dca0aec1a285190fbe0b0407082cc85831464289809308760b7c358911f225a118c20f414984ea089428c845507e6236c16082c5075610740118125029217bc0d942c181f20b7c358912d1e6e11c420f42758dca01f4160877d04e90b0604f8875070650b41308679041e012c0d3427580fa0fcc2898275057e0b0407c86ed062224bc4958941122a255c1ef857e84eb14641d5827506fa59d416f86b1064e2a64166432781f6066c0d9427584ea0eac1da9481192a107401142cda1f615ac4ab41bd8e320f1c16e81bd11860fc41b4843514ea0c9c199840b059a234a21ac16311a6158451d43278efa29d41c8873320b106f60098a8b037a0fc41938a7d0af628ea1f8ca8b07e2102e2da8a3a87e3230c1b483eb0e32511a193c83d1476599453a426ba7962392134c88b27962a2a068c569079a453400980d10e921b9406596f9020e06cc07e812504d20e2c6c287c30e4e01cc3bc85190dee10ec42142698e92032c08385690a0a3ed20a0c73307ca0d5c165915b0fe605043fc876f064e2a2c135939a813b027413443e18eee21c2073c0e70a5505d628b8174873f075cb29439d90fa0d8e458848486370f0c1e48986861b1ccc52042a98bce51d4af68a68835f094c7f8413d827a298c08a899f055206bc4958905061a0474352430d93ea0f642e8941d13361ccc27c9482855304f40aac115133e13fc50d89f50ae2298c19986a50ba626cc4fa83bf07b2514a09eca63022a267c18689b302aa286c1ab87570279055608a899f02aa226c53187332a0e54043524155822a267c531830d136602fc154899b06360e2c49587f105be055218dd5070d4a06a405f830d13660aa44cd83c50ba649fc136905f15110c361c389d52b562a24352890512ba291c50d42a9879a24142e7873305520e1c4ea91a72b562a241d886a50d7e54049f980dd113a227c54087910f7212a427589e509de04d427a942085530f944828a17150212a400982d901961d243528a89020e037435f84ed278d091628c80a309f619f408286ff0e0203b4074936b13f508ae14e822b2a8504f600986a4817f2a0c09e839f114602fc4d28979115904f629580bf134a04f412289f103a2282c43e839d1441091609e852b017e26941b18244827b14ac09e82a9048b091450542a9817e26941cf929d114504f654189f1073e228c05f89a510a6200c8ad93b3120502fe54180bf069e04f42958387283a38ac79789f112de22b455080b3061a53da09ec8ad017e0d3c09e82a9063504f609e88d113e20e7c45183e1150616d4484413d873e228c165813c86372a0c38f85b5078e0e7c45182cb05ba02fc1a7838b23a22aac55089ec85fb2a843c3413d817e0d3c1cf88a305fa2884a7d839f114604d409e89c714150bf641c871b14162a0c1cf88a313e2283445642a995060e7c45180cb07aa06cc17e88ac8507458c8eb83c90ed655b414141f1879207c434e8282817f533c0e380bf144227c42e5839f11461ce4a41889922c62a0c372896f05520c7c2958e2b074502fe1cf88a3017e234438d8a0b148e14aca2b82a995064fc445640bf817e035c6cc8a0b01ba240a05fc3f1017e541c505829d073e228c8b6889d113e1f943dc82a909921b3418d909a817f0fc414e80be87e30a74557439f873e533c1f8839f13e2102c50581d1134a100c29583690511102e4f88163084628821b1d1d106c50fc64ac83f10a560e7c54189f106d21d1a1f8c39f08060fc44d2439f92b210d44d2840b073e27c221ac40b12b227c41be83830a56244431d890304fa2342205c9590efe102c4d2840f86fa156a205c95913e2282c0e883f1950625644f8836f073e282c1ee919d11590e7e0b183f114410d36532813b14450cc63d289fe85df287c22c42c984be1a1a143c08b108108fe1c593ae840f02549bd4139a1b6438436b90c8826717dcb92411796022f7c2c08bec81cf1c649dc403181ce0fbc03e93ad00621cac8e891c90aca15cc1a78207022e04cca8091ad118d04ce38c83c71132226c8b1878f1b22345ca038b8a822f081c2b2857300fa0f3c8ab967523a24eb40998139022e2c0a099c3ef079e00c48e4833125be01f49c780c501760ce42dd93bb107a474427491570baa1cec09984ad0d8e594209cc03107de472419c883d23a2002403e84e9027215bc6e241398e56540444f87b907d6174c9a782c301ae071410e81391bb1081e03e93bb023e0fbc8e4834f23a215942b9915709d2039c9d680310e560e8c1038bed18b62e141e281ef2a0222643f793b905dd081e1e387190b6e1d9c443888d22b61fc41779501040d039e8ab82870a5601f418a80e723a220f42b285730b761e743568555001219a411f90cd11aa1a1a073d15723a220f42b2857300120b248ab828700fa14ac9d680310e56540407342c99132458c2bd84f0850f13a403e417591220284207810481cf46b4597407d9072039c164817500621cac8ab83ef23a2477441e91c90ae6002419c8013079e01f450886631332286444583c70e3216dca4e869f0b9e27b4443839f238501f6a8088990fde458c19f964f122a264438c8287030e)) (q (ReplayFast.packedGroup 6 0x2b605680751aa202b406c807500364e8460e8c7f1a9e0a346ad40d980ea02b46a7801b012235646a884a9275a2d1c1f585d30352146c2dd8d530b664acc06c8d54815b024408680ad22ae33ac0918dac815b024400d84bf01590436048801b097e16ec3bb91dd29260fb415d401b812201d4a3a94cb017e004c05a9479021a3f541f782d900fa5084a66801b079234d2086c07528ea532c086815b81a2159a086c07528ea508400980b5299a09b408694c702471c643588ffe821b5084a6683c90d3e16dc03a9475002651e405a915700360c840c940918122532c03a9475002651e405a81230122532c03a9475002602d408694210d2e1b4c17886ad1ff5048e7ea87b70bcd043604894c700ea51d400980b529961b4c091810d110e22343f89421096a0f1c0ad807d158207b448d86ad02c1056e03a947522b6004ca3c916f1fa9048e34b9420821b0244a549420812302440918013016a0434369816127421ab2048c1890246004c05a810d0b76461c004809116ae056c8b181ae81234e840c48123012216ec8c38009271e02cc00980b52776043436986ad0326223c8b187e1035e2d6c5848717079240bca51830320be2c6a0d7d29d094e006a0c9d49d0ec61c5c61841898246004c05a810d0da64e843568da102c215ec26a41618d6219c4817415b81221d8c38b8d86824701d46a78d5b021a354403a93a1183a5274447882b110e1b4c0918b47035216dc2e884f3131a354a091c07502b504369d087fb0d2e1a6461640918b6a16dc6c3407580ea1b4c1fd877b02c2400a03ac10d00ea17542e4812280eb02440b082750312058408681230122146c1ef819300ea2afc2618d9a80eb0f0c0b080751c322af20c9c10d252a2d8a0c4c18917821734522418982c20aec04881891b4e173456241898ba6048c048810d0a3605841e181b10f76467c16b88030d661cc48af88272a2e324406b8637035e0412048c10d0246146c0b08091031209d4108968101ae53749eb87b30e62458c6d394f71b3506263f4810c8123043428d87e9031204341ef816104ea0aec9ee8b6316ba2bdc2bf852d07062c240488b2a8313043428d81610312064c15d93dd16c62d7470c8b5a83274acc2cb85b90f5e2d5a0c4c10d0a361fa4086851b04ea06246c4898f17810626086816104ea146c39893d701ae5a04108412382c2043409185110746365c25486df0baa064c5b086890012367c2d981891006270429041938dbe04340b083fb275a058c0c986cd003608ec561835b200a21f41c8423b821a0fec11d4123821a0fec951410d8bce04343fe947907ba02d4a1080bf024626ec7ea86e5299a5734b7b8699100a16ac8b19187096a490a086c24f00360434127801b06ba0feca1083c30551093e1fd9421056e0b04a3c83dd059a3f54157824e859b0adc16083fb053a154a160c1230c760d1c1608fd4856f0adca668123016a18ec7a0917f0bce3f5406b85bf0a3d0ade09182b70e1e02d215bc123056e1b947ea42b7856e0b061ed83fb2842177c12742b7a83a048e0919421016a0f7c1fd8a9b049f4674530412382c20fec091887d1539058605a810d0036058c1fd81230bae16ec2f28cc30ea1048ea108a2d1c322982086c0b5056e058416082cd2742093c08681230b6a30c2127d3ad14e60ccc12742cda75a325c08693a118710b0615b8161016a4eb49d082c1192e043461c42c1877e1ccc1ae83df0e3234ec9d88587030e511215bc0b5056e4fdc2bd8a60856f0ccc20f4161816a058415b84d5150e33b4295851b19ca3864673859d0f5d0ade05a81610b760adc43e86df0a36489215bc57b19c90ac64db87550e96450a13ac37307be09d46d382b1233a366a158c2751b4e0f0c51683df06e602d49d68c9107fa200c8ad93cb1b2509d613a94210786214213ad3a1232e2142127cc8f0ac23242108cbc7177e38645e041b187f60dd41919189109e29cc17c8aba82b705846ac411b86be3302077c0ef06e20dac4e440ef925e0d9c4a340758b961cc41ba82d68037006c68c80751a42006c68c8d2b14d24eb463883c3105e348a00dc013016a29a407787770a36006c15d40efa3a2347c5348d2902c22cec69585b70d2e4e8460883c90bf6262203ac0b500ea29a4056c7e9057501d6534851b1a5229a46908e0f27423042013c07504ea0b04013814b0599009e1609221023612940ad80ad004e10dc13a833700ea47dc07780ad075a166c19b80752bed02b605687e904e902b613a92210582046c251854d02b60cdc03a91f7082a47d40b38107020a3d7415b82b1077606c41e795cf015a1bec05f877f0c81046e160922102364b1c419411ba58e0cdc03a815b25d2093c13a8211026a0d3c17b92b723e6059c08d801d0e560bec9dd8391262e0bca17dc0b528f24fdc53485d3287e48ca17bc33700ea056c8fb842104e9056e160827524420cdc03a82112be2198432f88330236056c166c335020d046e09a834f02ce02d408d85510b7e1754a3c93f714d248cc3da87f7088a0caa160c275066e01d40cc8253058238142ca85d923e6225c1ca42c1866e01d413a89190332046c210816684eb4cd413a42bb8e82504c8004275a4420aec2518275066e084409a834f059a0b0451642cd866e1d0413a92210576128ca099295016a4002160c2f714d10aee910833700ea) (q (ReplayFast.packedGroup 6 0x2a6c16f85ab288d0a861508c3d0ac230ea150c9910fd2145c1dc8c3a82a32f440a8429f8a9e14fc2a042838c6246d2129c25304aa04ea11fc6bf117d08b60f18b77045a2cc42068b0f16f216b41168b31053e2cfc16583e503c62ddc5bc840d161e1a641418b4d078a1ec4a5c83570e661fc43fb832905d605dc08f823f14650a7e0f18b7716f21034587869905062d34116803116421adc14f8afb06fe1ec435890df082610ac86c429f96f21034587822d1662078c3f68b76850708b45988369081a2c3c0f1846316ed08b60f18b77149a11945bc8467169a0f2c8ac838505423f8c1d783d7167e2c843999179113222743f2822d0d6e1a641e4826d05061e8c15386c90b160a7a233c1e316ee29349d08e2b08ce2c3a232ca4d08ca2d340f18b77081a2c3c8e8938f16ca02cc5bc949d111e20ac1798b6c88cf2d9461b8b6c88cb078c5bb840d161e2bec1b9846385ee2db2206d3a11499078e52681e3045b4e8458741e388c611940f18b4d060222a42068b2115f608b459f41e383c6118a232c463149a1ddc5a681e383c638ac5b24463949a2cc42318777169a11944d78b7288cb17c45264463a7f229320f1ca4d16f20f7c28d857f0fd22dca088c11103c5106620c895688c35214511445f863602fc34c89871462299c51f899888172a54205892e889b4f2c4c9444994764f2c47b444794ea4f2c475440b952a2ada1d4c62b1fbd0c8e41d840a85a30b4480c8337201d0b461b083f120150b06160834d066e444a160d10b0552448a152c5d50b3a169425e42878fce0c8213cd0a7066e42d2126c3612145084e081819b833616ec0db83a91ed203ec05d859d050d040e081838103cb0df42ac41038142040c1dc839914ed040e0f2838701a23e3404580a104f2066452c810304171ac416f87c88207040c16f82c1215a1ac416f82a9066e082c34792032259082e7b2912283cb1d2405081e5071e084c04580930332066c1778399077229dc1688a590aae1b141618657075e0e9c98b8a070415084e07a8f2e83cb028413c834f00f6547c1098a65130e230c4988323049a1f5c3f182a503ca035c35984458efa0092109c27901420d3c03d83df088e084c222444795121db451d421384260f7cac287830da604f41e183fd100e1f6c191824c888b298c3b68a4084f3066413c838f0116461c79783350b2e5aaa13cc387128e24cc0cd889704f224ac2d58fb8886f117c337443588be140a217c45f0b0910a622f85088843117c283441f88be10ba20ec45f0899000622f8000882b117c223441188be1122205c45f0a01006e23e801a880719ac00d43f788fe006a1f8c47b00350eee27b801a877315dc00d43b588f2006a1d6c48300350e6e2b6801a873315ac00d43778abe006a1b5c47100350d86237801a86bf11b400d434d88d2006a1a3c46700350d16232801a866f118c00d432b88c2006a193c48700350c96240801a864719b400d43218a224da217dc411130d0bde1ef878c843f0f5410f42f38b6e23fa06fd34b01bd0bc61e98a5485b300bc40942d782e62132167c12509cd0b367a088c4837712640dd405d80ba2032163c65507710b0631584ce80bf017c02d42bb8b6e12c205bc0b70f52290a15bc5bb1ed200fc8c141c9a0b65bcc0e641ab8036072491181aa855311d400d41478f7a051a0b2c16501d608943ee428d933e0e644954005800a53d40e8800884eb15e400d424f8b9e222a0a0c3e50e66456cab9814080eb01d42c3858f0ece0504443424b894204ec28594f284931ad44724247862a1d04009817302d6262a05ec009019a4e3a01ec0bd007908ee860824b21821b6436d90d682d304349be86fe80d301a4ac5930d02d10846333801a803b1c940e64017803a005c07941cd92ca129400d41bd89fa006a0ddc25f0d1d06c60de8a88835f133c2208193819a041a0c4d1fb0e9905b628d80a111b22244075816d1f2a5484024969d0df505b6375906d027505860b0837706e60d8454b41618f825aba0a6c01b08e6482c123414793560d444f3413b894620cc00d41238c6210fa076c07720d901be009806f023a04ea037c57507ee03b49d6805b017e271c210813b0246051c0e685a10b2a38ac1e994d90e6a0eeca77885b00ee01bc08286ed0a32036209dc5750b3e271c09a8421275a06249d6842102da03b49d6842102e6186c163805b017e27a43de813d07be0fdc0e685bf138e04d409d414787ee03b40e685bf138e04d421093ad00b602fc1a781610c1204f40a3814d13d2186c004816d07be0b1c09dc13b1526158c520413b827628944ef949d0596221c8ad87f30ee60c943598780827704ec18f89ea8313279c4ff89ab13ae26c20b6c34d1391053621093ad06c6051e0b089c701da051c0a683352745058621080ed138e4eb402d80bf0efa15d41ca81d70e8229b446c8f3900364e1c238912e82470b3c0b6410d893e196c00d40d98492006a05ac429003502b61e981ba800b283c3528005149a16d430a834f155a100c54d407da2ae1594056807d151502b64cc826d0cc61a948e88e1f143102462c1801a80eb0f942f4401b8036474403a801b28ea356c7158cd10e3202445a380b50a2235446a986b127e20e6c812409180ea006c4749474803701d405680b50026006c0488d591a9e35449d093ad0a36307463f828d0ec1) (ReplayFast.packedGroup 6 0x9c77081cd264e3e2c015810b010a1e543d693190285068e3a7904b0eaa41243328027080a12820ccc2350465018e22e904a804f009c129806303320c2c24b90430eaa1d3c82493292095018e01381e12075009e0cc830b092e410c23280631f560664185848d207e125c82180b12082068c0138009206e12bc03282190eaa41243a7904b06764a3a031c1990616123481f8497208618fc02180070162410472880630f961d544109049108a10bc3ad874f2076412c997927b265241142578f8b0db611ac294852f07410c2e0cc830b0926410c3aa90490e9e412c3ad903b000e40f414d8fab02ef05dc156d3e91f1505de0bb82ac861740f400380b12082066481f849b07ae0c2c82384df082a2074408837d07ca41243a5842d20964134466904487cb0df481f81990162126c1eb800720820c2c82384df082a207c41d862907ca1b4c36b921d208a17f435484af08690f960589041084206621bec0a303310c2e0cc80b109360df4185867b20761d4c3ac846320950df681f81990162126c1eb903d000e41049b8904506fa41243ac874b085a40ec825880f267a48fc81b806508390df6058819906fa126a1ebc6490c8a19348259047206e095c99e903b0eb241241bed2cf20990bf62998177085d02c60cc8499208611940cc85170161094e7c581871fb902c60cc81a30922023c286851901f203ec00480bf1fba016c0be81871f563e2c08985c723e61abc19d930501620bf20ccc199207e0d84821834d20820f2c0cc903f069a41041b09043209a094c0dd903a84a7066481f836120860cdc81e862b23763eba0f0c1911fb90186021806083331164329865d20861d3c8254061887a17cc22c40078a760e642b781992086094c3a787550eb6412c824903b00c2001c0d1c0a50425001e99b9037110a0024257850b2082001c4aa903f00ca0862030c19920861d3c825856f073215840308a48833315bc1cc856103320df40508a4883330e6429d83d707ca06647d5853f207e124c0d18ee083330784770819920761d644ca904887af14ec1eb83990ade0024257856108223eac29f903f0926122c2064411873215bc004850b0b7214ec20890490eb240ec19d922502d5104629d92d886fb15bc2b0837d1491103681e8ee1005e107c40c879f00aa02021f2c53b07af412c91b853d1f56380481f437d84a63b8429d8035207e194c1be92371bfe3eaa1bec2531dc214ec0d142538ade0e642b0853b20861d3c3aa875b2096412481d933704ca50e40308a4a84674764a1c406184a63eac29f903f0cba410c29d87550eb64124442903b240e4cdc823831507060df481b863d042608cc0309439208a085c30986d50d9e21a421b4253a0860f5c129865d207e00d477080a5042611921ebc88306c240fa129c53b20861d543ad9049243240ea11ec18f1fb9068e01a903f0346106c81e41a383c23eac02a8173003600bc96c904903464b720f0c03508ba40fa01ac03506d5068e40c807b8f3e020201ac3e5006a08d403d853b0a7e3eac8fc9037047a4cc481d407b806a08d41f2805902e601ec8fc9037047a193481d841d034620947c5879f0056020203dc07b034a067c0d1c3e503c240f4026932920921d54821862b092a06ba01ac1e1207a05cc01a8fab0a7e10340d19049049612543aa904284970164221807b208204ec2f5842b103600020d1c1e1207a068c01a83e500f64ca40d241a3ac7e00d61f281e1207a0164221807b02e600d424a9043081a18fc0d1824b1f1600ac04287950d9e48fc1eb92d30839068e01a81e1207a12547aa9042806b05cc0d181972076000401a87592091068e1f2805902e63e2c01580850f2a1e6c367884503460f5c01a90490a6a4b4c21741a380b205cc7c5802b010a1e5491f904107ca110c03d8fab034614fca6a8411206e1384129952d1ebd00d61f2807b13c2078481e8035088604ec3ca923f0d9e410402c83d70e8614ec206842b0bd50f5e18a834107ad11963ad903a881b0f940f0903d00f6103481d8465092a1d6c8214465888604ec315875908c7476c824442b883a1044322864d09c2411c81b8f5f0dd64d0a206d04d07ca078481e840520920b7c1c3877c880b18d48ed43e580b205cc82592eb104a1d4c3a5879f20764124181c0810d6200ac1818f8a87b3110c03d8427094219449848681209214c496e8815108a0f920f0c44300f6109c250802f00b205cc1ec880f102a206491f88450f3e4bac042904b046a19440f08681243a412429883e5885e1d6429d853f2076549c19d8faa83c3110c03d8427094248fc975904b0ca208d424e80590dda1bcc82390450c8a1874345841d0a7614fc7d591f9206e078411e861920761c0c90b43d9888601ec21384a125ba412424e83d9046a0f2c1edc6290d0217fc39043d9a5ba4124221807b084e1284017805902e602143ca923f25d6265482543d7a5ae40da10cc219208e137c23543cb8dee41321abc78320990bae82d88e7020906e61508a81037229ac175835714a21584512941d10fa00240e88a1886af29ac1ae83d9233a2942175c9eb0e320d74175432992f22942175c3d527be032c2d586bc83732a0415081b907ba0f6c50c82a780de23720dcc2a7143206e4a978a5083730f5406581d1037200242d5941d121227aa153c3d501960fec38784050372))))) (q (q (q (ReplayFast.packedGroup 6 0xbf62dd873485c30b84195835f1e310b8679083b52219015e02b91231e4e0d1c88942ad8c2a36e214dc3a30a3a170c629428b99921584663427984a60d442aa425392c2306c6998699182509361268f1307e23caa126c01b064e445a125c1f5222d00ee82082e100763c3a02bc05722160d7c78b4057876a015a0eac35d28a505fe33981d518521a640bf83a2847b26840794233a696169c08342198b2a165c10c4229947a02d44f94219a4e6154210bc6ad154243720fac3f1066e449a03ac7330e320f1c03a41e18af608b20e0c6a5026e298a0dcd1d10363032c4be41a3a16242fc1a38f0283333ca41a3912482ef02fc05e8009017e2ad428885b90ef6108ca498ae6828f0dac19b8ef2823709e408bc3f10499042e0f78006816f06e44f940a78efa1362042c14714ca0d544e4407b926a222a033d1e10dda0b0a032c0b700ca2eac1aa8b9c80cb1ca408d4063822e14aa02ccf3b07e23cf202bcf1f06563c9a01ac1b105d900a628d8686804f009c1d682a91de5009e77b801b2149007e00381df003e009c11a825f04aa00d402b805906d6006c85e802920f2428c314864b099a4dcc85f8f4721721bdc8be85fd00c642dc39b861f03ea1a2c14587c50e5e1e1202cc03507723ba477a8f0110ca1d2c7798f031dfe18ac26693730dee45f47658efd0bfa016477d806389961aa202cc64d00ca077c30f81f50d161f1436786190e5e085a02bc035000e077c32887cd00ae3ba477a8efb00ca193419b861f1de613349b98ecb1dfa07d434587c50d9e186410b8703062a1cfa02bc65106d6006c85192af0dee42fa01ac0351dee0dac8594035869a0eb477a402b9e060eb4865402781221a1c01382130012144c0158f6129c6189c504850f0acd00ae01382130d0e02440048513005642f41a690c88057009c10986870122002428983990e9600ac1a683372196431c85283a9257a010c97b80a7209e019c1148557126e29ea015c2130012144c85d90b3217e4af431482a92e32195485190b920f2010c053904f00ce08a42ab8f73054629ea013c027075a0dac859868f217d009e77a834d004d00a685d874b2179007e329801f25ce116401483ad0036429434790b080533bcc15480279dee1a3c781401f8ca6001c11a825f04aa007c77480271de60aa401d86251dee478476680290cfe17d431386291df63bfc01592631df900ae0ef864700ba1a2c3e887d503823d9a014c25f0dee3c0a013d2e30da6009c77b802905723bec90d8ecd00563bf41d48f028057138c323805d05461b02014c0270ca60c4c0804027a5c613348f093730de63b2c7668efd1df607d43e7805c803f095411a83ad0036009c00f907720f61bdc971401f846a0954013801b075a194c048800703be00a485291e10dee3dc433f85f50c4e00ac7a29263003d00ae32986f722fa42b43a590af0cfe189c85485f723c209541dc8091073200ac004856715ba131c2a4895080573dc411a83890706222485582c30c8e0174151868b0faa07046334029800e00b432981df25c618ac1d486d30dee1bc486290c30c8e1a2c30f8029009210f4257921b1eea01743e8886f2412218435081f70e061c4416e8723218d00a60038f49003e0c4c7ba402780360eb404880072162432c84392e3099a47849b986f31e9e3df400fc0290f2e1e5490486cf03ea017486b4007804e3b840038327075a0dac00d9043208240fc81e865307964aba003c01f004e3b8411e8006803f009c770805500ae01647d59037207e007c81d922120861d3c031401f804e3b8402b903700b240fc33080551f561d643a99049243e412a003c0271dc200ac821810b20961d4c3a5903b2092001c81e848b207e4bac412879f0605001e01a84af003e00ac821810b20961d2c82486290ea640ec0138ee1084e00bc003904101021e6441d84290da61ac400e838506ad001e085904b0e9641248268753207600ac8218007004e3b8424786f7207e53241ed9037046a4e1201ac0090056410c0138ee1006a40fc245903d00f63eac017810b20961d2c82487532076001c040879b108a0bf4156401f8056410c085802702ee40fc329848b091e40f400f800900f612f4995810480f7009c770802f0216412c3a9903b000e065c7c5853300f5007e0138ee10056410c245903d005e123c329810b20961d4c81d84af033208d412a8085206e1e5c3ca864b10221b3c20f801f042e14cc7d583151f16065c08988bd2b7506662dc904d0d96150c26941778216412c3a59049209a00ac8218007004e3b8401a92eb00122094285879f208205dc11a92cf208e137c45e8ad482ef009c0008ee0821700ac821810b0cfa05da085c0271dc2042c81f8035033200ac8218007034618ac24a824b23b629248248717133d068e0138ee1021640fc0cc802b208640f46d483d9209219ec8ed4199846a05de82680271dc2042c81f8035001212bc0159043000e05dc3158495260e410436986eb0856411c40f84df064505de81f80271dc240f424e86f707b1042e0159043000e009c770848b207a042c82492dd0a622054422842e821700ac4ca904280f710bc03d88468057009c332875b0e9e40ec82581a303321d54824874f20961d6c81d81a305363eac003802b091205dc81e402b8eaa41243a7904b0eb640ec0d1829b1f5619743838665000e) (ReplayFast.packedGroup 6 0x16542d58009130603bc4ba9649001e045408c894712661ae4490400f80b602fc1fa81631016003c01f804d137e041c37985190b62036208cc98300de1c3c47a8013022a25d40778981071a0cc408c822b288e29bc38f8a408337063c778419986d60d8419b8ed91ff241bc7f940a98d0e007c33f405d88b217cc07d91ef26fd014e37d823b017d00ee0fa824b06c24422013d11d22560d1c79a401f804e18ac33d80a9003e095c96380da803f19e48da862d004e02a4820801f0c5618a433d85f30c2208d40cd845906264bf401d8053033206f402e8f7f1f0619d47ab41bd80363baa02ec05d00363c920ccd08b222201747c040538fa248240fb81990fa248240fb87d30696014c00d8f0880a70b947938f8500a640920cdc0270c5619ec852833721650666b8090ec828b066488a40a98152051407d867903364e3c3bc419b8152051404f867b0cf21e0c28881ae81632a6c85040a9828a03ec07c819b0c5a18ac3088235216202c47a78f7d09720a04054419b8cf2189c00f8145033619ec288809f035f0244004419b813e533c3c18a9b21fd051633d819b258e19ec314862b028a007c0d7801f0c5619ec0de8f05066e3c1a0dec67b0c5218ac3ac814482a3054479b41af80360dac3ac90ea8337007c33c867b0be6276a0b7d0bf066e42c20a8d11f068e44b20a2c1451e2e0cdc78f414586d6006c885412ba1220cdc84940db81b63c3c1b59104803f18b433d801e81b73bdc1a390b2811b178c42440278c4e19e433d85f309da009c06d83a3011a12cc1958a53216d023601386790cf618ac0a2808d02ee027c1d68150811b19ec315814509da023412f8105020e04ac0a8835f030605e47cd80111fa505461a68f0c811b19ec3158145011a095c0958ef306be0634875408d804e19e406d83a30c5a18ac046862b0c4e42a425b8f44811b42447f98261011a06140bd8fbd1f22044c19a41458cf617cc2768a5282573b6c1af900a804f13b431586272e1204ac33d81bd0c4e19e40a28027016e1e0c2554027828a19ec276862b0c4e05440b78009013e009a0b7c3bb037a35741ba90a921320ed412f8efa82a304ac33d81bd0d324e8415041458cf60eec0de814514fe13b43f441458cf60eec0de8a7f025613b431386290cf217d42f985f70e7a051486d81390d3249c4872915927420e4a0a2c731003104ae06d867b077606f46db40db89da18ac3139708803316ec9ef80190256015c40b8013016605440a284d522ae1d0436986ad035e0f2449e894d21b6243412380da82a3310c61e8b1118aa09fc17941458032015c009812b0da616ec9ef86ad03361b34465815102de05142b28741035e24f486b419b8b764f7c00c86d302561ab402b8897023e004c82f8031069e1d040d783c9127a066c86d8733051506be6e2878b1a8d066e3a0893d129a252486d9445121a036e06d8d3682df08d44bb810a82a334446798b3318d20f243d3414595fa2f345d28be7172e0f143d3405780ae35ac02b8145169e174c1f58019025635842dd93df184a1a6c5dd4145803204ac02b8d610b764f7c612869b0da601bc0a8805f0d6e0514062890702de4a649b081b729de044c08286cd2b76145c86b8efd21724d441a390aa82df015c00c805f07d204ac6b080d7043a35aa0a2c0190b764f7c02b8c2500be175c47c80d7047e35aa095c51123a20064075c6d32545015e00c86d307f62f1400c80eb07be135402b812b186e33f4b2b8dd8825700642dd80eb09aa4f7c6218c09077e0da470140eb80ae00642dd93df01d6310caff889922c622dc62a40eb87be30dc1ba87a1100a458ca4e8dd880af36c400c85bb27be30f417b860306ea1354679401980ae04ac00c93fb0ce6252c2dd93df184a56dc6b84019803204ac02b857b1ae213a46574057803205cc2dd93df07f60dd4075816f0d62066c4a4814500ae32bc037822d0ba6074444a8a1d200e273469e414581d6066c35885bb27be05bc00c837502560f7c28d8173035e0514443915b125106be4a483fb035e2f54066909d100a041c1cb825922c6274c3b2419b83360062075c01901d6066e2bd8de481d716ec17e8e2b00320dd409583df0a364f7c0e481af033603ac082808f012107262bd8c48835f253447882ac833715ec657410d8dfe215c086412b9bc6015e2bd8019817a00646f88de30b6a135429591cd110e456c358871f0b764f7c6eb8713276632e44b0806f107a2df46bd877b178a0a6ca01401989aa00640e480c50392033428d85bb27be06bc0cd94150256041402b83039346127202bcd110d62379438e80568393146c2dd93df284606d40e4419b8a360c2c2dd93df019a066c04f81b50255066e28d85bb27be0414181810c825716ec9ef809f03364d143398c5502563442185c0a10ebd06be28d85bb27be06bc95081c9019a548411984410df61c040b695808393146c2dd93df271e508c083867318aa3444109812b924a2f9a00cc51b09aa16ec9ef81c9024a04ac4a486b10032033405d8867146a041402b82c180e6127409d81af8c5606ba0e4c75d0a3613544a486b10616028411981c905810c2e7b480bb0eba146c2dd93df020a015c5e888712ace05b40794057820a08cc02b830380e6215c435845a8033041c448905b003208cc16040bd89aa02f45588ae907be2a3c4b588a515b9)) (q (ReplayFast.packedGroup 6 0x146427686d3025203840ac81830b6e054434f949d110e223c8ad882b089209a405a944b1192074c0e8885482a30bec4c98a911332074417c40e18a36003c09485130a3213b4369815b01c20bec4c9899d02a22a42070c0e1293a02d40c6415b91ba27cc5358a7f02a30d6c50040678a36144c007851909da019c094815102b605840bd817901c316dc34f80e082f725a41bb8a3082c3146c0bd415b801e146c09485130a3205840ad8159030602d447b8969037e078a0adc15b02f328941bb8a5082b70cb405a8969063e29020a8c51b001e04a418d85130a3213b40ad818502a216dc0bc80b50ed206368d78448830b05840ac8183016a08b447b81bf12d104a6369890513362a2409e8129037e1a920adc17b02b5060e46e899114fe06fc50c417b8efa058e260855a82b705442db814882a30c6c30289f314d6253c53f41498c0a038434f8993152212a435f93c701ae03746cc899881c30c6c3028769110e223c449915b10561e4c223944b097623240e989930b1a16443b8826d17aa0c643ff4067846a019c070413fa93a1a7c29b4067813e146c28985190efa04fc963806704ce09941c4920b0d620b7c8a0911f07ee3cda09fc51b0efa027c2898519027e488c0a4413f8a36146404f877d012a04fc0a4c0f70712291a09fc09f0a2614643e3920b26961be41328f5d01f9038628d86d3012a04f400785130a32115409f809f0efa075c3a0912f06d63ce204ac17b0062003c28d85130a321df40708157012a1bcc37692230292056c0a8822906e6103c85041518a32144c91190b0812b05ec007851b0a261464276809514be24ac08ac115128223944908163122a527c25485b50d3e200204ac0310a361df40bd800f0a26146411a809501f20bbc2d3810302a20b8c1b6417b8a3614642b3415b922a24ac0b187ab128102563be809482a343e4877834521e9053685f83452161003e007851b0a321d242b3400f8a32146c2b3851b01a21df400740df84de1c3415f4095829a4b1c188400f8dca003a010c3eb07be283a007c51b0042003c28d80d10c0a144c13d80b7004213b404a88e5127e2514019c4a90065025601085130a32025496395a9062218b4b8b40958a32053437981a32416133414b40218a3614642b380210dda1bbc28d85130a32027c04a85af04ca482c06580fd0d620b7c9be8150812b1464963809f00421bbc04a407f83a61afc461402180fe146c3be80210a32025404f8566812b144c28c80df012903de35882df02a1025628c81a280ff146c28c815a8043146c28c92c70042025403f946304ce47841618025006901fe04a8519258e01fca9481fb0de623ca03fc0f7012a008428c92c70a36144c03f815903ce0e0c01a817b0ca6088c37c844503fa0a3c9b58017123d05ee28c92c70626111203fc0f70a360e4437280350a36146404a8021258e0a7422291e10626239c37c82650bfe0ccc1fc801700fd03de04a8021079a0dfc43d83cd0a36034428c80cb27be06cc2c480fd11720ad204ac0210a26146428d80f901f602541e685ed0825025682d809f00120bbc04a8f65258e111401a81fb2332098c1d8827106f6073c42e40218a361bd401080fb052e080c12c91ab0ef9008628c92c70dee54a413281fd02f614649638021287a146c06883cd0a3203dc03988e703061bd443d801712f5060e1e68299052a09c4184801682f7146c3be4179816a28e434f896882c7248405a891482c3237405a8a3a82b3058c09880ee829f2a6c1444131829e004404f8383118104a64cd806f1512004c16689f5122e241208ed3cb0f7d031608380c5020a067c16088668207027c08141158e2e2482086d521021903be4588037806e25b205dc0bb130a0cd2034c34f148e2a6a032d5210399017e38b822c802304544748011022a175c2dd82cf1ed206dc06280bb03d62022008c01100be0f4c077405f8022002443b8129026221f445a8599003201a40828517073501161df83c713e90046008800900260e5c7f8801305ad00fe0c8819a802304542dd8065271206dc00880f5032a4d82008c013022a0194022838d29ea00242dd81b7271200fc082801100be3bc40bc8fba80bf06340bd8ed2807f04542dd8065036e4e2405d80c508960ecc1d88013008a0e34037803f036a03dc28d9361067a058403786cd20ea3dbc84d8a150546017c5cd406580de04542dd803f036a004c1d39299168a05641c687c3023a06140c1806501f203dc28d8a150d5a3d0c5c34159a53203941d38b4502c621640ac80c5056e041c28b851111ce06aa0c2c5bb036a0e343e1811d0012060c07c851b0d5a061450a88bb21310616356818d04f23bea0c1c11d001206f408381ad030606340c28ece83073bc40c18f8e837b03d40ca8f68823b1444066875d032a041a08ac0ef07a6045208cc77d06da597208ac0130ab103be01f8115023253d4004801300de0e74302967501de001c08e878903de27ac17688f11365047648a8941125623c44a24119a9ea01bc009811d066659d40038119128224ac4a288e504da1b8c20c411980de181408c89ef12d21b744cd411980de07bc3df82ed13661afc1368a010e2a2a8a08ac03f002601bc3398115023a0e7208ac92f13921b840039391274e3e349c682410e3e28f201fd3a1001f45341ea801311ea4f7c065870f023e) (q (ReplayFast.packedGroup 6 0x16c08180b1001e041408380cd0a4e08cc3be814480df016c523828880a7029c02080210026222c2e78a1307860752015c0a700b60104009805311162a2c037809f005501be00986c31401014e058800f00b60374058800f00b600ac081809f2a3e01bc072810f26fe414c2f985f500a5039602d81032702001c3be895280df25044a281bf11c900ae015877d081642841c7839f0fd6016a015c0b1001e1df41cf802b0cfa01ba06ec0cb0e92041a069c389013e003c0098a47025a1704b4040b1817e07643bf8041014e0f0c02d8021002602c4069894f1115034e05f86e501ba1a6486e86ad03d2034ca7a875d23fa0e9c1d5812511fa0b1206ec993078645ac44c91631b221b940748f2f105102c6058877f017e010405383c300b600840098a1311d645ac450879307fa0d3c523855a81631dfc05f804100b602c447586b501ba438c8da86e5133a471425540dd817e1b342008a7481631dfc07f8041014e037402d80b1013e1b94072835d0555039605f8a2f146226f41d28a2509da064a06ec0b1017e029c02d80410026035c0728a2f144e037446986e51462105c1d240e98dca03344c840e58e721dfcb2940b18efe02fc02080a7078602c4155835904921ce4871935321d102c6517890b12ad029e51e805b03a601042da8013141e29949d98fb9113227248b1941d06364f0a02dc05b01331df4058405b869e016c0534089802607440bc899881072674a4e8a6a80cb15ec51e40458a4e0122020c0130d4a19cc482804100ca267c0e88045027a070447640458ce6241402080130d4a01944cf81d105f22a2402282b3109e266c146877d0782003c0444065898250747b188b30279011600986a506b607441b88a6305f224ac4278a888083055400986a50ce601940e8899f1366241402280bf001e020c04c80350dca266c072892b0082042a072c00f2846027c1c1815304621c2204cc00f00261a9413e81bf125653f44cd40838ce60da44d940458ce626cc022890507be0da48d988a10f260ff4339406593660114482867300ca04f42b891a280cb241400986a500ca26cc02289050ce6020c4cf86e51336383c05f800f0ce6004c352877d055e0226a1a83532051020e4d9804500261a94339817306ce20d44e68a1c80cb0be454440218026008202dc0990106016c24280910146019454d877d0026039472781811dbe04d40c58f89298647cc17f8bbd1fde11447f590350112407a072c013031e061c0be8e2b1dae3b444da80fd01961ab45508f3081332a6c3be95751c56159c04c80088107016c54d877d072a0a3418e808320120266009809880b72a6c3be801300b60e54aba8e2b0ace002404cc18f030e05f47858f990d0a3f4202dc06500b6028c2b3406580262a940b58ab880b7003c083877d00b640a476f83ad0cfa0194380405b820e0414055877d1c56159c501800908a2063c0c382151da1004e009805a80df57c4346405b80de016c0ac887d0722053a037c05b02b2075c3a080130efa2a6c88183630721016e0ac805b017e00440378013001e5a0404f877d048a048a037c00f2d0203a4072809f00de0e24093819d03d60264ad98200822b010c09040538da2014a042c173010a0d9c0ac8a1081870984133804b282902d606180678efe085a024c067009220f43be4049816a019c02485e302ae045407c8a0507c6168c292812f146902d60ab804900ce06941c08087801e1dea033c94302ae012400780670d0e0e0c00f811c80cf012400780bf0422021c8a084c105bd012605a85eb016a021c0ab813f029202fc083810501560564024806714a601cc329823d05be11da024c2b900924d3421f82830c81052609f80b5020a048e08381450092048a0a2c067243605a209fc13f0067130408a8033051104fe05a9662823b02542ed867e816b055c05a811d034a0e0410c92b30ef904a61d6834d05523c3208ec11d07da04548e4411d8efa055c15241158706084a05ac157258e02d41a48381097a1df2070c65314a502d639d8a52812b1a1c00f91ba810f1304358406785c20512019c09f06d9003e28d85130a32003c1dc8a50801f13b428c800f0a26146c04386d3027a0584019806f00ce264c636888a80cf146c28c800f00ce0ee44b44067806601bc28d86d3010e04f42768519001e144c0b0949d28ae056a019c0670026146c3698087027a13b428c800f0a260584019949d110e456ca2a8268810f146c0338519107a159a019c9911326266454883eb0065019e28d8513001e146427680e10012019c05a8159012a18140948183022a021c08e8993152209f426089ee823b16dc34f949d0c46221c1b2915b0982047417640878b6e0c6c4c38a0f00fe021a05ac51b0a26003c28c84ed0da604f405a81d3027e261a05ac4ed0a32003c289851b0da604f40b080e10012019c08a831b07be0d640a88179132225a44cc85b7016a01bc0a4817a82f30ff44029163293a29fc50c8a01054d058647581611339054628d85d307be003c369813d06360752070c51b001e1b4c070806f012a04f418d815105f626741a1899882a3146c070806f012a003c369813d06360544289851909da05840ad8343027f27cc11485b7027d056e28d85130a3213b40f1815b143105865208a6b02b716d405a813e82a3074c47583431115038628d8513001e) (ReplayFast.packedGroup 6 0x56d4aef869100b7258c01040278072008418a800b017200143bf805504c200ac02d829103fa041c07e947123c242841b78aaf211a3cd489580271272000202dc005001607a4356805505a6033406440558016015402d914d007d016e002906b1c561ab202ac00b0c4e001401786ad03d2229c341402f800a10c41398c02801700ac0058261006e00bca0b8941002624fc2e9892b000a02fc1e481c320be251201bc92b000a02fc34b8699122a5bec4a0402f80160984015892f125600143c190a11536102c01789211c32255a005c037229a00dc71580370c5a4e44950820f0016081c2869203007200143c180f6806f0014a678037000a2a843104037807209ec05b80050f0602fc01b804080730014a674033828e006c77a402b846a001434380bf006656a4003802b0a1a041c15e80cf008a00e411c907f0dae0b6c8404039846a011401c8efa808b0014aee4039800a56a405f86d705b63bf2015c005006656a43c18007007228542048235005600fc0228efb03622a82022c0050472063c83f800901a22a8201fc00513f24d6a01cc23704863ba2019c005046a18b43408687002a27e40158039001200cc9c88fe91542026c86e83870f0500e601f818f2616061c767403384f6001411a862d0d02194c3288687002a27e405f80d10f0602dc3078039261600cc01bc69721b900ce0608a1a805700143bc9002802b143408380cf2a61001600280210da604f400991d1002a00cc01b8053143200ac2db949d0ec6266434980cb121e4c0a01bc005004247440228a51008a005400286d3027a00840198037026e003ca4e9455113e1ee426480d712b625a2022c57b002900de8e88a6b010616dcb2780cb14de4c0c1748a408067005400280330af62902019c88722b60054009945503c100ae0098a1300ea284200ac00500424744369813d00260024019802b1422284c1e38141110e0052015c005004200cc06891d10da604f4471888722b600aa019c0d1000a27541c391a7075e034cafd402b800a00848e8950103ae0c3429383b8802b004c9f88a4c800b00148ab800523a20054002803700565174018803507da003c1e791dd0aca59d43788033110e223c8ad87e1089a456c1e796750d2600d41e4826b294602cc083806b041500ae1e785652cea00aa017c02f009100de0098005006200d41f48015062a003c1e791d10aca59d403e81a9005600cc443888f22b61f8401b897313de27ac4a385d322da54041e4826d0d3e190c35d872d0ff207c414290c31096044415d40378066221c8ad826b02161132019c02b067e593c4c8810b122900ae4d9892b0216266a002c015000a19cc18d802b110e4f0c51e402b800a004c507915b22da01fc007877d000a004c507915b22da1acc37e86ff0c4e1a4ca80872b07d6118401589ff002a261c33983f311b605940e98033006e272438c82f5111a1fc40c3883f012219f4497403787a638ac1788215249622ba019d15b22be1dd4814402b801e00cc01581068067005400289870026283c1f58673019a27cc022857f1445005601b83d100660014007801322ae2a6c3be94f50c66032c4ad959913e628a400b8e290366005422085c505fe0de201bc037079a00c4019800f0026032c4ad81b3043e59240794037806600144ff800500c900ce00780dc805f055c27a400587f6003c00983df00821df400286ff0e021acc349802f153600cc02a888722b645b4127877280670f0c1ef83ff233e20142c380f0805f0fec3be800f000a008401b802f006500de1fd802a8067003c3808105021a041a002c3fb0efa00840b18004805700cc010400580560014009803703a215bc513405587f601041e18769248616d402981d11491014e009805e80570fec54d804107860f7c007801300560ffc06b880322be1f648ce822c805f01240ab80c4800b0fec02083c30efa00841ef800f0da6432c029867d0cee00147b2845109163c0c85882d9005e2a6c1fe8623100620142c3915b22c61dc43a59242805f3c0c00790cb0da60b6486e802f0a760c540b981571f8a015404087970f2a1e6440887ad10764b740a1842921ce0424257882d249500161fd877d004242fc00281570aae02847818fc5033e236427a8e0d2a5a001cad48c0f210d001600783fb0efa432c02083c300420f7c0098a9b02320ff4401915f00b60f4c7158005001218cc044405b87f601041e180130056035c3ec888b09be01ea029c00f07f61df486580e1069a42fa015c04107860084009802b00a6222c51b8a8b0d7e235c03d8999010a0dc4110893e80a7174c015804107860f7c3be8a9b07fe467c40188050d662abc8ad91630dfa1a4cb2a85b5089100ae02083c307be00841f984250056174c54d883507fe467c50e88030d66086c112963311b609dc3be8397042a1fd44b880668057008402083c3002628dc01586b3153601ea015c425002626641f983c307be36ac16188db127e08941b88179019a16f408088ef015a198c003402180421df454f8069073d0086029802b01620104053805b004201bc0728a9311d6003c090880301d2456c06b916d020a236417784e309ca040c878412187860ff2074c8eb0ba606a4401879322be456c0e295010a8a164c2ae8a6a81cb003c1e186e507fa1574401880522b6458ca8093b710da5274512406f80de)))) (q (q (ReplayFast.packedGroup 6 0x2032c44b00010186630800080bf4e24000405b897e000202acf690001014e94c800080a3175400040458bae0002020c777000100fe28b80008073144400040378bd6000201ac5e5000100ce2f08000806316ec000402f8b720002014c0010142027c014402d80025194050802d055242ca016c233214500ae15490ea804f009c80b83372019009e1a682a92015001e0038176804b06840cf809f0425008619383f11de5007e00085111a82018485486d5215500669d080008027006400040078002002428891d101d500160008511020e041409d9465039a01cc2ea84d120da08ea001c4a101b1000600f805b000600d400280bf002600043528007150207cc48240018002001e8e8801e8003007c0008005017e00843518025078e1e9c003832914d500960028003004202fc4f581f30f7d00860098003000a02fc5088a19078e093cb3d401f8006156200bc6590017005c90040038016001400181c6802f01b42be400b80020f4400281dd0762002c149803905fe4c0a005c0cb0001000e000800500060acc05840018002005c339805b0015005e00280171072002a00bc01f002e00044c385bd1c562724010892f036a042a010c007002653d41d58e2b00160c6c0008a0f003e1e9451e89630b6a17e200fc001000a02fc55091d109b619ca001c3ef0005005e00280168017001400591d10d5a2a8400f400b8016000400280bf0ce6230c3c1869921ba59145e481d2803f00143668aaf21ad002e1138006800300141fd877f042e001c1fd80050efe02fc020831b0162004c0ec8001003e1a644cc899303a2454a000c001000a435400380bf0026438c35a86d91116432c0e8850d1156100c4724007801600248a68005017e002c4cf8a670d32001c4ff8013146e0f7454d86230b6a292200fc0050efe46d48e290dc8017002c7b180070ab1002e00380050016019a00bc6ad0c41002e003941d0ab1001e8e88009000a001c0968881294d001e00291d1001203443568aa10d620b7c8db4003800a0772000c0070006000412a8038800f001c00280030002095c3be8026800f00040018251003d0006002877900061954002935b058e00044e2800500061954340935b015202fc86e8aa10a1a432c36b91b521c5000600380010131001e00b800b05ba001400194c90efa00041468655058e1a049ad862b000a02fc873800721ba42c448d86970d32038c0fc4017800619549b2800529921df4000828d017e01ac11790692672014400b90bf21ce3f1487482c70d024d6c32487050a8e001c30890dd083a077c34a882280170e5c000c0030caa001400580a9000200c40f280050006195400580a90002086c340822500620084102830f016a049a010c0050016000c32a80a9000200c43c1821b06da4282000c00b107a000c0108255046a00143c182c7005605cc1ab8f03214200b4000879724124ae487389950ea643a2010c0050f06000c163802b001605cc32a90692aaa1a049ad8fc50c5643741ab8f03217e42c401b8243060e428419c90e8802f000c32a80050d0618ac0d140158066051c851400b80aa00840018c4706024ea2001c003007e185c0179157001603447b2862d002a001400981dd07de1a1c92487790932023c077844f02ce005c55780251f0e44ac89b84e1119100be0028015007e18b4010800b249200ba01fc01f001500beb1a81c6803f00141ea80cb229a25f200ac00304ba028c12f800b000a025400f93471805002e001800b002a097c00fc0050ef2104c058401580064e040028687008a12642498497000e1de400290b1210e437486590bf1542035426b80f513b1002e00180050016005434380450932125c00f878321ba5c24550401f800a256200ac005003e097c051811c801700143bc8003002a002c0018005003e097c051867f012a1c2a005d3a500560014343800b008a019c24c849702ba02ec26b402b800a027c4184015800a03fa005c0050f06004c146804508be4372001c005002600ac001800b002a00bc8e883cf007e096c1bf8385071606e40048aa10d5a014c352899b14c626cc0e081a907ce057c16583c51f7e044c9bc92b7016625ea029d1d1071600242bd8a51000a47443568aa1070a014c26e90d880a7001405f871900a627bc30587be807f474400280bf1256245401f869700be0e1c197800880bf24ac00289472c1652f2017c945070a00d200ac0050efa0054013c2171e06033408380fd23c214341b590be802b000c013862707aa032c00a802e804f0f540658297002b4c2c0d9400b800600ac005801504b6009cb7d947303ce0f3401040278006005412d802b00160014013899b00b6001c3be90dd15420a040668f4e80b701541804027802a000c0138055069e016c5338c470706008202dc3010026266418d8879130d009e015800b000a02fc34c805521b90056009802b127e002c3328005017e009c02d864f174224ac00280bf0d2e00dc48a862d002a1a0a02dc055002600ac49f83eb004e002c00280bf0586035c472821d122a451401b80150d0d015600287788017199400280bf00261a4c005893f1742009e0028249017d002e313800500161b9c35586911926016a005c00500164f8c058400b800a4b14b1b40038016015413080030072009c02f8291051e07f407e802111fa0b5431c405f800a) (ReplayFast.packedGroup 5 0x5c0018039003210e401e800f219a3d2c853800b003641f425c865901f2416c000805d219e0bbc00382a304ea326a00fc03f0072006421c811a802f00e40078074800700fc01c80190872003c001802113f20092001c003007e005c08b4003800600fc00f86d507e242aa00fc003007e00ec00f824c804b002c0a64019801e17cc01c803f00160064054811a8033169c0d54017807a00fc00b4003800600f400c804d00a900660018039007e10ea001c025001601e401e800301f2014c007803900ea0062005c03d007e002a00cc00f007e00e4016800700b60b4400c803a80a7014c02f4025807201e401e803f011605cc016858908a6020c012408b801e022a03cc00f007e01e4043c02b0122001a03cc0790072194c2f9803f010e10e40d1408780b6021a03cc00f00f1022e003803f012100f6045800f007e02a4329803d01f6005200cc039001e0062045c03d01f600fc00d4079807e02a201ec039007e4d2a00cc01900790086010804100e90086b59877b0de2003c0248a530032517200dc021214e006c77c407580321ab202cc12901b500f601e81d102fd0006028800080930164192804880b301641a682a9220d01668878337224101261b083f12209011e03d80ab020900960168051000201d4963800f004a480400c826513f201ac02c824c804b00b402880010092482c0e6800f258e48042f989f9004a08341048047009603f410184c501be003202cd4391175009603c8059004901e60158075005600b46fe8197110601dc1c492c724024e1c13285f300a2052c2a5908f00f2083c023805480f307f4063802301fa02bc04682b080b300b401581a5071201642f9866104ca012c00c820e80b300b402c920080eb08cc0e64059805606941c58389069e047c016807900e6099408281ed2416003c12680190aaa05fc12983bf05960b9c3f788050bb900b6015806b000500ae0008051002602841cc402980520d340154029a1da0cdc8784001813e084c0508093011601d4014802d001e03e407d920308ae4b1c22c88e1000236642f989f9021e10f402c8d41001e11644fc801f10fe433a00fc3f1003d01767bb83f11ee1016614b885f171e3de402c402d813e0284014802d04260edc529402d9eca00a603a80a1005a0d3419b802904664292016c02d005300a403a80a10b4e046a000c05d000102360468000814702f4000405780ae000204dc3e1000102660b68000812b0a1c000408f8fd20002044c1750001021694280008107135400040818642000203fc543000101f69fc800080f722440004075a8ca0002037c515000101ae493800080d3143c0004067919e)) (q (ReplayFast.packedGroup 4 0x7e329800d0151006e00081cc8033022400140178002023a009c001011e15bc0094011803200442b780568023003427d8519020e025c00880190042002400f80810d4e59f42df848d001a0024353802f0866028ca7a92a514560ef40ff829f07d6006c39581da8023008400680450022017c02a867d074e25d4b2481cb00ca005c04e4021801a13ec1cb401f801a01a4004401b950a14e452d400d80c2007c001809b01120e3c098807b11b201f428c801b001a033404c400d8056011c00683050189007e001807b0056146446c801b0cfa007c0e68857062d007e0018519014a293a00dc003003300c403740178226012c011400b80e21d2c54c4003800601ac066800b0006010c04a400f8002010401b400b8002041c0018115001e002c09d80cd1ed9003e017934a8007005c0018001001e001c00c865300b2009c0c882c90051006600180a9002d003e00780178006000404381cc802b000401b40038006000403f80370de25af40d7800f800200ac07080588007000402480030017000401a805105d5000e0008037039a0124036802f00420622000c0010006002c000803f0072006421c800f002a06ec015812b000e005c0c88198802f06447fa400b801600fc01c8019087205ba005c001000700f47b291e101f9000601f801f258e) (q (ReplayFast.packedGroup 3 0x6641e801b07164c4c00a8387009e005c3a08045001600344b38077270e03b48f285f3211e0016220807b000a134400c401b808a20f40058017034e06942098113006605c403b813a8033247401040158036002e41e800b07160062005c023002a005c006868707b6009492494d3004e469c00f80670a1a011400e804f00f613440058020803f00c400f8015001a1a1c01280290066007408a89c28053000401a4027880e0222012c00d003e1a1c31580010939008e00b87410ca2005c0068381106e069c0d283cd068200940998680803f007c245848f004500968ab80c28047005c1818104804304e40738a9900c5) (ReplayFast.packedGroup 2 0x26000c00080070012003c04180cd002100060008037000a00343bd4005805600140008084800b002c002800102750016000800500e60412002c0150032272c00d883d07164c4c1c3801723ca115c83685f3211e005400d83870716013c41e80170e820114005800d0009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33193 : (runProg 6 (evenMask 217) (s33193,get4 s33193 0) p33193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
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
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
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
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h44 h60 h63 h64 h72 h78 h80 h88 h103 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s33193 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R (R (R Z7432 u24 24) u80 80) u88 88),(R u1 Z3 1)⟩,⟨Z923,(R Z4656 u106 106),Z923,Z923⟩,⟨(R (R Z1630 u24 24) u64 64),Z5433,(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2513 113),Z5996,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z163 u8 8),Z3861,(R (R Z7574 u24 24) u88 88),(R Z163 u8 8)⟩,⟨Z1114,(R Z4977 u126 126),Z1114,Z1114⟩,⟨(R u44 Z1835 44),(R Z5534 u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2676 u124 124),Z6500,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4234,(R Z7731 u64 64),(R (R u72 Z402 72) u88 88)⟩,⟨Z1348,Z5204,Z1348,Z1348⟩,⟨Z2051,(R Z5628 u103 103),Z2051,Z2051⟩,⟨(R Z2892 u88 88),(R (R Z6827 u24 24) u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u44 Z574 44),Z4476,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1445,Z5303,Z1445,Z1445⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z5745 u126 126),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7129,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R Z7462 u80 80),(R u65 Z30 65)⟩,⟨Z970,Z4921,Z970,Z970⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5456 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6100 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z185 72),Z3886,(R (R (R Z7642 u24 24) u64 64) u88 88),(R u72 Z185 72)⟩,⟨Z1161,Z4996,Z1161,Z1161⟩,⟨(R Z1868 u108 108),Z5555,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2755,Z6580,Z2755,Z2755⟩⟩,⟨⟨Z475,Z4277,Z7770,Z475⟩,⟨Z1376,(R Z5228 u106 106),Z1376,Z1376⟩,⟨(R u45 Z2084 45),(R Z5664 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R Z6855 u64 64),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4527 u106 106),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1474 29),Z5343,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),(R (R Z5772 u106 106) u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,(R Z7298 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R (R Z7504 u24 24) u88 88),(R u65 Z64 65)⟩,⟨Z999,Z4940,Z999,Z999⟩,⟨(R Z1763 u106 106),Z5477,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2579 49),(R (R (R Z6301 u24 24) u80 80) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u78 Z281 78),(R Z4092 u103 103),(R (R Z7661 u24 24) u88 88),(R u78 Z281 78)⟩,⟨(R Z1196 u88 88),Z5016,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1948,Z5587,Z1948,Z1948⟩,⟨Z2810,Z6680,Z2810,Z2810⟩⟩,⟨⟨Z535,Z4331,(R Z7841 u64 64),Z535⟩,⟨Z1406,Z5252,Z1406,Z1406⟩,⟨(R u44 Z2199 44),(R Z5689 u106 106),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R Z3048 u124 124) u127 127),Z6956,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z747,(R Z4560 u103 103),Z747,Z747⟩,⟨(R u29 Z1502 29),Z5376,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z5802,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3471,(R (R Z7340 u24 24) u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3767,Z7525,(R u1 Z102 1)⟩,⟨(R Z1036 u88 88),(R Z4958 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1819,Z5511,Z1819,Z1819⟩,⟨(R u113 Z2617 113),Z6436,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z324 u8 8),Z4202,(R (R Z7683 u24 24) u88 88),(R Z324 u8 8)⟩,⟨Z1315,(R Z5038 u106 106),Z1315,Z1315⟩,⟨Z1984,Z5608,Z1984,Z1984⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6794 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z556,Z4424,Z556,Z556⟩,⟨(R u60 Z1422 60),Z5273,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 (R u44 Z2245 44) 60),Z5719,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7084,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4596 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),(R (R Z5401 u106 106) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2469,(R Z5838 u106 106),Z2469,Z2469⟩,⟨Z3531,(R Z7402 u80 80),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,(R (R Z7443 u64 64) u80 80),(R u1 Z18 1)⟩,⟨Z931,(R (R Z4668 u106 106) u126 126),Z931,Z931⟩,⟨Z1645,Z5437,Z1645,Z1645⟩,⟨(R u113 Z2517 113),Z6016,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z167 u8 8),Z3874,(R Z7587 u64 64),(R Z167 u8 8)⟩,⟨(R Z1121 u24 24),Z4982,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1845,(R Z5540 u126 126),Z1845,Z1845⟩,⟨(R Z2680 u124 124),Z6520,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z406,Z4240,Z7736,Z406⟩,⟨Z1354,Z5212,Z1354,Z1354⟩,⟨(R Z2056 u8 8),(R Z5634 u106 106),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u113 Z2928 113),Z6831,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z579,Z4492,Z579,Z579⟩,⟨Z1453,Z5317,Z1453,Z1453⟩,⟨(R u45 Z2299 45),Z5755,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3327,(R (R Z7201 u64 64) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R (R Z7467 u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z981,Z4925,Z981,Z981⟩,⟨Z1723,Z5460,Z1723,Z1723⟩,⟨(R u113 Z2550 113),(R (R Z6188 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4060,(R (R Z7647 u24 24) u88 88),(R u1 Z195 1)⟩,⟨(R Z1171 u24 24),Z5002,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u45 Z1873 45),(R Z5561 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2781 u126 126),(R Z6600 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u78 Z491 78),(R Z4286 u106 106),(R Z7786 u64 64),(R u78 Z491 78)⟩,⟨Z1383,Z5236,Z1383,Z1383⟩,⟨(R u44 Z2140 44),Z5668,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z6862 u64 64),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4532,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),(R Z5350 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5779,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3386,(R (R Z7306 u64 64) u80 80),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R (R Z7509 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z1009,(R Z4944 u103 103),Z1009,Z1009⟩,⟨Z1787,(R Z5488 u106 106),Z1787,Z1787⟩,⟨(R u49 Z2589 49),(R Z6328 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z286 72),Z4098,(R (R Z7665 u24 24) u88 88),(R u72 Z286 72)⟩,⟨Z1254,(R Z5022 u106 106),Z1254,Z1254⟩,⟨Z1960,Z5592,Z1960,Z1960⟩,⟨(R Z2835 u127 127),(R Z6712 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z541,Z4346,(R Z7852 u64 64),Z541⟩,⟨Z1410,Z5259,Z1410,Z1410⟩,⟨Z2229,Z5698,Z2229,Z2229⟩,⟨(R u60 Z3054 60),(R (R Z6974 u24 24) u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4567,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u29 Z1509 29),(R Z5382 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2393 45),(R Z5809 u126 126),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3491,Z7344,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3793,Z7537,(R u65 Z116 65)⟩,⟨(R Z1041 u88 88),Z4962,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u44 Z1823 44),Z5515,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u60 Z2646 60),(R (R Z6452 u24 24) u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u72 Z331 72),Z4215,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u72 Z331 72)⟩,⟨Z1329,(R Z5045 u126 126),Z1329,Z1329⟩,⟨Z1999,Z5612,Z1999,Z1999⟩,⟨Z2868,(R (R Z6806 u24 24) u88 88),Z2868,Z2868⟩⟩,⟨⟨Z560,Z4432,Z560,Z560⟩,⟨(R u60 Z1426 60),Z5281,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u44 Z2249 44),(R (R Z5725 u103 103) u106 106),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7091,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4604,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5408,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2485 u80 80),(R (R Z5845 u106 106) u126 126),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3543,(R Z7409 u80 80),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3633,(R Z7449 u80 80),(R u65 Z22 65)⟩,⟨Z936,(R Z4687 u126 126),Z936,Z936⟩,⟨(R (R Z1656 u80 80) u88 88),Z5444,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2522,Z6036,Z2522,Z2522⟩⟩,⟨⟨Z175,Z3878,(R (R Z7633 u24 24) u88 88),Z175⟩,⟨Z1140,Z4986,Z1140,Z1140⟩,⟨Z1851,Z5545,Z1851,Z1851⟩,⟨(R u113 Z2714 113),Z6536,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4254,Z7744,(R u1 Z426 1)⟩,⟨Z1358,Z5216,Z1358,Z1358⟩,⟨(R u72 Z2071 72),(R Z5641 u126 126),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u60 Z2947 60),Z6842,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u44 Z584 44),Z4498,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1462 u124 124),(R Z5325 u126 126),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2310 45),(R (R Z5761 u103 103) u106 106),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3335,(R (R Z7228 u24 24) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3682,(R (R Z7482 u64 64) u80 80),(R u1 Z40 1)⟩,⟨Z986,(R Z4929 u103 103),Z986,Z986⟩,⟨Z1735,(R Z5466 u106 106),Z1735,Z1735⟩,⟨(R u113 Z2554 113),Z6216,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z244 u77 77),Z4074,(R (R (R Z7651 u24 24) u64 64) u88 88),(R Z244 u77 77)⟩,⟨Z1186,Z5006,Z1186,Z1186⟩,⟨Z1928,(R Z5567 u106 106),Z1928,Z1928⟩,⟨(R Z2786 u126 126),Z6620,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u78 Z502 78),Z4298,(R Z7807 u64 64),(R u78 Z502 78)⟩,⟨Z1390,(R Z5240 u106 106),Z1390,Z1390⟩,⟨(R u44 Z2150 44),Z5676,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6877 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u78 Z717 78),Z4539,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u93 Z1490 93),Z5357,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),(R Z5790 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3460,Z7314,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3741,Z7513,Z88⟩,⟨Z1019,Z4948,Z1019,Z1019⟩,⟨Z1800,Z5494,Z1800,Z1800⟩,⟨(R u113 Z2603 113),(R (R Z6353 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u78 Z290 78),Z4103,(R (R Z7675 u24 24) u88 88),(R u78 Z290 78)⟩,⟨(R u93 Z1286 93),(R Z5027 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1969,Z5598,Z1969,Z1969⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z6763 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z545,Z4355,Z545,Z545⟩,⟨Z1414,Z5263,Z1414,Z1414⟩,⟨(R Z2236 u108 108),(R Z5709 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u60 Z3061 60),(R Z6991 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z783,Z4571,Z783,Z783⟩,⟨(R u93 Z1531 93),Z5386,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2397 45),(R (R Z5819 u103 103) u106 106),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3500,(R Z7352 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,Z7558,(R u65 Z126 65)⟩,⟨(R u93 Z1076 93),Z4968,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1827 44),Z5522,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2660,(R (R Z6472 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨Z343,(R Z4223 u103 103),Z7697,Z343⟩,⟨Z1335,Z5193,Z1335,Z1335⟩,⟨Z2032,(R Z5618 u106 106),Z2032,Z2032⟩,⟨Z2877,(R (R Z6818 u24 24) u88 88),Z2877,Z2877⟩⟩,⟨⟨Z564,(R Z4444 u106 106),Z564,Z564⟩,⟨Z1430,(R (R Z5290 u103 103) u126 126),Z1430,Z1430⟩,⟨(R u44 Z2253 44),(R Z5732 u106 106),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7108 u24 24) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z896,(R (R Z4623 u103 103) u106 106),Z896,Z896⟩,⟨(R u93 Z1582 93),Z5419,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),(R Z5858 u126 126),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3566,(R (R (R Z7423 u24 24) u80 80) u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,(R Z7455 u80 80),(R u65 Z26 65)⟩,⟨Z962,(R Z4703 u126 126),Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5450,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),Z6080,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z181,Z3882,(R (R Z7638 u24 24) u88 88),Z181⟩,⟨(R Z1145 u88 88),Z4992,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1863,(R Z5551 u103 103),Z1863,Z1863⟩,⟨Z2749,Z6560,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z446 65),Z4268,(R Z7758 u64 64),(R u65 Z446 65)⟩,⟨Z1364,Z5224,Z1364,Z1364⟩,⟨(R u72 Z2075 72),Z5653,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u60 Z2959 60),(R Z6847 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z599,Z4519,Z599,Z599⟩,⟨(R u29 Z1468 29),Z5335,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),(R (R Z5766 u103 103) u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3353,(R Z7247 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3690,(R Z7500 u64 64),(R u1 Z44 1)⟩,⟨Z992,Z4933,Z992,Z992⟩,⟨(R Z1759 u106 106),(R Z5471 u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2558 113),Z6252,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4083,(R (R Z7656 u24 24) u88 88),(R Z270 u8 8)⟩,⟨Z1192,Z5012,Z1192,Z1192⟩,⟨Z1943,Z5573,Z1943,Z1943⟩,⟨Z2797,Z6660,Z2797,Z2797⟩⟩,⟨⟨Z519,Z4324,(R Z7816 u64 64),Z519⟩,⟨Z1395,(R Z5245 u126 126),Z1395,Z1395⟩,⟨Z2161,(R Z5682 u103 103),Z2161,Z2161⟩,⟨(R u63 Z3018 63),(R Z6883 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4555,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 Z1497 93),Z5368,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2357 109),(R Z5796 u106 106),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3465,Z7318,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,Z7519,(R u1 Z92 1)⟩,⟨Z1029,Z4954,Z1029,Z1029⟩,⟨(R Z1814 u103 103),(R Z5501 u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),Z6412,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z314,(R Z4116 u126 126),(R (R Z7679 u24 24) u88 88),Z314⟩,⟨(R u93 Z1299 93),(R Z5032 u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1974,Z5602,Z1974,Z1974⟩,⟨Z2846,(R (R (R Z6781 u24 24) u80 80) u88 88),Z2846,Z2846⟩⟩,⟨⟨Z550,Z4382,Z550,Z550⟩,⟨Z1418,(R Z5269 u103 103),Z1418,Z1418⟩,⟨(R Z2240 u108 108),Z5713,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R Z7068 u80 80),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R (R Z799 u8 8) u14 14),(R Z4583 u126 126),(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u29 Z1554 29),(R Z5393 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),(R (R Z5826 u103 103) u126 126),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3510,Z7395,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R (R Z7569 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1091,(R Z4972 u106 106),Z1091,Z1091⟩,⟨Z1831,Z5526,Z1831,Z1831⟩,⟨Z2667,(R (R Z6485 u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨(R u72 Z386 72),(R Z4228 u106 106),(R Z7722 u64 64),(R u72 Z386 72)⟩,⟨Z1342,(R Z5200 u103 103),Z1342,Z1342⟩,⟨Z2038,(R Z5623 u126 126),Z2038,Z2038⟩,⟨(R Z2888 u88 88),(R (R Z6823 u24 24) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z570,(R Z4462 u126 126),Z570,Z570⟩,⟨Z1440,(R (R Z5296 u106 106) u126 126),Z1440,Z1440⟩,⟨(R u44 Z2257 44),Z5738,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7113 u24 24) u88 88),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z908,(R Z4650 u106 106),Z908,Z908⟩,⟨(R Z1604 u127 127),Z5425,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2509 113),Z5980,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,(R (R (R Z7428 u24 24) u80 80) u88 88),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3614,(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),(R u1 Z8 1)⟩,⟨Z926,(R Z4659 u106 106),Z926,Z926⟩,⟨(R (R Z1631 u24 24) u64 64),Z5434,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨(R u113 Z2514 113),Z6000,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z164 u8 8),Z3866,(R (R Z7575 u24 24) u88 88),(R Z164 u8 8)⟩,⟨(R Z1117 u24 24),Z4979,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z1836 44),(R Z5535 u106 106),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2677,Z6504,Z2677,Z2677⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4235,(R Z7732 u64 64),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1349,(R Z5206 u126 126),Z1349,Z1349⟩,⟨(R Z2052 u8 8),(R (R Z5630 u103 103) u126 126),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z2893,(R (R (R Z6828 u24 24) u64 64) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z576,(R Z4486 u106 106),Z576,Z576⟩,⟨Z1447,(R Z5305 u126 126),Z1447,Z1447⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z5748 u126 126),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨(R (R Z3316 u124 124) u126 126),Z7148,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R Z7464 u80 80),(R u65 Z31 65)⟩,⟨Z971,Z4922,Z971,Z971⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5457 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2531 49),(R (R Z6124 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z186 72),Z4054,(R (R Z7643 u24 24) u88 88),(R u72 Z186 72)⟩,⟨Z1167,Z4997,Z1167,Z1167⟩,⟨(R Z1869 u108 108),(R Z5557 u126 126),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2764,Z6588,Z2764,Z2764⟩⟩,⟨⟨Z483,Z4278,Z7773,Z483⟩,⟨Z1380,Z5230,Z1380,Z1380⟩,⟨(R u109 Z2121 109),(R Z5665 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2994 u124 124) u126 126),Z6857,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4528 u106 106),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1477 29),(R Z5345 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z5774,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3375,(R Z7301 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3726,(R (R Z7506 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z1003,Z4941,Z1003,Z1003⟩,⟨Z1765,(R Z5482 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2586 49),(R (R (R Z6304 u24 24) u80 80) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4094 u106 106),(R (R Z7662 u24 24) u88 88),(R u78 Z282 78)⟩,⟨(R Z1197 u88 88),Z5017,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1949,Z5588,Z1949,Z1949⟩,⟨Z2817,Z6692,Z2817,Z2817⟩⟩,⟨⟨Z536,Z4332,(R Z7842 u64 64),Z536⟩,⟨Z1407,Z5253,Z1407,Z1407⟩,⟨Z2204,Z5693,Z2204,Z2204⟩,⟨(R Z3049 u124 124),(R (R Z6971 u24 24) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z748,(R Z4563 u106 106),Z748,Z748⟩,⟨(R u29 Z1504 29),Z5377,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2384 45),Z5803,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3472,(R (R Z7341 u24 24) u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3771,Z7533,(R u1 Z103 1)⟩,⟨(R Z1037 u88 88),(R Z4959 u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u44 Z1820 44),Z5512,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2626,Z6440,Z2626,Z2626⟩⟩,⟨⟨(R Z325 u8 8),Z4206,(R (R (R Z7684 u24 24) u64 64) u88 88),(R Z325 u8 8)⟩,⟨Z1316,(R (R Z5040 u106 106) u126 126),Z1316,Z1316⟩,⟨Z1987,(R Z5609 u103 103),Z1987,Z1987⟩,⟨(R (R Z2865 u24 24) u64 64),Z6802,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z557,Z4426,Z557,Z557⟩,⟨(R u60 Z1423 60),(R Z5275 u126 126),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u44 Z2246 44),Z5720,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7085,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4598,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),Z5403,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2475,(R Z5839 u106 106),Z2475,Z2475⟩,⟨Z3536,(R Z7405 u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z7444 u80 80),(R u65 Z19 65)⟩,⟨Z932,Z4675,Z932,Z932⟩,⟨(R (R Z1653 u80 80) u88 88),Z5438,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z6020,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3875,Z7589,(R u72 Z172 72)⟩,⟨Z1128,(R Z4983 u103 103),Z1128,Z1128⟩,⟨Z1847,Z5542,Z1847,Z1847⟩,⟨(R u49 Z2682 49),Z6524,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4246 u126 126),Z7738,(R u1 Z408 1)⟩,⟨Z1355,Z5213,Z1355,Z1355⟩,⟨Z2067,(R (R Z5636 u106 106) u126 126),Z2067,Z2067⟩,⟨(R u113 Z2933 113),(R Z6838 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u44 Z580 44),Z4494,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1456,Z5318,Z1456,Z1456⟩,⟨(R u45 Z2301 45),Z5756,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3328,(R (R Z7203 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,(R Z7476 u80 80),(R u1 Z37 1)⟩,⟨Z983,Z4926,Z983,Z983⟩,⟨Z1730,(R Z5462 u126 126),Z1730,Z1730⟩,⟨(R u113 Z2551 113),Z6196,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4062,(R (R Z7648 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R Z1172 u24 24),Z5003,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u109 Z1906 109),(R Z5562 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2782 u126 126),Z6608,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4288 u106 106),(R Z7793 u64 64),(R u78 Z496 78)⟩,⟨Z1384,Z5237,Z1384,Z1384⟩,⟨Z2144,(R Z5670 u126 126),Z2144,Z2144⟩,⟨Z2999,Z6869,Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4534,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1486 93),Z5352,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2329,(R Z5781 u126 126),Z2329,Z2329⟩,⟨Z3417,(R (R Z7308 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R (R Z7510 u24 24) u88 88),(R u65 Z69 65)⟩,⟨(R Z1010 u24 24),(R Z4945 u106 106),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1788,(R Z5489 u106 106),Z1788,Z1788⟩,⟨(R u49 Z2590 49),(R Z6333 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z4100,(R (R (R Z7666 u24 24) u64 64) u88 88),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u29 Z1255 29),Z5023,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1962,Z5593,Z1962,Z1962⟩,⟨(R Z2836 u103 103),(R (R Z6719 u24 24) u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z542,Z4350,Z542,Z542⟩,⟨Z1411,(R Z5260 u103 103),Z1411,Z1411⟩,⟨Z2230,(R Z5700 u126 126),Z2230,Z2230⟩,⟨(R u60 (R u44 Z3055 44) 60),(R (R Z6976 u24 24) u88 88),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4568,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1527 93),(R Z5383 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z5812 u126 126),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3495,Z7345,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3794,Z7552,(R u65 Z117 65)⟩,⟨Z1042,(R Z4964 u126 126),Z1042,Z1042⟩,⟨Z1824,Z5516,Z1824,Z1824⟩,⟨Z2647,(R (R Z6456 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u72 Z332 72),Z4216,Z7688,(R u72 Z332 72)⟩,⟨Z1330,Z5047,Z1330,Z1330⟩,⟨Z2001,Z5613,Z2001,Z2001⟩,⟨Z2871,Z6810,Z2871,Z2871⟩⟩,⟨⟨Z561,Z4434,Z561,Z561⟩,⟨Z1427,(R Z5283 u126 126),Z1427,Z1427⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z5726 u103 103),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R Z3183 u61 61),Z7092,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4606,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5410 u126 126),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z5848 u106 106) u126 126),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3559,(R (R Z7410 u64 64) u80 80),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3635,(R Z7451 u80 80),(R u65 Z23 65)⟩,⟨Z941,Z4694,Z941,Z941⟩,⟨(R (R Z1657 u80 80) u88 88),Z5445,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),Z6052,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3879,(R (R Z7634 u24 24) u88 88),(R u72 Z178 72)⟩,⟨(R Z1142 u88 88),Z4987,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1854,Z5546,Z1854,Z1854⟩,⟨Z2734,Z6540,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z4258,Z7745,(R u65 Z434 65)⟩,⟨Z1359,Z5217,Z1359,Z1359⟩,⟨(R u72 Z2072 72),Z5643,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u60 Z2950 60),Z6843,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4506 u126 126),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1463 u124 124),Z5329,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z5762 u103 103),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3339,(R (R Z7233 u24 24) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,(R (R Z7485 u64 64) u80 80),(R u1 Z41 1)⟩,⟨Z988,(R Z4930 u106 106),Z988,Z988⟩,⟨Z1736,Z5467,Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z6220,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z247,Z4077,(R (R Z7652 u24 24) u88 88),Z247⟩,⟨Z1187,Z5007,Z1187,Z1187⟩,⟨Z1936,(R Z5568 u106 106),Z1936,Z1936⟩,⟨Z2787,Z6624,Z2787,Z2787⟩⟩,⟨⟨(R Z509 u106 106),(R Z4306 u126 126),Z7809,(R Z509 u106 106)⟩,⟨Z1392,Z5241,Z1392,Z1392⟩,⟨(R u44 Z2151 44),(R Z5678 u126 126),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6879,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4546 u126 126),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1492 93),Z5358,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),(R Z5791 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3462,Z7315,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,Z7516,(R u1 Z89 1)⟩,⟨Z1023,(R Z4950 u126 126),Z1023,Z1023⟩,⟨Z1811,Z5495,Z1811,Z1811⟩,⟨(R u113 Z2604 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u78 Z291 78),Z4104,(R (R Z7676 u24 24) u88 88),(R u78 Z291 78)⟩,⟨(R u93 Z1287 93),(R (R Z5029 u103 103) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1971,Z5599,Z1971,Z1971⟩,⟨Z2840,(R (R Z6767 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨Z546,(R Z4362 u126 126),Z546,Z546⟩,⟨Z1415,Z5264,Z1415,Z1415⟩,⟨(R Z2237 u108 108),(R Z5710 u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7039,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z784,Z4572,Z784,Z784⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5388 u126 126),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R Z5821 u103 103) u106 106) u126 126),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3505,Z7353,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3825,Z7562,(R u65 Z127 65)⟩,⟨(R u93 Z1077 93),Z4969,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1828,Z5523,Z1828,Z1828⟩,⟨Z2661,(R (R Z6476 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R Z352 u103 103),(R Z4224 u103 103),Z7703,(R Z352 u103 103)⟩,⟨Z1336,Z5195,Z1336,Z1336⟩,⟨Z2033,Z5619,Z2033,Z2033⟩,⟨Z2878,(R (R Z6819 u24 24) u88 88),Z2878,Z2878⟩⟩,⟨⟨Z565,Z4449,Z565,Z565⟩,⟨(R u60 Z1431 60),(R Z5292 u106 106),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z5733 u106 106),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7109 u24 24) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z905,(R Z4628 u103 103),Z905,Z905⟩,⟨(R u93 Z1590 93),Z5420,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2506 113),(R Z5864 u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3572,(R (R (R Z7424 u24 24) u80 80) u88 88),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,(R Z7457 u80 80),(R u65 Z27 65)⟩,⟨Z967,(R Z4704 u126 126),Z967,Z967⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5452 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2527 49),Z6084,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z182,Z3883,(R (R Z7639 u24 24) u88 88),Z182⟩,⟨(R Z1147 u88 88),Z4993,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1865 u108 108),(R Z5552 u106 106),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2750,Z6564,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z447 65),Z4270,(R Z7762 u64 64),(R u65 Z447 65)⟩,⟨Z1368,Z5225,Z1368,Z1368⟩,⟨(R u72 Z2076 72),Z5658,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u60 Z2961 60),Z6848,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z605,Z4520,Z605,Z605⟩,⟨(R u29 Z1469 29),Z5336,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),(R Z5768 u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3355,Z7248,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3691,(R (R Z7501 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z993,(R Z4935 u126 126),Z993,Z993⟩,⟨(R Z1760 u106 106),(R Z5474 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2575,Z6256,Z2575,Z2575⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z4084,(R (R Z7657 u24 24) u88 88),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1193,(R Z5013 u103 103),Z1193,Z1193⟩,⟨Z1945,Z5577,Z1945,Z1945⟩,⟨(R u63 Z2802 63),Z6664,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z522,Z4326,Z7834,Z522⟩,⟨Z1396,Z5248,Z1396,Z1396⟩,⟨Z2189,(R Z5683 u103 103),Z2189,Z2189⟩,⟨Z3045,Z6891,Z3045,Z3045⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4556,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5373,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z5797 u106 106),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3467,(R (R Z7332 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3763,Z7520,(R u1 Z99 1)⟩,⟨Z1030,Z4955,Z1030,Z1030⟩,⟨Z1815,(R Z5504 u126 126),Z1815,Z1815⟩,⟨(R u113 Z2614 113),Z6416,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z317,Z4190,(R (R Z7680 u24 24) u88 88),Z317⟩,⟨Z1304,(R (R Z5034 u103 103) u126 126),Z1304,Z1304⟩,⟨Z1976,Z5603,Z1976,Z1976⟩,⟨Z2852,(R Z6783 u80 80),Z2852,Z2852⟩⟩,⟨⟨Z551,Z4384,Z551,Z551⟩,⟨Z1419,(R Z5270 u106 106),Z1419,Z1419⟩,⟨Z2241,(R Z5715 u126 126),Z2241,Z2241⟩,⟨(R u60 (R u44 Z3072 44) 60),(R (R (R Z7070 u24 24) u80 80) u88 88),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R Z802 u8 8),(R Z4584 u126 126),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u29 Z1555 29),(R Z5397 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,(R Z5828 u103 103),Z2435,Z2435⟩,⟨Z3512,(R Z7397 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z141,Z3830,(R (R Z7570 u24 24) u88 88),Z141⟩,⟨Z1095,Z4973,Z1095,Z1095⟩,⟨(R u44 Z1832 44),Z5527,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2670,(R (R Z6488 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u72 Z392 72),Z4230,Z7723,(R u72 Z392 72)⟩,⟨Z1344,(R Z5201 u106 106),Z1344,Z1344⟩,⟨Z2041,(R (R Z5625 u103 103) u106 106),Z2041,Z2041⟩,⟨(R Z2889 u88 88),(R (R Z6824 u24 24) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z571,(R Z4464 u126 126),Z571,Z571⟩,⟨Z1441,Z5298,Z1441,Z1441⟩,⟨(R u60 (R u44 Z2258 44) 60),Z5739,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7116 u24 24) u88 88),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z920,(R Z4651 u106 106),Z920,Z920⟩,⟨Z1606,Z5426,Z1606,Z1606⟩,⟨(R u113 Z2510 113),(R (R Z5984 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3591,(R (R (R Z7429 u24 24) u80 80) u88 88),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3615,(R Z7440 u80 80),(R u1 Z9 1)⟩,⟨Z927,(R (R Z4666 u106 106) u126 126),Z927,Z927⟩,⟨(R (R Z1632 u24 24) u64 64),(R Z5435 u103 103),(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u113 Z2515 113),Z6008,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z165,Z3868,(R (R Z7576 u24 24) u88 88),Z165⟩,⟨(R Z1119 u24 24),Z4980,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1837,Z5536,Z1837,Z1837⟩,⟨(R Z2678 u124 124),Z6512,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4236,Z7733,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1350,Z5209,Z1350,Z1350⟩,⟨(R Z2053 u8 8),(R Z5632 u106 106),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u49 Z2895 49),Z6829,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z577,(R Z4487 u106 106),Z577,Z577⟩,⟨Z1450,(R Z5308 u126 126),Z1450,Z1450⟩,⟨(R u44 Z2264 44),(R Z5753 u103 103),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3318,Z7149,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R Z7465 u80 80),(R u65 Z32 65)⟩,⟨Z979,Z4923,Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5458,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z6148,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z187,Z4056,(R (R Z7644 u24 24) u88 88),Z187⟩,⟨(R Z1169 u24 24),Z4998,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1870 u108 108),(R (R Z5559 u103 103) u106 106),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2773,Z6592,Z2773,Z2773⟩⟩,⟨⟨(R u78 Z486 78),Z4280,(R Z7775 u64 64),(R u78 Z486 78)⟩,⟨Z1381,Z5231,Z1381,Z1381⟩,⟨(R u109 Z2122 109),Z5666,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6859,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4530,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5346,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2323 109),Z5775,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3382,(R Z7304 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R (R Z7507 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z1004,Z4942,Z1004,Z1004⟩,⟨Z1770,(R Z5483 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2587 49),(R Z6312 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R Z4095 u106 106),(R (R Z7663 u24 24) u88 88),(R u78 (R u72 Z284 72) 78)⟩,⟨(R Z1198 u88 88),(R Z5019 u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1950,Z5589,Z1950,Z1950⟩,⟨Z2820,Z6696,Z2820,Z2820⟩⟩,⟨⟨Z537,Z4334,(R Z7845 u64 64),Z537⟩,⟨Z1408,Z5254,Z1408,Z1408⟩,⟨Z2205,Z5694,Z2205,Z2205⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z6972 u24 24) u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z750,(R Z4564 u106 106),Z750,Z750⟩,⟨(R u29 Z1505 29),Z5378,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z5805 u126 126),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3488,(R (R (R Z7342 u24 24) u64 64) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,Z7535,(R u1 Z104 1)⟩,⟨(R Z1038 u88 88),Z4960,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1821,(R Z5513 u103 103),Z1821,Z1821⟩,⟨Z2628,Z6444,Z2628,Z2628⟩⟩,⟨⟨(R u72 Z328 72),Z4210,(R (R Z7685 u24 24) u88 88),(R u72 Z328 72)⟩,⟨Z1322,Z5042,Z1322,Z1322⟩,⟨Z1996,(R Z5610 u106 106),Z1996,Z1996⟩,⟨(R (R Z2866 u24 24) u64 64),Z6803,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z558,Z4428,Z558,Z558⟩,⟨Z1424,(R Z5278 u106 106),Z1424,Z1424⟩,⟨(R u44 Z2247 44),Z5721,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7086,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4599,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5404,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z5841 u106 106) u126 126),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3540,(R Z7407 u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z7445 u80 80),(R u65 Z20 65)⟩,⟨Z933,Z4676,Z933,Z933⟩,⟨(R Z1654 u88 88),Z5439,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2519 113),Z6024,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3876,(R Z7629 u64 64),(R u72 Z173 72)⟩,⟨Z1131,(R Z4984 u106 106),Z1131,Z1131⟩,⟨Z1848,(R Z5543 u103 103),Z1848,Z1848⟩,⟨(R u113 Z2708 113),Z6528,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4247 u126 126),(R Z7740 u64 64),(R u1 Z420 1)⟩,⟨Z1356,(R Z5214 u103 103),Z1356,Z1356⟩,⟨(R u72 Z2069 72),Z5638,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2942,Z6839,Z2942,Z2942⟩⟩,⟨⟨Z582,Z4495,Z582,Z582⟩,⟨Z1460,Z5322,Z1460,Z1460⟩,⟨(R u45 Z2303 45),Z5757,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3331,Z7204,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,(R Z7479 u80 80),(R u1 Z38 1)⟩,⟨Z984,Z4927,Z984,Z984⟩,⟨Z1733,Z5464,Z1733,Z1733⟩,⟨(R u113 Z2552 113),Z6204,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4066,(R (R Z7649 u24 24) u88 88),(R u65 Z227 65)⟩,⟨(R Z1173 u24 24),(R Z5004 u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z1920 u103 103),(R (R Z5564 u103 103) u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2784 u126 126),Z6612,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u78 Z497 78),Z4290,(R Z7795 u64 64),(R u78 Z497 78)⟩,⟨Z1385,Z5238,Z1385,Z1385⟩,⟨Z2145,(R Z5672 u103 103),Z2145,Z2145⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6873 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u78 Z714 78),Z4535,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u93 Z1488 93),Z5353,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),(R Z5784 u126 126),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3422,Z7309,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R (R (R Z7511 u24 24) u64 64) u88 88),(R u65 Z70 65)⟩,⟨(R Z1014 u24 24),Z4946,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1789,(R Z5490 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2591 49),(R Z6336 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z4101,(R (R Z7673 u24 24) u88 88),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1278,Z5024,Z1278,Z1278⟩,⟨Z1963,Z5594,Z1963,Z1963⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6736 u24 24) u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z543,Z4352,Z543,Z543⟩,⟨Z1412,(R Z5261 u106 106),Z1412,Z1412⟩,⟨Z2233,(R Z5703 u126 126),Z2233,Z2233⟩,⟨(R u60 Z3056 60),(R (R Z6979 u24 24) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4569,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 Z1528 93),Z5384,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R (R Z5817 u103 103) u106 106),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3496,Z7348,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,Z7553,(R u65 Z118 65)⟩,⟨(R u29 Z1044 29),Z4966,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1825,Z5517,Z1825,Z1825⟩,⟨(R u60 Z2648 60),(R (R Z6460 u24 24) u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u72 Z334 72),Z4219,Z7689,(R u72 Z334 72)⟩,⟨Z1332,(R Z5049 u126 126),Z1332,Z1332⟩,⟨Z2030,(R Z5615 u126 126),Z2030,Z2030⟩,⟨Z2872,Z6814,Z2872,Z2872⟩⟩,⟨⟨Z562,(R Z4442 u106 106),Z562,Z562⟩,⟨(R u60 Z1428 60),(R (R Z5285 u103 103) u106 106),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u44 Z2251 44),(R Z5727 u103 103),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7093,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z883,(R Z4614 u126 126),Z883,Z883⟩,⟨(R u93 Z1580 93),(R Z5413 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z5853,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3563,(R (R (R Z7411 u24 24) u80 80) u88 88),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3637,(R (R Z7452 u64 64) u80 80),(R u65 Z24 65)⟩,⟨Z959,Z4696,Z959,Z959⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5447 u106 106),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),(R (R Z6056 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u72 Z179 72),Z3880,(R (R Z7635 u24 24) u88 88),(R u72 Z179 72)⟩,⟨(R Z1143 u88 88),(R Z4989 u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1856,Z5547,Z1856,Z1856⟩,⟨Z2736,Z6548,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z440 65),Z4262,(R Z7747 u64 64),(R u65 Z440 65)⟩,⟨Z1360,Z5218,Z1360,Z1360⟩,⟨Z2073,(R Z5645 u126 126),Z2073,Z2073⟩,⟨(R u60 Z2957 60),Z6844,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z593,Z4516,Z593,Z593⟩,⟨(R Z1464 u124 124),(R Z5332 u103 103),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2313 109),(R Z5763 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3351,(R (R Z7235 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,(R (R Z7487 u64 64) u80 80),(R u1 Z42 1)⟩,⟨Z989,Z4931,Z989,Z989⟩,⟨Z1737,Z5468,Z1737,Z1737⟩,⟨(R u113 Z2556 113),Z6224,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z257,Z4078,(R (R Z7654 u24 24) u88 88),Z257⟩,⟨Z1190,Z5008,Z1190,Z1190⟩,⟨Z1937,(R (R Z5570 u106 106) u126 126),Z1937,Z1937⟩,⟨(R u63 Z2795 63),(R Z6628 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z512,Z4318,(R Z7811 u64 64),Z512⟩,⟨Z1393,Z5242,Z1393,Z1393⟩,⟨(R u44 Z2152 44),(R (R Z5680 u103 103) u106 106),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u60 Z3009 60),(R Z6880 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z4547 u126 126),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 Z1493 93),Z5363,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),(R Z5792 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3463,Z7316,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,Z7517,(R u1 Z90 1)⟩,⟨Z1024,Z4952,Z1024,Z1024⟩,⟨(R Z1812 u103 103),(R Z5497 u126 126),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4114 u126 126),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u78 Z293 78)⟩,⟨(R u93 Z1292 93),(R Z5030 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1972,(R Z5600 u103 103),Z1972,Z1972⟩,⟨Z2841,Z6774,Z2841,Z2841⟩⟩,⟨⟨Z547,(R Z4363 u126 126),Z547,Z547⟩,⟨Z1416,(R Z5266 u126 126),Z1416,Z1416⟩,⟨(R Z2238 u108 108),Z5711,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z7054,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z787,Z4574,Z787,Z787⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5391 u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2409 109),(R Z5823 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3506,Z7388,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R (R Z7567 u24 24) u88 88),(R u65 Z128 65)⟩,⟨(R u93 Z1082 93),Z4970,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1829 44),(R Z5524 u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2664,(R (R Z6480 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u72 Z380 72),(R Z4226 u106 106),(R Z7704 u64 64),(R u72 Z380 72)⟩,⟨Z1337,Z5197,Z1337,Z1337⟩,⟨Z2035,Z5620,Z2035,Z2035⟩,⟨Z2880,(R (R Z6820 u24 24) u88 88),Z2880,Z2880⟩⟩,⟨⟨Z566,Z4450,Z566,Z566⟩,⟨(R u60 Z1432 60),(R Z5293 u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u44 Z2255 44),(R Z5734 u106 106),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7110 u24 24) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z906,(R Z4632 u103 103),Z906,Z906⟩,⟨(R u93 Z1591 93),Z5421,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2507 113),(R (R Z5906 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3574,(R (R (R Z7425 u24 24) u80 80) u88 88),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3644,(R Z7459 u80 80),(R u65 Z28 65)⟩,⟨Z968,(R Z4714 u126 126),Z968,Z968⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5454,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2528 49),Z6092,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z183,Z3884,(R (R Z7640 u24 24) u88 88),Z183⟩,⟨Z1148,(R Z4994 u103 103),Z1148,Z1148⟩,⟨(R Z1866 u108 108),Z5553,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2752,(R Z6568 u64 64),Z2752,Z2752⟩⟩,⟨⟨(R Z455 u77 77),Z4272,(R Z7765 u64 64),(R Z455 u77 77)⟩,⟨Z1369,Z5226,Z1369,Z1369⟩,⟨(R Z2077 u103 103),Z5659,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u60 Z2962 60),Z6850,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4523 u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1470 29),Z5341,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),(R Z5769 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3357,(R Z7291 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3692,(R (R Z7502 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z997,Z4937,Z997,Z997⟩,⟨Z1761,Z5475,Z1761,Z1761⟩,⟨(R u49 Z2576 49),Z6276,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z276 72),Z4086,(R (R Z7658 u24 24) u88 88),(R u72 Z276 72)⟩,⟨Z1194,(R Z5014 u106 106),Z1194,Z1194⟩,⟨Z1946,(R Z5579 u126 126),Z1946,Z1946⟩,⟨(R u63 Z2805 63),Z6668,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z531,Z4327,(R Z7836 u64 64),Z531⟩,⟨Z1400,(R Z5250 u103 103),Z1400,Z1400⟩,⟨(R u44 Z2197 44),(R Z5687 u106 106),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6895,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z724,(R Z4558 u103 103),Z724,Z724⟩,⟨Z1500,(R Z5374 u103 103),Z1500,Z1500⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5798 u106 106),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3469,(R (R Z7333 u24 24) u88 88),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R Z7521 u64 64),(R u1 Z100 1)⟩,⟨Z1031,Z4956,Z1031,Z1031⟩,⟨(R Z1817 u103 103),Z5509,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),Z6428,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z320,Z4196,(R (R (R Z7681 u24 24) u64 64) u88 88),Z320⟩,⟨Z1307,(R Z5036 u106 106),Z1307,Z1307⟩,⟨Z1978,Z5604,Z1978,Z1978⟩,⟨(R Z2861 u64 64),(R Z6790 u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z554,(R Z4414 u126 126),Z554,Z554⟩,⟨(R u60 Z1420 60),Z5271,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u44 Z2243 44),(R Z5717 u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7082,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R Z803 u8 8) u14 14),(R Z4592 u103 103),(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨(R u29 Z1556 29),(R Z5398 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u44 Z2453 44),(R (R Z5830 u103 103) u126 126),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3527,(R (R (R Z7399 u24 24) u80 80) u88 88),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z161,Z3854,(R (R Z7572 u24 24) u88 88),Z161⟩,⟨Z1101,Z4974,Z1101,Z1101⟩,⟨(R u44 Z1833 44),Z5528,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2673,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2673,Z2673⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4231,Z7724,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1345,Z5202,Z1345,Z1345⟩,⟨Z2042,(R Z5626 u103 103),Z2042,Z2042⟩,⟨(R Z2890 u88 88),(R (R Z6825 u24 24) u88 88),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u44 Z572 44),Z4470,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨Z1442,Z5299,Z1442,Z1442⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z5741 u126 126),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z7117 u24 24) u64 64) u88 88),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z921,(R Z4652 u106 106),Z921,Z921⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5429 u126 126),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2511 113),Z5988,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3593,(R (R (R Z7430 u24 24) u80 80) u88 88),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R Z7441 u80 80),(R u1 Z12 1)⟩,⟨Z930,(R (R Z4667 u106 106) u126 126),Z930,Z930⟩,⟨Z1639,(R Z5436 u106 106),Z1639,Z1639⟩,⟨(R u113 Z2516 113),Z6012,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z166 u8 8),Z3873,(R (R (R Z7577 u24 24) u64 64) u88 88),(R Z166 u8 8)⟩,⟨Z1120,Z4981,Z1120,Z1120⟩,⟨(R u44 Z1838 44),Z5537,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2679 u124 124),Z6516,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4239,Z7735,(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1353,Z5211,Z1353,Z1353⟩,⟨(R Z2055 u8 8),(R Z5633 u106 106),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u113 Z2921 113),Z6830,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u44 Z578 44),Z4490,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1451,Z5316,Z1451,Z1451⟩,⟨(R u45 Z2297 45),(R Z5754 u106 106),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3323,(R Z7169 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,(R Z7466 u80 80),(R u65 Z34 65)⟩,⟨Z980,Z4924,Z980,Z980⟩,⟨Z1712,Z5459,Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z6184,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z191,Z4058,(R (R Z7646 u24 24) u88 88),Z191⟩,⟨(R Z1170 u24 24),(R Z5000 u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1871,(R Z5560 u103 103),Z1871,Z1871⟩,⟨Z2776,Z6596,Z2776,Z2776⟩⟩,⟨⟨Z488,(R Z4282 u103 103),Z7782,Z488⟩,⟨Z1382,(R Z5233 u126 126),Z1382,Z1382⟩,⟨(R u44 Z2138 44),Z5667,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6860,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4531,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),Z5347,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),(R Z5777 u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3385,(R Z7305 u80 80),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3732,(R (R Z7508 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z1005,Z4943,Z1005,Z1005⟩,⟨Z1786,(R Z5484 u103 103),Z1786,Z1786⟩,⟨(R u49 Z2588 49),(R Z6316 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4096 u106 106),(R (R Z7664 u24 24) u88 88),(R u72 Z285 72)⟩,⟨(R Z1199 u88 88),(R Z5021 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1954,(R Z5591 u106 106),Z1954,Z1954⟩,⟨(R (R Z2834 u103 103) u127 127),Z6704,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z539,(R Z4339 u103 103),(R Z7847 u64 64),Z539⟩,⟨Z1409,Z5258,Z1409,Z1409⟩,⟨Z2209,(R Z5696 u126 126),Z2209,Z2209⟩,⟨(R Z3051 u127 127),(R (R Z6973 u24 24) u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4566,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u29 Z1507 29),(R Z5380 u126 126),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z5807,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3489,Z7343,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3774,Z7536,(R u65 Z115 65)⟩,⟨(R Z1040 u88 88),Z4961,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1822,(R Z5514 u106 106),Z1822,Z1822⟩,⟨(R u60 Z2645 60),(R Z6448 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u72 Z329 72),Z4212,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u72 Z329 72)⟩,⟨Z1328,Z5043,Z1328,Z1328⟩,⟨Z1998,Z5611,Z1998,Z1998⟩,⟨Z2867,(R Z6805 u64 64),Z2867,Z2867⟩⟩,⟨⟨Z559,Z4431,Z559,Z559⟩,⟨Z1425,Z5280,Z1425,Z1425⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z5723 u126 126),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7089,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4602,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5406 u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z5843 u106 106),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3542,(R Z7408 u80 80),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R Z7447 u80 80),(R u65 Z21 65)⟩,⟨Z934,(R Z4686 u126 126),Z934,Z934⟩,⟨(R Z1655 u80 80),(R Z5441 u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2521 113),(R Z6028 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3877,(R Z7631 u64 64),(R u72 Z174 72)⟩,⟨Z1139,Z4985,Z1139,Z1139⟩,⟨Z1850,(R Z5544 u106 106),Z1850,Z1850⟩,⟨(R u113 Z2713 113),(R Z6532 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4248 u126 126),Z7742,(R u1 Z421 1)⟩,⟨Z1357,(R Z5215 u106 106),Z1357,Z1357⟩,⟨Z2070,Z5639,Z2070,Z2070⟩,⟨Z2946,Z6840,Z2946,Z2946⟩⟩,⟨⟨(R u44 Z583 44),Z4496,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1461 u124 124),Z5323,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2305 45),(R Z5759 u126 126),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3333,(R (R Z7227 u24 24) u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R Z7480 u80 80),(R u1 Z39 1)⟩,⟨Z985,Z4928,Z985,Z985⟩,⟨Z1734,(R Z5465 u103 103),Z1734,Z1734⟩,⟨(R u113 Z2553 113),Z6212,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4070,(R (R Z7650 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1174,(R Z5005 u106 106),Z1174,Z1174⟩,⟨Z1924,(R Z5566 u106 106),Z1924,Z1924⟩,⟨(R Z2785 u126 126),Z6613,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z499,Z4294,(R Z7796 u64 64),Z499⟩,⟨Z1388,(R Z5239 u103 103),Z1388,Z1388⟩,⟨(R u44 Z2149 44),Z5675,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u60 Z3003 60),Z6874,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u78 Z715 78),Z4536,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u93 Z1489 93),(R Z5356 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),(R (R Z5789 u103 103) u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3427,Z7311,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,Z7512,(R u65 Z71 65)⟩,⟨Z1017,Z4947,Z1017,Z1017⟩,⟨Z1799,(R (R Z5492 u106 106) u126 126),Z1799,Z1799⟩,⟨(R u113 Z2602 113),(R (R Z6345 u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z289 72),Z4102,(R (R Z7674 u24 24) u88 88),(R u72 Z289 72)⟩,⟨(R u93 Z1281 93),Z5025,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1966,(R Z5596 u126 126),Z1966,Z1966⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z6752 u24 24) u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z544,Z4354,Z544,Z544⟩,⟨Z1413,Z5262,Z1413,Z1413⟩,⟨Z2235,Z5708,Z2235,Z2235⟩,⟨(R u60 (R u44 Z3060 44) 60),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R Z776 u77 77),Z4570,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5385,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R (R Z5818 u103 103) u106 106),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3498,Z7351,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3811,Z7555,(R u65 Z125 65)⟩,⟨(R u93 Z1070 93),Z4967,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1826 44),Z5521,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2651,(R (R Z6464 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨Z340,Z4220,(R Z7696 u64 64),Z340⟩,⟨Z1333,(R Z5052 u126 126),Z1333,Z1333⟩,⟨Z2031,(R Z5617 u103 103),Z2031,Z2031⟩,⟨Z2874,(R Z6817 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z563,(R Z4443 u106 106),Z563,Z563⟩,⟨(R u60 Z1429 60),(R Z5287 u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R (R Z5730 u103 103) u126 126),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7107 u24 24) u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z894,(R Z4615 u126 126),Z894,Z894⟩,⟨(R u93 Z1581 93),Z5418,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2490 49),(R Z5855 u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3564,(R (R Z7422 u64 64) u80 80),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R Z7453 u80 80),(R u65 Z25 65)⟩,⟨Z960,(R Z4702 u126 126),Z960,Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5449,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),Z6060,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3881,(R (R Z7637 u24 24) u88 88),(R u72 Z180 72)⟩,⟨(R Z1144 u88 88),Z4991,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1860,(R Z5549 u126 126),Z1860,Z1860⟩,⟨Z2748,Z6556,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z441 65),Z4266,Z7754,(R u65 Z441 65)⟩,⟨Z1362,(R Z5220 u126 126),Z1362,Z1362⟩,⟨(R u72 Z2074 72),(R Z5648 u126 126),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u60 Z2958 60),Z6845,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z594,Z4518,Z594,Z594⟩,⟨(R Z1465 u124 124),Z5334,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2314 109),(R Z5764 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3352,(R (R (R Z7237 u24 24) u64 64) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3689,(R (R Z7489 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z991,Z4932,Z991,Z991⟩,⟨Z1754,Z5469,Z1754,Z1754⟩,⟨(R u113 Z2557 113),(R (R Z6248 u24 24) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z266,Z4080,(R (R Z7655 u24 24) u88 88),Z266⟩,⟨Z1191,(R Z5010 u126 126),Z1191,Z1191⟩,⟨Z1940,Z5572,Z1940,Z1940⟩,⟨(R u63 Z2796 63),Z6656,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z518,Z4322,(R Z7814 u64 64),Z518⟩,⟨Z1394,Z5243,Z1394,Z1394⟩,⟨Z2156,(R Z5681 u103 103),Z2156,Z2156⟩,⟨(R u63 Z3012 63),(R Z6882 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R Z4548 u126 126),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1495 93),(R Z5366 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),(R (R Z5794 u103 103) u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3464,Z7317,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,Z7518,(R u1 Z91 1)⟩,⟨Z1025,Z4953,Z1025,Z1025⟩,⟨(R Z1813 u103 103),Z5499,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2612 113),Z6408,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,(R Z4115 u126 126),(R (R Z7678 u24 24) u88 88),Z300⟩,⟨(R u93 Z1293 93),(R Z5031 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1973,(R Z5601 u106 106),Z1973,Z1973⟩,⟨Z2843,(R Z6778 u64 64),Z2843,Z2843⟩⟩,⟨⟨Z548,Z4378,Z548,Z548⟩,⟨(R u60 Z1417 60),Z5268,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2239 u108 108),Z5712,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 Z3067 60),Z7060,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z796,Z4576,Z796,Z796⟩,⟨Z1553,(R Z5392 u103 103),Z1553,Z1553⟩,⟨(R u109 Z2412 109),(R Z5824 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3508,Z7389,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3827,(R (R Z7568 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R u93 Z1083 93),(R Z4971 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1830,(R Z5525 u106 106),Z1830,Z1830⟩,⟨Z2666,(R (R Z6484 u24 24) u88 88),Z2666,Z2666⟩⟩,⟨⟨(R u72 Z383 72),(R Z4227 u106 106),(R Z7711 u64 64),(R u72 Z383 72)⟩,⟨Z1341,Z5198,Z1341,Z1341⟩,⟨Z2036,Z5621,Z2036,Z2036⟩,⟨Z2883,(R (R Z6821 u24 24) u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u44 Z569 44),Z4452,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u60 Z1433 60),(R Z5294 u106 106),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u60 (R u44 Z2256 44) 60),(R (R Z5736 u106 106) u126 126),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3310,(R (R Z7112 u24 24) u88 88),Z3310,Z3310⟩⟩,⟨⟨Z907,(R (R Z4643 u103 103) u126 126),Z907,Z907⟩,⟨(R u93 Z1593 93),(R Z5424 u106 106),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z5964,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3575,(R (R (R Z7426 u24 24) u80 80) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3645,(R (R Z7460 u64 64) u80 80),(R u65 Z29 65)⟩,⟨Z969,(R Z4715 u126 126),Z969,Z969⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5455,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2529 49),Z6096,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z184 72),Z3885,(R (R Z7641 u24 24) u88 88),(R u72 Z184 72)⟩,⟨Z1160,(R Z4995 u106 106),Z1160,Z1160⟩,⟨Z1867,Z5554,Z1867,Z1867⟩,⟨Z2754,Z6572,Z2754,Z2754⟩⟩,⟨⟨Z459,Z4276,(R Z7767 u64 64),Z459⟩,⟨Z1375,(R Z5227 u103 103),Z1375,Z1375⟩,⟨Z2083,Z5663,Z2083,Z2083⟩,⟨Z2965,Z6853,Z2965,Z2965⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4526 u106 106),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1473 29),Z5342,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R Z5770 u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3359,(R Z7293 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R (R Z7503 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z998,Z4939,Z998,Z998⟩,⟨(R Z1762 u106 106),Z5476,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2578 49),Z6288,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u72 Z277 72),Z4088,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u72 Z277 72)⟩,⟨(R Z1195 u88 88),Z5015,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1947,(R Z5582 u126 126),Z1947,Z1947⟩,⟨(R u63 Z2807 63),Z6673,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z534,Z4328,(R Z7839 u64 64),Z534⟩,⟨Z1403,(R Z5251 u106 106),Z1403,Z1403⟩,⟨(R u44 Z2198 44),(R Z5688 u106 106),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z6934 u24 24) u80 80) u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z729,(R Z4559 u103 103),Z729,Z729⟩,⟨(R u29 Z1501 29),(R Z5375 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,(R (R Z5800 u106 106) u126 126),Z2382,Z2382⟩,⟨Z3470,(R (R Z7338 u24 24) u88 88),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,Z7522,(R u1 Z101 1)⟩,⟨Z1035,Z4957,Z1035,Z1035⟩,⟨Z1818,Z5510,Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z6432,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z321 u8 8),Z4198,(R (R Z7682 u24 24) u88 88),(R Z321 u8 8)⟩,⟨Z1309,(R Z5037 u106 106),Z1309,Z1309⟩,⟨Z1983,(R Z5606 u126 126),Z1983,Z1983⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z6792 u64 64) u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z555,Z4422,Z555,Z555⟩,⟨Z1421,Z5272,Z1421,Z1421⟩,⟨(R u44 Z2244 44),(R Z5718 u106 106),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7083 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4595 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5399 u106 106),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2459 u64 64),(R (R Z5833 u103 103) u126 126),(R Z2459 u64 64),(R Z2459 u64 64)⟩,⟨Z3528,(R Z7400 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3860,(R (R Z7573 u24 24) u88 88),(R Z162 u8 8)⟩,⟨Z1102,Z4975,Z1102,Z1102⟩,⟨Z1834,Z5532,Z1834,Z1834⟩,⟨(R Z2675 u124 124),Z6496,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4232,(R Z7726 u64 64),(R (R u72 Z401 72) u80 80)⟩,⟨Z1347,Z5203,Z1347,Z1347⟩,⟨Z2044,(R Z5627 u103 103),Z2044,Z2044⟩,⟨(R Z2891 u88 88),(R (R Z6826 u24 24) u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z573,Z4475,Z573,Z573⟩,⟨Z1444,(R Z5301 u126 126),Z1444,Z1444⟩,⟨(R u44 Z2260 44),Z5743,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R (R Z3314 u126 126) u127 127),Z7120,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z922,(R Z4655 u106 106),Z922,Z922⟩,⟨(R Z1629 u64 64),Z5432,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2512 113),Z5992,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3596,(R (R (R Z7431 u24 24) u80 80) u88 88),Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33193 ok33193)
