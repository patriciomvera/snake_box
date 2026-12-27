import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s33479 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 135249057988616) (lf 57349)) (node (lf 3020201997) (lf 1144026468625399884) (lf 3020201997) (lf 3020201997)) (node (lf 5436416009) (lf 7896026214343152943150) (lf 5436416009) (lf 5436416009)) (node (lf 136905372803303) (lf 1130538755527983112) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 4899282953) (lf 3187075) (lf 8560036925811680657422) (lf 4899282953)) (node (lf 64324987297813) (lf 9150359765465805717532) (lf 64324987297813) (lf 64324987297813)) (node (lf 131955422757064) (lf 138550545711156) (lf 131955422757064) (lf 131955422757064)) (node (lf 1080995317913796782) (lf 1130531059751780372) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 46732801187861) (lf 139651063988264) (lf 114360215797796) (lf 46732801187861)) (node (lf 136901614297269) (lf 864791188308672552) (lf 136901614297269) (lf 136901614297269)) (node (lf 12691900407449786155080) (lf 8855355995265201438784) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 9298262528114529304756) (lf 891820488761327684) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 303139) (lf 12214362166) (lf 303139) (lf 303139)) (node (lf 17114325175) (lf 7895990184446622285868) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 138552693194836) (lf 1876163) (lf 1876163)) (node (lf 114852565098911132447113276) (lf 5460875831733246869512) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597587) (lf 3293511) (lf 81373255860236) (lf 1597587)) (node (lf 3154468879) (lf 16912769148) (lf 3154468879) (lf 3154468879)) (node (lf 1044945627757707400) (lf 7896125293534955274286) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906726059) (lf 891797947766325260) (lf 15906726059) (lf 15906726059))) (node (node (lf 3020136461) (lf 878296495806578716) (lf 134149948997646) (lf 3020136461)) (node (lf 9002839869819446395028) (lf 7527172387765978988572) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327135043605) (lf 9372080995515052818484) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107217) (lf 1044920335768289302) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 188435) (lf 810743601377476654) (lf 130853024677926) (lf 188435)) (node (lf 1548443) (lf 1080969471201902632) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 7896125307828606435400) (lf 2056395) (lf 2056395)) (node (lf 140204444672183) (lf 1044943975603830854) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1026919682631049378) (lf 12886237248) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1613893) (lf 7527136367765052981292) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 139654889193596) (lf 7047258149) (lf 7047258149)) (node (lf 9408965512754617893054) (lf 7231790284410349322248) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 7674674273965792755724) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 1117010368419266646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827885064449117683724) (lf 9371909855430677545006) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057873069) (lf 738675560569667598) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828892453707908) (lf 1080953531236483100) (lf 130851816718356) (lf 918828892453707908)) (node (lf 135802505339063) (lf 9372062967922403770396) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839052823) (lf 7896125297933001785398) (lf 5839052823) (lf 5839052823)) (node (lf 16309182643) (lf 1071946881670430756) (lf 16309182643) (lf 16309182643))) (node (node (lf 3825393673) (lf 1116988376039227438) (lf 8560181070686570725444) (lf 3825393673)) (node (lf 4362575901) (lf 1117004865827602472) (lf 4362575901) (lf 4362575901)) (node (lf 16980386013) (lf 9150548940839411433544) (lf 16980386013) (lf 16980386013)) (node (lf 9372058511608756486326) (lf 16846028880) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 8486322024707295297670) (lf 13423108168) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670170696942895236) (lf 8265060173910305767468) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 9298239994716249522262) (lf 15369543845) (lf 15369543845)) (node (lf 3375389) (lf 8560027915313891016712) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764917767) (lf 3260781) (lf 129751768203276) (lf 4764917767)) (node (lf 925737) (lf 1144050657881211000) (lf 925737) (lf 925737)) (node (lf 8707854107422429315212) (lf 7822320306140008218676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855504637150434525356) (lf 16845488142) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 106505) (lf 107215269134376) (lf 8707908120375079010326) (lf 106505)) (node (lf 31339772813353) (lf 918829986595848232) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120885333) (lf 9150593966940080570422) (lf 8120885333) (lf 8120885333)) (node (lf 139104664576181) (lf 1130537658029604902) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537312397) (lf 963869287243235380) (lf 129756331606096) (lf 10537312397)) (node (lf 16980091053) (lf 1008923970718318632) (lf 16980091053) (lf 16980091053)) (node (lf 17114603743) (lf 138552156323916) (lf 17114603743) (lf 17114603743)) (node (lf 136905708437688) (lf 1130538762775740532) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 57727112224777) (lf 954875282128011340) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 8265105209906579554348) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 747682759421771784) (lf 15638257831) (lf 15638257831)) (node (lf 3309861) (lf 8560172030501967134728) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 6124958620587021942796) (lf 1138821)) (node (lf 95119232770189) (lf 14362632278) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147973) (lf 105564793733166) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 1130481581190922252) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 109960357789828) (lf 3416479) (lf 8781478919489890746382) (lf 109960357789828)) (node (lf 101716973740197) (lf 95667980976156) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839167571) (lf 9150539922645040398388) (lf 5839167571) (lf 5839167571)) (node (lf 1974385) (lf 1130538756333289492) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283283) (lf 864785697394393132) (lf 130852890460196) (lf 117110136283283)) (node (lf 136351858475188) (lf 954863182198259752) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827037) (lf 136352327729216) (lf 1827037) (lf 1827037)) (node (lf 69827109511271) (lf 1130531062973005892) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1351843) (lf 963870381587324982) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 7527082324569524437036) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 136353804124246) (lf 1892547) (lf 1892547)) (node (lf 1139548161054572732) (lf 6789041405042750504968) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1409359877) (lf 3457357) (lf 7674521151578461880332) (lf 1409359877)) (node (lf 4228243471) (lf 17046683715) (lf 4228243471) (lf 4228243471)) (node (lf 15772262603) (lf 117659421818926) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1062934733606715404) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049483) (lf 819740898585133084) (lf 7674521155976508391444) (lf 95118293049483)) (node (lf 31339772698647) (lf 112160655638556) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206597) (lf 7822284278442500816950) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507124990184) (lf 1130537656955863062) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5838921751) (lf 900827139535339566) (lf 9002902921859335503928) (lf 5838921751)) (node (lf 1564827) (lf 13422362664) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 117661166649416) (lf 6510321749) (lf 6510321749)) (node (lf 140204310421719) (lf 1071965573368102982) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1368103) (lf 963875884313002048) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 8855301941074556616748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 9371909876321398472788) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 9002677715489687502856) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 7305793435686459179020) (lf 11074183301)) (node (lf 385065) (lf 1117015865977405536) (lf 385065) (lf 385065)) (node (lf 114912724082885) (lf 9150666020136072118318) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091621) (lf 891797947900542990) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95667109314694) (lf 1134996726765027356) (lf 6789149499130388987926) (lf 95667109314694)) (node (lf 100617327796375) (lf 819749693805658152) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164807) (lf 117659958689846) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867093) (lf 882796796832153638) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 172041) (lf 1144009973803499566) (lf 127556503011396) (lf 172041)) (node (lf 8389107765) (lf 14362001448) (lf 8389107765) (lf 8389107765)) (node (lf 14832803997) (lf 9298167929425630068808) (lf 14832803997) (lf 14832803997)) (node (lf 8121147497) (lf 1130537662458789992) (lf 8121147497) (lf 8121147497))) (node (node (lf 57727112241189) (lf 963880282359513160) (lf 57727112241189) (lf 57727112241189)) (node (lf 98531217821732469624815622) (lf 116559775957036) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 9372081019704308629600) (lf 7986815079) (lf 7986815079)) (node (lf 3490077) (lf 7674593206973476683784) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208302727) (lf 3244399) (lf 8781316789903305113614) (lf 11208302727)) (node (lf 3691421747) (lf 774704900767809564) (lf 3691421747) (lf 3691421747)) (node (lf 62128917192781) (lf 9298059832039456702516) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1130493676355878932) (lf 1957999) (lf 1957999))) (node (node (lf 1225023080049508360) (lf 112163272884264) (lf 134150485868566) (lf 1225023080049508360)) (node (lf 3825655849) (lf 1008901980485435432) (lf 3825655849) (lf 3825655849)) (node (lf 8120885321) (lf 9372062982216054931510) (lf 8120885321) (lf 8120885321)) (node (lf 139104933028021) (lf 882806692436803640) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8117414155484147122316) (lf 1080971125033140276) (lf 9003074085033454960744) (lf 8117414155484147122316)) (node (lf 532543) (lf 1144031961552699432) (lf 532543) (lf 532543)) (node (lf 1585320401457348688) (lf 9150548943038434689100) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 2056315) (lf 5460866824533992112136) (lf 2056315) (lf 2056315))) (node (node (lf 57728185999369) (lf 963882483530252364) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874311) (lf 9371909854331165917228) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 1130511267736879112) (lf 16577781959) (lf 16577781959)) (node (lf 3227943) (lf 8560181037701221892104) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 7674485122781442850828) (lf 1138823)) (node (lf 846771849111306380) (lf 15033983072) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595147913) (lf 7822320302841473335342) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117024664621465828) (lf 738675560435449868) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1006739467) (lf 3359103) (lf 8781541969884674048014) (lf 1006739467)) (node (lf 103916265447573) (lf 7527082315773431414812) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309215443) (lf 9150548929844295155764) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 747682760361295894) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136283269) (lf 11543273516) (lf 107763280150566) (lf 117110136283269)) (node (lf 499763) (lf 1116992771199516712) (lf 499763) (lf 499763)) (node (lf 1810587) (lf 8855401031261475225664) (lf 1810587) (lf 1810587)) (node (lf 69826975260727) (lf 1130534361507938372) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 29140078370853) (lf 1116992774085738550) (lf 29140078370853) (lf 29140078370853)) (node (lf 565315) (lf 7527091331768779194412) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 136354475212896) (lf 1925283) (lf 1925283)) (node (lf 14093884496544902529118) (lf 8559928836122088685576) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 6789140486433576091660) (lf 2483134469)) (node (lf 131403384971407) (lf 1080980466318344259) (lf 131403384971407) (lf 131403384971407)) (node (lf 1679437) (lf 138550143057966) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 1098963530625744908) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112710479093893) (lf 918841536836894748) (lf 8707601874500905631764) (lf 112710479093893)) (node (lf 93694038668630720082395158) (lf 116558702215196) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 990909030104334484) (lf 9298023804341949300790) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 132506990739664) (lf 747687708499165220) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 100065692762246) (lf 13087653934) (lf 9076734934150581715000) (lf 100065692762246)) (node (lf 2056371) (lf 1080973869248479272) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 138551887888456) (lf 6241820749) (lf 6241820749)) (node (lf 140204310323383) (lf 13288824902) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88859811120685952352403462) (lf 1116999922857476160) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840344261) (lf 7896107278036934131756) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 9298239993616737894484) (lf 16443580645) (lf 16443580645)) (node (lf 3547567) (lf 7231799291609604079624) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3195235) (lf 8560181039900245147660) (lf 1105927)) (node (lf 4362444841) (lf 1117024662070427760) (lf 4362444841) (lf 4362444841)) (node (lf 130306155323589) (lf 8264961099116549947444) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091565) (lf 1130531059349127182) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11678113926) (lf 1144021518205829148) (lf 8560117995003019984918) (lf 11678113926)) (node (lf 7010591510958326464662) (lf 11543085096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116066455) (lf 138550679928886) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434676557187077582389332) (lf 936839992360697894) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1286299) (lf 900818886352986164) (lf 9076734941847163109446) (lf 1286299)) (node (lf 12953559221) (lf 16912449576) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 9298276015816687157320) (lf 1826911) (lf 1826911)) (node (lf 66528306077753) (lf 1130534364192292972) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 31338833174537) (lf 1117002666804314179) (lf 31338833174537) (lf 31338833174537)) (node (lf 127007083520135) (lf 136350985551916) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927751) (lf 698136016694919176) (lf 7449927751) (lf 7449927751)) (node (lf 3440927) (lf 7231952413996934955016) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3195253) (lf 7674521152677973508110) (lf 13355835527)) (node (lf 12282388627) (lf 10469310492) (lf 12282388627) (lf 12282388627)) (node (lf 7583965257) (lf 7896125296833490157620) (lf 7583965257) (lf 7583965257)) (node (lf 132507192090799) (lf 1130504671472320532) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14161191059) (lf 116561319460904) (lf 8707610890496253411364) (lf 14161191059)) (node (lf 66524816023605) (lf 864790088797028392) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120967253) (lf 7822320312737077985344) (lf 8120967253) (lf 8120967253)) (node (lf 139104664461525) (lf 1044936279022436408) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 157236471513102) (lf 1144013272338382900) (lf 135255500439656) (lf 157236471513102)) (node (lf 8523341879) (lf 1117024657037197352) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 9371954907919625748556) (lf 843877) (lf 843877)) (node (lf 2089211) (lf 6789032397843495747592) (lf 2089211) (lf 2089211))) (node (node (lf 11611234443) (lf 1117004868713644108) (lf 11611234443) (lf 11611234443)) (node (lf 57729259986953) (lf 9372026947921477763116) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1130517864806744072) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 114358336749576) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 6051198665889813790732) (lf 1204363)) (node (lf 8707709974640019669132) (lf 16643981347) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 9150485876150976970798) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117024664621449416) (lf 828747552983023628) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 13624270987) (lf 3506559) (lf 127552879132686) (lf 13624270987)) (node (lf 134702322458773) (lf 100066027552796) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820693) (lf 9371954894725486215220) (lf 6241820693) (lf 6241820693)) (node (lf 7584194665) (lf 882790749182656534) (lf 7584194665) (lf 7584194665))) (node (node (lf 954862087049461892) (lf 1135001675037114412) (lf 114360350015526) (lf 954862087049461892)) (node (lf 11585104751533025017898) (lf 12885426216) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1826971) (lf 9372062987713613070400) (lf 1826971) (lf 1826971)) (node (lf 136905775538391) (lf 13154345028) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 99517413499013) (lf 1144021519950659638) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 9150404810258172526636) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 138554572243056) (lf 1876069) (lf 1876069)) (node (lf 1148555360443678942) (lf 5534689829625983565832) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 7231871351402665394188) (lf 4630814725)) (node (lf 1071961176664260774) (lf 1144030862041055299) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928820162573) (lf 9150539919346505515054) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 16845471756) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918820095354028164) (lf 954852741669879836) (lf 7674728321559367811092) (lf 918820095354028164)) (node (lf 93696104730989123407757334) (lf 138548935098396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653250196) (lf 8265042165009354391606) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443662547) (lf 891802896575283236) (lf 16443662547) (lf 16443662547))) (node (node (lf 117659959222406) (lf 1008901984982138926) (lf 129754720993336) (lf 117659959222406)) (node (lf 9224227824150015983770) (lf 13690830888) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 9298113886230101524552) (lf 6241755165) (lf 6241755165)) (node (lf 9372063017957968363702) (lf 1071971070926241872) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 819750800901554310) (lf 1144019869408149568) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125908377247941) (lf 9298059827641410191404) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 9372081013107238862932) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 9076473698983914684424) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543626759) (lf 3178857) (lf 9002947933666353479692) (lf 1543626759)) (node (lf 7583834157) (lf 1144046259834699888) (lf 7583834157) (lf 7583834157)) (node (lf 130305886822541) (lf 8855301945472603127860) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 1130534357884059662) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5435940877) (lf 107214061027368) (lf 7674737329858134196246) (lf 5435940877)) (node (lf 9076653869361651826838) (lf 1080958476085461032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108003719927611542) (lf 8265105215404137693238) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104933028083) (lf 1062940781927301158) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1279055281468375052) (lf 12080930868) (lf 134153707094086) (lf 1279055281468375052)) (node (lf 12685058221) (lf 1080980466318344232) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 117661435084876) (lf 8523604055) (lf 8523604055)) (node (lf 136905775456441) (lf 1130537662861443182) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2751766537) (lf 1144024264971190339) (lf 2751766537) (lf 2751766537)) (node (lf 1035937878814244998) (lf 8265096202707324796972) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 698140414741495816) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 9002839845076273135624) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 6125057700878335901710) (lf 7305658333200028598407)) (node (lf 29140480991253) (lf 6715389547731715719196) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178579145) (lf 117659824472116) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203773485231) (lf 1130512368053829652) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 131954482479144) (lf 9002839860469435924516) (lf 1220629)) (node (lf 4362543145) (lf 963869282075574312) (lf 4362543145) (lf 4362543145)) (node (lf 8120967241) (lf 9298059838636526469184) (lf 8120967241) (lf 8120967241)) (node (lf 9298276040563618513108) (lf 1130537659237564472) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1835164) (lf 900819991971561526) (lf 135256305746036) (lf 1835164)) (node (lf 12953575607) (lf 1144052852273938472) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 9372081008709192351820) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050675347548) (lf 8559919828922833928200) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8633859947400709554314) (lf 1135019264605519939) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047028805) (lf 7379508373079091216430) (lf 7047028805) (lf 7047028805)) (node (lf 108807456308923179341512744) (lf 1071941932593037320) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3359031) (lf 9003074032256896827400) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 5460875833932270125068) (lf 286725)) (node (lf 7315234853) (lf 14227767363) (lf 7315234853) (lf 7315234853)) (node (lf 57729796874249) (lf 8264961095818015064110) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404873) (lf 10402988040) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 4899282953) (lf 3219847) (lf 8781397854696597929998) (lf 4899282953)) (node (lf 93091568025198314593337380) (lf 9371720694350722990108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 131956429430988) (lf 139650057355316) (lf 131956429430988) (lf 131956429430988)) (node (lf 1144046262788374702) (lf 1130533258775068692) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 83418980840616371454885892) (lf 783720904101576748) (lf 8707908128071660404772) (lf 83418980840616371454885892)) (node (lf 136902151184567) (lf 900819985864507432) (lf 136902151184567) (lf 136902151184567)) (node (lf 778333) (lf 116561118134336) (lf 778333) (lf 778333)) (node (lf 9298276040562678857908) (lf 1130512371275055172) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 319523) (lf 954863187500105782) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 8264925065921484406828) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 139652204838996) (lf 1876131) (lf 1876131)) (node (lf 139104664527037) (lf 5534662808028219293704) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 6051207673089068548108) (lf 7158066364012550996100)) (node (lf 4228243495) (lf 16912449603) (lf 4228243495) (lf 4228243495)) (node (lf 1044949476249747592) (lf 8855355985369596788782) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943819) (lf 936833944040112140) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167620109) (lf 783715955829489692) (lf 135249460641806) (lf 5167620109)) (node (lf 9002857884217955877012) (lf 109961632350236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470319301) (lf 7379562420672666271798) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192074449) (lf 1130531059885998102) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 188423) (lf 819750800632234030) (lf 134151559610406) (lf 188423)) (node (lf 2056381) (lf 1116998268757737512) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 8855355999663247949896) (lf 1663131) (lf 1663131)) (node (lf 136905775440087) (lf 1130531063107223622) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1026915284114751620) (lf 12885450816) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 46734412161093) (lf 105564659515436) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 8265105231896812109908) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 7674512142180183867400) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3375457) (lf 9002839847275296391180) (lf 10000375941)) (node (lf 385069) (lf 1135024762163740739) (lf 385069) (lf 385069)) (node (lf 100344827939109294114947084) (lf 8855446057362144362542) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 747682759824424974) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1171471) (lf 1080949679992627228) (lf 134150351650836) (lf 1171471)) (node (lf 101717107859607) (lf 9372080982320913285148) (lf 101717107859607) (lf 101717107859607)) (node (lf 7986667543) (lf 8265060179407863906358) (lf 7986667543) (lf 7986667543)) (node (lf 9224480056519836713138) (lf 16845668388) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 188425) (lf 1116999921649516590) (lf 108864805060676) (lf 188425)) (node (lf 8389140541) (lf 1135019264605519912) (lf 8389140541) (lf 8389140541)) (node (lf 15101304989) (lf 9298122893429356281928) (lf 15101304989) (lf 15101304989)) (node (lf 2039929) (lf 1130533264412213352) (lf 2039929) (lf 2039929))) (node (node (lf 2751782949) (lf 13422362691) (lf 2751782949) (lf 2751782949)) (node (lf 8412670172895966150788) (lf 9150503889449974857772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041038983332) (lf 9372026971011221946454) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391773) (lf 8707601867903835865096) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4765048839) (lf 3309933) (lf 130851279847436) (lf 4765048839)) (node (lf 925761) (lf 1144052854756982908) (lf 925761) (lf 925761)) (node (lf 8707854109071898083468) (lf 7896107282434980642868) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007368015970476) (lf 698140415546802196) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5435924489) (lf 109964249595944) (lf 127553416003606) (lf 5435924489)) (node (lf 3825655861) (lf 11677319208) (lf 3825655861) (lf 3825655861)) (node (lf 712789) (lf 9371954895824997842998) (lf 712789) (lf 712789)) (node (lf 134706483601589) (lf 1107976778201088038) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12684861589) (lf 1008905283517022260) (lf 130855843250256) (lf 12684861589)) (node (lf 16980091037) (lf 1080981565829988392) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 139651667968076) (lf 17114587351) (lf 17114587351)) (node (lf 1121531563521933496) (lf 16846323828) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3825541129) (lf 954875276826345539) (lf 3825541129) (lf 3825541129)) (node (lf 4899528773) (lf 8855401020266358947884) (lf 4899528773) (lf 4899528773)) (node (lf 16577847527) (lf 1130494775062216712) (lf 16577847527) (lf 16577847527)) (node (lf 3326245) (lf 8707745983091911983112) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 6789041407241773760524) (lf 1204357)) (node (lf 130303739125925) (lf 14362001475) (lf 130303739125925) (lf 130303739125925)) (node (lf 110514274869385) (lf 8855301942174068244526) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835899593) (lf 698139315498287116) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 109960357789828) (lf 3441021) (lf 9076626824669780443150) (lf 109960357789828)) (node (lf 101716973740181) (lf 8264925057125391384604) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430150867) (lf 9298113875234985246772) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 9933119508) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99516339626117) (lf 900827139401121836) (lf 134151425392676) (lf 99516339626117)) (node (lf 136352328261814) (lf 963870381587218472) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810643) (lf 138551351017536) (lf 1810643) (lf 1810643)) (node (lf 69827109511255) (lf 1062957274601717828) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1368227) (lf 1008906383028650038) (lf 1368227) (lf 1368227)) (node (lf 12953575609) (lf 98967589650476) (lf 12953575609) (lf 12953575609)) (node (lf 1892515) (lf 138552827412566) (lf 1892515) (lf 1892515)) (node (lf 1139548160517701820) (lf 7231763262812585050120) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 2483101701) (lf 3490125) (lf 9076473701182937939980) (lf 2483101701)) (node (lf 7449468943) (lf 17047249022) (lf 7449468943) (lf 7449468943)) (node (lf 13758980235) (lf 123156980039726) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930667) (lf 1130533258238197772) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112710479093899) (lf 878307490923020316) (lf 8559964871516177481748) (lf 112710479093899)) (node (lf 65424767508519) (lf 7822338307344378200092) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330671253) (lf 8265006136212335362102) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587536) (lf 1130538756467507222) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5838921751) (lf 918829992434565166) (lf 9076689898154307928120) (lf 5838921751)) (node (lf 2056383) (lf 954873077803057192) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 123158724870216) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421687) (lf 1130534361642156102) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 30239724216359) (lf 963875879145463872) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 7527172396562072010796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 9150593983432754987092) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 81372987424776) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 8560172032700990390284) (lf 13221666949)) (node (lf 532527) (lf 1135030262339436640) (lf 532527) (lf 532527)) (node (lf 130306155323595) (lf 7084369478396991160372) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057823949) (lf 1130512367651176462) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9597698182) (lf 1134992876326379548) (lf 91269531746326) (lf 9597698182)) (node (lf 135801968418967) (lf 864785690750451752) (lf 135801968418967) (lf 135801968418967)) (node (lf 118211661586583) (lf 123157516910646) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867061) (lf 1130511269750145062) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 466965) (lf 819754099167117364) (lf 129755526299716) (lf 466965)) (node (lf 4094009373) (lf 15033172008) (lf 4094009373) (lf 4094009373)) (node (lf 16980353229) (lf 9371954905720602493000) (lf 16980353229) (lf 16980353229)) (node (lf 66528440295481) (lf 1130538761970434152) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3825541159) (lf 963880277192015939) (lf 3825541159) (lf 3825541159)) (node (lf 12027736550504384708614) (lf 117659287601196) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 9372081032898448162936) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 8560036922513145774088) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355786375) (lf 3285391) (lf 6124994650483552600078) (lf 13355786375)) (node (lf 12282405043) (lf 810733698323644444) (lf 12282405043) (lf 12282405043)) (node (lf 6510223437) (lf 9371846808334429126708) (lf 6510223437) (lf 6510223437)) (node (lf 69826572574767) (lf 747682760227078164) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1543675923) (lf 1597480) (lf 135249997512726) (lf 1543675923)) (node (lf 8120639543) (lf 1080959575597105192) (lf 8120639543) (lf 8120639543)) (node (lf 712777) (lf 9372080996614564446262) (lf 712777) (lf 712777)) (node (lf 136905641205973) (lf 1130511270958104632) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 157234323701774) (lf 1116991674574110772) (lf 129757942218856) (lf 157234323701774)) (node (lf 8523358271) (lf 1080987063388209192) (lf 8523358271) (lf 8523358271)) (node (lf 15101321425) (lf 9298122895628379537484) (lf 15101321425) (lf 15101321425)) (node (lf 1024123) (lf 5534653800828964536328) (lf 1024123) (lf 1024123))) (node (node (lf 1400875) (lf 1008918477656555596) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 8855446056262632734764) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 891797947497889800) (lf 16577781927) (lf 16577781927)) (node (lf 3260711) (lf 108860778528776) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 8707502790911056789516) (lf 1204359)) (node (lf 1062952877763674276) (lf 16107462768) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035269) (lf 7896107279136445759534) (lf 128107132035269) (lf 128107132035269)) (node (lf 1080992019110461640) (lf 1130493675819008012) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9597722763) (lf 3383707) (lf 108861181181966) (lf 9597722763)) (node (lf 101716973625493) (lf 98966515908636) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 9371909858729212428340) (lf 14430134419) (lf 14430134419)) (node (lf 7584211049) (lf 1130494776001740822) (lf 7584211049) (lf 7584211049))) (node (node (lf 810733704834072708) (lf 13087637548) (lf 108862791794726) (lf 810733704834072708)) (node (lf 1007677) (lf 1144014369366392872) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 9150548936441364922432) (lf 1827027) (lf 1827027)) (node (lf 69826975031351) (lf 1130537660042870852) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 88255274378863047984037892) (lf 1135007172595253302) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 100067101294636) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 138553498501216) (lf 1990851) (lf 1990851)) (node (lf 14093884496544902398014) (lf 8781289765007005958152) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 8560027917512914272268) (lf 4630618117)) (node (lf 131403384938639) (lf 1080980471888609364) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162635) (lf 139649654702126) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727060930605) (lf 1130537656284774412) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552835717) (lf 10940022812) (lf 6789149498030877360148) (lf 112711552835717)) (node (lf 93696104730989123407855654) (lf 117658213859356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653364884) (lf 9371810780636921724982) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1990771) (lf 1130494776941264932) (lf 1990771) (lf 1990771))) (node (node (lf 117657878806662) (lf 954858789453594670) (lf 114361557975096) (lf 117657878806662)) (node (lf 1400987) (lf 1117002666804314152) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 139651399532616) (lf 8389369941) (lf 8389369941)) (node (lf 140204310192311) (lf 16845946950) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100617059360903) (lf 1135012670153392192) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713432342661) (lf 8265042159511796252716) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 9372026969911710318676) (lf 15638241477) (lf 15638241477)) (node (lf 3383707) (lf 7674521149379438624776) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 8707754992490189996044) (lf 1006706695)) (node (lf 368681) (lf 1135039058432458864) (lf 368681) (lf 368681)) (node (lf 114912724033677) (lf 8855256909476329340980) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057627309) (lf 1062934733740933134) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 95667109314694) (lf 94568939094056) (lf 9076626829067826954262) (lf 95667109314694)) (node (lf 9076653869361651925158) (lf 954857684640038952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553951430) (lf 139650191573046) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 112434676557187077582258228) (lf 1130517866820010022) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1269907) (lf 918833290969448500) (lf 114362497499206) (lf 1269907)) (node (lf 12953559213) (lf 17046683688) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 9372062992111659581512) (lf 6510338135) (lf 6510338135)) (node (lf 8121032761) (lf 1130537662727225452) (lf 8121032761) (lf 8121032761))) (node (node (lf 57728185999399) (lf 1117002671837872200) (lf 57728185999399) (lf 57728185999399)) (node (lf 127008023044231) (lf 138550008840236) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449927719) (lf 1130481580922486792) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 7305739390291907379208) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 8781325797102559870990) (lf 11208417415)) (node (lf 16308953267) (lf 954848888546983964) (lf 16308953267) (lf 16308953267)) (node (lf 7584096337) (lf 8855355988668131672116) (lf 7584096337) (lf 7584096337)) (node (lf 140203907735783) (lf 882790749048438804) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013723795) (lf 117660831105064) (lf 91270471270436) (lf 12013723795)) (node (lf 3825639465) (lf 900818886352863272) (lf 3825639465) (lf 3825639465)) (node (lf 794709) (lf 7896107289032050409536) (lf 794709) (lf 794709)) (node (lf 139104664461493) (lf 1130531062167699512) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1288081174635397134) (lf 1144013269854871604) (lf 130857722298476) (lf 1288081174635397134)) (node (lf 516143) (lf 1135039055815114792) (lf 516143) (lf 516143)) (node (lf 942181) (lf 9298239989218691383372) (lf 942181) (lf 942181)) (node (lf 2056435) (lf 7231754255613330292744) (lf 2056435) (lf 2056435))) (node (node (lf 15772000427) (lf 1117004865827602499) (lf 15772000427) (lf 15772000427)) (node (lf 5436416069) (lf 9298276000423524368428) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642281) (lf 1044920334828765192) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375413) (lf 8707908112678497615880) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1335435) (lf 3162439) (lf 6789068428839538032652) (lf 1335435)) (node (lf 1062952877763625100) (lf 16644333688) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044949476249747652) (lf 9298059828740921819182) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976939) (lf 1130504670935449612) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624500363) (lf 3539327) (lf 129751902421006) (lf 13624500363)) (node (lf 6936804533563976614036) (lf 8264961085922410414108) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7852433477) (lf 9150666023434607001652) (lf 7852433477) (lf 7852433477)) (node (lf 7584194641) (lf 1130511268676403222) (lf 7584194641) (lf 7584194641))) (node (node (lf 7822230220957683957892) (lf 1144008874291871788) (lf 8707908129171172032550) (lf 7822230220957683957892)) (node (lf 1564861) (lf 954868679756480552) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 9372081002112122585152) (lf 1728715) (lf 1728715)) (node (lf 136905775538359) (lf 16845930564) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 125906229502117) (lf 900825483422752832) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 9297978762848117375020) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 139654083887216) (lf 7315726437) (lf 7315726437)) (node (lf 1148555360443678910) (lf 6051198663690790535176) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 9463472261) (lf 3473755) (lf 7305658327697637818380) (lf 9463472261)) (node (lf 1071952929991475342) (lf 1080981565829988419) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928551661581) (lf 8265105211006091182126) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 698139315632504846) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828891447050372) (lf 954848888547205148) (lf 8560226080294565445652) (lf 918828891447050372)) (node (lf 101717107957927) (lf 139648446742556) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 8855337975369133785142) (lf 1761367) (lf 1761367)) (node (lf 16443662515) (lf 1044925283906158628) (lf 16443662515) (lf 16443662515))) (node (node (lf 1543675913) (lf 1008913530592428078) (lf 130854232637496) (lf 1543675913)) (node (lf 1548349) (lf 954875276826345512) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 9371900862525073948744) (lf 8389369885) (lf 8389369885)) (node (lf 9372063017957968232630) (lf 1130534362313244752) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1035927981531652258) (lf 1144019866924638272) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8412670172896167502018) (lf 9371846803936382615596) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 9150593984532266614870) (lf 15906676901) (lf 15906676901)) (node (lf 3178773) (lf 82472499068936) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617368583) (lf 3211625) (lf 114358605185036) (lf 2617368583)) (node (lf 925741) (lf 1135043453861691459) (lf 925741) (lf 925741)) (node (lf 8707854109071898132676) (lf 9150449850652492824628) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127393965) (lf 1130537656418992142) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 122889) (lf 98966985670696) (lf 108861718052886) (lf 122889)) (node (lf 9076653868811560468630) (lf 819750793317302312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553853078) (lf 8855401025763917086774) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641320661) (lf 1130533259983028262) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1279072873654419468) (lf 12080144436) (lf 135253218738246) (lf 1279072873654419468)) (node (lf 12685058205) (lf 1117009263874179112) (lf 12685058205) (lf 12685058205)) (node (lf 778327) (lf 123158993305676) (lf 778327) (lf 778327)) (node (lf 136905641238713) (lf 1130538762373087342) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7046766629) (lf 1144024269602144328) (lf 7046766629) (lf 7046766629)) (node (lf 8486466154191170060422) (lf 8855392013067104190508) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 1130485978969063432) (lf 16040927463) (lf 16040927463)) (node (lf 3195173) (lf 101164197019656) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122313) (lf 3277175) (lf 8560027918612425900046) (lf 1122313)) (node (lf 31339638464533) (lf 7379472334386467536924) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353741) (lf 123157382692916) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452463) (lf 936833944576983060) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3557007381) (lf 136350381572136) (lf 101166076067876) (lf 3557007381)) (node (lf 8120705081) (lf 1008905279020367912) (lf 8120705081) (lf 8120705081)) (node (lf 794697) (lf 9371846814931498893376) (lf 794697) (lf 794697)) (node (lf 9298276040563618513076) (lf 1130538758749208632) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15033958556) (lf 918834390481076278) (lf 15033958556) (lf 15033958556)) (node (lf 12953575599) (lf 7084333445201925619756) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 117661971955796) (lf 1892581) (lf 1892581)) (node (lf 14020088513050675347516) (lf 9002641686692668473352) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1417261) (lf 1135019269370642508) (lf 1417261) (lf 1417261)) (node (lf 4899512329) (lf 98967723868206) (lf 4899512329) (lf 4899512329)) (node (lf 108807751456828358694338600) (lf 1130534357481406472) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408183) (lf 129751499767816) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 5534662810227242549260) (lf 77978150488493595035746308)) (node (lf 7315234829) (lf 14228676692) (lf 7315234829) (lf 7315234829)) (node (lf 7047028745) (lf 9150404811357684154414) (lf 7047028745) (lf 7047028745)) (node (lf 136904835915977) (lf 16845438984) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9195012228) (lf 3375485) (lf 91268994875406) (lf 9195012228)) (node (lf 93091568025198314593337364) (lf 6641611578635998052380) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 131956429430984) (lf 8265096207105371308084) (lf 131956429430984) (lf 131956429430984)) (node (lf 1144046262788341934) (lf 1130534358286712852) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 99516339626131) (lf 810742501865848876) (lf 127554355527716) (lf 99516339626131)) (node (lf 136902151184565) (lf 918834384642424872) (lf 136902151184565) (lf 136902151184565)) (node (lf 761931) (lf 117660629778496) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 936856485035114564) (lf 2023543) (lf 2023543))) (node (node (lf 352291) (lf 954863182198366262) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 8855220876281263800364) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 123159664394326) (lf 1925351) (lf 1925351)) (node (lf 1139548161054703836) (lf 6051171642093026263048) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1089541) (lf 3375437) (lf 6789077436038792790028) (lf 1089541)) (node (lf 3154436111) (lf 16913031292) (lf 3154436111) (lf 3154436111)) (node (lf 1044949476249731208) (lf 9150503890549486485550) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040943787) (lf 1044920335097200652) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167751181) (lf 810737553593761820) (lf 6124994653782087483412) (lf 5167751181)) (node (lf 9002857885867424645268) (lf 7822320292945868685340) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 7527136373262611120182) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057856721) (lf 1130533258909286422) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 450583) (lf 878301994572759086) (lf 9002893914660080746552) (lf 450583)) (node (lf 1564851) (lf 1144019866924613672) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 9371864833728054919240) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775440055) (lf 1062958374113345606) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1026919682161262724) (lf 13087801408) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115943860034904130) (lf 7822284272944942678060) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693637) (lf 8855401042256591503444) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 8559955857719852957704) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 3408225) (lf 9076626823570268815372) (lf 11074117765)) (node (lf 7583686701) (lf 1144031961552699459) (lf 7583686701) (lf 7583686701)) (node (lf 100344827939107644646129676) (lf 9150593962542034059310) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639725) (lf 1130494775464869902) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 122891) (lf 1116982328255512604) (lf 6789140491931134230550) (lf 122891)) (node (lf 135802102669479) (lf 783720896249823272) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 9298077847537477845046) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 828753601303609382) (lf 2007157) (lf 2007157))) (node (node (lf 466967) (lf 1135002774548742190) (lf 8560226106682844512324) (lf 466967)) (node (lf 4094074925) (lf 1144026463994478632) (lf 4094074925) (lf 4094074925)) (node (lf 14832804045) (lf 9371909869724328706120) (lf 14832804045) (lf 14832804045)) (node (lf 66528440393833) (lf 1071984265065775208) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 31338833174565) (lf 13423370312) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630279) (lf 9298077842039919706156) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 9372062999808240975958) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 90169080578056) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9597689991) (lf 3342701) (lf 5534689832924518449166) (lf 9597689991)) (node (lf 11216124835161132335144) (lf 1144052852273938499) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1712209) (lf 8265042163909842763828) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 1130485979774369812) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 663565) (lf 112155286634531) (lf 129752439291926) (lf 663565)) (node (lf 35737953558569) (lf 954858784151683112) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510272585) (lf 9298239977124063477814) (lf 6510272585) (lf 6510272585)) (node (lf 139104933028069) (lf 1130538757541249062) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14832345229) (lf 1008913530995081268) (lf 134154378182736) (lf 14832345229)) (node (lf 1564735) (lf 1117010363385823272) (lf 1564735) (lf 1564735)) (node (lf 139653010940118) (lf 9150539935839179931724) (lf 139653010940118) (lf 139653010940118)) (node (lf 136905708339384) (lf 16846340214) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 7046897705) (lf 954875284275494988) (lf 7046897705) (lf 7046897705)) (node (lf 57729259987013) (lf 9150548925446248644652) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 1130504670667014152) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 107761266884616) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 7231763265011608305676) (lf 1335429)) (node (lf 130303739125901) (lf 14362894422) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035271) (lf 7527172397661583638574) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 1130484879725854732) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13422895238) (lf 3506557) (lf 101164599672846) (lf 13422895238)) (node (lf 134702591025331) (lf 9371729701549977747484) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309199059) (lf 8265105214304626065460) (lf 16309199059) (lf 16309199059)) (node (lf 62129856946257) (lf 16845537300) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108525670533) (lf 918841537910636588) (lf 8560118003799113007142) (lf 117108525670533)) (node (lf 136352328261812) (lf 1008906378532012072) (lf 136352328261812) (lf 136352328261812)) (node (lf 1810635) (lf 139650862661696) (lf 1810635) (lf 1810635)) (node (lf 69827109511223) (lf 1130533261996294212) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1400995) (lf 1080963977066709046) (lf 1400995) (lf 1400995)) (node (lf 12953559225) (lf 7896017206044386557996) (lf 12953559225) (lf 12953559225)) (node (lf 1990891) (lf 139652339056726) (lf 1990891) (lf 1990891)) (node (lf 9335178535360133824700) (lf 7305550239107557474312) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630585349) (lf 3539277) (lf 82472767504396) (lf 4630585349)) (node (lf 61026049777679) (lf 963886874261880899) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 131953073193006) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478797) (lf 1071941932861472780) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112711552835723) (lf 900805692213452828) (lf 82473304375316) (lf 112711552835723)) (node (lf 65424633258007) (lf 9150503880653881835548) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470204565) (lf 8855301946572114755638) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507124990160) (lf 10403102742) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 118209782145171) (lf 918841538044854318) (lf 108863999754296) (lf 118209782145171)) (node (lf 1466539) (lf 963880277192015912) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 131954818023496) (lf 8389402717) (lf 8389402717)) (node (lf 135805995245751) (lf 1130537660177088582) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88859811084653856798556166) (lf 1080969471201927232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115943859833552900) (lf 109962706092076) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 9371954912317672259668) (lf 6778560549) (lf 6778560549)) (node (lf 3449251) (lf 6051207670890045292552) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 8707745985290935238668) (lf 13221798021)) (node (lf 7583834159) (lf 1144037461594194016) (lf 7583834159) (lf 7583834159)) (node (lf 130305886871749) (lf 7379517383576880857140) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 936833944174329870) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95667109314694) (lf 1135014318951071772) (lf 7305739397988488773654) (lf 95667109314694)) (node (lf 135802505322647) (lf 900814488306286632) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804116164759) (lf 131953610063926) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528305913909) (lf 891803996086911014) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 466953) (lf 864790095440904244) (lf 134153572876356) (lf 466953)) (node (lf 8389107757) (lf 16107044904) (lf 8389107757) (lf 8389107757)) (node (lf 14832738461) (lf 9298239987019668127816) (lf 14832738461) (lf 14832738461)) (node (lf 8121147449) (lf 15570526312) (lf 8121147449) (lf 8121147449))) (node (node (lf 2751782921) (lf 1080973869248479299) (lf 2751782921) (lf 2751782921)) (node (lf 127008023060679) (lf 123156845821996) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 698134917183275016) (lf 7047274535) (lf 7047274535)) (node (lf 3359007) (lf 8707610875103090622472) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134610055) (lf 3309935) (lf 6789077437138304417806) (lf 10134610055)) (node (lf 12148170899) (lf 900805692213231644) (lf 12148170899) (lf 12148170899)) (node (lf 7583965261) (lf 112162266251316) (lf 7583965261) (lf 7583965261)) (node (lf 13503521126143666995246) (lf 1130494775867523092) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10134659219) (lf 116559171977256) (lf 6789149506826970382372) (lf 10134659219)) (node (lf 35737953542185) (lf 1116988373152940072) (lf 35737953542185) (lf 35737953542185)) (node (lf 991319) (lf 7527172407557188288576) (lf 991319) (lf 991319)) (node (lf 136905641205941) (lf 1130512370469748792) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 157236471185422) (lf 1135006073083625524) (lf 130857453863016) (lf 157236471185422)) (node (lf 4228309039) (lf 1117015860944044072) (lf 4228309039) (lf 4228309039)) (node (lf 15101305041) (lf 9371909871923351961676) (lf 15101305041) (lf 15101305041)) (node (lf 1040507) (lf 6051162634893771505672) (lf 1040507) (lf 1040507))) (node (node (lf 3154485291) (lf 1008918479804039244) (lf 3154485291) (lf 3154485291)) (node (lf 7047028807) (lf 9150593961442522431532) (lf 7047028807) (lf 7047028807)) (node (lf 15503777959) (lf 1130512367248523272) (lf 15503777959) (lf 15503777959)) (node (lf 3309863) (lf 8560226073697495678984) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 78074720927756) (lf 1335431)) (node (lf 1062944631225090188) (lf 16107044931) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912455598217) (lf 8265042160611307880494) (lf 114912455598217) (lf 114912455598217)) (node (lf 1117020816129425608) (lf 747682759690207244) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11476770955) (lf 3408255) (lf 8781587005880947834894) (lf 11476770955)) (node (lf 134702591025317) (lf 9371756723147742019612) (lf 134702591025317) (lf 134702591025317)) (node (lf 8929188018558074372242) (lf 8855446060660679245876) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211025) (lf 828747553654112278) (lf 7584211025) (lf 7584211025))) (node (node (lf 954848892909928580) (lf 954857689941966892) (lf 8560226090190170095654) (lf 954848892909928580)) (node (lf 516147) (lf 900825483422728232) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 9298122889031309770816) (lf 1827019) (lf 1827019)) (node (lf 113038991888536552793096246) (lf 1130538759554515012) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88255274414891845003001860) (lf 1135007169977540662) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 7896026213243641315372) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 139653010145376) (lf 1990819) (lf 1990819)) (node (lf 14093884496544365527102) (lf 9002650693891923230728) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483200005) (lf 3211609) (lf 8707601870102859120652) (lf 2483200005)) (node (lf 131404458745999) (lf 1117009263874179139) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928820162629) (lf 8265096203806836424750) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 1130538755796418572) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552966797) (lf 10469531676) (lf 9002839851673342902292) (lf 112711552966797)) (node (lf 93696104730989123407855638) (lf 131951865233436) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098995421161226388) (lf 109963377180726) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7986913395) (lf 828752501791981604) (lf 7986913395) (lf 7986913395))) (node (node (lf 117659959222418) (lf 954870335063883822) (lf 127555697705016) (lf 117659959222418)) (node (lf 2056363) (lf 1135017065582231592) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 7896161336625625464904) (lf 6241820701) (lf 6241820701)) (node (lf 135805189939383) (lf 1044949473161969744) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 127005875364007) (lf 1135012667535679552) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377215173) (lf 8855337969871575646252) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 9298276022413756923988) (lf 15638241445) (lf 15638241445)) (node (lf 3375377) (lf 8559964864919107715080) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 9076689873965052117004) (lf 2617319431)) (node (lf 7583670313) (lf 1135039060579942512) (lf 7583670313) (lf 7583670313)) (node (lf 130306155323533) (lf 7379562419573154644020) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127590605) (lf 1130533258372415502) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1006739465) (lf 107213926793256) (lf 101165136543766) (lf 1006739465)) (node (lf 9076653869361651925142) (lf 963864884028997672) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999917328870719638) (lf 8265096208204882935862) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 112434528969722038816768052) (lf 1044926383417786406) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1269899) (lf 918833285130903604) (lf 127556637229126) (lf 1269899)) (node (lf 12953559197) (lf 963886874261880872) (lf 12953559197) (lf 12953559197)) (node (lf 8523620447) (lf 9372081006510169096264) (lf 8523620447) (lf 8523620447)) (node (lf 136905775554793) (lf 15838961772) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 57727112241161) (lf 1135017065582231619) (lf 57727112241161) (lf 57727112241161)) (node (lf 1035945575462789314) (lf 139649520484396) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986798663) (lf 698139315229851656) (lf 7986798663) (lf 7986798663)) (node (lf 3490079) (lf 7674674271766769500168) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3309941) (lf 9076473702282449567758) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 1144000075715117084) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12396716473473078755400) (lf 9371864822732938641460) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507192058031) (lf 1130511268542185492) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 123156241842216) (lf 7231952429390097743908) (lf 14161207443)) (node (lf 66524279119913) (lf 12080021544) (lf 66524279119913) (lf 66524279119913)) (node (lf 696393) (lf 8265042170506912530496) (lf 696393) (lf 696393)) (node (lf 139104664330421) (lf 1130533261190987832) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 15101075613) (lf 1144021519816441908) (lf 134156257230956) (lf 15101075613)) (node (lf 8523341871) (lf 1144046255204073512) (lf 8523341871) (lf 8523341871)) (node (lf 876647) (lf 9298276018015710412876) (lf 876647) (lf 876647)) (node (lf 2056427) (lf 7305541231908302716936) (lf 2056427) (lf 2056427))) (node (node (lf 11745452171) (lf 1117004870861127756) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874309) (lf 9372062976718496792620) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487820872) (lf 1130531058946473992) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3391797) (lf 9076842994153359736840) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1597579) (lf 3211591) (lf 7674512144379207122956) (lf 1597579)) (node (lf 1433647) (lf 16643981379) (lf 1433647) (lf 1433647)) (node (lf 936859236700815496) (lf 112161863598126) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960235) (lf 882790748511567884) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 89620666974236) (lf 9076870019049658892302) (lf 7453250302387237781643)) (node (lf 9002857885867424759972) (lf 7379562406379015110684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5704818709) (lf 9298239976024551850036) (lf 5704818709) (lf 5704818709)) (node (lf 7584161873) (lf 1130512368188047382) (lf 7584161873) (lf 7584161873))) (node (node (lf 954862087519248516) (lf 1144008871808360492) (lf 127554489745446) (lf 954862087519248516)) (node (lf 1548467) (lf 963875879145439272) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 112163608428616) (lf 2056403) (lf 2056403)) (node (lf 140204444672231) (lf 936857584546742342) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 125905692565637) (lf 918839882200670272) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663171) (lf 9371765739143089799212) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 138555109113976) (lf 7852597349) (lf 7852597349)) (node (lf 1148555360443547838) (lf 6124985639985762959368) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 8707610877302113878028) (lf 10000343173)) (node (lf 1071961176664260750) (lf 1080981571400237142) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939109294114947140) (lf 8855401021365870575662) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091627) (lf 698140415144149006) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918828892453707914) (lf 954870333855924252) (lf 114359142055956) (lf 918828892453707914)) (node (lf 135802102669491) (lf 8855392004271011168284) (lf 135802102669491) (lf 135802102669491)) (node (lf 7986667603) (lf 9371846809433940754486) (lf 7986667603) (lf 7986667603)) (node (lf 16577880275) (lf 1062939682415673380) (lf 16577880275) (lf 16577880275))) (node (node (lf 3825393685) (lf 1080959579020197934) (lf 134152767569976) (lf 3825393685)) (node (lf 4362575925) (lf 963882476215304232) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 8265105225299742343240) (lf 15101305045) (lf 15101305045)) (node (lf 9150697582724241866934) (lf 1130537660848177232) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1035923583015338118) (lf 1144021520621748288) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7822338331541218279556) (lf 112161729380396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 9371954913417183887446) (lf 16443547845) (lf 16443547845)) (node (lf 3408153) (lf 6125057697579801018376) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764852231) (lf 3309929) (lf 9003056020057410568204) (lf 4764852231)) (node (lf 532521) (lf 1135043458626453624) (lf 532521) (lf 532521)) (node (lf 8117504253868195217548) (lf 7527172400960118521908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167116) (lf 1130538755930636302) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5435940873) (lf 100066497314856) (lf 9076734915458884042774) (lf 5435940873)) (node (lf 1515577) (lf 864786790262095912) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 9150548930943806783542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641320629) (lf 1071947981182058534) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1279072875734867988) (lf 954862087988478004) (lf 8707908152260916215888) (lf 1279072875734867988)) (node (lf 16980091061) (lf 1135023662652096552) (lf 16980091061) (lf 16980091061)) (node (lf 1040479) (lf 131955086458956) (lf 1040479) (lf 1040479)) (node (lf 136905708437736) (lf 15973179502) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 31338833158153) (lf 13690830915) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035945575395639430) (lf 9150539918246993887276) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 738675560167014408) (lf 16577798375) (lf 16577798375)) (node (lf 3227941) (lf 7305793433487435923464) (lf 3227941) (lf 3227941)))) (node (node (node (lf 335881) (lf 3342711) (lf 90169483231246) (lf 335881)) (node (lf 64325255864357) (lf 7527046286976412385308) (lf 64325255864357) (lf 64325255864357)) (node (lf 132506252353737) (lf 131953475846196) (lf 132506252353737) (lf 132506252353737)) (node (lf 1144046262788374758) (lf 1130517865612050452) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 5704491029) (lf 138549404860456) (lf 107763145932836) (lf 5704491029)) (node (lf 8120639529) (lf 1080962874132037672) (lf 8120639529) (lf 8120639529)) (node (lf 991329) (lf 112163071557696) (lf 991329) (lf 991329)) (node (lf 9298276040563618382004) (lf 12349300792) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1835200) (lf 918834384642531382) (lf 1835200) (lf 1835200)) (node (lf 17114341567) (lf 7527055302971760164908) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 131955623329876) (lf 1925349) (lf 1925349)) (node (lf 14020088513050675216444) (lf 9076428662987640897544) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 3020251173) (lf 1144026466477916236) (lf 3020251173) (lf 3020251173)) (node (lf 57729259970569) (lf 8264952088618760306734) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487591464) (lf 1130537656016338952) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3424567) (lf 130851011411976) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 1106053) (lf 3375425) (lf 6051171644292049518604) (lf 1106053)) (node (lf 59926403915789) (lf 14362001443) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614661) (lf 7379562416274619760686) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803301) (lf 698136016963354636) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 109960357789828) (lf 3391869) (lf 7674674275065304383502) (lf 109960357789828)) (node (lf 93091568025198314593222676) (lf 7527055294175667142684) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1080987069898653896) (lf 8855392017465150701620) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1144045712696983726) (lf 1130537656821645332) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525670547) (lf 819749701120606252) (lf 129753378816036) (lf 117108525670547)) (node (lf 105565532897460) (lf 12214255656) (lf 105565532897460) (lf 105565532897460)) (node (lf 12765696389844770111562) (lf 131954281152576) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 69827109511283) (lf 1044942876092203076) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 417827) (lf 963870386754863158) (lf 417827) (lf 417827)) (node (lf 4362575929) (lf 7379508371979579588652) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 131955757547606) (lf 1990887) (lf 1990887)) (node (lf 1139548161054703804) (lf 6124958618387998687240) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 872488965) (lf 3391821) (lf 7305586270103599759372) (lf 872488965)) (node (lf 7449468967) (lf 17046986878) (lf 7449468967) (lf 7449468967)) (node (lf 1663051) (lf 116559910174766) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 1130531059214909452) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217805837) (lf 819744752848519196) (lf 6789077440436839301140) (lf 42334217805837)) (node (lf 1499191) (lf 8855337961075482624028) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 105565330604086) (lf 134704470319253) (lf 134704470319253)) (node (lf 1085498367919587536) (lf 1098963531296833558) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 712727) (lf 864786796906020910) (lf 107764488110136) (lf 712727)) (node (lf 1564843) (lf 918844280247222312) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 116561655005256) (lf 1810525) (lf 1810525)) (node (lf 136905775308983) (lf 1130533262130511942) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8412526040113556504708) (lf 954868679756505152) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 8265006130714777223212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693605) (lf 9150548947436481200212) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 8707529810309797806088) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 101164465455116) (lf 13221601413)) (node (lf 4362461225) (lf 1117015863829921888) (lf 4362461225) (lf 4362461225)) (node (lf 100344827939109294114897932) (lf 9371954891426951331886) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307900154029) (lf 882790748645785614) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 385039) (lf 1116978477548462108) (lf 90170020102166) (lf 385039)) (node (lf 135802102669463) (lf 810742494416699432) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038389123694614) (lf 116560447045686) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727597867123) (lf 1130504672680280102) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3825377289) (lf 1135014320159031342) (lf 114362363281476) (lf 3825377289)) (node (lf 4094074909) (lf 14227767336) (lf 4094074909) (lf 4094074909)) (node (lf 16980353237) (lf 9150593976835685220424) (lf 16980353237) (lf 16980353237)) (node (lf 8121147509) (lf 1130534363923857512) (lf 8121147509) (lf 8121147509))) (node (node (lf 22542605918217) (lf 954873077803057219) (lf 22542605918217) (lf 22542605918217)) (node (lf 12027736542807803314182) (lf 9371864818334892130348) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449944167) (lf 9298240000213807661152) (lf 7449944167) (lf 7449944167)) (node (lf 3473693) (lf 6789149491433807593480) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10134560903) (lf 3211631) (lf 6789068429939049660430) (lf 10134560903)) (node (lf 1466419) (lf 1144052856904466556) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 8855337974269622157364) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007367613317292) (lf 738675560972320788) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 663561) (lf 112161125400616) (lf 130851950936086) (lf 663561)) (node (lf 4362543159) (lf 963865983540641832) (lf 4362543159) (lf 4362543159)) (node (lf 794711) (lf 9298276005921082507318) (lf 794711) (lf 794711)) (node (lf 139104933028053) (lf 16845684774) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 103914386137229) (lf 1080962874132160564) (lf 135253889826896) (lf 103914386137229)) (node (lf 4362592311) (lf 1135024762163740712) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 9298113888429124780108) (lf 1843297) (lf 1843297)) (node (lf 136905574121656) (lf 5239505895649074839560) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 7046766601) (lf 963882476215304259) (lf 7046766601) (lf 7046766601)) (node (lf 5436416071) (lf 9298122878036193493036) (lf 5436416071) (lf 5436416071)) (node (lf 16040911015) (lf 882790748243132424) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 7674737322161552801800) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 7305550241306580729868) (lf 1597573)) (node (lf 130303739076749) (lf 15033172035) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 109962840309806) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579048063176) (lf 698140415009931276) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13422895236) (lf 3539325) (lf 7674737325460087685134) (lf 13422895236)) (node (lf 103916265447589) (lf 7379508363183486566428) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916691) (lf 8855401024664405458996) (lf 14295916691) (lf 14295916691)) (node (lf 7584211053) (lf 738675561106538518) (lf 7584211053) (lf 7584211053))) (node (node (lf 117110136348821) (lf 11544059948) (lf 101166210285606) (lf 117110136348821)) (node (lf 516157) (lf 1080963973643681832) (lf 516157) (lf 516157)) (node (lf 2056413) (lf 8855392024062220468288) (lf 2056413) (lf 2056413)) (node (lf 66528440148023) (lf 1071964473856475204) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1466531) (lf 1080971125167358006) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 9371756731943835041836) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925315) (lf 131956428636256) (lf 1925315) (lf 1925315)) (node (lf 2089087) (lf 7674485120582419595272) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 6125057699778824273932) (lf 1409392645)) (node (lf 96218744414351) (lf 1008922877850550356) (lf 96218744414351) (lf 96218744414351)) (node (lf 1053954476615417994) (lf 136351119769646) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478765) (lf 1130534357749841932) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95118293049477) (lf 918820090991370268) (lf 6789140490831622602772) (lf 95118293049477)) (node (lf 65424633159703) (lf 9371864809538799108124) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653364932) (lf 9150449851752004452406) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507124957392) (lf 16845553686) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 118209782145159) (lf 11677319203) (lf 9002947957855609290808) (lf 118209782145159)) (node (lf 1466523) (lf 1008916274136809512) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 136352864600136) (lf 6510321693) (lf 6510321693)) (node (lf 140204310323415) (lf 1130538759688732742) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88859811120682653817520134) (lf 1116998268757762112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747322053) (lf 7822320301741961707564) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 9150666041026793046100) (lf 15906709733) (lf 15906709733)) (node (lf 3514795) (lf 6789077433839769534472) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 3162467) (lf 7674737324360576057356) (lf 7231862348606289805445)) (node (lf 925743) (lf 1117024657037197379) (lf 925743) (lf 925743)) (node (lf 112713566560397) (lf 7896026217641687826484) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 1044920335231418382) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11678113930) (lf 1144000075715338268) (lf 7674674279463350894614) (lf 11678113930)) (node (lf 135801968320663) (lf 918828887084204072) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 136351656640566) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329169461) (lf 1130512369261789222) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1261038683465875464) (lf 864790088998453300) (lf 8560226107782356140102) (lf 1261038683465875464)) (node (lf 8389107741) (lf 16643981352) (lf 8389107741) (lf 8389107741)) (node (lf 16980353181) (lf 9372026963314640552008) (lf 16980353181) (lf 16980353181)) (node (lf 8121131113) (lf 16846225512) (lf 8121131113) (lf 8121131113))) (node (node (lf 7046766631) (lf 1080973874818842696) (lf 7046766631) (lf 7046766631)) (node (lf 118210990497927) (lf 131952938975276) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986864231) (lf 1130480481410842632) (lf 7986864231) (lf 7986864231)) (node (lf 3408159) (lf 91268592222216) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 7305586271203111387150) (lf 11208351879)) (node (lf 16308936883) (lf 918820090991149084) (lf 16308936883) (lf 16308936883)) (node (lf 6510223433) (lf 7822338320538517733428) (lf 6510223433) (lf 6510223433)) (node (lf 140203907735787) (lf 828747553519894548) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013707411) (lf 116553870237736) (lf 8560036937906308562980) (lf 12013707411)) (node (lf 4362543157) (lf 819754091852234792) (lf 4362543157) (lf 4362543157)) (node (lf 6510256201) (lf 109964048269376) (lf 6510256201) (lf 6510256201)) (node (lf 136905641074869) (lf 1130517868027969592) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 157236471513110) (lf 1135006070465912884) (lf 134155988795496) (lf 157236471513110)) (node (lf 516151) (lf 1144037459110920232) (lf 516151) (lf 516151)) (node (lf 123709958095056) (lf 9150593979034708475980) (lf 123709958095056) (lf 123709958095056)) (node (lf 2072827) (lf 6124949611188743929864) (lf 2072827) (lf 2072827))) (node (node (lf 11745468587) (lf 1080976068271767619) (lf 11745468587) (lf 11745468587)) (node (lf 4899528713) (lf 9371954890327439704108) (lf 4899528713) (lf 4899528713)) (node (lf 9076870068535266164902) (lf 936833943771676680) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326247) (lf 8707800026287440527368) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 5534689831825006821388) (lf 1597575)) (node (lf 1062952877763674252) (lf 16107724912) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595131529) (lf 8855337970971087274030) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621465800) (lf 1130494775330652172) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 11476787339) (lf 3441023) (lf 114358739402766) (lf 11476787339)) (node (lf 134702591025301) (lf 7527091322972686172188) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 9150593965840568942644) (lf 1744981) (lf 1744981)) (node (lf 62129722695761) (lf 1130504671606538262) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954862087519248530) (lf 1116987276527599660) (lf 8781587019075087368230) (lf 954862087519248530)) (node (lf 1007679) (lf 918839882200645672) (lf 1007679) (lf 1007679)) (node (lf 2056415) (lf 8855446067257749012544) (lf 2056415) (lf 2056415)) (node (lf 140204444672243) (lf 13154607172) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 88255274414894044026257412) (lf 1144014371850010678) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 8264961094718503436332) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 136355548954736) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 115457101795695841518534718) (lf 78074452492296) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 90169349013516) (lf 4630683653)) (node (lf 855780147877691534) (lf 1144030864524427348) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535388872717) (lf 8855392014166615818286) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792429645) (lf 10403020812) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 774704907278172292) (lf 13087506460) (lf 101165002326036) (lf 774704907278172292)) (node (lf 93696104703966975552176150) (lf 136349911810076) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002017000365523092) (lf 7896107283534492270646) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896691) (lf 882795697320525860) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870385950048390) (lf 963877534318641198) (lf 9003074058645175894072) (lf 963870385950048390)) (node (lf 2056347) (lf 1144024264971190312) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 8855392028460266979400) (lf 8389369933) (lf 8389369933)) (node (lf 9372063017957968363734) (lf 1130531063778312272) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 127005338427527) (lf 1135014321366990912) (lf 127005338427527) (lf 127005338427527)) (node (lf 125907571875973) (lf 9150485875051465343020) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 9372062998708729348180) (lf 16443613413) (lf 16443613413)) (node (lf 3408145) (lf 8707538817509052563464) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 108861046964236) (lf 4764803079)) (node (lf 532525) (lf 1144046255204073539) (lf 532525) (lf 532525)) (node (lf 130306960629957) (lf 105565196386356) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590573) (lf 1071941932995690510) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 122893) (lf 95668450738216) (lf 107762206408726) (lf 122893)) (node (lf 9076626847213796245654) (lf 1008900880973791272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568553951382) (lf 8855392018564662329398) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 112434676557187076642734132) (lf 1130531060959739942) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1286173) (lf 12080021539) (lf 129755660517446) (lf 1286173)) (node (lf 16980123837) (lf 1008922871206674472) (lf 16980123837) (lf 16980123837)) (node (lf 794719) (lf 116561923440716) (lf 794719) (lf 794719)) (node (lf 136905775554745) (lf 16846258284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3825541157) (lf 1135017070347386952) (lf 3825541157) (lf 3825541157)) (node (lf 963880284776317062) (lf 7896161321232462676012) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 1130484879457419272) (lf 7986798631) (lf 7986798631)) (node (lf 3522847) (lf 8560117987306438590472) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3342709) (lf 82472901722126) (lf 13356032135)) (node (lf 1482805) (lf 6420241642551826022428) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 116560312827956) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735727) (lf 891797948303196180) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7748434236364146507923) (lf 123158389325864) (lf 8560118002699601379364) (lf 7748434236364146507923)) (node (lf 8120639541) (lf 954862082686615592) (lf 8120639541) (lf 8120639541)) (node (lf 991317) (lf 8855337980866691924032) (lf 991317) (lf 991317)) (node (lf 134705544077493) (lf 1130534360702631992) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1573020) (lf 864791194952532022) (lf 135255768875116) (lf 1573020)) (node (lf 1040447) (lf 1144050653250650152) (lf 1040447) (lf 1040447)) (node (lf 942187) (lf 9372062994310682837068) (lf 942187) (lf 942187)) (node (lf 2072701) (lf 7674476113383164837896) (lf 2072701) (lf 2072701))) (node (node (lf 15772016811) (lf 1135019267223158860) (lf 15772016811) (lf 15772016811)) (node (lf 44535120437257) (lf 9372080991117006307372) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820840) (lf 1130533257969762312) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3424565) (lf 127552476479496) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335443) (lf 3227975) (lf 9002677717688710758412) (lf 1335443)) (node (lf 3154468903) (lf 16644595832) (lf 3154468903) (lf 3154468903)) (node (lf 8560226109437932765320) (lf 7822338317239982850094) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726091) (lf 1130511268005314572) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 774708756574732316) (lf 130851414065166) (lf 1155085)) (node (lf 9002857885867424759956) (lf 105563585773596) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7852433429) (lf 9298276004821570879540) (lf 7852433429) (lf 7852433429)) (node (lf 132507192107241) (lf 1130517865746268182) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 1144021519279570988) (lf 129753513033766) (lf 1237015)) (node (lf 1548459) (lf 1008911876090232872) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 7822338331533634011208) (lf 1728667) (lf 1728667)) (node (lf 140204444672215) (lf 1130517868967493702) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 810742502000967812) (lf 918841539252813888) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1728707) (lf 7379562415175108132908) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 139654620758136) (lf 7047258181) (lf 7047258181)) (node (lf 1148555359906676926) (lf 6789068426640514777096) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074084997) (lf 3539291) (lf 91268860657676) (lf 11074084997)) (node (lf 1071961176664227982) (lf 1117010363385823299) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344237589254090412032012) (lf 9298122879135705120814) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873101) (lf 1130485979371716622) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7527046286980775231620) (lf 963856087936163868) (lf 8707908119275567382548) (lf 7527046286980775231620)) (node (lf 105015777091751) (lf 9150593952646429409308) (lf 105015777091751) (lf 105015777091751)) (node (lf 7986667591) (lf 112162400469046) (lf 7986667591) (lf 7986667591)) (node (lf 16577880243) (lf 1130533259848810532) (lf 16577880243) (lf 16577880243))) (node (node (lf 188437) (lf 1080971124630487086) (lf 7674737355146901635140) (lf 188437)) (node (lf 4362575917) (lf 1080976068271767592) (lf 4362575917) (lf 4362575917)) (node (lf 15101305037) (lf 8855401035659521736776) (lf 15101305037) (lf 15101305037)) (node (lf 9372063017957162926262) (lf 1130538760359821392) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1035927981061849222) (lf 918844280247222339) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8412634141899923931268) (lf 7822338316140471222316) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 9150666042126304673878) (lf 16443547813) (lf 16443547813)) (node (lf 3424537) (lf 6789140484234552836104) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617434119) (lf 3244397) (lf 127552744914956) (lf 2617434119)) (node (lf 7583834153) (lf 1144050653250650179) (lf 7583834153) (lf 7583834153)) (node (lf 8707854109071898132620) (lf 109963242962996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368016167084) (lf 10403037198) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 663567) (lf 105564055535656) (lf 114359276273686) (lf 663567)) (node (lf 35737953558581) (lf 900815587817930792) (lf 35737953558581) (lf 35737953558581)) (node (lf 5839167561) (lf 9371909859828724056118) (lf 5839167561) (lf 5839167561)) (node (lf 139104664576213) (lf 1130534359494672422) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1279072875734867980) (lf 954870335466537012) (lf 127557308317776) (lf 1279072875734867980)) (node (lf 12684992669) (lf 1144030862041055272) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 136353133035596) (lf 15101321431) (lf 15101321431)) (node (lf 1121531563521933496) (lf 16846274670) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 57728185999397) (lf 13691805772) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 9371900847131911159852) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 1130493675550572552) (lf 15638257863) (lf 15638257863)) (node (lf 3260709) (lf 7674728314962298044424) (lf 3260709) (lf 3260709)))) (node (node (node (lf 598025) (lf 3449251) (lf 7674593210272011567118) (lf 598025)) (node (lf 64325255864341) (lf 94568469331996) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159329734856) (lf 136351522422836) (lf 123159329734856) (lf 123159329734856)) (node (lf 9372026984762366017710) (lf 1044920335634071572) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5704687637) (lf 139648916504616) (lf 108862657576996) (lf 5704687637)) (node (lf 106115288719541) (lf 1116991671687872552) (lf 106115288719541) (lf 106115288719541)) (node (lf 991305) (lf 7822338327135587500096) (lf 991305) (lf 991305)) (node (lf 9150688575524852891828) (lf 16845832248) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 15033958556) (lf 12215148598) (lf 15033958556) (lf 15033958556)) (node (lf 12819292335) (lf 95669054717996) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 136353669906516) (lf 1990885) (lf 1990885)) (node (lf 14020088513050138345532) (lf 76974940848136) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 7315234859) (lf 1144026463994478659) (lf 7315234859) (lf 7315234859)) (node (lf 7047094345) (lf 100067235512366) (lf 7047094345) (lf 7047094345)) (node (lf 108807751488355205353373736) (lf 1107970729612066824) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3359035) (lf 134149546344456) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p33479 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6fa3d4c7a9102d4bce2d98614a5e32084336884110d94bbe25682970dfd4bb600c80bea4f7175c93d52eb858a06fa974c391005a0eaa973c61d0d014b9634f85db0d014b8e25d82a7026d4b8634f91f2a5bf1f0c3e752dd83ee0ce208dc16702354b6e01692b6a5b3060c2eb82af035d4b5e0c185d9035d4b562f09218a5a708940d652d1843a034a967c8210fda06b2966c161008603022eac3930baa12fc1e452cb90222072964c73b0e7a178c28247ed90821fb2960c821258217d2963c51508b54b162f187412587163434352c19082217295fc5fb257b0f1c95dd25710b14ae611381aca56f0e442d4849b0755497e39c86790b2d136e1cd840b24bd136626c851309b547a603b91e8a56b122c26b52b38d6e16f42cb52b1893a0eaa405c39910154abe0218161250d0b6615792a685af0b5c19282d8a55b16c43ad8614a48f060492352a783064a9a955c00b000e04c2954c00702654a9e2e6805f035d4a9635b87570e790f561cd83d4a54701c41ec42a58e3e1c8409a42a1854a0c7415052a1a2fe05ba8e7c077239d4a7e20985b30c1d04e601d8085002202ea09ac139002604d294ec7210951316e0c48045033d1c0e17e82f918b51bf607681128ccf1c0c2bf86fc8cc7199c2be866288c711dc29f8462a537172c2fd52998b82069a94bc4a50a494a5635b85bd0df54a4e16082bd06714a461bf82d0a51f03b4099528d88e611b46ad4193830200c410381928e7f1874332473b8e76161c39f444786f6111a44bc2b5112e1ff643f87fca517084c10d81f101714a2639c8737059e1352943c09301714a160aa815101714a0e24686c2a5032074438c88310e149fe04980caa4fb06340f88022a4f70aac0d75279843a1a0293bc0150b2d49d62ec83c787260f1a939c39300c60f223efc7df10e721ac439527184d60ce2937c18b0bce165a936c3210a4949ae03280968fe321e43f852698bf2499e0d692658d062162931d257105d49860f78236a4bf01041e0525d8b2e1dcc35e8524a4b7176c3085259830247340cb43a987220ea292bc881103549560c081928ef71dac3bd525380ce021a928c2370d01493e3b583490ef549263b99248a49b0e442cf83f50751492e0f78338a4931ae4292524784f6168401a8194a48b167c1fc85fa812f07bc04b80c8a4871bd43c440c181da045205ec0bd00120302920c545075e117291fc7710ac61ccc3ce523d86de04940b7523b8c1a11e4358523986fa1dc438b879ca46f1bc436f8596a46b0d3431c877e8f171dc41be85610f3a178c1ab85410f16187408e45058ac248ca223c1ef047911062208505088d48ce3b8837d0f3d48c624f815ca45f152c3c5411d8ede1e243c586b70b6e165a08bc11700160472047c189007e16fc14a81a4811b023c003808ca45b019c046522b80960ef2914c0190026032a913c623085d0f7603a83dca44b1dc438b879d0a261b0a911c5690f2a224442147bf90fe1efa1eec39b09a217a41ee52218b660eea90fc5b50c25487634985c70bf9486e2d08192a433062c16181be89530e043cd44a3894612a42925217831617840de422f812e08bc064521586aa05e2909c5b10c21484609980190195483e0be854302ed48361398338a417151422f52098dde1d8a5e1c26b05a52ab6440885895032f0c55680a51501481e07681368f431dc43d0520587320624026802290eb122c29244578b72115c1e147a98f5221d272cce591cae1492901c7db10b5480620391f8a3ff170402683bea3fb210440b47db91061f6a8fdc40d0fc7177c8fc40ef81de0ce23d5c7ab0fc502760aa809c87af0e6c1eb51f987360f628f8c5e50bda08e28f4c39b23e11f368f487cca3ef19a411e47b38f661f323bcc76b0ef147d60658019026147ce30e867ca3e317b41ec51ef8bd606fa0e0c18b038147b60798130a3d703b409851e99126210a8f3c10d020e008a8f2c15702f1478e2a284b0a3c317a48efc39b07b947764198568a3b70e6c2f683dca3b3062c2f681c0a3af14fc23b845c90bf21e442f51d58d6e1be28e9c53f08b947463b7878a9023220c40851cf8bda06fa3d9c7b3108615a2419c88710891eb63d68832a39b205c42087e0a3970d4c8d448359022220c41a51c98fee21fc3e2479b8ee21e6a8e3c8111106216a8e2c1550195470e36583490ef9470630e865e91171fdc43f888aa37f178c33e51bd83de08e230cc4a70a49185e30b857b0c3146ee2c3858d0cf946e62bd857d0cf946de3d7888ca36b027c31491a8a367178c39c51938696464a8d8c8911109467e1a3919ea35f0b6c8d6c32d048146ae0c6818f067146a60f78216a34f1f94440880ea34b1dbc1b0865b0f19213e3b5884ea347002406551a180da032a8cfc76b0a761b2c3be518ba3160e228cec8090f8722243e147f591121fd28cdc39d073e14928ccc289231d465e07c86c5096546561cd85e500ea0f628c9c53b0c661dfa8c8c26b231f07bc1ac8338a31b14ec0ae518b910e2022427c53b0ef9202e2de83c08d0b1f64341c8810fc9034634185850d09033e067801101a11ec63d8880a8f4b1e944278578a313122c25948879112221a8c3c06501954616403918391261f328c0c17122ff22643eac84b0fa9224644988908f930d6410947af8f5e1f225e1c0a101462f0a8bec52f068205728bdc42908b5) (ReplayFast.packedGroup 6 0x4ece4008844a76309ac14d53af8836010455653ad83ee165a9d5c35105394ea68e385708e2b130c38a52c1a5820f1a9d3c4ad07854afe2e5859f257d4e962c2865ca747189404ac09503f14e86406939fa38e17d29ccd39920f94e5e27e9396a73b072c93d539b8dde12ba9ccc0df22014e5e2738dbea72b176c2d7869f0c214e4e2d78610a72301ac042524d886a49329c7c80f24ae49d29c6c53f0add4d660339358a717159c0bc5389824a33229c3c5410f094e162b3817ca707166c34b85f4a70317948ef481b80be206a9bfc297095d4df641b87c0a6b34d64042537b8a7a12c29bcc10901ed4dde2ce87510bf54b8e01992e2a6eb16a41d55373824e049465b5371844a06b29b7c04126db16cc1df536b8bba1d6430a536980824d9e0358086a6cb4aec2b8536380d2022287bc27101ed43be87790f7039e43b22ffd2cb079117f6258851b08b915c62ff85710bf94d86256880aa6bf01ac1eb525f80d6497a9aec42b013946be1bf91aea6b7019c9299359801604ca9a9d1c726094d2e982859f006e216c40883aaa657172c1e353058b3e17e23f6c7ed25ad4b8e21b924ca5a71d9c35b8764a56301749585289a51249d2967c59d0ea217fa959c5b9077d4ac693a85d9044a4a2641187ef035943be0f281cb21dd49a62f381bca4cf17b41ed525f8bbe0f6a918c52f2461490e2f1925ea46b17ac94443cb80b60f2a90dc043269547d62e69268a387166c97151938b9a499a449c5d1259d222603691f491030e649a9487f80ca021243dc3ed265521be347930490d70154969485787324aca42ac1812435214e3b592348f171dbc92147818f1614121d6c76b0f01065e0c08196832b06040ca43a587220e921d3c391074d06c61c883ac8307060c0d843c987260f220d6c18303591e5e3b687968f271db43c947918eda1e42425c76b232521263b591c28efb1dac3be477f8ed61dfa3cac76d0f2920361fc92b08faf20343eb47cb901a1f2a401c84b1005210642588489057212c41547a790821e9a410c841104120a643788288f7321bc3dc47f790fe1fda400c88910011e8e44487a2904f22244134837912620da3fcc8930ff120fe435887a800b2204002457990ae15e241ec8550af120ee42985788a0f20fc28348399076141a41bc8370a0d200e41e8506900320e4283431990060c623d1c801063100163d180048f4f1e9c00253578bca0f5298bc05d262d4d56033930ca5af018c96b52f787de4bda951c39b25454a660c49298a5071dcc94141938b4e064a93ac06324e9489e1ce9226a45f1dbc917524783be491a915c3992455115e1cc8456a4430e64910521980e64862117c06f045d03de0a980f68d871dcc36141f9831a07e23ccc7710f311e763b8879c8f3f1dc43cf41bd831606f20ddc18b037510be1ce842e82d305440b441a78312069a0d2c189034906860c481a0834706240d141b9831606e21dec39907790f0e1cc83c28c4f1dd431347898ede1e223c3c76f0f0d1e163b7878487b70e6c1ed4275831e09d224ac39f0929067e0c4819e8f1b1dbc3c6484f869e213a1dfc399077d0eee1cc83baa3df01cc8f748678bd2219a96ac07325a948fe1c0923ea3b301dc8ec51ff873247fa8d2c54b23494d4e22983bea6a3122c26953398d1219f299bc3f92671086e35b8740835f17340c19337035d085610a831f04354d3e3938762a69b01ac8fc52b1806e4ac29a5c16102264d2600c80b6a4d3073c934534780d64d162f291f8a687187432e4aad80d20212166c2cd02611f962e587e5155a4a6a97fc5b925fd4d060338084a3230dfc8c8530984ee0462402c06925d51fbe40287eea5c70794911481b83a64c223f2c18307261f9440d81af25c60f2299fc2bb0671499e0e78183243a089c933533d80ca021a934c183044e1a4c934533ba4ca17e299cc037248a471c9585337a4ca17ea8f7c18b059e47ba908c0672421468e8d18084a66b4aec2fc533383160b142f581baa5d7062c97552ef8eae4bba958c3910b3e4ac2994c39326514a5e2f582c5254912ae2559296a663060c11681ac87570e441d5532f830606ba984c1830b9a4c22967c183262e08b4967532d82c2044a995c59d0e9e4a6a993c18b264d4ca626083c8a573060c95c51cf83160b148e753278586473a992c07123bd4c7e2cf85c70d2617e2977c6b70b7a4bba975c5eb25d54bf61068338a3b701dc8ed52238d3217e2441c4cf25f9219e1cd807509a20f6a428c66d0af2219c441885090f3151425948698aaa488a40fd3110c250f2e11285d903060e4c98f886910f2207c3f483cb025606c2991c15726430e140bb531f8c361a3c336531d8b52128436a531b90f221a2982c2050b4a10ec98253198082021a3ffc8930ffe0c62969c183039a4b4a98bc5d1078d4c562c6868087b30e6c2ef841107b121f60c591ce89731c5443e87ee896b12d428584b8a4f7018c93d43c187320f02989c03d01094c462be8680a61f146c28a84d2a61b00ec042530b8076021a979c41725e54c2615481aea5ff0e6402392fea60f0b1c09a428b85220a2c19c527b8baa1fb40c1927aa60b186c31d530382c205da980c5890b16008a3f6c7ed10414bfe22c83bea5fb132429252fb82c2010c05c52f98e2e165a97bc0570ba94bd6204861290fb201443e4817910621442bc41bf8316)) (q (ReplayFast.packedGroup 6 0x38b20a3c8a106420ccc10b852302a614440aa9205007e11840a38f0f1c5a37e421d8205159e07340f38ebd9dba485c7a241478a22148c0aa8153240a11844508049007e0c8419982170d1e50a470e8dcd1c16169475e8e15037a17142f08e2503ce051a75ec1cd1d7950a6102942929f710ec5de542981c2379a75ec2270ba601540d687e7102250a2718c22b01a6381a714cebd1c6238a275ec201040a3af276cced90456089476e4ed98a461464288851f1c86089c72c492d82aa034a486c1c32201228648683210666085c450815302aa3b6410182051c220624011820502aa054c1018e11240a144429184611c2a0ccc19491c5046e381ca7d82250c7224b2a7dce1506660c841948511046e381c11291d1128d3b661908333042e3b62a7cc36907114dc69b88439086a38729b8ce2308763c1276cc15302aa244c76c52d19e16105c792cf25038607646f04f259d6207346ee4f0b9e16076c0e78eb09e173aec0e18ed49db3243c0114e53a38a08da486c3210666085c450815302aa38a476c890d0046062475e82010386234a486c3210666085c4508ed91c5205541cc839b1e163c9401985d900c6394c75e82010b5a070c92a890d0fb1394e2c081a2921b1a0c9b881ad25a2394a450c15302aa062c0118f550a22148c1cc8461121a2282a7bd3df10a92436288852307321184101890d1c6e0e6421d8f16914316040a894f7040a243405188a0a9ef068c7084e31840638420a3c15502a6481470e803f0092373470583fd2696128471885bf028e068470c54f5824e05b23c5c54706ba1e2aa11c5ed00ee508a0d0c295034153ce053815e8c7f18fc3258596a9e316e42db84aea9df0d8c2a7949f23a21b64a6e54ed8eea53ae3118524a9d306340c58236a9cf14bca3454e582221bbc25a54e38aaa1db42978800a9c3122c25854df87320e7422d54dd8c9218f42cb46e18dc21bcc2cb54db8b0e15ec37f54d9884a10742ef91dea9af193c23054d58a5e5332a69c603079a106aa68c0b102d1533e28d851509ad53361a580a102bd532e2a486e7293f0d8c3c451038a9e527a878cfc32206075487854c98b6e197ca63c58d0e0153161c194c38e3e08fe2b1879c847708fc193823aa983193c22d54bf8cee52e2a5ec7b10a0d52ee2b094b987061e7a366c6cb0d9a34e2a5bc54123a106ee2f581baa96b124c07b54b3814a4182a58c35723a152be28584d6a95b0ddc2ae8794a957158c91954a98b76068aa3ac0f928e9529e29b877ea94b06cc18451f7818647daa51c5bb03415286390879c8ff71e8c3fd82b0a93f0d8c8e848538a6e214aa44c6cf29114a7633b929ca93b1ba43c4549b8c9a19042cb549986d651f62ac947ca92f0dac3c9545d911e5172a4ac3490d9e1df2a42c3612909524e28a845ea92316e41e054558aba5152a47c4b30a36117aa46c361291715043c4482b905610f2a44c34911161df2a43c7fd0fa152162a0946ea90716f41df54818bce06eaa3fc8870ef951f63858792a8f70844a3cc5bb03494a962f192a4a8ef122c26a54758d8a0a7a159c1ab056551ce0378022a8e31b243658c60a8df19448e8546d86ee46043c9546b8bd20f52a34c0fb02b9222e4458284a8cf0a8ca32c32d0425518e24584aea8c30c9c109545f8a661b243be545d8d92213a98ad2c90bc64c52a2dc37b047951663898792a8af04a415a545586e21c343c9544fa89e10faa29d1b928a3176c30947bd8f7a053aa27c8290f8d51362f4934c905720ac446544b885e14923dec7c30f7951268ff94450429511e25984af288b012c959419f8092067aa21c11f0e0a0b52a20c3030c2d50fe2da81a0a87b01d41eb543b8f721f4aa1cc5b5286f00fc0d1403183ae00c292fc41124bd4bd62d992f4a86b17640d65417a82e0ce2a19c06d026550c611980d2a85f15843ce542d80e24d129bac4a126e949a60379268a857161c98a542980520fec9ee5427808a068aa09c5c128254a7e351929ea8170124a0553098b5a4c22a12c6bb04e9046e021811aa847170402693d2a84306f48c881bea83f01242df82990349507602383bca837168401854198b8201341e154178c4a07e2a0ac2950349504e02683c0a823101c440540f8b66104c440540d86aa05a29b0c04b26c1220602388808887110c4148838a573174c95c540b8b6a502614981a4a80709f4a01540780ea1f8aa02c5ad07514fe62ef93f8a80716ac0ca54018852189a9ffc5df0c254ff613582d4a7f701c43f153f9881a4a8a9fbc5ed03794fd61f092b0a66b4cd41e353f38752471c2fc40318062080492a53f18b7e06929f7c03907ca0654901929aa7db09ac1bf82d4a7d7142426b53e98af647e29f3c03f01154f961ac91a8a7c716d40d153e1839e4dc49329244a7bf1f6c42d85f8a7bb12741d553db807e4d029ecc4c107ce0f229ebc03f04294f562d69255239a0eaa9e9c1bf037a06948c881a2a7a317040d253cf864e085a9e6c06926194f2e2e081a287b301ac1ec53c9807e067a9e3c06b0fc50226035841101114f1601f8084a787010420b8088a783006408c530980720eac0ca849726114efe2e681d503594a262ec8063044e4a229dec5d900c61a0c96881aca777194c3555269846649a29a9d35325c54ee62e592bca653018499453b78db2165a04ac20d0c4202529dac379071d) (ReplayFast.packedGroup 6 0x1684a7b4f1d8b96015c04592bd263d3ae60458f5502a23ca478e84551d1e546c05e8025008a3c040fd8eb9263e480c42a52d1a50a3d1622a84591e093c2e00391c49de3047428c83290f393b8e2188ed98b3e0ea276ac73309b93b362038ee89d8b101c7534ebb8c3a179435086809d6347743bf4ea788a247fa750c30102693a460228e9081173d5403e808b1c0537767508ddd1be51ea63d4931c9d433a8476a81c71d753a860ea81e11d6137766f081c91bb93a462dd820f0345022e04581510a321444748808c9d3317749794e9188325452045ce9901163bc474881cb1da93a660458e9103ca073c7624e9180d23b32747c4552509022e19983290a22147c0458ecd000e01940348067046e3a4471e81cf038608947508e8f2816023ca488e631d4e12dc74c84a1184d3b3698680d28117022c711c03b000e034a197c15302aa163c2c880228117547ca8e808b010a01940348f451c46070c9cc408baa3e5474197808b2a2e062c968432f8b72047c19985190652147c032806900d608dc9688f0b065e4dac26e939903863b647668ee3098a30a2a8fc5bb2a3e068aa90c5e30d015246288851f082e12cca48551f841e051aa8ec92d011a021420c80691e8a388c0e7813f1cfd50562df94148d0b1a1492a551b808e114c942551986660c840a88155017202f40228212a8ab054c0aa818b00ee008aa0dc55d02e14fde2fa91c725c53c8679c92b91da13c1e29d834f0efd3ad68c283889c5b01dc9fb4e1da5d6135a707c15102ed381e0e681e71da937fe3e5888f0efd37ae2ae945522fe48f2197c015002e176c1974de783960aa456d4dd98b5e184a6e8c71f09a5051e0a38dd11b9b035c06d8dcc9ba3051c0698dd11b9a381c03681431c1d37460a380d300a20c840a8832901ca03846f78dd100e201bc0368deb1bc237642ec8177071e13046f388230fde38b41248e1d03060abc6ff4de79bc21764199832907920f7c1f683e3019e37cc6f382390b66399e35194509c5b06b4710c21d019d38760a38de101a6001c19983211e4a073c6f985b527c61d642ee82170d4a18420a3c0d300ce01ac0328e1d028e388406b8e489c3b383c06b8e3c828f05440bb8329064213041c780d30a3205440bc8069000e14442b78e1d028e388e09f8e6a828f034c003815102ee05e428885190ade387403280670a3e01ac26a8329066601a411b8147027e38ea70ecf451c231054046414782a6054406b8225027e04947058c0105fe044a069c0d31d7a388c49681469bf338441fc8df89c233c041f68f069bf30f8c790492d8b72010420a8e2c828f051c19083331d7a546c01f82112a3224b401e802502a237e47058e730402506c1fc8a690fc2028c8fe94049bf3147c288803d0962168401f802502a237e470e880d093a206453987ab01f606526fcc15115a603f4534492d807a00fc03d81510a22147c6fc8e111cce12c424e8ad3014229ca0a3cebd2a3600f401f9519125a07940ed8f0b1d6a399c0a3813f1d1d546e0428ebcaa3324b471291c501ae393a496ce231d7a034c1998321065216bc35284190c26176c2f08a7d047200fc49682111db22b8c19983290472094c5bf551381462b3a70ed5131c394b9630e92e4aa2f054c0aa83990082008a711ce23238a545c06f8e06aa2f039471155158ade05e2a83c3330652541aa89c2011d6d388e71180d7238a3932a88d1c51cb1543e36c86c2aa1b0fec2008f04aa1705440bd4e19829a3862197c5af065e147c30e93950b2e1d6c3ac86c2aa131b643c45507847224b2a82c15102f1540e180829eaa030fbc1fd8f00a9ff00ac0138e10a9fb126c47854fb9bd60f946f35431a38a3902a14c06323e9506e0ed941aa7bf012c37e537f80ae0f229b8c14d1c054c0630e926ea42f0e641cd84209e8b054c0a885110a3e04549bf81129dd316e47164ec18b921d242fd4e3183320842716c451077d2efe373878894fb054c0aa930094f7161433248a1a4b20ea22d3ca7b01462eaa069cf5511420c8419982170a46144428f80d31c5a38dc75e8041007a11842588ec114fa37e47188419081e3c1c2d38f0094fb081421d8bbf14fa035c8e28e3a9d83147c2888041007a12c429184611c6e0814760843b177e29f477493451ced29f60a880fd14f93b0628f8511008200f425882051bf23b049b88bab09ea2efa760d3451e02169c78386a30901169e2d3869903b6172c1f68ec09dd3148c28883a107c611845d54ec1a7be064a75ece2d1c6e471406b8dd09c6303947824e2d81c238da714ce4928623b3270ac1552861218e43191fd075137e66fc804d008237726fccde7007e3ada069c3330652034c8e2823c90db208443647dd9d323ba40a3c2c32555034e0a380d702aa034c72f41478fba0c8419982171142051c6fc8e291c2237340ec83210666085c0aa8e3115891f761908333042e22840a38df91c5238b470887dd03b6070c71292171c291f762d3868f004a054492a87dd0fe224b4703822b26420992716c5110a462284020846106420ccc10b81471bf238a40aa8e2d1d7a064c3ee885f10de035c0648e469d7b01040aa8eb708762df411580c91c8138b60208e2d29f63ada716c04103b6070c5de843b1e0e485c7644df99c52148c2888e2d1d823d146fc804108c23c3c21d8acf03b6070c75e4f4581c2))) (q (q (ReplayFast.packedGroup 6 0x4f662a594d69c5338a4a7d53d58aba51b29e5c34728d14f1e03093d8a77f00e49ea53a7806e4f72958c34b256149462ae9250a40b0dc49024f0586ba3c1276ec34f1db93a3e0358e8ea73f00e4a02537580c650d20d0c5bf03414dbe2999494a5eb177c97a52db87f64b6a99dc03726e94c7634785d10456186c3364e738b7a39ca984c39b28a94bfe02693caa5f30d5ca5b52f38a9e527a976c41726dd499e03b9266a533013494c526d8ede1144224926d23a14b461bb918311221574928816f0e0a047c26b52bd8a5611a42b452b18a7253ca93cd1ff25fe084293bc10d02d14956135810f2a0549461bb8792a48f0d3c29d87c3110e0574a3a884ea40f14cc07e834f02b948162ac9458a4071c6c392863ea0eb15841c0879c9e8b14fc23d856e9e7314d4a6648398a7220e2794c10f1e431bbc2594f1d8a1e05a2787c55b024e05ba785c5570eda15a443488430cd2460c22380c302e13c1637487869e0308e411e809328e53bc61ac946505393ba61a1945e9dbb14ec0af4ed1897e41d2764c65b245d20e6051815e8bff0e0c33b879a862b1c7497c43138b9600b42cf8313253613dc27685ff07550c4e016885b10b2204492b83ab0573138c9bf42b785720c5415b4167862620e208dc04302ce4bb408d4ebb80aa4efa75bc59f25b61d3c9cf4e8f881e4c2a73dc8110fb64c22739c04b274d396620b93c69c93019c9034e479c8e079c0e690809c8f3e1c0e78f909c873e1c0e18f849a7b13fc27e84ed1a7938f60a981551c7939062f2867c9c530fc41fe8f009c4717243a285fa9bf30a040ca4a7d800e47e2291c3af0849014e99d81ac8053167c1fc91f4804f009c701802901a649fc01480d31c463d54714805307be4a1422c815502a202dc0fd84311d1e022c7398e191c8100a602983df1c463d54035806900ca051c01492851c521164721939880a7051c7118f5502a2055474780b71c524bfc0fd805314fa0144035806900ca4e647218df90bb6148a721c15502a202dc0fd92850862022c70c8e4680a73d5471192ff00a6021a70cc5ad1c85014e71192851eaa05540a880b70c8e07ec70c8e8f00a201ac034806500a6148a723cf011d924ac47234e4380723922449c06311251f662ec80630d0649e40d645238116148c7aa815102aa02dc10787d88a47148c28c85110a3e3b747878f391e524fd472c47d99c8239cc72687d90d064ae479080df1c8539ce78280df1c8d390688080df1c81393601c85ad24a938660a88155016e385632980b8804f009c0a347dd80e249fa013c02707be3d5497f950d1eaa385474740299d1e051a013ce15004e3c740a34027804e00a4798405386660ca49284029828e00a493f8e4c805301c4726402780a639cc01380290fba53fc705940b1c311f767aa8e151ce600ac0168e7b0fba3ada73dcf551c2a38a60a881551c5139ce70a8f55028e3a3c73981471cf6393475cc06f24fd39ee19983290472033c7264e73828e3d5402985af0c3a1a7c739865d0cbe11541078e7b1eaa11542ed869f0c3a1a0410e8eb9046639360738e4c9d733d5422a843100ae022c0738ed11e8a50d48d394049cf7039c8804e739eaa051c70a815102aa02e432d80b69caf005c93b4e4f8bc2184a724c3a9239a495271dc4131dd13856003805306660ca470a85e11c763c2c11e81bc9c77014c70a85e1000e034c7aa85af0c3a1a7c7274e159c2a001c0698f5500a616bc72b80072a0e036c7214e15800e014c7aa81a91c2a3924a83800701a6010c71d4e538a320ca43cf4e498d4a001c06985af0c3a394a70ac00701a6011c70a95011eaa014c2d7807b0116392420e869f28a1395e30e869f1ca7176c727ce4f0c3a003400783210a223bc433e4e498352001ca8380db1c924a2472b4e15800e034c0298f551c2a010c0a480e71cf5393e32e80b30cbd38562ef86a5081a3762029c053080a385271ec189008a008a029c0531c2b051c70a800701b649fc7274e159eaa039c7478f348fbb1164942405381ce014c0a38e151c7a1f74729839b28aa011c02181491ce51f760a380531c2a0e6c0458eb928aa011c02180451e1e1a4c3ee4eb9828e014c0738e151c7a3d540a981552406481475d91011e723b442d08eb8a407471406d8e469d7716e4a084e3d9eaa3d1400392849c2b039c02981471eaa385400380711d1e393270ace1501ce014c71e8e539ca647147264e539eaa0ccc1948e531d7538f670a859f1c793c767478f549c7b471406d8e431c7a3ae602a91f49c2b014c0a38e1500ee0ccc19491c5047a38b270ac39b28aa010c03b8e151c77052471d4e4d81b6393271dc0db1c7538f629185190a22147ca8847dd9d6e39cc2d08f0f0b8e17e442d87db248e04ec3ee4053828e3ae40298025005a039c9688f5480a7022c7aa815102aa014c07380b91d1e02dc71e81fb041e206478e91009c7b10c476c8f449c53083c05b40539eaa001c0218e29240610c402988111db2039c7a24e29808a010c003808b03f6014c3ed885501b650c2029c05302a6207406d8e290b960f2425d91c5026638ec09d8e3c9c534714724405382aa015c02a80531c51480e0a880bc9e3b1eac42a4eb9828e3d5429185190a22147c06d80e71d723c7472c8f391e163a3a78ec5cb01163d540a886931e3a3d1494280bd004a011c02281fb1d6e) (ReplayFast.packedGroup 6 0x1c6436e826e9e3b2d2c04b832505d201f409290d52b0e3f6a04bc09702f938c61bb855d254252b249dc4190119025e04b81ef06b224ec837830505fe05e40a89597233215ec2c285eb0bce06dc2f084470f3638c436491c50d5218a493f82111e3a53fa8e2c65d2a7a550a8ccc2ff060a062c0f78359243206fca99801700d2568424195ad2332066c10993952ae24714abad10103b255d2ad6c7752a2d55d67fb81db1f8954f670281e71e9d545e30e94f6a51b01f41748fd4a33354f4937493b812e07bc8de823720de0c1417f817902a224eca1886750ce2545c72b80cb00360074ad0493b812e07bc0bc959702a208dc8cc806500da24ec8e2c483161a2dac092928d21bd46660bc815103de08dc8de8e31233224ec364c6c916dd46660f783590ee2032c8e2927f003a08440cd9574a2ff0ddc8bf493b80fa24ec7029198aa2f164c2ca95a09f2b01f47e781cf1fed38c61ac8e30987709ac1684097ab92025c0be830505fe4ccca408c3b180631146f5879b188d30ee61d879b04922dba61dc2490d932db46f58b0c812f05f4ae4830505fe025c0bc8b4b2b5a1b241ac81512aba01f400882dd1f2a0924092836f1bd6311c3b8951702d61f443df814f09ee13b407c8c35187654ec2a4848b0ac6512aad6c2ff16960a24665807d024a24ec03390cb0386431a7cac24918893dee0a780f909ee13b45ab8b610a92122c2b194e109661e74397885692773f3c0e18fc491ef027cad646c98492300a04bcd932b922d2c1ac817902a223dc03e83050d92092449d8e050672025ca8b8e42927731141ac930d29e613dc61a46c982a20d640cc8295010a2d2c1248c4500fa381419c8097041253cc61a86c91f2a035c7bd48f786b2063c196826d0512084405480af004624ec12488f6aac30d3c29d9560ab9b04fc7d555cb911e0eb2105c20b0671385670a8210ab9305f4837c359071d3b46768906eab8f019c09855c58f863b72ae1c32d0421570617f817cab1b56347e74f1d85263c72a34c54928d137366e68e5e83d33bfc7a781e91c0956fe308925b0bba1e6aadec5dd0e7156ee1a7918d28bb1f2ca2e55b9824a4352adbc7d511324942adac55b06ee481409592a0ab670dccacd5135a26a56c6ad781d303a23fda3dec34f0f7a4632ac3c35900ce561c04255afa21e3f3c0ee90f2ab5b1ebc76e55878332561aad5c067026d56a601d82109c6338c404255a786f60e3a8bfc1ef046e46f4061866922fe506aad2c23d046e179cad1c069037d38c69868e30ab4350c43388675280a54f63b9953cab3f004405c559d870a05f2acdc66b2a5245fe8bf94acaaeb0e0caba55998936449aacbc3592a7602d41498210ab2b4aac9a054318c9a50c2ac9c125056953ce2a494f2ab23157491e558f8a6e10e43bf51d9811a3f6a0dcc1bb23b206e403984d8ab1b3f140e48ff6ab1701f47ed545184d6556c8c8877328a156261b382e7071155e607c9578a91f1514a475587807a0a6aac2c2f905ce2c32ac1c7df0da9560619682a2aaff0d0c3be557d8dd24bcaabdc6511e0955e604f8158a8a309ac8c8837f0eea5142abbc5e30e8155d633d86792a7955ce3298214aae34a346c7556fa3360472ab6c64f245d55ae1a08838aad3533444d556790fa1362a21d251288605baab2c50b0a361182ab1c1ef070619dc2ff95330bd646f28fbd4ad23ee506aab0c77f236e3b72a49c5092925557e192829aaabb1dd40f98338aab70d640cd86ed053954a62ae9528aa7702d4a9d55598d42084aaabc37302e1463e0a9826d231d534629d834f2aae0572085c10b29a1555e8db884eaaab11e49dd5553875e53823d4c6b50e8a1ea2aa8c073037936ae2718daaaa9f0da417d8eb51e1d4c462bd9310a8b31964a2c554d8762540aaa5c32d063e0ccc9d65549884611442104cd9824e3362137c26f0d851ea63d4933aaa8f0a7414f804903455516a8195370785550e0f78359237a08f49f282130316024c037951903324f4c8c785892a8309b4011553f8dda1d7aa9ec359231e46ac1378596a8db15141d7946d095d37fe1a6853b1bfe517aa9dc54d02d154e608794e08e6319dc357472b8e621caaa9bd503000e01048ef8422aa6b097412b8ad6aa6708e4a97823ca75b46ac9d68338aa6301c4210552f80de06faa96c60d0d5d54ae1378338aa53031c0b85527825605aaa92c3b50dee170aa91c57f0af61cf2a8fd0990e9e4282a8ec1f30b2d53de1ac94f6aa2f031c615551583360852a88d34105b5543602383c2aa0f16e4a81c425083601ac8ef550180d206e2a7fc1ef06b2009c8cc8210a9f702d40bf54f7842653d61448338a9e7043c0b454d78cf6165a395c72b0b2d50060f99400a99b1ec41c454b7909e03e436284b4a94f0da40b8549f8f8620e2a4ac35f016a085aa48c0c728eb04940b554738256156c0b7546d8a36116aa34c359021e02d40b454658c62529aa2ac10f28a9517e29d94cca8b30ec42e15455875e12d2425c84b0a7646dca6654518b2e50d40da82d28c43188419c54358e361c942cb543186b2066c0f78212a80b19c433a8596a7730f849dc53e18b9a4f82434c76d10d149b62a5926c86270f941894eb7880a3ada9fac41926c54fbe2d693eea6a70fd49a952bf87ca4afa92ac6ef24a93ca62a48f289c4716747114df98b5637e29eec55b29e9)) (q (ReplayFast.packedGroup 6 0x58aaa43c54723a10ace2a384ae82e716dc380412b84d20b842ae83750e2604ac159948702e554ee1af953aad93572404252778a920d7c0579276ad8f05a4a0f8210ad8b07247f654cd86e25332a94c3752a51510e1bf944297d72dac0c88beaad870dc42ae8125029f053c0b756c18e4e04cab5fc3572ce30de4b3856bd86ae2efab5dc04904215ae61a1877e9117222cb52569f8f9e03e4b4f56b78e32124426956b58d8a1d72b59c7190e46526ab58c21f056149762f4925cad5f564438696ad8fa21ff4ac956ab86de0ddc67141ed83da0d143d156a98a6e2122b53c6532929564e13482e32b255a961a483acad47161c96156a181f20a12af4c3772bd251f2b4fc7f505095a761718284a78300249e0569b815e05a2b4cc12721a95a5e92487009d930d84764550986c25422a74c01b002a53a2b4ac36106715a262a284612d12117ab49c2110c3a5a462dd865cad1f006c00a80c8ad1b006400980ccad171c7c95a5689875e121215ac2e3056947268e493caac5f0d3cb175687a36a2022360c6c1092609d2b1fc37b06a658fab42c70d0da55a0e06b941a99570ddc655568184e60b4a44bc371299a1c4c094889684371d9410d8766acfb59f407280e71efd59fe84b80db1fe159f682d80e11fe159ee09d90deacf3162c2c8867cacef006400580b8aceb006405c51f7a30622448fb5607867a59baa8dd51b096153362ac9606913758cc8db936e84ff0d3c44a889b04fe5332b39c7270ec959c6181838e977f151c5df56578252595ab37c36b2cdb0bc41c4566b900e2244a3e55f9a3062244a0d94ad018659aa9ecc399073a57e49ec448d891a1d0232ac54b0ca959ae3348240acd31adc39c56678c5252c2b32c3570f11195632a96638dca1e129dbc54b245e1e243218655276d59862ef8596acbf0c7416a565d8dce1e12b2dc007019909fe1a7827eacb358e4b1a565786e21c4c44b92048ebf1b143af5655842259062dd9640aca706cc11b42c9859208dab28c1ef2352593e109964d808a592e2da81a4ac9309ccb23c6db250559163b085b10ec9590e8c1941aac8300fc0d25443a3062244a21832d23ed58fe0f791b5112a1f3c8fb563d8b6a0852b1dd6170a364902b1cc7cb111e467ab1bc5b10e0158d629d93caac670d1c29a810102b9522629d810129110d9e1b38388a36b0d3c29d87c3110e46d28fbc37723ed58c601e8112ac5f54f48db9464a8e70dbca3951b59dba46d43bf562d81e609d28c6c04d27a109fe3e18887231a09fc427562b8256156c15a948702dd58a63fb87d0ac4f002c0098084ac4b1bac2cb55cb8a760d3cae58edcac47085c10993f1808a4fc2b10c01b001a02e2af3c39f073212ba36bc04500860a6a369d5e7100d15ce36b85730da5535e33c94d6ac3f18742f3867cac3b49fc0388065083d586e0038114abfb004400380baabf3007400780b6abd715741bb816ea8370ddca0d55d58a8a118428d84b6a73f0f7c9cf55c1a556494aac2c5870c2132ae1c491852b212c7eac28cab05d22c7a7bdc3cd08452fbe0fa80ab26b91efe208912c812f57f4ae0817d2bfa0e341c59505012e05e2364c669018608ea04bc30505ba575404b95f90d921dc42ff8677246646ac2a8856317de3dec3df858d8b1a161439e4f7b812e57ac1298b4a8f7f586c1298b0d024a48f47bd87bf0fa1586e2768be097df2fb41298b6c8d931b241298beeac33122cb0bc3af23c558561298b1eac2701cc11d55fdabfa05f2b08c18d031608e2b07c23903ea032ab06d48705614606a5683770aba460275cc23d1d7208e2a74c0cb29d1582e032927e97df2e5c5f78deb17d958262dd865eac0f1c4c3cb52dd8eea4b72b02c48b2c0715141d784aeac0316bc30885850cbd0ab644891c50eda0dbc8c1889128360ab406187ff03d608f2affc37b06a20e3aafec3512b4e5752156c3710aba4944156816eaa571dcca9555fba4fe57daafcd5f915ae096c5b555f984a609845f555f7847a08dc2f381beabeb0d74a4e48758a8a21d2af9c4f71b45042e2a6835b0215515e989930d02d127b6387945693d727ac4f68022abe31bbcaf6c5492bd957be442877ea88715741bb91831122510aa50c381294157b60879188aa8f0a742dd9546829f1f443df814eabd701f456b55d5812e5752af4c8990faa3c3aaf3c89124a157960368130abc718343b355e18a8a116aaefc625067156ee07e95baabbb17ac39c55cb8f96572a7decfc71f7a077c7e555db8a1212c2aecc51d0a1e12c2aebc7c106ea460ca9455d5abaa090c1248ad6abab2ba41298b82aba7194488155d1a33a0e22ae7c5352b9d567e986803b2b3d573e07e815cab9301940348236ab5306fc11b4097812e05f2a30c20f02d14bf63288c43a8c20e3a04bd5a91886025ca82817905131dbc1ac854f25e6440c14b828d25fa05a2105c3590512082aad6d10302f156a61c58c42ab430f0ca0c80470421310e1ac95a71885565e2c4858f0cf9561e1ac81992b5155c61be838e9887310c5a55543a62600f400981149887025c0bc91030ca2310a379c3590de6195c3c34f1d8bc218420adc0a302b5310e12482611885025e04b8f1d06f605f2a9ec34f10714a860f181e7039a44328e2c669295946661a7918c9e3b3c740be506f8c021d9278ec0970716025c1bc8f1d18060924586426f8922) (q (ReplayFast.packedGroup 6 0x2d8a64ac7550eb2182c2da86070b5e16cc0ee8beb0992177464a90431a1e1b3c64e82e1195a1c9c26f8d10993b0f8c1fd9129269a3272821c7550eb2181c2d785b303ba182c2da8beb099232542ee82ed1b8f0f8c1fd8dc6a0631d543ac860b0bba44a49a68fd89b8f3f6c9a6912c992b325468782ed224d353621d8fdb226644b474790469a2f44dc89283f307c60fec21d912f22523f647479042992b1b3c89284df05da0b84688872719592fae8818f052cba5b3c3c386550f0a15045f58d1719ee13bc6874beb97d62cc45538c671a6e2ed469182ed0202064405390af023640c25f5cbeb16b213bc5b54beb97d60bb487a8c9497d7371c6a68beb21eb13bc6434dc7a1f243d424d825117b52fae5f58c949a9b06445f584ef17b5339618d831d10ce499c16844c98b66181c3058755099132767e8849b1fb113266a684fb09d613d46e38dc10fbe36c20eec5b30b5e181c2da860b0eb21d54bac976903ba447c6a68081011a327494684fb09d613d46e38dc1099236c264ec2f305d232749d58ce489931324889c53d095d444688983e32221447e3ac860b0b6a16ccbb487550b5e0774bb3911ea51b3f441f18fd2a23f5d646218255177107763aa87590c1616d42d99769223e023492c849b1ffe442c0ee913ca23f447cbb485b30c0e182c3ac87552eea4a3292cd2591fc94a36946977eaec75d8c7e281c51fb55d8ead78fe524ce0f8c7f5528da51a5d8c25a80f91a7e139c6c78175154e156c09392df06ee0dbc6a7872119754a36393848b095e14f42a28d8f090e5d7427d928d19755dfebb18d36a75709ac9d5577d8a361434257577b8abe51dabbcc53d095e5dde289856eaebb11bc2358d22a2eb5d748ba57758c160232891c039038a5dd489187e1093647f40d85775832e071413e9122aee743fc88981c522595dc62a284aeaedf00e424d827d2edd496687e81dd224d447ebb485b30b6a182c2cc87590eaa447c04697670c6618c403e8fe51f8a3f6c7ff803909360e941799258aedb44048a391652eda00e424d976fa4b206c2bb6d10122ca09f4899511faed216bc2da860b0eb25db2883d139220e071488f576daeda02347fd576da20e077489c576ba4ce1c9c43e57698b66182c3ac9768ac37004cb0d4c4386a6310abb4cb292ecf0234bb1d7632ecb05341fd9126aec73f947ed83e32ec305147f588671f7547368e681b0aebf13ec5b5575d8936452aa31cb5909d614f4257848b16c51f7e29e94628ae71f7c2b9575b8a7e4b1c2b750ffa1fe0f8c87e575986ae1e1ababc54302d15d5629e9188a5bf466496f816eaea74f2c96f8f0eacaf09a4b2b57518c9e5972ba7c3572ad95d361c1879aae97177c1ea57498c0a106aba3c37728f9518619e966c84170544105850f28c1056e29c815a8627015c18954558dde5152b67c3612d9d549e1b79526a4ab0d6c92a4df9806a37e2a73c34729cd584619980270c520c8410b47e580c61f92785c3771e153c06b088f009d6314b4758573986825ce2ba2c72709a55bd6b7a8842964b2c94ada8b00ae8713ec2798b2aae8313f42738be4ae7f0a749b0829aae7b0d343be48cd8a5a14bc466573b8bd21d02b9cd5d102bd5cde3e19206ae6b16f41e151b7a36e214ab99c3691e1d5cc6039928eaaaf031caab4f7781b6035c06f8f76ae5f4bec14d572d81ce03947b3572b8022001c05b47cd8f9a15a2b94c5ed0b2d5c9e07280df01ce3d9ab92c4fb17755c8e1bb8868aa1b1164a865721a3de134ab8fc1e1038e4452a30c35905265182b8ec51b0a1a12cab8dc019001602eab8cc0f102295c5e0e181d91f915c3e0c4970eae2b153c3c6571386d621a2a79c35b29e509b6247826cae232ddc27c8b36ae1f0634109570d8b761992b85c629004d5c262d885b505395c1e2d983c09a271c343898d129ee33dc40728fd4ae0b14ac29489e4ae07234c12b88dea5434a84b8181cf03ca3f1ab81d2a11f96072c7eb57018c92193c1e156ff8a9a116ab7ec5570f6605b2b7dc3bf001a165ab7cc2570496240a9bcd473135109b61369378a86f16eca1b4a7b8af629ea14cd1ff05315bde14996f6853312c414c84aeade75bcc12e8249180d5bce56f824b1629519e1ac9466ab6316e41dd550d8b725432a7ac43b175547762ab91dca26b01ac9f347cd8f9a05ba147c28f29e93ef689a95b12de607240f08fbcade73efc0ea90ecab0316f437c528b8b6a16c494582150426010cac04c3b80da01bc61d4d758a5a14ac6ba56ebadd65bcab7bd1ff052a12d2b7ad183247955068d5954106715bceb79824904862b2ab79cb7b04a62b728c5c5870af61be2774cee90686462ab78c5690f9a05c2b77c1cf26e9359e296852b0a52359ab76c4e709fa13cc6d356eb84ae5ba6125825d1589589636d9624adcf164c2c086feacbb151cb2e56e58b6e1982b33c5112cce022ab71c547246e1e22b50c6c52d4107b613481ecadc30ce415d82369b1f363c1308b4a99b3049466c56ad86de5ab28e0c5af23815b7e2df86faadbb16fc3805417803209c4a0b40f3859603cab6dcf7702924072b6cc6cf02023ea28d1c0652345596e004965aadaf002400380caadab0694009857f04e95b4e0c7801f002a04cc16d56d1a45209d2b67c657191b1b943c340f381e65b32642cc8509c63232b66c6bf04e95b2e134962b86de) (ReplayFast.packedGroup 6 0x3f140c4964b034609dc1ac86d5042e1acca8e42ed87c60fbc7f24183878a0f9c0c1427f838a4442128c3df0119040608d87590bba040413f83df0c260bb41288fdb1cb244b41f39133125a4fd43519139221e44ec9e1933d00ce42341e590d484a30f7c12842ed800e01047ed840107de44cc8fd912c84a30fbc896886704a109fe3ac810104fe3f6c172c417011909fe3ac825102021d6413f912d0812219a170c727026109fe3ac91ef221e1d6413f882324e909fe2ec87ef04fe21ac846427f80da1fbc0e6814925ae42dc12fc2a723d504063ac81011fb6038406d9047211a024c0a191a121a909460a190d483bb3f6c0a490b68363176493941018eb2040482381dd01ca44ca080c75903621d5489384c90076094489c913d1d2243ec01c92b710321eac2d4827f0202097c0ca4101a27a3a4487d8039256e20643d5880f0d0617740c893cd221e0b8489d9289257244b402f925f09a20402170c61d0d3e37643ec87be84ff4efc12fc1c3279a443a128c75903ba44cc0d88755227a449c2d484c90e861a6c21a83a51026205442f887304a218ec2bb86d504ee097cb2590fa84bf1d543ac84c9227a449c2d481b103ba44cc21a83a51026217c34d82510c7615d440792570bba4efc0e1910f23de568c86a8727278e09fa128c1fb040650e487d41dd83621d643aa913d224e16a408d85dd0832184c35286a3227244ec12681dd208d093621d803310c621ba0eec03b1d1e4cf4896908d262e21b498e41b18eb2449c2ee83df1b8d060e8a383e322a5040687490d50202431a08dd7750101040601c94028103020408082510b6616bc2da85990eb21d543a1811b2eca060c7ff8fc51fb600e424d827d0ae6500a0c1c7590b660404bb28fe48237046c7fd83fb2295046ebb286330c623f147ff8fe50936393401c91cc810304042d985b50c161d642ee811b010249641fd83e32ec63f1439381c52b5e3fac03b81be8103046c2d985b50102075c87e4081810209440ee86330c62046c08085b30b6a182c2cc87590eaa17741f983e32eda097c39395a32ee6448c879886700d63a3c9fc9345049a40dc83e90c700be442401982a9045a174c0d891a70305097e1f1859924be410cbb7915883bb04042d985af0b6a1d642ee914b220e0f8c03481bf22ae1c9c92f411b85c20402040c1010eb25dd408d80811fb5046e12f811b0202077417484eb1a2a1c9c65841978072065a12fc25f04a1093687e849b2215046e080825103ba16bc3aa965d2d9e1e142a0825f04aa2e942778ba6820309440ee85af0b6a182c3aa824d05ca33e458a91031e0a5974b6787870caa2a7462a8cf1173e33b40808191014e18d4858811b20690b9612682510b6616bc305875505da2cd4b2e96cf0caa2cac56682e5164d0bb63aa87590c1616d42d785b304a2093426f82ed0c161d64272c08d2b15137e26f8c692cba5b3c32a8c61170e3174172c63522e9093612881dd0b6616bc2da860b0b321d643aa88a119de09345368af309ca0b946264a6d849a1d6430585b50b5e16cc0ee825119de29b458182df224e44e487d86310c663862536c2510c16077412f8cee84ff497c896424d84a21d543ac860b0b6a16bc2d981dd114233bc126825f15e5093630587210e4e1d543ac85b50b5e16cc0ee8251114233bc382824d04be2cda126c34306d6093459682f92ad24942126c27f049a096412f8adf159a0d7cb28427f86d61564a4b825f04fe29b2450c59909be22846518b1504ee0ba427248a1962a1c9c1358cf32ab60a745cf8ce50c66455c88384c123de4392272d127227243ec31886330072228226fc25904be3bc4566425183ba181c305825109be2cc417c8cf689bf09443aa86070b66077426f82f9154d137e59084df16c61c9c1738b0e89bf137c272946316d52a9e59082e9195a1c9c2758d1084a30b843aa87590b66182c30381dd19ee094469b84c9ab3244f2170c7590c1616cc85742518eaa182c30385b3092e094459894632ebd09462d982e129ca1d543ac85b50542043c2d7860b0c0e07745f584c90bba449c1a182a101f22bf4553825106ce46748cc425184a232ec3938d3e95fb0f8c1fd912d26ce3f6a128c25115fa1c842758cba95fb13ac6a74251897615fc3c7874104d6556c14e8ce5225a09441f18bb485c3181c0ee82e118b22bf417c87550b66314cbbe86070c160b8463387590b5e449c1f983e307f644e4899912d1a9a3f6c7478c730a8a1182629c60705c22bf40ee8c590eb2182c2d98c87192a56646438c5318cd327601e9362992b181c30582e118ce2bf40ee8c59192a314e1728c530e4e137c6474c958c0e182c1708c9d18cd0b86305860703ba0b84598825d19ed0b863aa87590c0e16bc2d981dd192a40c487a8d010eb216d42d9860b1a2e17746e3860703ba0b8413e8cad0e4e410a68bd12704fa43f2680c2f32efa345c8928d0107c60fec2a295e122523f647478460a1eb1d6430585b320620bb4857c5dd215d40c62d987590c16181c0ee85dd164240c487a8b0f05be42ba87ac7590c1616cc2ee8727208609f4857cdc7224d410e2d985b521fa43fc1fd925f1f8940c630381dd16420bbc64ec5b30eb21d548184c958eaa1d6430585b50c0e16bc2d981dd17d6132464a8b2116b21b3c64e8b0f05be40c689283e307f640c264ec72709be))))) (q (q (q (ReplayFast.packedGroup 6 0x1dcc0c489350c1a18142cb8e57001e592c191832b154e1d641c78a9d23de23846d381cd1d8d2a760a68a9c9b4f078c470c8f904c62382553caa7037e0c040a68efa954f0cd41958ee5039a23e4553824f0472236249ac93b04a224d41e287730a2e1dc428e8f150bba48d46d38eca926b147428785b51a9e12bc49d83c504a21dd419a87730a2e0cac3b881891eca177491a85970c221a8c11c89351dc2369e0e68bea926b126c4788249126929b628e850f095e145c1e284d31ea63c3453691769a9f1dcc3b7941f2bb21be268bcf59283e3a12688ce83283e3d4a471c93b1a2e16d473382510eea0cd43b9832b031201f447185970bc208e46888ee69a9b07347734d178b6a399c7af4d159a6619ac6964d11844e2b7a49dc93b1c0929b624d8747097e369a128c3df04a229b48ff8d4c989b1dd43b786a50cb929b61288c4d07be3444a098a6c88b71484287845d1d22116a688c251189a29b468b8d112816507c1288c4d07be21ac2ee8d4f08a634543b086169a9f371c6f684011e3d345e68885b507be345c30b86150bb634547488d4f281e1ab26e3c3ef07ce37c26a7c2511a9b31345364d158a42143c68a92ff08ba1a942304d1784a2313468b918d14d9345e287851d1e41345619a83230ca6085a688cd1104a231346fa83ef1e4534466268251080a0fb46f64d018d4a184a626c3df189a44d46804c4d880a33b23a5c7430e961d147758c4d1e2534066808de907be33946fa83ff1be24bfc2e0833506463b1444082169a030fe4676cf4f19cb06242da8b6a997738cc93f8e5a902f1dd43b9839b2e5118b63ba876f2c12197410784311b9e00cc76c40038c5a000c40b43fd87360ff43ba8521066e145c287818919763b9492e85bb0b7e3b6c770869925b61d3c9d44cbb87fa167c01687730ede17243a48ec1266e216c73688110526316495b84972dba3b82658c3e5267531363b9876f189932b63a79244992b1dd43b791771c6a083cb044c678e9e3c4a62cc59f07fa4ba2629c59f0ee61dbc14a85bf0e025b7c24b87430756471c31d4c4d852a5b7a5f5c7730ee21cdc39c84bb054e1fb25d2d22928651fb63f681b096d71dd43b9839b2cc12c0e3ba8521066e145c2878f151e060e6c92e4afd80da1f92563c14b1bad2a9e3b895968bef166c34585f6953b050c74b4a6d94da37a41f78f0294db0f8c1fd8dec9143016c9f0486f8e921d4c77d486d9da6018c78f486b8eea1dcc0c483990b82165a432c5a3093610d41d248618eea1dc44308ec71dd6173498f93051dee1a24720486187361dd42908773066e145c287818910c249742cb85c50bca21947888f150e964872432c59f263e17ec3a58f5a90c73d4498f8f0c90c316ec2df88610b9a3b6c7708699259d21868e193771ea520662cf859d1e25204ea09847728310fc623d86a3017a417c1f8847b017a3dfc23d80bd0d4211f4344934710262064032931910c22194829903d209a172c0e7859f10c5219605e88610b36415c81f85cb039e218e2fc8859039e01949de8009010d2186032931910c52066409847d268e11ec05e86a110322182431c3ed07f2412240cd3471031218623d80bd08fa1a2443185a110d62184432901290d740f4432c2031759218e23d847d0d12218c81e9013206a21848ff859f2099218e344859b10c640ec807886180b62182431c59b08fa1a242e588632012401c0e7803f0bf2216492b925326524012431c59b0d12017481f8861839e0894029481388fa4d1c23d80bd0d42204c40c9037017a2eb4101906090330fb482b481380d24f9a1f8c3f108f61a8423e868910260fbc40c80bd03ce015c1898acd0486218481e9039040647fc817486180a6166c830481988f61a8c05e905e902711ec05e86a308fa204c40c85e5268a0f5400880070abe489c2028e271c4a0fec82583bd077e12ac42fc5bd2ea92066202905090270fc423d80bd0d461a8423e86891025205641687cb2561204e06d881320a650b4809481381b6204ca1690149027036c81d9051201e073c02a859b1c42014a1f8c47b017a11f48f4905708f61a8435180bd0d12204c82f83f10b96015c06d88150b364cd240ad2692025204e0f3905e8fb30c14ad347bf88d218c475846b38b3e0f9494d45a9893616a436a463b8b9a17ea029c5cd00a50b2619682c88bb311cc06385728aef194c3564575869a18cc75845738aae14b4b7844ef86ba1504a4e44df86fa1e72267c02d0b4a0eaa264c29527e10bb617684df1fd509ee267946a80630404018827b0096010413fc14d02963eaa0e8d5af03a207147e2427b8062001c2ee83df04f647e40c1c18322a60fcc8a1427b8062046c2ee83df0c2604043ac87550d4a132401e803b007e12d4150821504fe5dac87f81d704f509fe01884c90076046c2ee83df0c261a9401f82150eaa1d6401e82a1096a001c08084ef21fe09fc13dc57304f609f4861457395ee2b1c101917489df17748fc44c98bba0f7c018800705da13248fc84df87f6450a264c11b0bba184c35181011fd64fe47fe8f970456219c7dd946b23d21c9c7e7823b1bcd00c61ef811b0e8617743aa810104a200c40a6976102010f2e0a28fba80630f7c309868905da0e641e083bf092e10c41f383ef1ffe3fc4a078e3b0d463dfc7fd8ffd040a168c30d863b10c2219443987ab0062) (ReplayFast.packedGroup 6 0x1440f1845b078a094401b87a50da23d0c1d3869b1a461acc20f46d183c600dc22d8d5d006e078c22d87a50d2e3d5a34ac3a5074f1dd419a832b0ee219f406885e7046d00de0288f1b03c6116c12883a70da23a4471380371c120e9615c9269074a079c3598de2874b073c15c40378b3e0f142d28d1d103a107c4088ed9074a00dc24b8e8d1c720584aa143a783c61ac478d868904a20e9c7a785cb0b3e4fda1d3c1e308b616ec02882b90d2a3b9c0e68ee70572073c6fa8743057209440e781cb1de6023c4718f49074e3a045538f4a8e0f39440e78e448d2b1dcc4ef930080a33d7c0f18f1b08b61c1c02887110f4a3d0c3488d5d03c6116c78d83c50e0e014412887110f4a3d0c3488d2d083e10dc71593cd0d291e963ba876f2d2101460f1845b1e360f1438382b904a21dd43b9850f0ede14740c487a51d2216ec33288e900a2526c4e289df083e10dc0f28e1b11c6023c25b88191c66128450240519e363a442dd88e9057209442c48051086e07940f381cf1c36373c70b88e3011e00fc2f588191c66069471a82770f51014678d8e9103c6116c474859f05720f141288d1d083e23941d4881100a123a60728e2691cb16ec74880370066383463388e303ca386a028c5d104a220741e3805127891e960f1845b1e361a9c383c7750ee606242da87070b2e277c21a843716691c1e2da87750ede1784383865d0e221a5619a832b04721a52388c4350d1a357234acedb0d2a089c61647078bc216d41288775066a1dcc19581890d12180c3838435086e1d4476d8239044e303a383cd5d1a3a277c30185968d6700fc43f45a580ba4caa15ccf1b03c6116c1c982510eea1dcc3b7877103121acc01b82b90b4a1c442da88e1086a2c9c5a188e911ca2d141d48597101e171430285db0bba180c5a08b3f0d1a18ac7ad87070f491c4615c86b3006e03e40f1845b04a2143c3b7851d0e2216fc25b8b2b0b9629b479e84a116ba2cec318934a94db49348e38a6c96573cdc7a4843509422cea388c2b90b4a1acc01b81e308b60e4c12887750ee61dbc3b8818916562cf479b8435168623a44728b4507522cfc3158597101e1a342e286831e8e1e9493785e31dae3d2c38892d6967b2cac15c81e308b6238421a8697167d2cae15c86290da3078c35842b983c63d0435980f903c60f1412887750ee60624aec86d10b7e353c24e8b2b11e20ae2368c6b301f257640f183c504a21b442f8841b093a2caa368c6b301f257640f1845b078a094459e893b09422cac478841b0da2319e3ba87730ede062474885bb1c4e165c301865c967b03e4191850f013e10dc0b48b3b01fa29ba59ac7511ead1ace287851d1d1a507c25786b294db172c34b930492773d4c7488e328d671acc470c1e31e811ace746941f11c210d421b86b30da21d467488e388da316d412887750ee606247a994fd0b2e17842ed8edb25123d42359c437086a507c368893b011a29b470d8e331c4e373c3a8805727721aca536ce911dea37dc0a092cd1d4924ee21a86d10092078c1e2841f1276589c08a493b886e507c024808500a2058470d8e331c4e1d4495f48f3a61a38aa368d41f03c60f14128876f11c60a4c2dd8f530da229b2470c1e308b6238459d46d18da2107a470c1e308b623a41288b27078a1dd43b985170a3a062420d85b50b2e18142ee8b4109a6138459e4819886a10dc189ce831d22383215cd7490b2d078e12888f311c2172c0f1941f1a9e1d0c15c8313248a4cdc42c8dd724ae00fc2e58de68573078ca0f8e75057204fc74d42b983c6507c73a93db029237a20f1c8e10b9623cc0f183c504a2206459a8c670bf6216492b93291d3624ec9ed82b91bd124ee28e850f095e094449d8b2a966b147428784af11c2172c47981e3078a09441898da71b8e2cac210803f0da22cd443d874f10b24cdc92b8de7a6524d047324b358b963a1c406880f24ae2cd26e3c49b093a37f43688e869b4f238447983130b9609446d3849b1df237f43a993db248a3aa442c92572651369e470851d0a1e12bc47981e3078a0944595842127b60f1428b851d09aa2d542608e970ea61d9c5ad48f383c623cc7a74d4f8b7e353a658c5bf283e0a54aec870091e723cc0f38e0498b3079c6fb48f383c600fc479941f011e316465881e51ce132c6479808f02963bfa62ccef32682051475148f383c6143c28e84af11e6316465893db1d4532c60a28ef298b31b4474093db027e3a8a59ad32926823aa2479cb3518b232c412885cb26522074408851d0a1e12bc36888f29963073c0a28ec698b32cd49ed81cf1d25313625f8ee4966b01a49e24aa79e122a7476b938f26752a763b987710bd60b1439c4a6d966a2cac3678af28da300fc14996270231000e2cf86b50e8a17d442d881110e231641d583a50da2000c6fb493ba7b6108249ace551e1a01742cf92c091e73d8c78d8cb11d19238e024940891c3078c7a743a79e9e1d147b141e391c6238449d88f30a2e0f1428e870509a612fc97b881d1022078c1d392db02923baca058e74874f24ec4708517078a238c28e870509a623cc2da8d4f097e078c97b881d102209447898ef9074e502c24e8e8683c71d340f18b64874f00b426783a714da10c462648f38b6a1dd43b981890c1a18142cb8517078a147438284d3097e28f413088f291c3238c49d85b50eea)) (q (ReplayFast.packedGroup 6 0x49ec8bb445b8ede1dc434e843716c62c3c5ba8b73240a46c43bc4437839e079476343fd9cf23a0c74483fd1cd910d67968f531ec23b841fec6530d3a12fc0e78b62874b0ff47a9865307490ff62ce874f0d3a0e942fa865310b23c9c76d917724ae018c2ea43a78d6a175494086d4874b1a745ac8da5039e31347674313834200a40008313082e3d0c74888e8862702340d0c0e7005237dc74880e51b9d00a60738e05000221ac01485e30bce0134359934106560cd411b833105b6068406f82b99c8a38fc1578e5c83432ffc1248b06805318a419a81a108ca0cac01486ab0d6608f4616824d84922d320f1c49f1af9068600080e710d617141288ce50bb6178434d82e51bda37ec6f1861b044e4bc493a419f8dde1d9a0cec51706561dc4198851d26820b4426a873a80a312fc5b1403791c612ca014c6970d1a3d1a001c0b502f1000600080e70339000601b800119ca3cca000c3a5033a119422d81890006067c0008df71bd23a442dd87a50572373c40b86890b8e09346f1400180d6000401482b911e6000401482b903121dcc3ba839b1ea217942cb85bf1ea6126c02881e30b3e0674232845b0ee210dc971881110b64ce40c487730eea0e6c2f285970b7e3d4c03582510bea17340d08eda85730e6c0ce846508b61dd43b981891d2216ec3d288170b2e1a242e285e51c5e3b7c126c1cf26a500a61cd87750ee606247868f110b7617942cb4001833a00047868e9101ca387a000c5c7033a1a44128859f00a217d442d881125c62034000893b283e0c4a000c2510b8e0674348859f00a217d442d881125c601ac0c492b7000223cc74885bb102e00a470b405187360674232845b0ee606243a18d4f0e9e1d247a98f610f4a01442f4949a83c7143c28e95d9283e12ba0cfc00307360674232845b04a21dd419a87730656143c28e81891e863c2474885bb1c4e205c2cb84371dae17947a38239044e303457083cd0396308477984e3057212bc60f4003833e000a0d0c189102e16fc43e85ed23be06843a7934f1ac9068628b851d264e3872001c0030c520e6c0ce846508b609443ba8773031237d46fd8de90d2e179421a85970b7e37f43a781a12706216c4088864834337d42e685c91bc6380403b92eb03d21ac459f4003833a067c6f48435072237d42e3859b0d1a19a4314839b08ca116c128833506561dbc198851d0c5a09343558c231b9e2cfc6b981a1047201140f48071264e4bac78082b901ee38046fe829300061b3c63941a1967e19a419a832b047a38b4611822b0e0d067e03593c4833b0e946768f1b1e82067401b8f3303c638120cec3a5033e3d040ce859b074e06847af405383aa014a0d0c7750ee21794343867d043a1a240d081e704a20ff4029c05500a50e9e1cd8f41033a1dd43b98189099e17142cb85bf0d3215c440883a68ae317c403d81e904a2216c2b886958e9e1d4c77c44cf8be201ec0f4819d0b3609441d3881110b6488a1d3d2db029a3bac77c880d283e39c215cc7730ede32c20cfcf41074a078c7a083a50b8e0674345859b04a2067c6f481e70bf2216434182b91d9606840a68eea8573089c75d41a18a2e14742f6887d00ee4c9c16284d723bd067e7a083a50b8e0674345859b0c52094412683a7033e373c2648dfd0342204442d931f0bea0ae43a18745153a38020d0c3910b8e094424d92b70006000470091f5239e378a0cfc2510b3609342e3868b0c52079c98f885b1022067c26480db1d6e396c0388cba833f094419a8323042e0684719933b1c1a0a4c0cf43a7874e09442f881e9263e216c4088f410b8e067434586690a1e1474267934b1bae507c25786290d522d621d3c2510be207a498f885b10220e9c406849b1bae507c6fe462d843a089c7168de2874f053477f43a5806e3cca0cec0371e6633940ce8f431d22389c07081e31be906761cd87750ee606240ce85e50b2e16ec7ab4337a56e471c656419d8312067415c88170b7647a42078c588573073c0f38de303c7103c89a419d857206740f18f511d2250dc71780e11bf5078e12885c70d264c7c42d8811066e078c01680331bee3a3c71541e3866e09440f181a30b7e4adc7a941e3807e078a19bc251295201440128ee2857300dc1288335065606247868f110b76205c5818ecb04721d2c113919315be01542078de8833b0e6c12887750a420cdc28b850f03120674431931f1d2216ec717881724ba00cc76f88611eb6314c7118f58833b216c4088251033a3d447488e2f0066203495b8d16833b216c408859f04a2171c349819d1662103c0f185bb0f4a18b4218802d0751078e6fb880d1d6e34420cec6930b8e0e6c3ba83350a421dcc19b83230a2e143c0c4819d0bd24974a4d85bf042e3d4c7478eb71bed067642c868303c60e6c19a87730646145c195851d031238b42f6887d00ee205ca4d819d23be085c780812d09ad078e19a832b0472094477382271d762b7c2078e0480a31dd43b7970c806f238415c81e308b61dd43b9818900a200dc2da85db1cae165c00793e3074a0cd4191821701be39849348d4d261a38121d2c7750ede1a7c32e40379e3600dc21a8437074a3d0c7488e26874b3c6c01b84370ea2014478d8037074a172c21a83a70d120ae41288c5903ca073c77a8edb126a201404791770e8a3d4a1d3c1e308b61e9434a8f42806f) (q (ReplayFast.packedGroup 6 0x1d342b485510e9518b62df8399108a173431689e48e970e6c1cf85690aa615544f48dd1140116fe3a5870708b614ec1cc85bf0ec618b442287a514211de6051944e8ec71de43b185bf0e961c1c22d834f0a7628bc4f287510ae215a23bcc7630b7e1d2c383845b138a14ec1cf8779109e22343d78841233203e4b0b8a2f0f4b1d442b447798ec61b1450285452bcd1d8e2df874b0e0e116c29d889b0d661d442b49737108916fe383853b0a1215442df8569108a1f0c903839d07321544383853b0a1216fc2b48845110e3c1c31487c31dba027c230862d014627922dfc70708b60e641cf86b3113628bc2df95e68ea30e6c1cf85530aaa28346e88a2a8e9b13f44fa474b943e1c1c22d84fd0e95116e3a6856d08b51d361cc91468e97292429d87770b02164c1cc86b3012e226c42486fb145e223425a87af01f2466226dc47709b51c1e38389c48e230dac1c4470788ca1be61cc839b083a1b4600b800f0109136e29f84da8d67025c4b246ab89fa139c520469589fa287a349c9df08d2285a316c7c3110e52dc8cc45f98b7e12ba2e6c7c3110e4664250884e8b370e641cf853d0b3616fe25886c501f253422cdc399073e444a2b8d49f1089136e1ce839929be117431484cf813e558224cc49b093a534222dc3991e2e3c6c2b5919a886f1d6c37d44358b920fe42cf874927410afe15f933e874f15ec2c2866086cf03fc07d8a7286272bdc07e8a6a84a316842fc42478916576ca3b41d3a81a05f20cec4b1290612ca02bc039075501462a096648053013400093092845000628e85170ee61dd4128800107324bfc2e0886b0052015c0ce81d31dde091c24b941328320c4c79b81e506ce17b493785eb1e3e3cecaaa8f3f09a61a4c028436786ce136c0a68df086cf3b4c0f28f1f10da49ec8c98f3f0bc63cea189c057005200040e98eef10d6094467285dd0bc23c7c79f939d1da5091e02b802903a63bbc000886b0a2e0cac198851d048e3cdc67285dd0bc2134c169814502963a7c0a68e7d1c9237c2123c0570052074c7778247283e052c73e424780ae00a40e98eef000221ac2e282511e7a091c0f29376848f00a402b8251000221ac8c68277033a3cf42ce83a71e76216c43886d50d6a3cfc2f485eb1e3e50a476941d3833a00a402b8001231a09dc43585c125fe0944287851d052a238c79e84b31cfa506424f953b03a63cdc2ce83a71e761a4c9dd82dd06461dbc189830506022d646d88abd1a1e335c123834f06ce5a1c61b43a78bca179c2f18f1f10da0e9c79f43139b5e2d6c34981cf1e76179c76941d38052015c000918d052a3cf42e088e31cfa127c287851d0966504c0ce886b0c0a35fa0cec02900ae0004435918d03a63bbc14a8f3d0e9e1d1c0ce41d38e9a1d4c0cecf3f0bba3cda02bc1d3033a015ca0f814d158d07a62608eae833b00048c68057052a507c738819d03a73844000419d8292379202bc00125fe015c2e088e30a1e1474259819c80af000497f8057033b506422983350646114410b4057800221ac8c6827704a2125c0f184150826101c0ce8de51de63be4776874f0b3a015c1d38efb0bc617ac77b91931d8d067600081e3080e104c20a8323231a0cc414f810910d609440f485e30bd6067434a814d1bfa37b46fd8de30b3a05140e988931bb62bf46e941e98002078c2038413082a463428b851d2412134c0ce886f03d22d940a68e01097e37b20f1ceff011a0534702419d829a37d201bc08d1c0900a6189800110d600dc01485eb086e00dc18985f103c600048c68771086a00a40ce819f0e75068658b82e71609067601b800110d600a42f587250bd20684026819c886b000443580290bd6178c2f480370626094421a87531d8e3bb49448ef6886b000443580290e462d3a014c03703c60c4c2f8800110d6463412885170a3a4824014843510de2d9459983cd09a510d601481e30002463418985f1006e482443585170a3a21bc21b85ed09a63622014c037062600044358499099e00a424c8037062600042e08189086900a625d845b005110d621a8817086d133e2f3843689330c4c01b886f03c600048c685f124122d3a01bc1e3034200042e0850f0a3a023c01b445b834200041fec40b26bd00a633484bb03c60c4c2f881a100520004435918d0bde0ff4748845b1e5e1d242618e9d242219a419a832b047a392ca80822b05864824617445b8976130425f8eab1c6a035c9088e5c87fb3c9c25f917683c70c4c2f8800125fe17041cc87750ee6504ca0c81e324de1a74aaa83fd169910d679584bf1eb50ff618980010b82068426d941910d6078c2f5877507321dcc93785170a3a134c34e92ff282617c4aaa8d870ee2366c01483a5036a333438980e519290e961248c2c83c70004a0c9413062617c497f83a50d3a55545a6800125fe504c18985f128320e94aaa869d0b8206840e78437011e238c77081e31cd90e9628b80010b82068426d851d10d6178c2699419062617c401492ff06561dc419883a5086a0ff4a0f88e30d2a0b4c3b1869d086e2dc45b28b1116ee194c3899176874b145c00085c10342136c28e886b0bc6134ca0c83130be200a42e292ff04a21dcc3b783a5011e1d9437c44358a2e00042e081a109b614742699419062600a497f825106560cc424c849f086a023c169843708b6194c7938ef51db6) (ReplayFast.packedGroup 6 0x84350869508ca1f6433497230aae069c4cc96f50ad1069e1a888e8801f0e6401086a10d2a11943ec858f017e29844ba800f14ce477442440bf87320084350869508ca19a4b91400f94021604007801d220622dc05f88d1034e247c05390610da3080c81b46958c5a440c09545bf93ea26c4530852b2e25163e2c780210d461e9434a83990c5a008435184650fb219a400b800f0b7e276c04292168b7f15544348569061e16fa34ac3990c5a008423287d90cd25c8c53345bf9086211444888870f221df438296b48b1f008435091032cba163c27988bc8b1f0084350965d0b1e13cc4af458f87320084350910302561194a7387cb109a1a521cec0210fb2163c2c4868687331b4421880210d120e6c1ce8399116223c42a685bf2dfe11748a3915322be26942e589d31d2244022dfc8b1004223c4368847900421a8488187d90cd2155c2df89fb0a5a277c4eb49fb8ad2210c44889df295a276a4efc39b07320f92458c0211162060a1f2c07f1fca0f947f549d38b3e00e40ed93f28da300841ce839908ca1b444e996ff0305274e01086530c52119436887d9145628948e28895110e14b43bf834d12250f961f28ff6939f0d540a88589002e0cb4b7095a8936f53dc1c749a587360e648a3915307ca457a010c58f0b12008433e498f936e5c4c5334969908621144488887295a20ac533493f80020cd419182128d5704acb91402188b62844122839b073e1aac2b184d308b62844122839b0042005c1cf86ab09aa1ccc098493bae664614a7c493586a20702122c8d9134a0df4a618244925311cc50b48f988e65d72478c39d07321a8c34f96fe908f20a442348d9870a4e1246ac383127522de1b087870ca2521cb7348b19d924f620c1c8b7030628923ecd385003a005c06587d91262092447547d986fa19dc2ff893b04764bac18f95708c5b14b429589fa8b27242c0bc42758a8a12da122c4e714190706182838e837b11ac4ef412b8a5e14ac45840c9921604ac00e858f1d9207e42c48581002e003c0de80850382091413a96bf0c22032446a825b11f10916979836302a21dbc146824484eb0d8c0a8876f0042164c13a824587160ce20e0c0172206003c2a78ec9010a16240de858103460d8c1cd802107320e3c1be89352d7a55f408c816908aa0704950841d1bb1070646a88d9048a23e2095c90b22064bcc2a7836302a21dbc508858f0b1216040108017001e164c330862d02d20254107892913a65af4b38827503820ce41be8085139e005c010813107361d5426c88f104c21f644c78a59127e25a40958a3c91e313cc47849d38b12005c4e9838f06fa0de40e089358b12160400b800f010a18447de893493a7005c2c485810042003c2c9838b067209d415d80850c22273e06488d9049e23e2064c017003a032472382610fb124d648088d92b6623e2494d10306c6153c0b4820f02a224a41c582889253557c1c7462d9216005c316931307360e64241841c8c5b242c3168929049e273a485d1030ca20d8c2a7893502d2284400b89d32b4e242c9898a1e946705c4517c0c71261242e316890b048624a24e9d2f322060d8c2a7893502d2008400b800f052e18b408c8bbf010a287c27e89d2943f0e6c1cc841d0d4a485a502c00127a527a632791028f0f0d84328878693cb0d84a3746d18a961b424e2c2ef07111be61ce83990ca61be24b2c651296124ee33b823c84fb406c80c827d04060eb2438c36b10e124d6007801d2e9e574c05d48f386c605a2474c2ff276923961a1954e90df0d4443748e18a9657d2438c33d2cd659ba437c26b05fe0a7a436c3432b1120661bc82d08f9b1834358416d818605b237cc54d016a11822e6c46b0ad1116e40c85cd08b51b461ce83992981116e37c86d110da10643e686f910da11dc00b886f1d7a1dbc22d486f8ede003c942845a90db1b442c485810c2521ae19f954e8df318b437c89c490cb4be40bb48638a8221862b0856e90572804429891e8f9b18b44e2862d0df2163c2c087cd10c219723e6c82b08b63d5443087cd142d20ae415886188ee2712415c9df142e28943188f568da30e641cd88190da2108240cc62d1389205e2af84d28fb3031c49f47cd93be18c451247af8abe13523d4c37b24c11e961cc87a507c60fb48a447a587360e648a183f922a91d8e2a087078abe15ba316c62d0e0d1d461f7840507f645023a6c5630a491d2e1f183ed1fc10ace3738399073e0aca383c39907360bb222dc39d073e1c1a21dc55706de1f320c1c43b23ca116c1cd874b03060f8c798474b88b60e6c1f18f3283070e6c1ce8399073e060c383c56d0ad6149222dc39b0732116c23281828d670fcc1f18fe68c5b0f7c2df45f9a36e4ac22ecc7792a7916fe00b800f010d166e1b985d889b70d443ec44998a7620ac783443b887612642cd8a2f11361aca24cc5bf0932003c0ab801d138a136c05c859b0e0e27942fc80a308fa416a2fcd62f146517361cd8017001e0e6423e80850839166e2cd85cd08761acc13b81570042005c0078399003a15144f5953d0f96223c42786c5022612d22e6c399073e17e221dc7070a761a5421d862d0b7e0e6442287c3110e17348cc8edd109e3c1c07c809f0d8a18a4aea8a04887716fc3a588450f86221c76e843b1e0d1d2e383853b0d2b15a434a85510ea118b6383853b0c5a)))) (q (q (ReplayFast.packedGroup 6 0x4b547738b650e1a4b5c3f387db07de064c70241e980623d3c25d820703d23d92103c7730ee2177439b41e98e162d3a0d7c759097e3d9201bc5170a3a4b5426a403180ae3ccc28b851d07da00c47b284d3097e00dc596403183c6000476180310392078477388051c0900c60188f5f00ae3ccc1f681e30ee206bc54e8ee717d615ec103873b054e0b1c0f487ec840f015c79980311ebe0fb40008ec30b96145c28e84bb09aa06c49168207005638120d7c3ed0b96000476185a10e861d5c2fd8f6310b621643ed92571bf24ca498b8e8d1d5e398407682c700da1f9409b8ee7097620149bf8e048063015c79983ed0b96078c0008ec30ee6145c3b8851d00623b9c2f381af246a0b1440287570e8238147b184bb03c24dfc95d887a835f003c3b9877500ae3ccc0188ee724de179c0c583ed0be2145c28e8f6509a612fc3a48d410eba58942de8d351e36127474686cd165900c61f680011d8616840e4806300623d9476092bb0ba900c603180011d8607241f685cb0b42178c5f587430c7606bc42c82a724ae00c2103c0011d861dd43b7881d10421f6c42e885504a207ec344868b0cbe3d5a0d6c3db1e35065e77382db055e2c2a01bc0011d86078401b405780023b0c02b81971e9e07243d2419780ae1b3474687d91eca078c0008ec30646143c3b783310a3a177c9568f6305460a040d68f1b096e1284645895d16d616bc7ab86b50b561d1c2d48c8910ee181c3d58c870c66065a0d6c00f1d1a00047618f6305020cc419182a30eea1dcc287851d0b66165c259849f12b9015e3ec8f650a2e0cac198851d035a3c6c02b8eaf09ae130c9338ee705b60abc65b83f907f63d3c92f8e0480af06b43ec8f6500ae501c7a7405780023b0c78d85ad0072078c3b9876f0b921d241fc8337266e49147b18e8d10b60a5c07688111cf6015c021849702e6081a0d6c7d9035a17b42ef8f4f05b2097c2028e0507b70104929425f8fb206b42f685df05b201d4773825f07b6381216ccf651e9e1d24773851706560cc428e8eaf09ae0b6c26182af19ba04fc3c8875c835b1f647b280011d86145c28e882b1e9e16840d68ec110b21a0c2fb8eaf09ae0b649338ee68bef1f6441581ad03c601d41ed8e0504be4864773425f80023b0c7b28f4f0b423b0442c86830b9201540a4932f04be3a321edc075263106b63ec8f6510563d3c3a485c903c6145c28e840507fe38147a0806b268a24b495183db1ebe3d5c73084d70bee4c9c42c8ee70d0608b402d81ac90571dd43b985b31cae47e23ecc5e90fb24d3470247d990ce050c75747a5a3d23b9a3c8d3611d191c463b987712b791b5e007818b0eea1dcc1f683e31e9e3c6c2f085b30b2d064e0008ec307ce0fb41f18f411e9e3c6ca07892d1c72064c7ab40318bc61dcc3b891b30e8212ec1e483ed00623d3a366c0011d8607640e18e05193a3b9a103cf1b1eae000476183350a420c8c2878e390432118410394f48d271b34a388c688b7f0bbc49d459382d212c425980470b7a113c1df445b801e0dfc0f7826b2322463c0aa96110dae008c61d9652873f0cb418f829a8737013497f93e527a1020630b85dd0102184a1b3c36705ee0bbc591436795e20bec57f431386ce0c4a122c24516ae139c5aa424589e6138c5b041bd801e16ec9804183801e38f406940bf80164aa2007c0bf0ace003c0be40cd867a2712064c4c51ec900762b08798802f0d04388400f88b628441cf85bf019a003c1228ec914ba14b41cd400f8b7e003c00b801d0b26116c0bc845b1422060c064839b0a5a1e42066c45b14220e7c0c186930f4a1f640de848301991f660c185bf08b628445288a6113ea0ddcacd852b1e16250a3d2c45b14220e7c12289f50a560e6a3c8ca6714aa56cc4a340c988b603221cfc45b09fa28421cdc1830b7e116c508800f002e007449480cb0aae15a4223884323061e4451785691086460c1cd839f14665bf41b9836f023e24949ee89370ac63b5234ac3790d291be617f8bc28c5b0dec8de45938196111a2c4c125087506f62df83532ce2003c2c4837b03de54ca0c1c5930306164c316845b14221f642df86f90aae06f442191830f2316fc0078017003a032c2238a2b2a5224c20dec1bd0ad118b62df845b142218b437c88cc8d5715542e6459388b6164a34ac2ff27f916fe489825311d5163e1bb8f0e8b0356340e381e12239075e87781d703b6070c88645718c1a1d921cec37d0f35033600e8017019a28bc84b4399ae2e4402159d1b110a5079603e8f68825707640e181db1f95003e00780bf88b62842010d0ed039a3efa007c669073202fc0f2802102565c4c3348399017e079400780210256267c455855510d215a418785708043003c1cc80210a5618b4159899e804319a405f81e52e45003e1ce802106f6003c0f28f410ace541405f855507321f643348017003a1aac065890b06aa18b4ad38569139e492c4b442b38ace008448581e5017e0e643ec866905665c14b8942b389fa0acc2df41e5873206f205fc0210fb228aa007c55700421f641cc80bf140216044de800f0d421a5435184650cd2163c422884d0f86221c3d8879106d226f42c480170f4a0544881898f06861df41c486c505ba3bc40008901284207940e5911c8f4b55ac4684791940220ac48f8a672562440c468458f88ca15a22c0c00f0732) (ReplayFast.packedGroup 6 0x540c4801b12962584258816102c6032c8fc84770cba10bc10c85250ee20cacb3c82412df125862c5801508fa47e2170c55f002a007ca3b82e11055252e2c580152401249eb0b81612481087e00f8015026622cc4d9821f129a2584b9991830faa201c44c8927129649444b8494b929a1c84436894a924f2534382892712e215843ce838313c1249e1a1818b031e092c38994f91242252c16e9290843f007c00a8133031600344e789a9024e087c4dc83772bd61f443ea87fd11320b444bb92510e0a5b4c1bf808511be5a3c493807d018e3e0a168c7130569087e4e789a9024e22cc4d983490ed61584390897713920b44134836f0f9e1f44b1587a30ffa1c14158879d0706087c4934a118d8a0a124e7c8b313660d244e749b39366283612e88fc940309a4a4449f593ea003400f84970232160c2ca88b30e0200544ac8a0113661b3c04288df141301f47d44a01937a28824fdc37f2bf126f61b489bd26dd27d607f895893c3092c49049d78a7a15ba4e0c0fd01fe2292459c8b329960d8c2a0800d003e04640ba8169122a27044d049cf8b7e28224e0c26314252456006801b290a55b405d48b392b2003400f8113139e22cc4e080fb0ede06340c789d3122a382c0bb835706720de41c582ab1305245605080a3122a3b244f049c193a6150427a84e302ee0d5c97c8a090abe15bc4e085910b0606340c4847708fa084433049cf8a821b9c259977713ae273a4efc4770add273e2a08583001a1b9c25989cf096a144c1df89db88fa15ba4ebd65d0dce114425a49d3801a006c05b8ec92c41273e2c88583177e59741b0866093934de44bb49c5a5e601440bb42ab8556007c00a81312b7126f644787b1019926c62b1968a8557007c00a813105550b4617182e712990aae00f800d1362044c168818b031a063c0a589bd06720d9417182e7129a0dec1be892112e204942ae9591214a1f541558899044e1e5a4dece6d05523992168c00d002a007c0a889b102260b4409889bd024a3a540a58e62937b007c00a82d1026200340a889b10226229c4a580fb1cde051473142d18652062c00a801f031e0b424d8c00d003e063c0c4829d05361bbc08a491982a21dbc1b191aa920b245c48286cb1231227e48280fb113d26660a88998934b155c2ae8d9485a30b444cfd6c105a526661bc83552355240e129825d04922424481837b29d1263e46980a111390ad613482b492eb1c7438b85fb2cb90b7e16f96ca8a1b18f4286879f0a1214548e8831f0c4d143618d832723a2143431344a98e2212a2397c72f11d525a61bf81ef047a05441af833904e209cc0de80a9015e008a3d0c6770f41257e2ef9324928f3ddcb968f8f01c240423a8c0a501462a0a3a5c23d0d9a08da359c7510d661d2c7ee49438022001c05c49379d6a05ba498c53d075e475c28d84b0925b1dac2998800925321dc3ce492585160c2248fc72f0e52097a489c5572aad242e1b580cc92030ce435d8788837b07bc11b91a9037a084226fc56109bd23c625993df095d211e423843c91d7158c3cc48e98cd2111a468c54f22064bcc45596e4919b0beca7c48bd8f86221c8cc91970ef922de91494248d0b15842a0879d10ee1e7a02ad5d12b9d00ae01581c700aa1a1499745d587da1d249b285d491630fa423a9263265522ae1b095092d9e4744322825e90ef178c8e8861d02391c86390907490cf01c41eb48598c3a179412f45738ae60c3c75848558c1a1d723cdcbbf2cba0c7418d92250f3619cc2fd484d876602c422e482b8abe4d4240ec5af1a011fb6023950d078616f43c6400f801e5bea3f3c00f2a811f9600796e28fb7003cb1247d9801e5aca3d5c00f276d1e9600794d68f23003c9d64781801e552a395c00f28a11c46007872a8dc3003c7804315801e0c5236bc00f24051b3600793008d07003ca4d465f801e501231fc00f286918ee00794ee8bf7003ca6e45f7801e18fa2d4c00f0dc1165e00791e689d3003c92144b7801e49f2198c00f246d0b660078780823b003c08e425f801e165a011c00f004509468fc8585085d081e2b1871f0f3108061808bc283d301041de41e381da4cb20d8c2e7195506be2f095a2835b14ecb9c4197850238320c9c001032e064c75f4197840608047154193840a384a064c1c303b2378a02bcd8d185219ac6c340379a2a303a018c0011d86078c02b8f3300623d3c0c986cd1d1a065c78d85ad07c64e9c4079257006e3b9c03181b10baa12ec0d782071ec900de0f180571e6600c47a781930d9a3a340008ec3032e3c6c2d683e3274e203c92b81ad1c0a127428e850f09624b5401b88051d5e032469a41ad85ba000476181c725ee3b9c7b281011539065e00780571e6600c47a7819303c616cc9b58f650d9a3a340008ec30eea1dcc28b851d09a612fc0cb89c90b2e178477381c71c0a0104929813f1d5d065e0c980571e66000476186d703863b9a0c9c0311e9e015c79981e30a2e147459481930eb206bc269819707de0f8c0d68e0483272ca40188f4f00ae3ccc28b87710a3a064c0f483ef07ce38147a092ed1d32185c5bb971108f6134c2748dbc83d30f8c78d419380623d3c02b81e30a2e14740c98711040e0b1c26a419380ae145c28e84d300ae3ccc59481e91eca064c0cbceaf1eca0cac19886d7032d064e0f48b2900623d3c02b8f3303c6)) (q (ReplayFast.packedGroup 6 0x1dc41be833883fb07f44a282e1049e294a0fec18d03120d4c108809f2e1e18a4ab088a305c2093c460400d801e07f400642b98ede5a520fec24b04ba235a0cbc46b038221a2007c1930316063400a8189001e0d4c3d4927f0421003e007800d91be062c006801500fa02140cb81c31f9d065e0c48fc4801f064c0c68189032e0b741c3813d26420d7cb8782110c5202d4506800f110a16442c1865d03fa0b7417c82e711fe510c46e41978b22160c09e932106be5c3c0c68189042202d432e81fd0c52065c1a18a0c853b0e0c19c4197831653e415c880913fa298c44385372d71003e0068015003e063c0c4801b0ef65ae4362852d0a6e0a744f5800f032d064e0c988d28573227ca7c40218042070c0ec8fc6845b229c0c941fd831606343b4413d85721dbc47a8361027a46ac453950a827b23cc47a83610b22162c0c58015003e062400d88b907160dec1bc92fd11920cacb47867f25f60a6c09881fd038208b4873813d218107f61bd81fc91e70ae445c837d11e523d60c988b891e724640bc48ed868e20e2469d70304ba094c48448b982fa0ae6476891911e60ae4a4288b906fe5be245cc8ed06c60ae4ab69485122a23cc46988b9114a5be245cc01f002a04c445c838511ea265c48d89fd024a0294185902491eb22e447a88b9070a25ec48380a50616411a47acdeb19560cfc48b42b991da246446988f50706289c15c8deb143508b60c5910f2276423486a822d11f7049449148f591e6098c125893c91e723b40ba89a091db274c46493211341236e1bf82da91a713bc00748c9831a06241ab821103251da61c187688f7b03ec17987bc8537063c0c48359053522e617d88b88da71b1436948c5a95e15ba45cc2e7132122ce2b08f44914b1584a5f489f900e460c44886c8913b155c91e405586820152364d41b0d9252b23b4c67704711b4e07c97548da302840ac42ab88f61ac213ec35b2ead08162a788f284071b4c00b419383260dec48188d70486234a0fec92106f20dec4918015003e04c409282e3071643520e0c22b044e42120cbc27d12a5064e1028197032607f40e0876f0406206415586cb14350aae27e896a840707042c18595040a1dbc0fe86fb1ec5065e102876f1441064e10181c1040a07f4006801b055605d405b81930c521b442c185950ede1bec0cb8dff1149065e0c487690142572c0cb8e128ed31dbc44e8f628da31dbc4b688c9014203ec70642038382160c2ca82050ede07f437d89051ec507f610281fd113e234a0fec2050382003c3688303113e1da43b787710312236c47e88ff11ea23741a4852d04d20dc476181fd04061ffcaf746d1840a0c8c1c741c1840a0c8c0e0820506460e3c10286d1040a227e0c581891dce070c76146d185fe23ec46e85950ee2162c39c88ff0e1a3d92102c18d031e08141ab889e840b243c10288b284fb1b2c4f8420586aa09f445c8189040a1b4245cc00d003602da459c18d031e227e4598338913b232436588c486770fd49f9427d804e46ac1aa83510676003400f8189003602dc45c8113113e263c44e88db11fa234c76e853b01f61f2c447838d04f9227e00f800d0226062c0c48253113e01f47cd81c31f3922e60068015010922ce00680150036054405b80d2914f06340c783532e1e5c2c19c4819948e258c3658a4a8657196c1b0970e843f0c0c10f42e186a600340c6818900363854b8742b98316063400a801b2cf2032c120837f12fd0aae006801f02ea044a10fc18b002a007c0c78379133e2062007c00f003e003410f81750226062c00a8189055625744e082b911b6021403e8f9f1f3607147ce42b9801a00541c5838d11b6021417042ab801e007c006821f02ea044c459801505560b741c5838d0606021415c80fb05c223f44768a0111b90b860c5818d031e06247928339019239a215cc00d002a02142c185950e02007c08988b9119222744e086cf14110aae2c1859511661c0400f800d0226005404282b9117222744e082aa8573003400a808501f60aac47e88ed01f6003400a80850d9e5b640a690b48557062c0c482f30042070c859400f803e003410f8175022622cc4ac8015129a007c17081330a7a05d415c96710556003c28c89610add003e007851723550aae1b2838b0556229c4c989870a765d4a007c0150036032c00f82e1026653a400742b9801a0054043838d1032252c4c384eb12f1003e0068015010e162c0c585952ce2003c8d58f450ee21d0419581250571258628f951b028d003e2c8858b0b06003400a8595003602e400780d32bb246aa4a6c01f002a0b84099853d02ea16442c5818b001a165400d80cb23be02144a6838b071a0c0ca7489610e821a1c4b8832b024a25dc23b80b901a646ac15cc2b901b6376a4bbc41d128e0ebcb10497188fa54b24b0c5910b161584282856f08fa1a024a6c00d002a007c0998085129a20660c5818f103125364bf894b824a0b8c499d0a702923eba195c997124656cc4c642e18a7a157c24582e10ade252c258421f916627d410f855f126625744a6853d065524ce4d082ef067a087c2af89f51166160c00a801f0b2a483c4b087010ade24cc51b87210e3e04c43ae91fb09b124ce0c5818d049632aca7c8933130627ec4034961843e157c90788b313420cae0bb82e10ade122c0a8855f0b22162c2c1818b031a) (q (ReplayFast.packedGroup 6 0x15bc2af84e3141522fe02a85410ade14542898531117d23beba7956d06c605da45fc9dd14063b243c5961724364902299c2fb002d14c602a85410a6611f42b7855f141615741bb876d024e25ac29c8531116a280ca6587ad89da2872299c43112a628542ae876d00aa098c4d192f90c520d94221c17511690d961cb83950a72028c221405587220e5c1ca8a230ed60154232847706ca253451489dd0a6e20dc28388250fae5a0c21f436580aa11dc4ee805508fa11dc2328a2307220e5429b83650ab628544ae8631087a20b43d887cb2a7a22d40ba886d13450d9629b876b072e0e544a4850706d21f5c787923d12b9015602a87ad14460d9429e856f0ac228a21b2c53314161dac1cb83950ab6049c2718a39117614ec276883712d628d43e0836f0e420d92299c76b0a8605d42b785510ac228e452289bb0a66049c1b4896a8f5b01543d6812714151eb62ae837714461dac4b5853b0f5a22d2454c06b26191eb62ae95eb0fa21eb402a8a230ed60ddc4b5853b0a6e149c2b785130a2a22a445f89690faa2264a3e8175124e23bc4ce48bf917e249c4f34969872e0e4c38984c691df16fc4f9896912a922a6511876b0aba0ddc4b585330a7622ec0ba88ee80ab157c2b785430a4e142c3838055140613dc50e40558abe288c3b58397072a01544a688370a0e1f043eb923d06ca1c9c26b811f2bd628e490388ce86cb22a4903898480ab48fc09e94c306ca268c45a8a0313020b9c02a496b872e0e5428387d702dd25a692a945512f9258e1a194f892c30bec774495d941648fc4c049598a7e277a4a9c9dd08da28524a4c76b07220e5c1ca8537106e209421e8631135a05d44a4494d8aba28a24a4c949129714ec29b88ae92931dac1cb83950a0e1f2c4ee953d116912663188498928b1b14b0248ef934e0974477494187021a1249ec35124e124e60638c2c92570584b5d81189253082411149238d8a5cf2490c26b284e0a8a47bc1ef063a09c410991a9008a008a355c5370d5517f61ca8397100115162a294d1109e03e444688f70bf9247e30684790849246e2a0878c8087010cb3a81149233194c8e5454b8a561aaa0c6c37d06ae152c0c64917860a5af408b4915898612fc866490f812e3192484c0492c95241e19291ac920b433425f90d29207240c07d80ff1549240e54780fd18c123fe14081948e2b1ad43a38714832b560c0ca47998b6e187c12f400d801a1e623d0c00d0f411e060068780831b00340c64193801a064a0cbc00d032d12a600684a890b3003442c48fd801a247a43bc00d10ed22ae00688aa91a300344684685801a1a1247dc00d12d1116e006845a91eb00345b547e5801a1f923edc00d0fb51f6600687d88f5700343d547a5801a1e92114c00d04511c460068710866b003419a4315801a0c5236bc00d0dad1a0e00686828cbf003432f463f801a18fa31dc00d0c7517ee00685fa8bef00342fb45a9801a16a22cbc00d0b2d13a600684e890af003442b4331801a0cc216cc00d05b10476006811c84bf003412f4023801a008a02fc05f25b107660ec8fce91e707347e248e79c8607340ec907891bf157c8ef41d1a1e2074488d81c71fe507460f081c91f9900860e880208b031604ac690f303aa441246ec55f1e89235e2ab857491a714f44ed457588e615d2464c2690f4523060138338917321f4b90479986ae1eaa0ddd48103761e62453c6af0c3a1ac2075d4950c523ac202cc40926c1001607580590009228e13894b4913f1704471484d8bb64a7a420c71b04e60b5240cc5150a264904abc96168f43151c373965d0c9218f43c4875d063a1804941825e8f3711dcaf0413786c65c52005c00b000e04da07bc2c3057603da3c0c9750dce1e6a3bdc54d109916fe19e85be886f16c421b42c9864a0b22383c53d0e0d1da634f91c08e5700f49a046f986a6569a33fc3830f41196e1bc86f883c7010c0f145a587d216920fec32703f9165632394008b23103c9a3458b80023aca2c1c0011bbd0e1e1488163022d0cd63b7956e86570dfcb7042e182a6505a14dc35f2d8d0a3e1b796ae85130bac4f6422d82a20a22114c3010e55088e000828e843f0dbcac941fd866a1e020cbc563123e1e720c7c567031e05f20c9c56306ae0df40c6418f8a522d1c00f96bd09fa2d3a0c6c9292465062e8d2865b016a54eca0f8214831311cc5a6413d86fa530a00fc52d16a1005624784b0801f07bcb53400d8326003c006813d0029006e0e0909f044a448200ac3532e1e18a401382e1031a062410881fd016a006c00a89451242252449583490a6e1dfc446884102ea1aac49c4015802a26642c18629004e0b840c5859502ea5a3c10f86fb031e007c40c80c71cb5063e11182291c89007e12488e7031609240cb88fe802b18a401382e10316005400f817502625a3c116818f132e25ec4c58375032d063e1b6818f0316298c4fb8a4b032f14ac0cb418f8c5204941b6832b0a5a155c0b787cf110e063c14d89528657062c52680c71c62089c835429b86921dfa116c9451256248c47d89390a6e063e235843a80370d4cb87818d031208440fe80b50c52009c170832b031e0e1c0c6818906a6084405a818b00364becb47829b071608b477382251cc1063e0c7818900360c14b974387924625246f589408657063c0c4801b05fe5cba170c18d031e) (ReplayFast.packedGroup 6 0xe543b6855509f613cc41294e3108a15a4401888d112a1e540b38445138e2734b5e868d1e0e2752222c16711a20e5c1ca8393087a538c44a85550f2a14bc3b684f3088a1f2c9e5884509ce20942b48803111a233c3468f0709322004b5e8a42893310f41c9852f088a1f2c9e584f311a213ec24c8a030dde256a467ca3b12ce27bc51886ef2c09059e4688397072a0e4c21e94e3112a15543ca86690f261c14297876d09f620941c288450ad21194401888d0d12233c362884f2a5a059a468c397072a0e4c21e94e3108a152a467c393087a14bc27d84450f964f2c41287610eba0c143068950904b0e4c2aa843d0a5e0e5c1ca94e3108a15a422287cb119e209427384fd279613ec4d589af129e266c377960508d62672467c393087a0e5c1ca94e3088a1f2c404834106d60e240a5917c814f10f41c9852f07220e543148651014d232e1ab87e4918f182435847c78dde21ba222c43d072614bc1cb83950eda155428340a7923a029c95884450f8d22ee51c8a6514ae59743d086490c7a22d6391871904bd22be17f95fe915b10f41cb839512d121c629c80a706d25ce2423c7710f3e394c18d8335866a149430f91d0906319bc286478d8cae1e3233fc7330cfd10f61c988b5087a13cc501482d8bba20a63f68610904b13cc4d3481588a60d923d5c207220617943d5480189e6139c51647ab86c6081c3d5863b0c3a2342340c8fd032e23ac1c185e50d0102ae05580b100451fb62d885af026d10f63f6843d2996288a234c391072a14ac234884725791fb627e8a1c8f6313cc27e8a348deb13cc2738a39027a28b221ec43d00aa05f427e8a29143a139c09e8a0a8d0b155c29683690ad2037c0b8443d89ce282c27d84f309fa1554296876b072e0e5421e93b30ad110f6501848b08ca10f450e89c308d6277424c83af124e1b6c37594d312951766ba7817c898f153c24586f5021e12ca24cc9dd140658144e14443948604f44da44418ce6081a21ec47314290e4e02a8a0e86cb0d8c2a787ed040a012c73983c30b7204da0b3c99b139a26fcba789d480ab25dc22089a300aa05d451482d91446059c50584df0e0a156c3b5839707260e5409384c71062200429d88b480ab059c220805506ca266c27589aa86cb110c1b2843d02ce01542ec84990f62271a2ecc16700aa25ec4e84499ad7a126429d8a2289331db40b38397072a157440087cf06ee3c3c505443d89da059c02a89cb0e8625ea1b2c4411345059e22089a302ea22bc4a6836510e222d429c85d90a720e441cb8395014610fc41688290f9620e40b3843d0aba299221ec2d910290d964a688af00aa10f424c868513aa0b6497c89d90c521db42ae83648d0b14e41c88397072a028c21f882d10521f2c41c81670d0a157427f8a5b05b2297a342c397072a14e41c880a3087e20a441687cb1072059c476813d0aba1a14532443d929a22bc02a88ad129210f446584ff09ea231cb5e88ba887b0e441cb83950ed614dc21e8825106e157446784ff027a231a4a6c8af00aa253240ad2f90c5220543b6855d06ca22d240ac391072a233c52b8539290a10f440a891c90e30154438894d88ce270a438c2d9086221c451188b50bb30e441ca85d8929710a412f48af8abe01540ba88af271a01544ae856d0abe0154018848b129603e48f184530892051c292494b92da13fc0ba855f143a122c1cb8395027a5af44a58a65119e1dac4a68969a33214ec9be494ba5a2288c3e09199116922be4df88af09fe13d44f989e3027a122cb5e89ff13f221c43b6855d06ee4b444b587c1027e46624a4c6290c624be446548719296232c29c89f88da7221c3e191990da6213a3c0c55f25691de637a91a48b271b6432f4441929201544e1844113ba3d142af84eb1415110602a84310882164c3bc84810a8621821ebc3d507ae15ec00383be8b2711043c0923f0ac21dc421880550ef205442a1856f12d2122c29288710b2619cc9138011003225fa2c9c77102a2150c2b0848b0a4a48fc00e872f0f3e081c394831b0b26043c086810712ea15f4217801112ff04c48fc84d492eb1bec461c3bf0fbd21c697991030de218f435088fd00391de602a87788f0301543c089c30f6313d42758a2c8f5b48aca0e97568ef3270c3bc88b48f03282c3c08a230ed614dc1b4855b024e25aa3c0c4410f021eb2220ca2908821ec44ba89690a7a098c21880550ade1c1c3c585131476259c43888c3149d244629e856f0a26230e373965d2ef25114259444192d225d4a4280551386119c22047b18f62015413189cd12ea25a43bc88c32996293c02a84ff13991ec6232897512d20154a42844193861de448880a5116a1e2c1c894cb220618a450e8441105a1ec4b03895a92eb0e1402a8177138625a45148a2309fe13ac50e834312ea57c492a81b1131125d63b5895b0aba0bbc4ba497b89d613fc51f4979877a0eec00393e892ef015427a89c28ef3119c3bc4975872e0e5429b94bd12c525b602a89c289330e441ca849892d301544aec9c309ea280a342c4ef12e515161c18684899f0ebc2a286c528da5df431484cf24811116414844492a71b143bf85318c5251b202ac05512a614c416c89a292a70154298886308fa25261318a148ef30e441ca956b0a721de2298c531145122fe0ab81768a6314c445f847713b922fe45f80550a82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b743e0918310e106ee067809f0142027423081bb17c6093c5c041bba9420df43b88353043206ec046918d009a01e419787e68d2b2acc07588690d2a21bc452888d115e35a2446c86901d62acc43788a52a7a1f04446837b03de47dc6c648bb8c52009c2d783530df207bc223862d0c821784a97825f0ee60afa457cd6d1bd6596466081a718e121be614824916911a566ac886901d62acc34a953d0f82460c437888d9796094c5a4486f914a22b43afcd8d2b22332234acd592a7a1f048c1888d0d2a22b443782430ebe3102456c3532ce11a5634a8cdf18820dbca48488d8ac25284438c7a3185233241b9947490df2e04a948be890d32acc6ac962f1b0d214669f84ff1b7d211e26d83530ca607bc48c964f0d6120de23e87cc904b1ec40bb480386de049407e92de900314fc23b88608f7f11dc26747b181d605d468247a3818e30a23cad41b287603a23c2c653016a524a375c0e5202918be20d85e92a0517f61d7891e8ae702d4ab9443f874210fa24cc499156513e66df9659191d12666c3884b179510ee6c4884918f10d361a487be86332d240c88c7881d703ac0be430f83de47da0ffc9530ef9057e02a834d06ee14b42b4886910862114448888724a25cf43bf86b50b9e168c317885081d736140af950502f20c640ff8d8b0932155c29680eb08764e5c2398569108a221c18785fd0aae14b42398569108a221c2ba87712e8246441308b6510922be2187c7711992155c29684730ad221144438843230615d41aa82ff09f207bc19580c30ae605c43148631061e52543be8d690d9631c2075c5570a5a0dec1aa89352ce2361c23985750ad2210c4229183110e48f46278b95069207bc0759465198117f666e88492bfe313a24ccdc304c22da20ffc31903fe361c2cd8c288877049421d8473272d07fe0ff8c3e863305e41aa815f093254146c583192ae21bac2fe94bf0a12144c2ff867706f61c7438b87592a6607f435494f109e635ea375c5ff2ae21dc4b38929303de14ba18cc5570ed60dec5b4878519be0dbc092923d05d21f443ea87fd09fa13cc27d8dc51b52351426d860d19260d24134821f06320ac438281eb03521d7411c86eb0db6197a3c2c3552ce213f46e246f5915e324a24ccd8b1852155c29689132306210c27e84fb0ad212642358d891a523564342c653247507fe1248b6682bf36140af81ff0d0a07bc1bd8d8b23ee210c37a46858d0a1bd442191830ebf54a461446f58a5a15542b486ab88e6361a0ffc15f02f207fc0f7837b001e1bd48fb88430d56356237ac00f06f607bc6b591f71086152a0ffc15f02f2362c296855503fe1a548c187d51086226435585690bfa52b4232846f0cd21ab435786530c1a348234ad5292b2230020ffc3552ce217f20afcd8503fe362c296869502be155437a415f8aaa2f8c23985691086460cac88b9502be13e234ac5550d0a1a5437ac5751b0d1a565c095b317c51a1661f95b31b8117f627e8d8883ff05e41aa849903fe14ba298cb951bd62f92297c4f904a613f45b241fface2136c09a876d06ee14bc1298b0b16ce2be400f9591069a09a43e787d50632221c0ff877e8a5f2e545f38ad5024a14b403e8e3108763eec33484652a5a023227cc4fd17c9126624c8b8104a62b9a24cc24304922b52234c6952e62196a222c68311ed110e2a78964887b1c7400e44398f9e1f443d187fd2d610e5e3af83ac872b5ab491e43938d8a14c21c8c5710c1a1ac496986af0bc61a0a178c1ef06fe46448bf952b02cf24fc0da868282bf0c0ca21415d820e585a053c7cf112a4944af58705023e1a5202ac3930aae10f42978397072a01540af876b069e141c40187cb111a213c91881670932269a02ac0550ed6057a02ac055087a0e541cb83930a5e155c401888d014e0574362884f1445029e21e83930aae14bc1ca83970a0e1f2c053805501f222b48be84e709fa110c52d415d887a0e4c2978557072a0e5c28387d700aa05741a08347069e26d44b7886f247a26520aec15d087a0e541cb83930a5e155c401888d0c523c1c0afc0551445057621e83930a5e155c1ca83970a0e1f2c0af809f2e3a17f4422856908ca200c4468055241605747838a2282bb10f41c9852f0aae0e541cb85070f96057c2fe88450ad2015421c89f902ce26740ae836f12fa21bca73895482bb10f41c9852f0aae0e541cb85070f96057409f896a82cf10f41ca8397072614bc2ab85fd108a141c3eb8684814f01541c9855702ce10f42978397072a29943b5834f115a141c40185fd01f21f2c446884502be213c3bf8569013e563c36292310c5211944ff948f1471015622280550916151c053856304b253c417887890dbe0c5c475872f108d0c5e43b885909a50bc62b1831b06421e7ca76819684b3158c24585470ede1e148e886f106360c840cb94eb0f3d029e02a878b0a8e11141c9855702ce10f44b9825914be13e44ec831701f2554c4ff80a7296247444dd836105e221c448e40a782ce0e4c31480a708d2295a18bc43d02ce1e2c4b983470a8e0e4c2978391072e0e540ae87c10f8620dc40483171e323a2cb3684ad2cca26ea12cc16700aa125c22287772d7a22ec5df89bb06c2096448e417b8b7a0eea02ac43d02ae01540bd849982ce0e4c37a87b0888b0e4c2738a0a82cf0e4c27e8a1d06ee0e4c21e852f072e) (ReplayFast.packedGroup 6 0x460caf58c329337155c2b48843230648f45ff499989221b044cbd55d04bd2656009806700d6136445a96cd2ab9166e279859a932702bcb2d894691d720c447e825f0ce623aa4c8c26901f65a724c7c40507f23f7a4b4c7db12d126362a591ea9317122c9cd4989995232941d18ca2930f106c0208422930b158ca5f49838d5e1ab4300868293031bb4303876692ff4aac060497d83361824a92497b8bd21774211497791fa23aa4bac48b09a601d495a497384c6092c12e8aea92d31c7c3ae860d12d125be1258c3292db066c376860b28b125ae39982d68cff158c33f49698916158c38f89b111d646542694967818e3022420c72310812576a0982148f1b161c2bd87230e021d72345d15f0d16458225bc3610dca1e32056c4b7015a008a14ec77103de0a724adc36928c1255603691ea92a7155cb78459b95ca2d742cd8b5892a3031c613494f88e611bc696494d89e630e23cfd5210f3d252e097812d004525261738cce927b2c8c1758b00924f153c39188aa906720cc9a0491f86be054419c955d03de1a1a428c50b27d51186a67876126c2117442884608c8f1964323825e896f12dc01144f9a8f213e248ec00f019d246639a872d1cad23de215859691b7592c8c6842091a3037c06b905a919f11cc2358d5c9127425c8b1915311264462027c08d009d22de3ae82970ec922be2378d3291371814305825e911b13ec2798d3a90e743540a18fda90e3124426b486f88e6366a436d0df02863fc2434c2510a4921463298484908f14b42948d8081ab3fc484b80d520b5210624587db116a0ee4bb844b7896e4d7241ec46f08d6347241dd1e9285a46f23dfc7bf04bd20ce0578825807a08123f3c119004602a410247bf89221b0a00cc0190926512a3d9c00902320812325c0a90c951ec632b86fe8f4f13f42798d7e861f0dfc18747a384e20ae23afc1ef04211cf62358d5e8e2306ac158416782ce0afa2c6c683127d14be20a84ae83b3076487942458ace05e4116c60f02ea01542a7822d12ca1634122852e8d570afc119865f0471091611680550c1e5af42a7896502ea09142c6cb6104a62f82122c24504a61d7a2bcc7110bfd152e0098007023108b630781750d560154307854f29624bcc2db81751b1e1634102815106ae1dbc2e78579016a083437c837b12020ce4116874b0f46155c3d383090a960afc421873d04c22d223d3c0550c1e5afc45b47a386f61e9475c4769827642da3afc4f317ad1cf644891830d92370a2c6c58d02c201542a792f30b9e1c760f7829a8b1b1c7402a8ec90b191c7606787a30c1e05d43558483212d152e2a585690a5635b238bd6ed2be636ea355c6ab1b091bd632f86ac8d2b06d446d460f9a0a01540be8695290a097430746d788ee0ebc20e46958d2a361a36ad1af036a1e4234ac2631a0919ee1b08bbe8cdb06cc8d7450d8cee1434a5f85090bfe1c7438b866d0bf6598a18ad6cf062919b618a974c8a97152c27e8d688c9702bc0114637ad9e22aca8487a50e3a5d32247c7170f490576247815c8c4b195c322825e8c1f2b5412b8b1c8b9f173c56a825b16c5173e130825317c516362c68c3d04b62e022c6c24f04862f8a2bcc57915ce098461e4579849e09245b1432f928649fa18cc31917950a96152832e8a6314b42b4883310a513e68c684608877575ca9e43978aae1ecc48941bb81f60d1c36840559b1606ec02a805685e3186c2e786b50c6e19b498d839685db1b5443982ec84671dcc9064049809206920ddc05701d606ec1c2843b02ee13e41b481ef02a20d7c2bc8531100e258c06682fb046637141788c908af313e412e815106d207bc298880710da0334664822915f114c68c1875f1b1a0dfc8fb44f9914a10ee1318d86837706ec02b405584ae2f2a002c05500090e5e02a883a865f01542bc42ed80aa20f2152c0550f4d08ce17d82e719b9086623e88608377092c614405781d61ec44128ab30d2a015c23d81bb114a0864119832f08f6229411984db0c1a48ec4b882a50c961f0432f918325a60c0c3af4233908e0bb210cc05701d606ec452869508f62acc10c8233065f14ec19787c10f96460c447875f034e10ea197d45f054a2fa40d38530846703ac34a8057037611ec10c88a506f62acc1a7853b09b60a943e087cb2306223c3af83032ce20c7418f832f0c0e02341cb86ad0ce2197c31f88412d0202fc1198073128e12669a48132872f1da436b823d174a0b52197c6b10c521b5c1cb42a58a764f2ca2f8b8c84330d4c32981ef108e1ab435882130cea16d430a41bb8d2a03ac02b8ab3116611ec06787a30432425c3e780e52b89015e07586951566015c0dd832f0f7e0a92197c1bb10a206ec197850509be19ec24c803106f60d4c37c81ef0b1a4a4ca2084f88b1b00c4a91873d0c1e1afc19c84f9804e1a647a6432f89320bb61a991b50f9e1d7cb1f8dc52cb21bd2152cd892b7635ea0ddc2a50f7e06ea152c2a5093258fc6c642a59b0e158491c85050f4a137ca3581bb077202341768261165906ee6bd84db113631e202bc695156603ac0dd80cf00ae14fc2b089df09be1414a90858d0c4a15f42f192e706fa1dc4067860f0f46426c72f9099127a1a6427c41bb8376033c02bc0d100ae1e8c84f4219a83636320ddc53f0ac2141426f94a110020a942f1952128d64b9c31286230376)) (q (ReplayFast.packedGroup 6 0x584304860325da1044320820d04be091c471873d139501e62b38179270a011436683df0de6110c067805906a6234408284650df60de44cf89ab071e0f3c03c933309b11bee00f83090372268a379c0cf0ace120c46788d10dd6425c986893900d601a413088928d9b02342b3847f019e234215dc72d0e6a265a11fc73909b1065e130824909fa3122044c0c7185d0116067938506a60aec97285db008a069c91f868703e625b2022c2bb0bb64b9402c938506a608fc3518197139e1a1c0f98213042e01144689595011213622c8c93f06a626da0cbc35306fa55c43378197138216d42d8830928ce0584945423f938e08fa15dd38506a6159c379923f06f205e4068838f0576164436686a1127e26d426c8735057a247a366c6f3247e03449c2856702f2110cb5181a700b21ac41a6864d0bc61bec4e6846b13722ce215dc6f3247e03449c2856706a605e41bc838f2d461b3423f86a1127e04144cf89ab079e01e42f382bb123d1b3635889470c9a1b3442c899f135601e2379c9c700b24e1411f86f3139e25f42c889d3ab2a13624e6c9cd22be459c3a2916492fb159c0bc8059270a271c11f9481088623442328f95003d1bce9c28059138e08fc1a985670ac60df4ab8879d0ce619bc0cb83090e521a0c37986b108ca11fc4be89ca847f0d4c068877106fa0e3c11f830903e6545a4e8c37d032d16462c885e50699273e8d985e3258527366ba8397185d272e6b3894c92530e2c49448e386f208ca468d67f01ce037c7cb46eb91a21bac471491992320b6a11fc0d12a4208fa222c1b3088a060c19c41bd86f60d4c22387a9037a06cc4cf48fb8f5206cc47d49af836a26ba4e4d23d1979271e0138147136318a4a8c444584e606d4222494d89fa253200fc01f1361265e15e89968e9b1dc43a649c384c20924624494d872e25324e0c5af2c7926fe1e685dd09b126ee28492c69373092460e49b189fa26c24dad35527ae4d024d9d08701b63f524d8c39715d926be39a82d6935b24740bc473989221ce2043c48b135e26b404349af808200f425849ad80ce01aca3b49ab825e267a4c6c98d0409267e0bc88a38c960584096c12d11451cf62358d630e7a26766f58cbe933749ac10848f9a556250c47c4999818e30c24cac0c71865264e32c84d692db593c10b492790661d9a360c3390d825b3426b48f9acea04c2471c8d1212d20f63b98647127d20ce20d86850845016602c938a8f1b1c8c08d86128e3b147c4cc468580825cd20eec27f03b91966a0384d28b3707bc1a9947b23950a6e9e282108313062414d45738af64e92297c57f0b0e184a243d3ff09b110b6ab284d2872313cc69b429b803e0e5c57140ef82a603ba04ec943261501669c280592d7a3b24979854f06ca440c49386d91156191404e889b079a108441984d8813b4e1402c83532ce24bcc36c91032d9e3b24abe96bd2ba6054404e81ef06f61d2cb6882b8813b023447c8567090e06e44c9947907325d0a02cd38500b222b414d860d013a136c1c88889085a1f643ae84d910a21c741e7927e885b0dec0f783532396084c05789a924fe01c446d439186f607bc1a995f7088e001cae483cf0846236caac409da70a016414d8685115a0274af88305072211946b3842c813b4e1402c829b0c1a0d4c04e838f0ae21d9c19387d92c4502769c28059019e0a6c342860d115a04f40dc85730a9249dc297859b013a236c2328581003e10b204ed2770a92122c1e783cd080e12bc25887db020e02722cdc60d08460f341a6452f891618349a0808500d613643ec87570a5e1ac22b9c60d1ace1e341a68465085b0e5c4cd434d8d5e229c343429ba70a01642b3829b09b624d406783272d4e11fc41e808d2cfd0a6e046938500b20d4c14d838f064e5a9c41e856708fe569c067967e85374e1402c88ad0ace023414d9277085a11fc1a680cf06f6222441d84d90fb213e63ac86b0885b49dc2a480b52a7615cc27c941f113e5df21a6c549091611fc4a381610962520c8c4429b80b202342b3829b001e11fc41e974300fa3fc2082c1051f2e038480a429b89e613ecba182491821041606d80d71efd02760f98023085a0272056cfc9039e3fb202cd38505360c1413784db027a159c1a680b50a9a54ec085810501a2033c2ca80ad00b21964242896d0b35210645a87648cb303544a783cf1136108a02cc08d00ce25b445a80588b3722d444d8764869b4e1414d83052be2136c09e85671ace233c2419133019e425c063814513390a6e9c28353069a02d4a9d829b03de1be4230c211134e238a14dd38506a659c41a6813d01a21654067953b0a9a02d40a8856708c249dc0838841015a166c1c78761064e0a6a2cdc13d01a2165442089750a2a5a2432c8353071606e427c89950422251c19684852c8e0f3c72b889b0bdd11869c283532ce204f406780d10372006c2cd82611859016623094cf0ec21d9426c840d00b211721a6c151270a04f41a98567069a07bc1bd9671119e120c4cf8f4124ee0ce4b648ff12cfa036c75c909723765b424d4d5c92619269e10b85bb04210d362b388cf0906033c1a6909693470084b2692a093434924b1b499f9ace233c9c2837b03de04f42ab85691086460c8fb923d19a51b0628e86c106710d3649c80c70aae30c45fd834d18390276011864b013926762ab85691086) (q (ReplayFast.packedGroup 6 0x12a641885a90af612a24bec4e700a925a64b48a9101fe2aaa4b4c0fb01fa31ba254c67309512536abd86e8919f02845c848cd83ea008a3d9d6bd00a91c0e1a9957085c309a438141f9895219cc17087e50bf608cc9d187b303f11ba61ae86e91e0a0c04135954691271f5444c94cc8f77098c6cc4579906215e432491d08f430bfc9d8473d89ce00141224711888605e2381c36d0e0503be07781188e070ba438846c989ce08b22e6cd130e1632ba16ad65d0f42192431e863e85a71d9416a82d30c025542298c33f119900160028003177a14ae1298b3889e3151ca788258894316e42de9758856b4aac42842838922543a0b6c345056a09a40c887052d6a0a0a062d2152ce10016002873d018a096c0018005247e05b2235c19302f105b62ab852b08d615a44219183247a2e4a062c563297e14ac2ab846b018a15a2081c13d02f9031691f8968800b001446780c50006040a062c0c5000a1cf42b3817d02da094c12d8b4c82db159c24180030a56155c2b488431122494438291832bd6047c91e8b9306061c0c5688b8b05e644ca062c005129a159c0be800500064e2c062810397aa094c5a940c586aa210c448918300061cf42b395eb283652b4928811f018619a43828483018a153c08191af0366515c46841039086460c2ab923d12d2096c5c940c58aae000c331846b0ace120c8b080c504a614c431a8b72818b2f4c3188bce800b14ac2ab85cd000a4e2c39e856702fa155c4219183247a000c1aa9671018a18ec3918103173a094c58941039122460caf586c9023e559a062c46b1122460c2ab89ad2bd64944364811f0e0a559a002c9970ace00140be402586fe49c2002c46b2716210c8c18557247a1cf4002802519a6153ca58863d0c920d54ad3876f06f6155c421918302a21aac19680c51b3e13c46c140c586f6232c4d586750e6a0b6c11d811f02d900962a794b10c7a0d54ad388432306224436489ab0f4d001642191830aae48f442288872716000c2958005135a069c4be89b117ed001639e837b1086460c2ab923d108a221c44880032bd6506c364925123ee047c38281f51346214444980c5018604841aa8157034e06cc3339457020a486c62d80bb004a011c06d8fe51ffe3f147d5818109420a0400287bb0205268e39e884306f647dc0fa889124a21c148c186c92bd6047cab381b3134526c61298b78935b33ac2988b9c912713f444949ab8f16232c0da830893470d542a48597025a05a4011804729c1267e0528a78932f155c29585cc8ed319d43b44991836e08ea15dc0010575224e449885319cd1c0e18093ec86cf0d9c179870292fb214c5fa8849171d25a64219183247a33324a6c557257a24de27e8d96925307bc3af9611134e0004355437586f21c9c181965f2ce107b61ba876d03d9064e2a781928e7b1cf44948c1c924b24946b0490d8e4e2432494c73d0006090c5de4925ad7a355a486c3030ae1224e27e84f317b920f627e8c2e904b13ec6aa479b8aae13ec4e445278c9a545203cc0791fb508ae0398130844f149c115822720fd1e36318863517350e4627d83908ed3180c357473d88d6000c39e8b7f04a62b8a39ec52b072d1ce605180a514ed149e88b8225212908361af820c873f0e7c2934197832e06e2396c78d0c2d1bee1a3899080af1ddc02b4371875e1e6a094c37102511bce00182448d9b102c9b4433b8b3e0cea168c369126d04a609482d088b70d6422d433787f20cda2f3c5e7040d16a61ae85a90f11179e220866f12d1005e17380168a4f149c605825b16f5149e1278243175111863358d06888b09bc376825e873f098c125825717090b0e01d8824841f0d4c1bd838f03de083a15dc1ef0889091eb6a95f68417009c4d89610837b00fc01e839f2b0d065e7169333058613620b3c3cd0c0a059a0c4c72d2d01059e39185ee80b347fc93c821280074e142b38059000606240b389ad032d059e9c28003138e0d4c1bd86f9031207bc02c8567048e05e4105830902ce01649c280030df206241a9837b138e07bc123856702f2082c18481bd0c5a19d432f8683134e24fc93f929300e201b426c420b8df20dec0f7835328621644105865f1d721d7a0dec6f9088e19d41bd81ef06a6091c0de868306120a6e49f94f6848f08cca95830883134e1400186f903de0d4c2b38189041f05e4106d53b016a11820cbc6f906f60d4c22387a90bce20f40f7950502f20cac492953a83134e1400185670906233c1a9837b0312065cb3e8ff1255e49fc85e806d2cf506260f795c90311065e2b3848311a106260f789a90535007e33789d08007033c2b3801f041a062423c80028313016400f8ec9032e0622001c0030dd5083604680cf003e159c001810482cb1a648b040798ed24352022cd771b9654f4560401fa70a01e40d3856702f20114a558059019e1cf40b2808d2a020f7c3798443003e083420a89cb0a9254e2106c6ad0dd64464107890c82cb01649c28079034e0114a55873d019e159c0bc89c711a20414241816102ca110c00f824703720832123c10511a2503ca7089ca841b4a84494858080f31b341ef856702f2271c9c2804500b20d4c06786f3088601e410684650832103c00f86a90c9a59041238379071e0aec26c812f2682515c93b85271299091e184950103ad083622194ab06a61bac35786ad26aa) (ReplayFast.packedGroup 6 0x244c3e78887021613cc27386f3045a3604296824b072e1e9c2378d03143e349c63b81ed121a331a112c00309e6360a107c73d0bb2063e4fc818f185a083c1bb818f09ce1bcc11289eb08e6254c4cc88d716fd0896112818f270a5af441e4225831e27ba107c18f03ff000c619418f831e56cc0ff852d1b32244c3ea8899031e56cc0ff820f295a092c27e84612d7a365a107c5291af907fe489818f2b661f3c443873d072e119410784e7044a09fc6cc894f069207fa112c225129e13f4b0286e7141508969cb96bd0c1d083ead98224831f063c0018d9a831f27cc124818e8007000c9c240eb91ae2e2a001c0eb0e7a000c2b3820f13da117c2fe84fd11ae2f422fec4fd1b39117e2fe8936831b07bc3c340eb8ace03ac39e40038e7a000c2b380eb82f206342b186c8800727b400180eb021617f422f852d13e613f464d445f89fa327a001c45f000625f222fc9ed08bd17f62fe813d133e1cf22fec5fd0f3b4e2c00186c88bfb4e2c2fe89850d9117f64fc845f01d6090c5c5445fa7160df4364923f0ac61e7438284fd0aae117c1ca8c0488bf155c1218395173105762fb847908bd02ae30684790bfa0ebc0ae841b00d602ac92088f72c75267eba7897c8b87093c12d8261158907c6a398cce8173084c10a85c303e2011c22980b8919f233c4cf49cf8d8a23ae1a2819105e60a1a308d4c3064a0a0c18d871f040e13c442886e50f11110622094c3064a0c6c1418611191a23aa1dac3b52a0517362e68d190e1e32ca47fc8ff150524ae038841c85ff0d4417f45cd89761732488d75112211bc6b7686f0920313ec4e748bb8d3e22ea420c3572b4d1e8e0a987a285071c6414146ab81d62ff2085c2770215057e2ae815e862f0c5c8e84247865a091a32ac37f0d5516ae49581168033054c00c41958b5606522d4c773120100d601a85a88c870d5c0068655245e190c302884089435d3c25083ba933f267c54b4a0380de280a50fcb8b26de2f2250ec23d036a07f247fca95032229d246ac8d5063e23fa50dd01d0502416250bc47903fd285686e84c122a127862bd89e0942707f43134a0f840a23fcafe927e941b02ac0b448ff8cee23fcba64a0b88e6365a504c25d04ae2b42501c87d037e1784211492390fa248c0df4a0180da584a4ffd0df0986459a467c0a3119d27f6afe820493f327e439e45d98ace17624fcd38504ee042c26d938b09ce13f427d822d0f4e043cb0c8d2e93bf13f427d8d5093232274668494990fa568c491c5eb09b123868bd867c919b1c2c58948c7a1be13048a9420d83de0832262d17122aa1314871487984ae2b6237ac4790ed217dc46386f4908f2334afb474183ee08f238dc6751321121606b80db1ee908fe11f84d485a70bec4a442458afe15ec3a0410b89ce042a0e2d6a702f1042e08582448373277c55a410ba70a03ac24280eb02160014ba780030aae555c3e787c3037214b427d871b1a62043cb0c41b98aae555c3e78887000a5d3c0018567072e11bc4fc848b2c3221e469889231759042e0758005019e000c2b380c70f4e0c14846898102f2042c16981b90346421483e81c509e62d1a242c8e10ace05e424295f1108e27cc1124485819e00142b387a7021e58644a78485018e425a470c56702f2131c00288e10f4d27ee2798d8093f3043c0bc492d886624b24fbc3012ce509be137871f0882081c337844504be181c3ae49f589e636c24f9c473072d27c6ba7873c81d72fec41e85670e7a2384075856702f257c44f7c4f3184d0b4e182837904d61c9c16949ed827a25f24f5c52d18610d761ae956c93cf028c0508b8884ff11cc63e407984fe01e20ebc1d727924a824f1c46f18bd2786304954c918f11e446349df9b2e35f4add8d9893bb0f743b247fb8c5e1d72136c26d021203d443c471b97a6535455c44398e365922112c4f31af90886092843902d6089411087fa93b7528ca1f86a893b31f0cb1a49a383aa41e24c7c9d9131e268a4ecc3f307fe10047f049d59fda0fb47f349cf89ea13ac6d149cd80960efa4e5d5372e69272603a8132938350ac9888700937316dca6386648cf319e469e8dba936f176c30a49b58bc6097a005c00b0df91c5e00381128de326d438b41378cae1bc409b49b589da36aa47fc11d0bd608ea32dc8ff23f1184631e86490bf622d414142ff85fe09acb8486111e3a177432d47ed8fda496a3a6c48b0e9924a661581ab1695238e6238ce303562dba418c48b11e11ffe0fb91be8cf313ac2768d46823b20c42ff94bf0a12047231bd4db242513c626c885110b2474218ac3830c6e1424a5c879d0cf20c5212cc48b09e1061e1b082590c8a1f920c2c185030e1ffa159c2b328f90cae10581ef06f60d4c49488e3065e3ae419586750b1926c629e84b29127224ca3949ad8c0e193435848bd869e22f24d5d20f10c1265e4cb83d4887b19cc21e42df8e260b7a3c3c4471d7226aa2c8c1ef06f60d4c4b286510f0e14442c896228e975a14b03428d80a24be42db83570a821dbc1bd81ef0df2082c15c890102ea0a343a5832f13575b5c2cd49a3a28a0fec7f64025861a0094185499790ce23fa3d1c1ef06fe1e8a47fc5e523d208ea464c34911910a8e2da82a28af31c7c00e44a9823e1e020fcd1030c92574c2a7883106c605443b88381095215e40fc40eb89ce03aa2d4c5ab11fd)))) (q (q (ReplayFast.packedGroup 6 0x94c49b416d934a267c91e87d10ffa1f3c3fa82e3024a0dbc2a7818f2d7a03ac04b863b0f0e18040b6873c831f09a4092836f05c648f43e887fd05620e540c78309035626cc420864293670a3c42088e2933f09a4092836f05c648f43e787f501fe053c03e83458a9e0d5404b87890d8a0a141a2875e8a07140ca3f488b85c609a4367888a9323003c17185fc8cf316cc2dc86b0863b0c74ae14417882e01041e04003800619e2494c0031251238e00188e2921f000c48748b1800622c24bec00319b1254e0018c84929f000cb55494580062c7a49bc0031705244e0018d5a91ef000c6b745018006140246cc0031805235e0018a9a915f000c62848ab8006330a44ec003197122360018ce090df000c671484580063352421c003186920f60018dac904b000c67a48158006325a3f9c00319311e9e0018b968f3b000c5e6479b80062f023c3c00317b11dfe0018bec8efb000c57d477580062ba23afc00315ad1d2e0018abe8e7b000c5ab46f380062cba23ac00308e91b460018b4a8d93000c545466d800630aa321c003188917f60018c7a8bb3000c6c84589800635222bac0031ae115a60018dc88acf000c6234557800634aa2aac0031829154e0018bb28a9b0d2c36844a986ee157436988950f9e49440b78705095114a6a8183cf083513f6032953089f71c1c08b44e79552119c55141ad86d606b2107c6290c9a009c107423d83de5a4c8d441fd83fa08f2239c7730eea097a126c6050c1611cc126848f05b25baa126c24d09f6139c30584731002183427e8175027a015460e8c310a5224e4296c26115c514a6a9387cf0f8654f454444fd8c1a2b741308c0a849b1834127824c89f7182c30684fb08e61c841278bfe89f71c8466644f389e629a40528a6e89e70284a8944e78c1611cc306897288e711cc1c1448f8a8222aa1c1c383285d11ce24794ba88df0c6c9e743d587aa51ac2ef876488c3108c40a842088bf114ca0e4397800631946a38cb90e96352a1c9c0032a690ab60019615174d09fe4d980df01ce3e220c7c00316da2dbc3868b0c82bf1a7c4b6412d8006364a04bc003012d03ae0018d8e812f27946c740498006025a007c003199500166ca8003a71604b4002873d01d6003c344804913f20874001827f1716255c0af89e30156063a001c04913f2000c64140eb84fe01244fc84e70de603ac63e427f825a01244fc8c81270a5af402489f9031f13f463f412d93f201242798c768217098c5ba404991b204b41a4804909fa13cc9c28005021627c439e800f06f609fc15d818f015613ec59482531759063e344873d000a08745e88a19199e057c156846f110a063a15dcbc904a62d1a13fc0050e7a042c9c284fd001e0d54b38822597a2094c5a7412da70a042c4f880050e7a003c09684e7045a089427d827f015634c213fc4fd0e7a339c4ef82bb17e50896085938506aa27c4b3885fc825b4e1408589f113f5042e27386f30e7a08b427d810b069201242aa812d044a0e4c6668d2d05c609a413f43938a5a11cc2ba858917250896024810b09ce1bcc112412da70a139c379873d045a042c1a4852d06aa01242aa8005044a04b442188850ad21df43bf84650726253a112c4f31afa15542ba82248723460c2c7427f872e2272085c27f270a139c11686f309f60e4422f96bd0e7a26446688bd31a621f3c1718269068a1fd4085445f89f613f439e8ccf17a20aec6974397ac52042a1c8c27f0e7a4e14273822d0de613ec1aa8049000a0e5cb5e812d17a634c41c88b50872f4e1439e84e7045a1bcc27d84fd009200141aa812d17a234bc5a783918fe65864b0280f9139d04b644891830a9a506caf594ad24a2030c08f86690e0a2fbc3368597025a283213fd3850e7a15344fc84e709fa13cc116827f13ea0e446d7800d2962190c3918605079a0c0c26c954926aa263213fc4e70de613cc12ac25b179108962798bc882175864b5096048093000c39e8005044a1ddc2798049001e4e141aa827f2ce2155c08580ab08be210c8c1879a8217000c5ef825316bd0126112834909e614b4001804900ae1bcc12a810b0aae15a442288870efa1b141cb80030e7a5814b924255800636cc46b8bde809327e4001873d000a154c0248255072f15d46cd425580062f52112c22504aa000c4f88da084ab000c112873d13d2346a112d3850006089412a8ceb04d20b8c001873d0a9a227427987cf1b721fd427d8d5509ce0ebc379822d29c22fdcb0280f9068a284212ac73d03160e5cb5e800304aa13cc6d94255800613cc5af825517bd0e5e273822d00061cf40c584f309f613f46a98bf51b6e33a415dd6052c320d141718269113a1b14b4f4225844a000c39e84e7045a09fcb5e83030c86223213fc00309fa367a024c35f03de54ec05a8211134e01220ffd1bd03fe3ae40d981b500121d7c4d38a04841f07bc1bf82330cbe07fe0f7837f046646f40da82bb0d06084a0c7cd9d1a5e14b450b410b800621ba002d38b041e042c0c7868904fe1e74273822d000a07fc41e80ab18622dfc4978c0f08de057a0ffc1ff04ff083c085818f09ce1bcc116800504fe02ac230852d072e11bc1218bac88c313ec698445f800622bc2b4852d104909fe48987cf110e0014107810b09f617f429684fd17a25cf44a28d2e844b000c6d0410ba71627bc0c7820f044a) (ReplayFast.packedGroup 6 0x5dc0a385ff0eee064c08e847d08f6521427792f900a21284324863d0d4a1b64046825f0eca1c8ca3583e5063117fe373965d0d4a1d9a16fccb5162a2cdc16f8af28633045c05e813526e6240c2d39016828f1ddc0c9811d0ec652142778863026a23bc18c89a3122202342ff92f902ea528c08b81468bff164c0bb863b0c021aba18cc77703260474277948525321d8c2a0856f026a144c18c81471ce6012c9c395e3288e5c0218cd2ed0d9a02343b386e7124d051e3d88319028d1776093812516150b5617982e91895064e32187110c9218f431f86510c9e25342c9876f0bfe05440ba836325e618ec36c860103260b54102971b0eca49fc15f87410bba241c09986d4857f06d404a82be85ab190c16a894d0e22192431e85ff0c764f04328819325e61b641b1817502a218fc2c9876f01961d040da85dd120e4a3c36a47418e2219442ff864302ea5baa388c7110a8256b2388d4b1220605da364d00f098240122c9c7770b260474321d6bf02f9188e4e595028b271c4432786c90c4615043b1948509de1d0448893570e9624544e285930f0621dc3b296eb02ea245c48186428e9702343a0c7110c9e271437386d9106617ea388d10310c91b26300869f0c762192321c5a7017a02347b480e7203918b685480df20c9188e35091030eee188c432811c8c471a8488185ffad7e05da2d3c9b30b4d05fe8819759270e05fa2c9c6e50b2517761bf876302ee440c0c9863b0d4206d4b07823a892b098c69642078e3e081c13786a3060e1d9222ac3852de503c62a1886102a21c842b0877109de4bcca6591030db2120422584550a4a0814078854b092a04c43084591a8265cfa2b3c82b12ea4d12286c69d22d511ae21786230e8111861df885f07791106042808d00d6106a1c9c80b0b7a215c2518429077d0d161a99651272a16bc316419b8c9a066c37b946685c30d443d042b180e24e02156cd7f18fe1b3c6ce428f935a197c4c141ed87260ab20c9c363177e27a42a589fc82db472437d411d81d605f4096811d2e9e05b40248193051e17f4388855d03da48f43e787c32d7a1b244cf884283db15741718269247a1f443fe87cf0fea1f0c09296bd2e9e07b4170879b0f0e23b407f834514fd0a3e45588d9115e54a43e787c311da235cae982430f4d064e08e816d00921574ba7800f247a1f3c3e181930c8623dc40a81ed11da1dfc221874a83270a3c2fe416d809205e4979884105ba54141bd8591043a0474ba783570ede05b4b5e863b0eb60d9409c867503260814b8d95fd0262509419c81f5019608ec43e892308c20f94116889d2cae243a0c9c17902c2152c9e0898d019608ec43e89231202108411689532cae22720b6c309108104760c98179023a21bc024816d0fe504760bc91030c924bcc420837b0b225d3c1ab850d130a19dc2ff88d5023a283c35b92970bba4bbc14b82390d5e1bfc0fa847f09fa165a0c9c2b108d6064c024856683271d0c00782eb019e01243be830920da05e40c9813485630ac4092897d10de110444642b18efa0ac4007477d818e19b2158c36f009205ac3e887fd05621aae35582490ef90ac61b7826905c624a41584567929e21bc2b387f311c605ac13482e32c1911ae092897d08d621ba2b3c0c70acd18b678e862c8633049c18c4791846e1ffc11d458b88e61e422c1d5b70b1d07662c581cd0b05070e0ec81c311e501be0fd806e936707ec05280a11541268e23e860d08361d94969973a9187230c0a4813f1ed5230e80b81431ed120ce306847d0bca178c41988548d0f187453d86868ebf1d7c46145d38ba64cc24aecd5309ee34ea349c69321851d7e3ef804b2ea91a2e3af868b0d1a1a448b5493d828610140a490aa8f631ec486281431f7d1ec60a2814d1f5916a63c491d10b521ec2079c82b01e651da49bc35f2d35013ea51804e814b028c0528a7e8ad31db43b585688d931aac36496331085222e07f888a926704d49b9814683c3433c0a18fd4838f07847c89081038e41ea0f0c1e11f0e07247c241e183c2268a48dd1012e3e5b147e44915922a10041ff83e71fd124564ea840507de453a470c66b16a51dd63ba8d5c919b53b434045a5a4ae1692169c2d312791fc648a912a8e1f1c3c46642fd85f20bf41748cae8343068417c82e919491fa63b080810ecd1e7e2de891a8eeb358c3358c1c8ebf45cc8b6869722c51ce6ae384208dc3158419381ef03e61e7ca1741198916124c08c46d586fe1b52281c34312c60b44281880889931bbcbaa4331982e092c67b4321ab62257213ac505262a137a132cbbb0b1e2ec2105c73901422a1a0c1c78b18f9051e499814d02963e62059d1f311c101be3a880a1155d014e190837b071e009c314833302a60c841bd821d070a051c0fd820b2c22084c059960b0992060c370806d00de01c402984db03360a4c13a8e6b1cee37540e693750fd21fc413286890d32496c73f42759c0604ec7564053ac2202cc013862906660c84109815302a2147c10e9651231a0694089833104ea166418980271cd639fc6ea86991c52014a0a3c15501960544b9581468e374dc477e43319e4a0cc4003818286633c94b2581ab9c0e37cc0e78de0831f05d40c7877504861d7a0c7c1750492063a09cc2c30092589c09c820502320d542a7945710fe03ac8e887890c7a0cc438d8775031f)) (q (ReplayFast.packedGroup 6 0x486a39858f196a1c846994057804e005c3e091830aae0b64699858f02462cb2013c0170aae34bc02b802705b234cc3e091830241015e3e5888f061e467c551402789da350a00bc30f15461f143fb8017196a009c69786fb0aae1b1436580511a61009e09e8017066232d200bc5570abe009c13b805706061c9c3b087650b62005c29f82650a36147c24596bf2d2d005e18187270eca1d842d8837904ee393c39387650ec216c40c48017013712043834017861e005c0b6870080af09dc02b923f0f82257418781170aae08bc697809b0cce1a4a04dc55f25f201442db86ff0d724b4202bc48b247e155c2af87c125a234ca013c30f15461f2c4478557043e009c02b81910abe122c04d826586061c9c4c987648323009c3bb8055043e155c3e09183032234bc390858f1a6506461878aa32c72009a02bc027002e06441328d2f09da015a132c191043e155c3908d33004e1ddc02a83910f81064613b830f022e155c117821f032222b418188dd0b4e02f480d808d029a3da20c8c30f1546009c3e5888f0137467c6974027843e155c13b87c12306009c04d8d390322350c91f8d552bd6047c0f284f71a5d07962af83030e4e135ca6788510a3e0b7a0c8c0270136138c69c409b84ee0c3c08b8557045e5214ba78434804f087c1bc8557061e2a8c1a387c50fee1f048c1853d1a621dbc97c82d900a20d5ca42804f2e9e18a431e86c51a5e0bdc07d8285050e099c0c8855f0916009c19c8525013610ba0c8cd3303ca064413241e5959a0794593421f996a155c3e087f90662137c382821e86631f048c18319ab2234ca0d8cdeb03610c3e0c281750aad06c60538cb4830b005c677402f8e0e183a00bc4552b3a005c4528494802f34cc12b8bad063234c4187801704ba2bca00bc34303620e1400b8aa302a200c48c896f2802f0c3c62f802f196a005c40487c3110e3b74ab58f07013e18a40c2824b27ca30320c2c8092b3a0e140178cb5100e2244902860f0da6157c3e182631e8a481c69b402f86860dac3b6833106b209ac19a8d2f0a66201c4048185248e0b740174335866200c41c2830108b65bca198c30f18bd0aae32982aa861f0c6469889bd067a5674693836b019a201c44882ef070a15742df9251061e0b4218cc2631a5a5674a428257175906c60d88cb485eb0bec01742f385e645bc3a4917885e71d3c3a3917085bf1d844d08764840757a463141218b1e34a2012c121004a0bcc0f284310406157c24592d10f820b7a090c02505e607942188d31040612a409042df88621e2c0ba8aa30a724f2c5c3828d290a0b7a101cd2f2bd201541019485051a34fcad98c12804b34bc0128deb1969009669782f303ca0c544428807004a0bd4b038b9f2b6633dca4296a919f10bd606393d50e0a1c2c307855f12ea092c62a8b9f02ee228ca794025804a301c12e8ade804b34bc17981e5062a1f04018802505ea31545cf8e0f23210bd6018825d2ad62bcc551815123222b32012c2f303ca34bc18a88072c0e2e7c1798d2f062a1f044768aa302a200c4403960703de2c541af82f5004a139218ac55d06ee460c44895eb0f265d1c187c11f0e0a1e0430742f383ca1e3c6978553121e09dc179882512b60e5c1258807061e1552179c90f0aba0bcc2c48537109222148c188912836555ca5680c311d21552179c547012d07960f282530de507960f287cf2bd6047c44a855d06ee34bcba387930e0a1e041298b2c83cb155c3e192b1154605d469781e52306201c2988cee83cb079444388531a6107963e192b11546155c1b1876f2bd6047c2a481510b1e56441168cb50abe122c3c08735066905b655184ef1206045c0f28cf118c2347c028853902d9079655181e505e633bc29a805102db1b140b696bf19690bce277804f05bf31f41278bf883cb13bc16f8c55051a169c05e8af3011a079216fcaa30a6a1504b1987c1230610d4a4684b706c2123ca84828d062a1b1467d816d09c6506caf58cb519e6030c08f8725036a13c48d742a598ba58cc68f412389de048c1bb855d00fa0a946798c55024e0bcc0a784e301f633c4a658aa2854b01f4277804f2d7a08bc15282611a7d0a96093814f05e6138c630422f82ea240a091c2f902462a8c1a0893b1a51048e17c83850c1e16fc0914203976257a45db412382a20ddc7879183100e258c3ea889928fa24ec902833f196a048c5db8bb90dd22e1a091c03112c60e1412e824b04c6048c8c88af28247306c60c804f066104860ba8aa281231bbc3f4402f86860dac1c48807112252b42ae9183294e0b4440488870f864664783884f1dba168c363802f0406048c09080910e12186c15241d78a165dda0dbc55f1189064e0528a90828f3df42618f6a809f1ddc0c9811d0b2625c43bb8689032604742a0814705be014497c86d90bf6075ca42974f017a1d5c3ad863d0c52245cb5e835709de164c3b784a1011a013c2ff855f00320e2ca12822f036e2302117c5ef06320f4c09841b7832e08bc0db88468bff023409a8318886b02f42d390208633045c18c8435127a3e941fc8fa0886b01fc09f8fb51f6210d47dc4319817a045c2d388c285bf05dc0ebc1470eee064c08e84ef02ea0c1a0a3c77703260474a4284ef028e11ec23e85ff0632440c31d83650d4a10f40ba87650bd61c8c2f481d70c1e02341f282de8633) (q (ReplayFast.packedGroup 6 0x5a1c9c3f7002d0e461fa80168713100400b438589d6005a1b6c3ef002d0d061f68016867f0fac00b433d87d2005a19ac3e7002d0cce1f1801686630f8400b4329880a005a190c403002d0c7e1ff801680df1d44037431b88f22782079c55f01e50c66a0e832080b7016c2e9430f8b66105a17ec4ef009108861b6822085ef14ec45e4247864a091a177c2f905de0b9c57742838b662732103c0130e2d07863d9860e827b14f42af878109165d542f484b123f2001c1c941038c1e0b6402a40f18e3e04f40f081030e4215e4a6282fd040e22cc40082f728564c440788701060e1d82103c10305fa150ca61831b064a53142bc87210ac6081c1878bbf25e6440c30880f10f560a0c372831706ca4b942498738840f040c2b182fd0a8615bc390813d040d0c3e08194c50af2078438f830f002e09343ae82f713810c3e081856305fa150c2b783df09010bf609e817685ef040ca618329298a15e42b1871f0bce14f4415848b26222332137c3f3002d07861378048836306c40f042a3a56a122c32c4295ae1254fa137c71f052a22dc12685790bb609bca62881e852b0a5409e94c504de05dca9d839e852b1c7c09e94c504de530c192831b064e15e427782a30eba1d94376829526861f241cf42a3849a176c30986ed05450a5614a875d049a176c90f42f389ea005a175c60f2962015216fc71910e104c60f7835306f60ce2060c6352965002e005872b018204c40adc421024211dc739413181da0f7403a8765060604c2060c76706060c140ad400b81821d540ba800b0e4e0b3e05f80ed034e044a005c175001604d44bf853d0e0e104c4c540c181820c0c182875b02b705d4005c117001614f441840c18182056c1bd8175059e0b7c49a811685bf1c1c206882a859f02fc16740c192b2157c060415b8c0a55443b0941f0e56093430680ed01f205d40ad840d00ea47ac0998379040213ea0adc11f07be033c01080d105c20b7c3ba8a7102b61f048c195eb16a50b860638ae285bf4274841909124f64222167c0ed026a05d42348112818304d41818175017e093423b8959174a075c167876101821bbc37e9616859f256428a934108ee0de4126860b0c1a0f74167863f083a1e440689671063e189c22c89468183181400681350606182c306876101821be406882de818302fc060813506f2068c170870129925a04a49807309310b7e18183790c0a1be42ca95512d02226a03fc07f002d082e10580a516f90b4e2f6807711bd0ade06f8f82854b0a1c0c2c1851ee10a1e14380e701c25b6a143c14b1f4603947b4406f80de2f1a0c9c9e703250a167d180df1f01087e12e821e84cf099c5678257162d099e129825d17410996576824f16e108be833813f20d9087e13082491815080e3358aba836305340d841e583ca04fc0a48fb283cb42a40a18fa283a7263c2128016836305147d941a9a5661e7c1df4191800247fca09844910e9062682280e52261061607380e1208105b61cd821482a70bf4169412381be039480540838106005a090c423122a005a053c0752701026e20f86b3002d021e1f28016806f0e8c00b40278b2e074a00bc01703090096329847b2eb5005e2ab803705b2021cb5e8017290a3b2404d80a6802f0c3c55180170aae00dc012824305b2009c0908b872e9e23b45d54121976a56cc5dd40878aae00dc0138017061e2a8c117815b0a9a021c15240258aae00dc0138017061e2a8c012822f0a9a0484043cec9175e58cc5c340258aae00dc16c8027061e2a8cb5e8087024203ec635802518b9048600b8557061e2a8c0ad854d181a0a345d540a79a5e34cc01284ed1a41021e01b96bd1a5e155c16c8027002e0c3c5518ec9010e34cc05380fb0405029e1878aa30a9a13b45d840878aae3b2497c85410ede005c1878aa30abe122c383926d089612c443a80f92cce15345664037804e317c00b830f154658d46984027804e005c2ab830f154600dc16c80871a7603f479c815b17763b2469240878aae1504afa8d2f1bd6069c65a4037804e0c3c55180171a62481c6934027834e0c3c5518017004e03e48cc878b1a61009e65a836f0aae021c01b878b00aa51cc3ea8899004e34cca3e8d2e806f021c2ab97550dc61bbc29e848b09625d542af8707014e0484b3495dd0bd251dc95584611e8a1124444803110ea0ca41998f5d048200da090c7070a7a122c258855f0f0225d4955813108c2054c224803110e9029e2af91b30acd021e2ab853d0ac2137c2828027014e5d54383848b0e52021c37b84b111fa13a444080cf1b9a53b2053c4df0a7a4b2437186bd0965009e29e86ef060a1f1c8c4808d1265005e00b8c5f0aae009c2a082d90f8222443e195f50f1634bc4ae9251014e1c3465a40279a621f2c447830f1546213c09080271a5e13b469441218d8a155c09084df0e0a14142b081230a7a009c69787c10ff21c1c91f87df196a021c42682eb024a0adc0d48f951651048669981210246009c69780170f82460c3e18557061e2a8c2c784a90362318a090c1211aa9048e693830f1546048c013945d1a5d048e0138d2f09ee34e2090c0271a5e005c3e181b118d1015e8c582f2804f155c3e0918302421f048c18055027a009c18c8cb4804f069c393813d0aae005c3e0918318d657ac08f878103c9005e3e091830aae005c013805700aa) (ReplayFast.packedGroup 6 0x394364950d016a13e422d418988ea08342774147828e037c084ca15098612fc86c4091806e01940178109024602442464147824e3b42084c0b10c1e26ac0a9810882175b5c11d40b18abe483c2b74037805e234405880370616042c22d821f0abe275c44481ef060e0d64185855f036e1d644ac856f03a656842a183b7250e269a085c55f0c1a20dc4448707036e229c2b781d3116a0edc22b40b191a200bc307803706160624444810b03420394073814709c602c421a41a192f61d649928120821700bc4688037061606245018307021622241cc829303c90626306897105620482085c60f1356042a01bc8d1006e22240d841098e76042484580df226104460a9830b0c1e1cec0c4810988aa09742e640b188ca2344049802f006e0a84183830b0162116c10f81ef03420a4c087811102121f24943802308b224aa0d0c53d03ae3c82058c6ef012606f430692fb2ef213ac211403788ca23440588037005e06f4049927f00da06820dec3af0fba10720d0d2fb00f106160b08078806f00dc058c465030a251446880e501ce00bc0a981230122280c7b781cb1ed625541434037806e068423280370162054c1368122816300dc23280b111a2024c0de9229004506f6073846511a200bc03680711f5e04847e98177098202d430784710246157c4df823e834353ec0f640b1816205da048c60d12e2578c3b289ad114e0fca01bc0df01ca119401b894505aa054c0488123037a021443f80670342250c0a2814b02c241920d0c1452009048e01796eb0436116a048c03701ca039c23288d101220a1c0a289551ed500de232803711a20614048d2af050500de06f80e5006e048c43f803d203604fcaca9024806f582c9868067080608ba017c08d0122068403f826711a200bc01b81851faa50747e8839106623f5c9fd8fd2806f00dc1d18290806f00bc0d082e705e600da173c2f319fd0a46046826700fe3fc201bc037061600bc048808d089610d201bc307052200bc046826711a2068403f835b0f5a0b9c12e82ef1fbe22247d98445006e04942204445824a2c12177c2e704ba06841d18b3885cf02340d0826711a20a44183802f06b61eb403f82e71fbe22241d18fb1024a3292173c08d0342099c468802f00fe26241738889024a3eca173c3a319f900be017829185220a8602483068523099c0d0807f012202347ea83a312250a0e4448078805f099c1c2802e84cf0684177830b0542111418382e72dee1bbc29e84c9091657c44c5875f05060a44a2380b908b6099c35480a507e11116179844504ba2d1a222c2f31a050bbe03f809123b10ba69fc86a304750a8623f81a182fa0684246426d816a05da0d0c8dd05cd02460d082e902a60b5437782ef128a0b74046826d2ee2144c7a2809084db0b5417781530dde09b44a282dd011a0ee4222807909920a84a1988d1110212c2222c10f02ed0bbe0a982d5128a0b7417786ef088a47fc15082830ecd11163ef82e685df0684174c2f308820ba458d42e7870a183a0d0c25d0496095c131815305aa25141738e0f15922b6c58781ef06b2068423d856d00b20e14179860f131611020d0c15305aa0d640f7807f011a23447f8828f074654ac0d082350aed0b5617782d516020b8c578421b809e22944b8860d2bc61da441b867104364b4c22287db02e513be5048b1904a62e8a275c6af0d62075c33c950d10b21b8c4d842a98fb65d520e5c1cb05522c041318b0e856f0adc7d944e988fa1232272d08f098241c225ccfe506663faa25bcff707c23f92258d2ff23fe4634753847b27ca087a250c4a101b612841b680e1201d128624c80d71f1a0ccc7c544999ee60ccc7ba410b964a098c08595b5161d12567fb83411fd51236246826304ba2d32246cb1904c2341a23ac2e104ba259a132c9c304c911c622d88a52dd502de0fa81ef016d087e4b9821e88d3170c2348b8504a62baa234c24304922b62233cfeb097e400222dc45b04ba09841298ba888b7116c12d82631595116e43c8b2088ab1c3c588871316ed112e02782570496097439e8ad315ca2d74539956316be06b404f80a32cfa11ec59d4441961209746544435886a098c12e8b58886b343c1308b1a884b157c43a441f80820efc2bd934c882f075c3d7440580be0abc25c440382c2586a200c90509821fc21ffcc7d01f23c821fdd1a32b490c9623e8762853f11040e94299817e5cac24c421789da01520cccac303762fda08ac7670eca0fcc35740438092136c4568305126a0c94aad83270e060d4c0ba83f9011a0454621846f008614f437787670ec218040cc875f091a0a620ccc47b11ba4b1435640438b2200940214115811a194c14f81150dde507c0218210822b023414f8653288a1d9c3529779011a05e42c880250086085c108829f0332507c08a87672d1a1a944a3429f853e01e436e83fb0269010e47c804300f10fee3ec906f0d050fe64b895e3106e18741f9857087ef023409043f5a6f60fbc4d843f38d6e26d21f7c5e310ad0fb6193965508dd0fae312821487d3413c260902887cf130c813419d8a7a067209ec55f027a51da10fc3e7043e093c56e43e7843e2c821efc3df0be90eae1ef83aa87530f7c1d443e587be14021e4c3df07910f1e1ef83c687c70f7c23a401787f6005a1f0c3f9002d0e8e2338016873f13fc00b439788e2))))) (q (q (q (ReplayFast.packedGroup 6 0xde41c780eb0caa07d431e974f0dbe009c465865f01760afc08541eb83f2153c3b781512bfa081421785650c32152a04bc54f02ea025a04cc4472c3e1ea2049c0990126475a0e2c4930f5d066625b8329002e45220c9c389066a09bc7ee4115822a3cd41948dee822b0e2418f8df282270c144c083f8820b436c261915a813b229c08a4045814a2ef40508aa8808702c40468269018a11ec04e80bd0006010c022810506f6030c058807f138e15ac2b681130022001c23580d707e2373c11d8a010a4a47a44619719094a1262089c0c508f602c4134809d017a010c061838500060114082807f0cb612141a080d708f602f405883f109323de4a2d823b0b660eec4e685e103ee185415481e0813b000c062847b04d2010c0228105018602c40f58943013a0882082c0c7132a2a2460e8bff2b22028c3e787c325623b745bf94851331011602180c704d2031423d81a7008a2a2460e8bfb11da1f2c4478105290a22b44cc919f011104165bf80e984a60b82022c0c50086030c13480b108f605ac05e808d0209010e13480b1018a11ec03f800308ca010c022879501d21ed48c1806f19a605ac05e811306ae4be404686a51ece3de4b6b83e103523dca0b5c32b0df1044e062800308f602c403f826908ca01143ca80e90f6a460c0378cd3034e1edc3e180bd07e202344ed8f6d11fe3b740cc8ca080df0dbca3a4045808609a405880c508f601fc001809f03d601bc052855d008a044c467839f1502136c0c982e3072a595cb61870500aa03e44b4848b038a1e02089d41b0f9e1f0c05281a7032613cc1298a7f2c6a2f12022c2690162031423d8044808709a405880c508f601fc0678043290a02f40468f67008b0e7c22a404384d202c403f800308ca010c3ca80e90f6e1f0c55d8edd1b41010e06280430886069c13480b108f6000c02288ad073e044c0518ab6822730941248b40808b01bc052820b0326506c12187cf14fe27645e2404384d202c4062847b00fe000c232836f024a05ac3e787d30f861ee4074839f08aa112c0378045008611c45618a8d152a1dac0894471814635e4b1a8c7488ab52140278a80889702c4062847b00fe09a41b7812502d61f3c3e184650fa61ee4074839f0eda11145448aa9156e0294027804315722a4c089c3490225111605080a31abe2ef402780431ac258d4636444384d202c4062847b00fe000c2328cd30f2a2a640518cbe8807265406396c317fd09a60ba80c484430d4c05881ef28b6196c02c86a3010d07ae1a995a723521a840c641c5a5560672062c0b1001e03141cf85d8801f012400181232e9e15a44d2811d129e08843e78111038a07ac0f786ab1192003a110d23d001d044e13482e30441000e08988a5000604743bb80b1130a0a461c280548007044c45280b10cfe4a740014113837a044c0ba80b1052203c4201839f1a11100e1cf824b185d0fd61c2822c822705dc0de81130a0a19bc14880f1247e2744201850506121c0c1fa4403816211ec28286a30ce602341fa83190a4e021c4a191f887eb11ec20183f085230a440de4113837a1414337847b0162271c08982918882040a089c53d09be14142b087710916274400c874d07ea10bc14880090dee044a220c0b1070908de0f7883b046d1016058860d06061cc44be8135019e1df483b4133928659dc099440389e6092410543738bb6185c309945302360dca1f9c39f01110ede7ff801722990ed625c836d002e450a1cec5d708090e661cc8fdf06da44fa1ccc01707310e0e441946a86e700741c1931084474884111837303ca3f7ca03839986663f9a1b9c33504de3f747d09407027e3ec2123c2471ac218d45e94359939a12ac177c57b05cf08bc00891f885ab020415142a1a5a2358a149cd0909ee340a148c48b0abe1d7c3ef857b045e00448fc84d509a61ccc8f542878d1a38c2141c57b0c160ed20f8c1f11b1109b62af887d11721eba133cccd0f1a33143198b90848f18cc3188bbc847f35746cc8639179d08be2be83b9085d088e0a4801706520e2485c922121750836106914707123f92106c26f002e3fc2100c7270401015e3f1805723f107fe44b8669070a0766058952c825b12541b6812c819303240ec41ed8d361432077c1ef06fe4644077418d86f607bc1a984471d72014cb6b91a90422088ca3c4171889212aa096cfeb06524552091c0b108fd00162ec80051bd6003a058c47d02f20634091847908fa02c4088804906aa59c40f68443019e19b40969571073a0b1400d412d8efa0dcc2ec812d134a05c43e788870bfa212429b891283970dfc1af81ef03fd0636058847d0092047409181cb0cda0dec368818d04a61e720f6c37b0319048e23e81230cee06f20e5c76b001e17f44c8826906920882091c47d024606f636882490cd9048e05886a108fa11e44e3846502f2012409180c50da2094c3ce91cb06aa24fc0f780af0262084c0d282470afe5b42091c1790222472c49f809f00920dec1aa838f061223ec0618123031301f436841238f2a0012088c79d04a61b42058c47d02f902461bf81ef2b9100de2af9744805f00dc01784e902f900de0be89ab016200dc048930d02224c4c0428177241e24dc13e83070245024601b9627016256ac30789ab005e001c032806b01220c1c1858147048a1d640eb862f02ee3ca41e1818909ca) (ReplayFast.packedGroup 6 0x120dbc1b7000909a64eb8004849b1d8c00242418dc2001211bc275000908ce1268004844712a40024221887a001210ec28d0009086610c8004803b0074002421392820012107c5450009082e430800483ff0dc400241f991a600120f9c27d000907b6452800483d722cc00241cb926200120dfc4df000906f64158004836b1f7c00241b390c600120d4d75500090696bad800480a30144002418f902600120c5d757000906267a28004830b41d4002417da5f200120bcd485000905d6964800482e7118c002416985b200120b2c5050009056e8eb8004829f157c002414d8a7a001209cc561000904de23d8004825f11dc00241238ade0012086c56d000903de2b5800481db150c00240c58a820012059c53f000902be0f6816522bd01de383800480e7001429f85db016501a640b8004805700142a1815103de0d7c038802b00ee01a4a2b80af2eae192c039837f046606d4138858b0672147487b80f723de3bfcb22836680e70c1c09a818480d303b4038802b03660c1c03480730026047406240ed805601a4039807103660c1c03c4077800a00ac038835f0a8601dcbab8937155a03b40d98073060e0472076c0050c96228c249826c80ef001401580ed000e01dc03981190f5d03b6076864b018b0d7c0f780c5021a16aa076c02b0026589c24980ed024606fc09782c501dd04be002855f09ad048e002855f0bd617b426e411da60601e2077c873029a0f2a075c0eb2b9a3eea075c149028642b2065c4fd24fd00ae038802b005d02a603593808123048c85b406d8c1e04d439d8400805700140f7837f0152062c01594cb091e0d9403682c32dae09042ed85e5010d01b6002802b0152123c0c594cb06ca1e8c1bf81ef0fce08e48f880910bb6021a015c00501521e8c1bf815103de0ae41af802b01965d5c325806d0591032e002837f02a207bc05482b900560b2c3d1948506be150c06588290fda177c1209433105616a2065c02b0152062c03887a302a207bc1bf835f0466032c93b8137034a0014395948526060fac00280eb0902522c0ad83cd139103ae00281d3024206a47bd89c8819700141af854302a216a2015c00501520dfc1af81ef0a8605440158937021a16a2015c00501525214038830d05ae20b41b3835f0ede05440f7837f04660a9c0fd80cb01de04dc0d280eb07d617142f189af0482183c43f8127219243447d790c50b4200aa075c11d019700140548071061a0b5c0f7837f06be150c065887f10ee0902065c00506be0614bab40a9800a02bc03880eb06ce0c341af97570152150c49b8151019604bc4a5896a825f00141af80af2eae05440388543126e02a4075830d06ce032c14e860f2d3200141659074819707bc1bf8233216e04bc065934102923f6a065c37f05ae01e439b887f019504be85b894b024704fc86a40eb800a02bc1af97570152150c49b837f01d6228c4a5872709b20f3c11b411188da2d32075c0710c1e0d7c0a881ef06fe08cc0758441051d03ae0028721015e150c49b837f022203aa043c421010d03ae002835f03de5d5ca9d80a90e42084c1bf81ef041e15cc8f98238815f07bc1af80eb015e5aea08ec071260504460f781a5237208e2075c07106be4c0c06240cb8bc60902062c1ef28f646a204bc6d7000901c60ba800480b31bbcb01404985ee1f3a007c00726d90016088800f01d605f400281792a0a06f41bc8353039607bc47d867504661632007c17d000a05e41bc950506a60124075891d019e5b5c04b81cb03de166c33a823310fe49fc341865f00e2594410985c1013500160be8049001e0c243818004801f05e4075817d019603c406286410c9a1f6400780b10c1a1d94357875d0716016412f885913a63dea02cc5870ee61aec48f400f819603ac06287d902fa012402c875d01d605f402480cb018a016404686530c9a04743bb800f02e649dc04b83bf03a5003e0be80eb0092032c0628059011a194c36d8319001e074a02cc08d0fb2194c05d83530c02207445d868300b20e3c193812304222424152412382c2033c142814b04fd0166248808d0eb604bc361832d063a01640b084b504450316065817d01d60d4c02480c50246180430387590eb625b419681f30f7d04bea05964d2c960ad40b4412382fa03ac00786b0818b05f41a9804901d60e3c621846f2c9a031435840cb82fa02ec075897d026a032c085808d1f75042e05887cc819703ac0be897d026a0fd405880490176042cb20835302464e6430686af0cd2194c3268629045a032c0b0862d013a0b74202894f1e1e1f3c443812f0fe6224c457412f81d604741a4827905020eb429b857503fe22aa065c22d0ab603ac0be80bb12fa04d41fa810b06a601241f6838f05ba10144a7814f01f205a42a484e312a6032cb2b8844824749acb058210821702c430686af056e0ac421140cb89c620f205dc1750311025e0918482804f05d407580c502a2440c04b817506aa153c3c485b70ede1ddc08e8379071e03ac024818f0caa0cb431e804f004e02ec09794a5123102ee04b817501d60d543bb811d22060de41c7818f02a2153c3c485b70ede19540fa974f043a04e406588d0804f025c0ba804901d60d543bb811d22060de41c7818f02a2153c3c485b70ede19540fa974f0c7a013c0f586f102a20d54881854f0f1216dc3b78777023a)) (q (ReplayFast.packedGroup 6 0x564114953d28fa357a114cd611b3a20e4476831119020a240d38cd082b31d0c089844502b23b74105c347190104a60c18377019a044423284e715722aa429b820b04522acc2c787d10faa1ff444c947d156e044c4568a9302522a62114cab900ee2ac41148113121a042c5498a990c520d244454229855e2ac2105c377017a011453f824315121da41058077156208a4157c4f7156d08a65588ab90226042c54989b9022e1b3c07f901e841729fc5548ab915660acc55b81d902161834a83873e83070334088804f0306139c55b82b909da2aca0c1c0c5022225940278183177a2f441d182b909da2f2a0acc83902b203ec63641838a564ac43e080df2c8503a6074834b28361f3c12187c310723072066c0cd01da053c2328122819b01c4116855908ca03b40a8876d0222033467e83a30306013c306812303ae342c28b85370b1e0ddc3e787d10faa1f5c44387fd1132082c794828318ae04a41a48ca704521e5c33486a70c520eb436287670eba12cc15e82c10c7e058c3104229809e342c1a4853707461c1442a86c5075a10cc25e85068417138c6814183abd23422066c22d0ab2044434480cd024e5ccc3e787d5110e2264a4c8d5f143206cc6ce817904ae2f42066c111045a11942c79183100e075c1b5815103063ca410580cd18d9082e2c787d51132460c40387cf110e049c027836b0ab21a240668957190206ce29b824b2d7255fc71882f1292d060e2c787d511321f3c02781830366138c90282570496331c5e48229184d06ce443855918da320463b85372d72122449641838b1e460c403890a8223119402481110366366c0c18ab50416361caf48d9729960a862718d7c84170124232824c830704442328049018a060c1288d86830704446ae853908ca01240d98d9b09c60ddc6be975303050446236804908ca0444554802704c60b5a088c1570222358c0dcc16902ed04460ab80c50eee09446ac95e909c6357c4928176809301242368111009211946cc8ab5069e20e43e0918303720154271858f1afa366c0a6820a837301246cc8111156a0d3c41c87c1230611941508d9b04465644af581b9199a047c39381b6854303c46cb807709ee35f2088c46501da0abc150807105ae3664b999183100e258c17c8110854311b402441b9809211b40dc404985920b5c0248d5f08ca0a8403b84f71aad0a8602482171abd01266b0846500e2075c55482a11aae053403b820b00aa358c024858e854335841a795cf0f820a8427180548543053c07882a08593098c6ae42af84a20152088c11116710a6e093812519b509be86f839121c509961d18d628467176c970421185de436a011c4290856097c1e9802282bf053c16a4001819e00041a9837b00a607bc75c85db042259440af91f31bb208cc9ca421183de0dec26d95ff272a0a6a000c0cf2dae166c1a981ef042200048e5862906f653fcaff417b9d9202cc30b812f04a205ec02a4251829e048a0bdc34509da099202fc05f1ff60db48ab413b81da02cc4a1405f806a005c7fd403584a200d4164817b23d2452c137911b039a47a488d80b31eaa0e248ae844903a245dc02f943d05d6130c870405f8bae3d540a7852509964384157805f0fd620fc09d8715217e4d848b4426fa296094401a82c91eaa5d2c3f180072e0e0aa422480768237053c16f8429299e046c12f4251806a0b247aa914b00130f5c0a7835904e2002400391f904a215ec1dd84a304dd0b267a18f0d0b6623d20bdc0351fc63fcc2d985df02f629f41df417b816616cc6fb8f552e961f8c0a7800707820aa42248122806b3d5403f8fe31bee0c7c7f780351ff24d847d3817b016611240e891770732053c29284cb027e3eda0bdc5bd02f60efc004800707ae09441644035863e3fbc6fb8f55006a45dc13dc27b03a217a4a35835923f2001c13841d1816611241c14035863e3fbc6fb85f11eaa1ad401a80b3089247a47e683990976053c0c8852503a2132c1b88fb687330baca1e84c31f6d00d63a78df70be23d548ff8fc312f2125c8f481d1006a3e9c1eb814f06b10dc63a2837086b30d649154395863e0e247fa438f86fe1e421b9c48b2e310cd619a838906da454a19acfeb066a3fc21b8c6b507390dbeb0d81e486ab02fc07543318d321a3c8b6432ba44204b2177d0d70662437a0cec8e1169904560a7920f0245003e08a800f0fc504560f483d70062122c0a7814d022a149417783bf139a001c0ce41e9a4420eec0f483bd0af629f409043278166117428a8122864b02340c9c19307310c7612f865f14250c6630b872d0126121a18ac2bf08221ac2184c3e122a90c1e1a0914885c7031c60e419d829a067408a800910d10b666af8d9d1b2e58bc55b42d799fa11b468342d38b6e4752155c48b0555071e48d81c701b203747bc8f6d03923dba164c14f0945024e2d8811b0ec100160498004838b0714002411382260012162c373000909b6136800485875dec00242bf882e0012012c02500090ae61928004856f0fe400242b58f5e00120cec19d00090aae9bd8004855310940024037806e001210dc21b00090a9616980048017002c002413d827a0012146c31500090a1646e80048503474c002427f9362001213ed48b000909e64ac800484eb0aac0024103820600120ebc1d7000909c6230800481e703cc002426f8ebe) (q (ReplayFast.packedGroup 6 0x7a409180ed049a0c9402b800f0bbe1f8c07992a302765c9a02bc74300d6513402b404f809e5d2c001808d0669013e00186af26ae0fda021c043013a01bc0ab80b1009e0a42058c09d000601dc078828503d2033405880f3011a003a079c0030fc60f64a03836e81630274001832480df010c027800300de03b409180ff0086022604e838480df05dc04e804f00e20a4404e800300ee0bcc5584043808634240378071156d01be00180b100de022407987cf01f203ec3e18c7f10721e2c6af8d9d28be3b745e8809f033615dc13a81cb136d03ce05880431a1202243e787c3107246646af974f1b390226001806f00ee36242c793dd1b3e07b4044406f844a055c0218d091afe02c4ae787c1230601bc0d3811718fe1f2c4478535000605e46ce8667055a2d3cb5284e300fa1ef417986291b125b6408f831480df333c0f8959100de053c6cf94bf011102c60218d09069e0d2c6ce8bd1018a2592023c2510c1d010e12e8b4e801300245038d8d1a0a362c17a8ab280130024008d5e91a190026af488e51b41000e02180090212000c0588011033202c48f482e8802302c41da40098012012c0084009826e02c400483d702124db40964011801204241aa4009826e02c40088271008e04dc058801104e205dc0a88109031607cc102832300120cac24581a9027a06f495580372529004607b817701da054405881370006058c9b0922b139a57b42458107002214940588030802315ec290822f05ce4c3c00881f528ee03cc16683388007000c085804312de3432085c043026e02c403f810b019e1a24232813102f211d43ca809f022647a40b68c09038246020b6d41b0faa22648c188070f9e221c2ae824b125e307461881b3028a258a098c0432dd5044e09b80b106be062ca24808d0941042e0218176821302c4046400f83a6003c0904103843e05b427740ff829e015207ec19901af5d2c1da40ab822e077200fc0b10272048c90780d7027207e40f6809d016205940b481bf00e219cc34f82d3019e07ac09180ab003e19e4326852903a602f498980ff2a3e03f4540900281ff022427b895081fb02f4a8f8a811afe127480640c792a203f407f80c71509035e09c80d70c12007c08181f9013a138c2768d7e803f02c4128920f003e059206bc0b10d610276058860d013a04e40788221043209a408580abaa6e115ca81409d81ae0274181810b2bc616dc15b409d81ae02c40eb809d00ee09a414185170a3205dc05595e310aa09fc16082bd0c7e07640b195de815702c40bb80ab01ae01dc0f08439050618340ec865f021249dc14f8113114e0fba089c60d019e02c412181212682051a084c04f0d0e042a04ec0d70c1a02c4084857b013a215439386792a050276084857b013a1834058920f04a2188a084c09d01ae183402780b1241e048c08485870e4a21543b283010e0104260a79544813b035c306804f01620a140c4831b0a2a05dc3bd809d02122154380858704e60d341bf811302422ab4a884113854a477c03a82da8213229c31f409d8602027206bc26501ae042407580b104a203b403b8117022605da084c10904ca02c406b82bf08160a14114814f05be0a3c12880ed017a06dc25d860d0e86042c0ec821b0cbe1d5c2cc85bb008a412c819905d0072126c08ac3e5106a0eaa084c2650162035c1428229029e0b7c147825101da02f4288850f00ee042c0ec821b0cbe16ec08a910101be03948038109046208d40984115816208a413280d7050a0944076814f05be0a3c10d8045016206dc3ab82bf08160a140a782df051e094407680bd079e01dc3068115071624d414f93132dae076c57a83131436037c801411581620452098c28b022d042680c813f2045035e132822902120914098860d01620424317804f00aa042c0ec809d08b2035c118823507f6068206bc9470816035c1f480df0d91035e06b80e509c904c630680b104520994084862f048a075c09881130ed254dc1e18f2902ed04c611482650212091430680b1009e042c0ec89c7114e1da4332865f08e600ac35f813102ed042630680b110aa0a24157953702125cd445387da8213013c02a80b1247611640ec82b90562042407282c9097e0f9a164d02b0982415215cc9470816051a159c5f706390abe30680b10cea1aba144c60d009e02c40e9841b2a0601ac05485870d4e0a3c9868a7b031214540ad4265826a1834058826507ba261c9a0812084cb02c430682652b2a074a132c0b110aa01dc14292ab2e6908a630680b1045209941448121048718340588242851302c40eb804f081601a402a8135019e051a132c60d0162106c121c2430bca1aba121c60d01620d32114c60d016208a4391834c84534b140ec418383060c248a1418386660c1a0acc389072a0c7c2618fb4819b033413241298a7614e46b040cd819a05dc0888183025205641d18d610452357cb2c8c6d034e2672114cd610e8608a43e787c3088a3b72114d5eb0b1e564408f805506ea32fa0acc129030604441bb855d019a1194114805504a2142c12181d902b219a43e09183112257ac3cb811f0e0a06da121c46500ee05ac6ce84f71b0105ae0a7816b2b764b446ab87c12a7905ae2ae8d5f1afe54f421d80fd10061f146178ccf0fee05ac0d38b4f17a231fc15688ea84530ddc78787cf0fa21f543e187fd1132) (ReplayFast.packedGroup 6 0x439c3a4800120ee016c93283de8077011c01d846504de0e849c8841a808f3eec071902d01ba41dc95780ea80830754865402981ba0ac483b4023a05a4abc83b40218d2e439200fc0dd20ed004e1168055040e1e2cb0d400d8c1e014402a4001803e04bc00080b3008e004c000800d003e00a404b84e30869007e00f800102ed007e01080290026007c043845308a200340008102803f0034000802901020b14011815f0082178400f4023801a0b1401480010026008c02085e1043e08ecb6b97070769010630985b301f9008e006802901020004009814f09b2008c3098dd90b6610b405a845a80470ed42bd82c52e0e5b5c9558041043d008601480130242003403285b30c26178416280810002007e0178023043d00360148013001a000c19a400d800602cc1288013013a07ac000800d02a60c2c036400d813a00a400980030242180c03285b30116025c000800d06ba56040c4800302ee4c0c1ad8785124100360148013000601941d988db000202741b3830d03d6048430187370b66022c22782b30bee02cc17584012aa20082000c025010600040148013025e01941d9801f0b66025c03880a50c0a00340568135015e045c07540af860a03ba056c379126a0c0c03888db022e1c0403c876123de0082052c001002600a400f812f012e01941d9808304f201c4052813505fe18dc0bd80512c020a64a4940a580ca16cc78e80ad05fe01f405240ad91b6070a052c0431f75020e0008073825e02b2000c08300e6053c00f81890052057c16282f3014a000422389511f2d029600f80730052053c0c4815f05e6094c5e44073804a007c30b838505e607846bd401f8052004c00f4029804a098401483a4806b00d41404067892609b2020c23b06fe2872014c02900e60104009804d011a2ab4042887f076208ec033865f0f4a0294056c0b304a1029611d860f028e0e3cabb402980e601040098029009a0dec0468aad010a21fc1d886f50f5208ec03381a30f4a1e4426c939903b613142e74073811a004c026841b005301341728028809b04bc0464029809a00a4039823b035e17841bf81fc80e7582c140851504f20232026c08d0b5e26ec13c40298cbe1e940394005800a461a011c23b06fe08e419681f523421a5200fc121025e04b2009c013009a00a400f80a5004602b4366812f04f2053c1529325038d02b602686cd004617b40e140a58bbe10240ad81730852226c9c9401f8052004c097801f08120c9a045c0b304be10a40ae401f803e004a026c0130052056c01ac51504f100a64548028803f04bc00f86af0bca1bd41a640298046004c13c82a50385008e0118013006a1b340148f948047004c01a812f00460f449e281d28047004c0978023006a097c2dd81730a520292011c0b3004500d609780b30bbe10242da825f004710a48bd8e910501004e046801303325d2c2ef814f006a16d401140358312184a011c3d923d2070a009c0132e96053c05d40138d9a47a406480130c52114422685b90116008c026918d0346504c3bc8647055217a4057943d00aa056405b4023a3d21b3409580af01063f02009c6cd23d2004c0118083015a16048f486cd254202cc0269413282a227c0d4946b287a0564175402380461b341d0803523d24a840019411020e063c0269415113e0e6c0d488671c8e0cc449c41078046504422480030d9a47a40648ddd042a11a44cb823b029e21d4b6b83c0804747a436680c90af617042de92a31bba239c11d810703a21d741f94013a3d21b34064942d1c8e004c2be83b90b823774011810781be246a011c5e50006117c0e8867d042a06fc22d4013a68a001c0099357029e47a436680c90782008c0d588748177062497a40b7a22a073405640af863e079c05640a5a61a074a032c41d032500ce019967d1fe2234405d8065014a02ba032c065014b49fc000972a80cb587422c832e806700cc038803b00ca0dec05b89a880cb098406782e1212d00ce3758033008221fa019d05b0dd60194130825b228e4f140198071220239342d687e123fa0ea40528353133503fe1a8830506f209ac39389f704020a5472740c1800603043318157017a029405890608183055c05e80a501820534001876f02fa0d5c028878b1c6e0e9c3f280f70c3e1494253902101f62e2a060c14d000603043b7817d06ae01443c58e37074e1f9407b861f0a4a129c81080fb04b631f2060c5f90006198c0608d9881f3000c12a8bdb04a62d62079c65d0cf61982076c119056903a62bf95848163091c11f406f880e01a202bcab504062a22021c1272711009600180b10006010c0378077004a13dc55840258086000c027801f00de01dc12680cd0e8603a46c0965918ee009414981a71bd6331a012c0430006013c00f802500de01dc126805681d313dc02140cd89ee360a037c0cd018a0094027804302ee13b427b806e819b085c0214025804a013c00f8003008602cc1d7825102ee5d3c02a95e909c2360a012c003004a02c6076807104a2183c2768042804b013c00f800303ae010c3a18177004a13dc276806f018a053402a8d81156205ac6c1406f803e000c128805505d62acc6c68d7b12ca18f44658bcb0ed203a2012c0030166062401282510a2a056cb95930d29b1015e17d84f71562360c6ab8d81014606b2027c043009e053c0c4800300ee)))) (q (q (ReplayFast.packedGroup 6 0xa407b800f0a46005a017c02d0036053c017935f07fa103c3178764805f00b4011801b13ba1d9c03c84ad01ee074a016c0230036053c28a85090a26177c1ec974b0812477c04e840d095e01d43ad811d0362490408840238036053c011802d0082177c1ec875b0812477c03a802e8083006c02080298052053c9ac40418046053c0bb80f70036074c02080bf00ea4a3cb9a953b09dd01060a78046805b053c00783d48047006c0a780232e960132011c01b0096053c307808901ee00b42ef840923be01d401787590082053c30785150a121174011402f829e183c04480f70a2a142408e81b108ba0442016c01b029e183c3b3875d005a00ba025c0f7029e4d7c1ec83fd0ff5006e07b804b029e183c00d804b029e183c02d80050982041202dc04b000a0514080404b82ee053c9ac805b00ba053c5d28135017e017c468812f00965cd43ae82c70ecd017e02d805d01ee107202ec14f017e4d6c02e80f700c90176b83880b0099016e07b805b029e4d640a781350872532c2898f290a12017425980f7084610dc0ee405d813a025c08885131e52053c5d280f703c6035200dc1210036231a02dc14f003f4d6c00f404f804a3572026c00f0ecd012e20992208093550c0774047805e183a020d30301d500be0938004802f003c04e8111008e005c01786cd118e0784342800c805f003c014841a802f003c023801706020c14017401783a6027408881e50242010400b8176808301c40204047801e0274126804700e60122023c2bf005221b2020c117040e12b48f0875c802f13bc015821e801f01040078017007f060c1ed8006802f003c020812c801f003ca1e8006801f0234020803f001e053c05981230062001c0cc84cb0892005c292400f8902003a020c75b0eb20234027804102be0034ba5807f08cd0106027852f00821204000808d0eb6001ca0383b52e0e012c03f8fff1f56127c5a34041811a007a01fc003003d00f60128b4c807704d4af280f500d100e60128d06805b1344983401b800e00a44c3887f00520afc003841b007200b400280df2126421403085cb0d3a073c9e385d51046208485187ef10ba206cb7792a710f6423400d82a7254a428201cc029000a42648aa84c1004a183c02a811101b205f422c905e805b00a49d780068053001c207806b000a04fc989930d217a0394810402180420012011c11113fd00860a28090800f0234003801f866a0834014801f22be0e247fb401f86520c7c7f840179c060ca47a64007800e06640018031000a03ac9b0804b070a0bcc1cf8143001a3fdc24a8e031ffe053c0c8827b1d9a16747e290010eba135c95a805f02fe06042e486b51b5e36d408c862b04ee0bb2003c007078a0ed4075936100965c1c16183850019001e0028023002e001c8fd40178006001401083b5003e177c30b80170e86035c0a782df01d603bc179940b0eb21d6c7e2900109ae4ad41db838700721ad41b9811904fa058413b8301032a207410a81250002099c02f40218006185c00280210047050c7f54021a6da5c1c22480312e96053c15182a902020504701401f800a050c7f240059d5e3ab400290df0006004c097801f21c6008486d85df23f6185c1ec974b000e3eec0a7811b10ea005cb8390d68043001486f8013025e00841b68fba8043001486f804d0025007e00290df002604bc1f083410652435c86d86cd1f75004e00290df0042438c011801f1f76105420790d721b6167c2e5802d218e00e400990e90e9e126c19b811503be072425f90d5219620148754013800a437c011801f1f76105486b802d218e00e401090e3081e436c2e5859f002642b424e880d0296204486a885b0076491408a81c9097612fc865929721d500ee00f8fbb0042438c00290df0046105486b814b21aa20344079257081e436c2e584ed0e920f248758063100a432a009c02d218e008c00290df003e3eec20790db082a435c01090e3007a021455690cb039200ec27687530026435414b80ec807700e42e5859f248a4fbc42d8277102203b41d5849709c608b408b402d803e3eec01690e9011e43540a5941f215900b601090e30e9e001486f801f1f7600fc55690cb0046105486b887f114241da00fc07b003d008e01090e307c20d0419490d721b6107c7dd4021800a437c001802108321202010cfbb003f03ac06d80e1004500160128111000a435c00f8021005a436c19f82e51f7500b6010801f000a435c23280298fc65d2c00380772e0d008600f800521ae438c190833d1f764da486d401f8862001486b8073075e007c8718465005a439c0108fbb00520482010c00521ae0ff486d803b20ee036402e902d11625434010403bac160394816402da1c600b483b80e701ca3eecb05902c805b1a4400290d701ba3eec1f183fd105e169486d401f800a435c1d7830f01ce3eea002c005005a0e84232839304220f647dd4005800a3eec01a8073005a0e84232806512be007a002c035016610c401683a108ca104413c81a521b6145409c845d0466001474890e720ee431c2e8805d273e4b2c1e3402d805a00d60128110805b119413783a1006a438c34e846504de438c1d0803b086201cc0238fbb013600b406e90770562439c2e3833b23b60102023c46504de00ec03990e30b3e0e8413c841b0c5e540c15280a921d617142c380cb2196) (ReplayFast.packedGroup 6 0x32fc017962f19a101561ee84cd2b2a04846e6810d00c5009691f8055024e0014099818505960e0491f80750ee20d4c19c93590049005e03a8165037e0df43b883530df201bc4e3805c801f093c6194007ab6601ea000c00100820034007400180060104003802d16a617cc03e8001002e00340468ff6800f3b2402b8007001301b468540079d92015c001834f0aba055cadd80090446001c681811f05f60b4202bcec900ae1be40c68061000258fc5a840579d92015c03dc003186257a4add8c290446309a02bc0030aba555cad987d51132015cadd974700f6088c0194057ab663b2400f40418e86000a00ec0570081003e007801c802b050c7fe40038006098c00a402582aa46846e64023804a008a03dc0251b0d01e6012819c801b003413c4077804a4c4203ac0250481002e012800a80df009411e406d804a1eea035c02528550066006801880d300943404067804a0e9a032c0252a41018e00694ec80c300948dd405f804a1982029c0250cc5011e0068524807b0094068401b801a048a00ac00304ba00f2001c015008e000c00d404782ee00540388038802b0054038803f84c22c6201dc135008d00560bb803b002a000c55b8d9f2b6630bc009963f1b3900ee001825b17a100560018169002a367455b884b17a1007600e803e802b009400692330006017c00a942b00022d3a00ac00d037e48cc2f186f900761ea490c80148077009437c824106a606fc3b8922900a60a7494986bf2bca001c01d405f804a05a400182d880bb4a4c4a195fa80b705448c8802a80b300341b0848b018a061c12c8587062e1cba02bd5c7010d007600a83dd00ea4d1400e403f807e04b200ac00d0029001e039800680830104278404d825e133a025c0252b7d012601280b0808705343a64041818a21da01dc00302e900de1168ab2806700946be4031804a2f3a017c025199900a60128c2c8043009455a401f804a366200dc0251b2d005e01280e880273b2410e400f804a185a005c237000700340018303001e09e400581350026177404e82610535002e00d807100060c1400581170606005c033822b01d5005e0068003071a006c00b837b001603c40078279013a0c14181801f2d6e008426c806900764aacb16851f04764b748dc889b00510086001801b002e0dec03883050016045c078800f013a0c0c3c8888901d5007e0068003071a006c00b837b00e20c14005811701e2003c13c809d06060f3c1e680eb111223e48f6823b01a64b7433e401b802e0dec0788003001e0274181959523460fec4a481f70f2208ec72084d8802f002c0788003060a0c0c16e8071002e031c170807d0805005e00680cf0006003c04e80f101a201c4182800b022e09e418180172b2a23e400d80570eea028c7b381492005006e7c9814920d1005e0068003001e027407880d100e20c14005811704f2008402b87750146007cacf8017001a000c007827900e20c140058117013a03c4068802100ae1dd4051801f017a065c0b383030036136426a81c50eae1d6428e851f071a0e2c36080950e3a082405c4021a0e604fc834401fa00a04fc801401b8006003c03883050016045c20780ea80170034001800f04d2002c95a82c30eae101c0da400b801a122c134814d00060c140078071001623c4155875700dd000e0068071003e008400d81352556000c13c95c1001a09e4134814d00621c6c0ee817113161bf2001c00d004209a4001801f003604d4240800b055610540ee40298786021a010c029003e0084aca81dc80430084014c029001601c4024402980e200a4b0d801f23d6001a014c01f000e57040ee401f803e1c9c3b2809300e2009401480ff011a184c2ef81bd015500a600f87270eca00a4005802f03ae00dc1ec81dc805f007c39387650052002c20c81dc8053009426c81b7081a0c6200fc01f0037008403880ef0036550a00fd35903ba01c4167401b801a09a404696270832067cb18401584f2001a006c015003e053c00d800d034e31e2006c01b029e08b45598025001a1b1428482eb0052005409c80fb005e1f043e291830fee54a4a0d8c29018602645e588eb169100be0a7801b045a2acc07d805511da15346ac8ec91795007e0a7801b001a1b141168055005215440218ab319920ddc0b78deb0f9e36243fa82fd0df631e200dc02501ee007c017801500e20104019801a803f0444017801500e201041cb80290b1e1f3c443801f0096138c558404b802a145428996bd03fe0164b018ab90c522a4c362924e803f00a400a858f0f9e221c3e18127072e144c026804b2d7a007c02c820a809b0a1c783404b8052163c3e787c309c6360476482fd179206ec63b404180522ad4093858f0f9e1f0c150802906ee00542a885090a265af46cc963507fe4b7a017c01500e200a4284851309da2adc2c787cf0f860e142718d7f005e31fc3c582f71b3900be1a388ed003e357a014c029027200b60128d9a805304e41308b52803f04bc40c4015804a007c0a7860f0b06007c0a7860f0e16005468482631b2d008e12b826317e1007e09c8015029e183c2768d9e8037053c00f8006802f04440f24015829e1424289801b054a008c016802f001e02740148017174a01d44e480a71d424a3c8ef80152c2e46342bd8585080e0444aba823b044e03cc3458aea802f006c011802d005e)) (q (ReplayFast.packedGroup 4 0x1a44bb806b25ca0072003c007001a000c00a800f073d00560018001006e005454f801106c6005e109803a802b21ac001400f80e6010412b8001153e05443b780c503f6003c00a8046801f4bcc88185b7001d00562458292801f187c02f400d8012001e00080070002009c12d802080170004003c071157100160388169157100060ab8001001600145e980a1001e003405e8006801f0e7c0014005800600140008015006217e4007804e802b000c0008005109658bc5de800f809a0e7a005c005117e000400180510dbe05f43b7814d02ae002c05e8045006a019c71b905b0f32030402384ed09163562005c003001a0e7a002c0030002055c00280bd008a001c062801b09ee03e2003c04900a64182002c00d00020bcc15d4001a646055c00281b9000a00040168d0d0026003a000c007007a0004005824900f1002e29680288003033c0008157213e38c417180a3002a567c8314007800a004c01f8038800b000c000812900160014003837b03de005cb1f8deb23ee33443e081a72796320200bc02d1b4258bc6b14007802e007c0038da0802f005c0278029087600b200bd62f000e358a002c0010016055c00b8004801700e467e962f1a15001602080cf0002055c0bb837d037e05940328077004a002c0178125000a23e40258054805f) (q (ReplayFast.packedGroup 3 0x1e00183691dd2355c65f95ed024a1b142814005800e00140044007801600160038001001e003400280271576008453f95b300262a22007c36306c229fa006c00f001a000c000803704c6005c008400f802a000c000800d006e00641b0820f001e57a4016400f8006000400680372bd200641b0820f001d00660018001001a00dc53f8ba306c657a41078022801b05dc00680190062098c5d1401980060d8c107876f00b600ac26380cd000637ac27b8cc6801b003400a95b304c63022006c177002a0034b748ba2802b00e41258028801b0034007c2631a1900361b1876f018a3b2491f805906ca440c32286570032) (ReplayFast.packedGroup 2 0x8005000601c401040038002000c002807104b629fa002c4ef00070004001802104c229c2001c071000600240a8800500720da41a182fb11ca2584a7c860f0066201c404828d104e00b43b88043084e0054015805b021e51a4a798007055600d404f8537087d00260388263007d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33479 : (runProg 6 (evenMask 217) (s33479,get4 s33479 0) p33479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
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
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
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
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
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
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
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
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h24 h39 h44 h64 h72 h76 h79 h80 h84 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s33479 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R (R Z6883 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u24 Z1107 24),Z4620,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u44 Z1836 44),Z5526,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2659,Z6024,Z2659,Z2659⟩⟩,⟨⟨(R u8 Z160 8),Z3866,Z7101,(R u8 Z160 8)⟩,⟨Z1327,Z5099,Z1327,Z1327⟩,⟨(R (R Z2079 u72 72) u103 103),(R (R Z5630 u39 39) u103 103),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R Z2836 u103 103),Z6212,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z478,(R Z4312 u84 84),(R (R Z7545 u64 64) u128 128),Z478⟩,⟨Z1443,(R Z5352 u84 84),Z1443,Z1443⟩,⟨(R u44 Z2263 44),Z5721,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2997,Z6534,Z2997,Z2997⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4483 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1592 93),Z5425,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),(R (R Z5821 u39 39) u103 103),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3183,Z6731,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3649,(R (R Z6916 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u24 Z1151 24),(R (R Z4642 u39 39) u103 103),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R Z1868 u108 108),Z5553,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2714 113),Z6066,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u8 Z261 8),Z4132,(R (R Z7171 u64 64) u128 128),(R u8 Z261 8)⟩,⟨Z1357,Z5148,Z1357,Z1357⟩,⟨Z2156,Z5652,Z2156,Z2156⟩,⟨Z2869,Z6270,Z2869,Z2869⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4370,(R (R Z7629 u64 64) u128 128),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1487 93),(R Z5369 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),Z5755,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3032,Z6578,Z3032,Z3032⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4522 u39 39) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1712,Z5455,Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R (R Z5837 u39 39) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3263,Z6754,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,Z6984,(R u65 Z65 65)⟩,⟨Z1200,Z4684,Z1200,Z1200⟩,⟨Z1947,Z5576,Z1947,Z1947⟩,⟨Z2764,Z6114,Z2764,Z2764⟩⟩,⟨⟨(R Z299 u72 72),Z4174,(R (R Z7289 u64 64) u128 128),(R Z299 u72 72)⟩,⟨Z1393,Z5191,Z1393,Z1393⟩,⟨(R u44 Z2198 44),Z5674,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u113 Z2939 113),Z6386,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z573 12),Z4410,Z7735,(R u12 Z573 12)⟩,⟨(R u29 Z1503 29),(R Z5387 u84 84),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2358 109),Z5776,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3051,(R (R Z6628 u64 64) u128 128),Z3051,Z3051⟩⟩,⟨⟨Z988,(R (R Z4558 u39 39) u103 103),Z988,Z988⟩,⟨Z1762,Z5476,Z1762,Z1762⟩,⟨(R u113 Z2558 113),Z5858,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3451,Z6800,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3814,(R (R Z7030 u64 64) u128 128),(R u1 Z103 1)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z4728,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z1975,Z5610,Z1975,Z1975⟩,⟨Z2783,(R (R Z6168 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z4272 u84 84),Z7383,(R u24 (R u8 Z365 8) 24)⟩,⟨Z1415,(R Z5331 u84 84),Z1415,Z1415⟩,⟨(R u44 Z2245 44),Z5699,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2979,Z6440,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z708 80),Z4446,(R (R Z7811 u64 64) u128 128),(R u80 Z708 80)⟩,⟨(R u93 Z1535 93),(R Z5403 u84 84),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2411 109),(R (R Z5794 u39 39) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6704,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z1005,Z4594,Z1005,Z1005⟩,⟨Z1819,Z5494,Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z5978,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3495,Z6842,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z6888,(R u65 Z20 65)⟩,⟨Z1127,(R (R Z4626 u39 39) u103 103),Z1127,Z1127⟩,⟨Z1847,(R (R Z5534 u39 39) u103 103),Z1847,Z1847⟩,⟨Z2666,Z6032,Z2666,Z2666⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3875,Z7124,(R (R Z190 u72 72) u84 84)⟩,⟨Z1335,(R (R Z5107 u39 39) u103 103),Z1335,Z1335⟩,⟨(R u45 Z2084 45),Z5635,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2840,Z6228,Z2840,Z2840⟩⟩,⟨⟨Z495,Z4326,(R (R Z7563 u64 64) u128 128),Z495⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z5356 u84 84),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2313 109),(R (R Z5729 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3004,Z6548,Z3004,Z3004⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4491,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5434,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z5825 u39 39) u103 103),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3207 u128 128),Z6737,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3675,Z6924,(R u1 Z37 1)⟩,⟨(R u24 Z1156 24),(R (R Z4647 u39 39) u103 103),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u109 Z1905 109),(R (R Z5560 u39 39) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z6082,Z2734,Z2734⟩⟩,⟨⟨Z281,Z4143,Z7180,Z281⟩,⟨Z1368,(R (R Z5157 u39 39) u103 103),Z1368,Z1368⟩,⟨Z2179,Z5656,Z2179,Z2179⟩,⟨(R (R Z2888 u88 88) u128 128),Z6284,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u12 Z522 12),Z4384,Z7702,(R u12 Z522 12)⟩,⟨(R u93 Z1491 93),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),(R (R Z5762 u39 39) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3037,Z6586,Z3037,Z3037⟩⟩,⟨⟨Z936,Z4530,Z936,Z936⟩,⟨Z1735,Z5460,Z1735,Z1735⟩,⟨(R u49 Z2530 49),Z5842,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3326,Z6761,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,Z6992,(R u65 Z69 65)⟩,⟨(R u24 (R u8 Z1207 8) 24),Z4700,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z1951,Z5581,Z1951,Z1951⟩,⟨Z2771,Z6134,Z2771,Z2771⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z4182,Z7321,(R (R Z347 u72 72) u79 79)⟩,⟨Z1400,(R Z5315 u84 84),Z1400,Z1400⟩,⟨Z2229,(R (R Z5681 u39 39) u103 103),Z2229,Z2229⟩,⟨Z2958,Z6410,Z2958,Z2958⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4418,(R (R Z7758 u64 64) u128 128),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u29 Z1507 29),(R (R (R Z5391 u39 39) u84 84) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2362 109),Z5781,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u44 Z3060 44),Z6664,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z993,Z4566,Z993,Z993⟩,⟨Z1789,(R (R Z5481 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u49 Z2577 49),Z5868,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3456,Z6810,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3821,Z7049,(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),(R Z5073 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2044,Z5615,Z2044,Z2044⟩,⟨Z2787,Z6180,Z2787,Z2787⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4280 u84 84),(R (R Z7396 u64 64) u128 128),(R (R u8 Z375 8) u16 16)⟩,⟨(R u12 Z1421 12),(R Z5335 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u44 Z2250 44),Z5706,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2985,Z6494,Z2985,Z2985⟩⟩,⟨⟨Z722,Z4456,Z7834,Z722⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z5407 u84 84),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5804,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3105,Z6714,Z3105,Z3105⟩⟩,⟨⟨Z1009,Z4600,Z1009,Z1009⟩,⟨Z1824,Z5498,Z1824,Z1824⟩,⟨(R u113 Z2615 113),Z5992,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3501,Z6850,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,Z6893,(R u65 Z24 65)⟩,⟨(R Z1142 u88 88),(R (R Z4632 u39 39) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1854,Z5544,Z1854,Z1854⟩,⟨(R Z2676 u84 84),Z6046,(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R u1 Z195 1),Z3880,Z7141,(R u1 Z195 1)⟩,⟨Z1345,Z5118,Z1345,Z1345⟩,⟨(R u109 Z2121 109),Z5640,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,Z6242,Z2846,Z2846⟩⟩,⟨⟨Z505,(R (R Z4339 u39 39) u103 103),(R (R Z7596 u64 64) u128 128),Z505⟩,⟨(R u29 Z1469 29),(R Z5360 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2317 109),Z5739,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3012,Z6556,Z3012,Z3012⟩⟩,⟨⟨Z894,Z4502,Z894,Z894⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5445,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z5829 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3232 u64 64),Z6742,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,Z6948,(R u1 Z41 1)⟩,⟨Z1190,Z4659,Z1190,Z1190⟩,⟨Z1924,(R (R Z5564 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2748,Z6090,Z2748,Z2748⟩⟩,⟨⟨Z291,Z4156,Z7210,Z291⟩,⟨Z1381,(R (R Z5165 u39 39) u103 103),Z1381,Z1381⟩,⟨(R Z2184 u108 108),Z5661,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z2892 u88 88) u128 128),Z6350,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R (R Z4392 u39 39) u103 103),Z7710,(R (R Z559 u76 76) u79 79)⟩,⟨(R u93 Z1495 93),(R Z5378 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),(R (R Z5766 u39 39) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3043,(R (R Z6598 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨Z962,Z4544,Z962,Z962⟩,⟨Z1750,Z5467,Z1750,Z1750⟩,⟨(R u113 Z2550 113),Z5848,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3339,Z6769,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z7003,Z88⟩,⟨(R u24 Z1212 24),Z4712,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z1962,Z5593,Z1962,Z1962⟩,⟨Z2775,Z6148,Z2775,Z2775⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z4188,Z7347,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1407,(R (R (R Z5319 u39 39) u84 84) u103 103),Z1407,Z1407⟩,⟨Z2235,(R (R Z5685 u39 39) u103 103),Z2235,Z2235⟩,⟨Z2967,Z6418,Z2967,Z2967⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4431,Z7774,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),(R (R (R Z5395 u39 39) u84 84) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,Z5786,Z2382,Z2382⟩,⟨Z3067,Z6676,Z3067,Z3067⟩⟩,⟨⟨Z997,Z4579,Z997,Z997⟩,⟨Z1801,(R (R Z5485 u39 39) u103 103),Z1801,Z1801⟩,⟨(R u49 Z2587 49),Z5958,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3463,Z6829,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,Z7060,(R u65 Z127 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z5080 u39 39) u84 84) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u8 Z2049 8),Z5619,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2817,Z6192,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z441 65),(R Z4288 u84 84),Z7496,(R u65 Z441 65)⟩,⟨Z1426,(R Z5341 u84 84),Z1426,Z1426⟩,⟨(R u44 Z2254 44),Z5710,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2989,Z6510,Z2989,Z2989⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4466,(R (R Z7842 u64 64) u128 128),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u29 Z1566 29),(R Z5412 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),Z5810,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6720,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u93 Z1076 93),Z4610,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1828,Z5505,Z1828,Z1828⟩,⟨Z2628,Z6000,Z2628,Z2628⟩,⟨Z3547,(R (R Z6862 u64 64) u128 128),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,Z6903,(R u65 Z28 65)⟩,⟨Z1146,(R (R Z4637 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1863,Z5548,Z1863,Z1863⟩,⟨(R Z2680 u84 84),Z6058,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R (R Z7162 u64 64) u128 128),(R u65 Z233 65)⟩,⟨Z1353,(R (R Z5130 u39 39) u103 103),Z1353,Z1353⟩,⟨(R u44 Z2149 44),Z5646,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u24 Z2853 24),Z6254,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z509 u76 76),Z4362,(R (R Z7611 u64 64) u128 128),(R Z509 u76 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2321 109),Z5751,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3028,(R (R Z6567 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨Z926,Z4512,Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5451,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,(R (R Z5833 u39 39) u103 103),Z2522,Z2522⟩,⟨(R Z3258 u128 128),Z6748,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,Z6961,(R u1 Z45 1)⟩,⟨(R Z1196 u88 88),Z4671,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1940,Z5569,Z1940,Z1940⟩,⟨Z2754,(R (R Z6100 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R Z295 u72 72),Z4162,Z7249,(R Z295 u72 72)⟩,⟨Z1385,(R (R Z5170 u39 39) u103 103),Z1385,Z1385⟩,⟨(R Z2188 u108 108),Z5667,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2927 113),Z6366,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4402,(R (R Z7726 u64 64) u128 128),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1499 93),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),Z5772,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3047,Z6614,Z3047,Z3047⟩⟩,⟨⟨(R Z983 u84 84),Z4550,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1755,Z5471,Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z5852,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3395,Z6777,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3793,Z7013,(R u1 Z99 1)⟩,⟨(R u24 Z1216 24),Z4720,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z1969,Z5604,Z1969,Z1969⟩,⟨Z2779,Z6156,Z2779,Z2779⟩⟩,⟨⟨(R u8 Z357 8),(R Z4260 u84 84),Z7362,(R u8 Z357 8)⟩,⟨Z1411,(R Z5323 u84 84),Z1411,Z1411⟩,⟨(R Z2239 u108 108),Z5693,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2973,Z6430,Z2973,Z2973⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z4438 u39 39) u103 103),(R (R Z7795 u64 64) u128 128),(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1531 93),(R Z5399 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),(R (R Z5790 u39 39) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3087,Z6692,Z3087,Z3087⟩⟩,⟨⟨(R u24 Z1001 24),Z4587,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1814 u103 103),Z5489,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),Z5966,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3488,Z6836,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z139,Z3854,Z7082,Z139⟩,⟨Z1315,Z5090,Z1315,Z1315⟩,⟨Z2068,(R (R Z5626 u39 39) u103 103),Z2068,Z2068⟩,⟨Z2828,Z6200,Z2828,Z2828⟩⟩,⟨⟨Z459,(R Z4300 u84 84),Z7519,Z459⟩,⟨(R u12 Z1430 12),(R Z5346 u84 84),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u44 Z2259 44),Z5715,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2993,Z6524,Z2993,Z2993⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4474,(R (R Z7852 u64 64) u128 128),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1580 93),(R Z5417 u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),Z5816,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3179 u64 64),Z6725,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1091,Z4615,Z1091,Z1091⟩,⟨(R u44 Z1832 44),Z5511,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2651,Z6014,Z2651,Z2651⟩,⟨Z3572,Z6875,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,Z6884,(R u1 Z6 1)⟩,⟨(R u24 Z1108 24),(R (R Z4623 u39 39) u103 103),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1837,Z5527,Z1837,Z1837⟩,⟨Z2660,(R (R Z6026 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u12 Z161 12),Z3868,Z7103,(R u12 Z161 12)⟩,⟨Z1329,Z5101,Z1329,Z1329⟩,⟨(R (R Z2080 u72 72) u103 103),(R (R Z5631 u39 39) u103 103),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R Z2837 u103 103),Z6216,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z484,Z4314,Z7552,Z484⟩,⟨Z1446,(R Z5353 u84 84),Z1446,Z1446⟩,⟨(R u45 Z2297 45),(R (R Z5725 u39 39) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2998,Z6536,Z2998,Z2998⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4486,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1594 93),Z5426,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),(R (R Z5822 u39 39) u103 103),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3202,Z6732,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,Z6918,(R u65 Z34 65)⟩,⟨(R u24 Z1153 24),(R (R Z4643 u39 39) u103 103),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R Z1869 u108 108),Z5555,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2719 113),Z6070,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z262 8),Z4134,(R (R Z7172 u64 64) u128 128),(R u8 Z262 8)⟩,⟨Z1358,(R (R Z5149 u39 39) u103 103),Z1358,Z1358⟩,⟨Z2170,Z5653,Z2170,Z2170⟩,⟨Z2872,Z6272,Z2872,Z2872⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4374,(R (R Z7631 u64 64) u128 128),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1488 93),(R Z5370 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),Z5757,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3033,Z6580,Z3033,Z3033⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4523 u39 39) u103 103),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1723,(R (R Z5456 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u49 Z2527 49),Z5838,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3317,Z6756,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3758,Z6989,(R u65 Z66 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z4687,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z1948,Z5577,Z1948,Z1948⟩,⟨Z2768,Z6118,Z2768,Z2768⟩⟩,⟨⟨Z300,Z4175,(R (R Z7291 u64 64) u128 128),Z300⟩,⟨Z1394,Z5192,Z1394,Z1394⟩,⟨(R u44 Z2199 44),Z5675,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2942,(R (R Z6400 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4412,(R (R Z7740 u64 64) u128 128),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u29 Z1504 29),(R Z5388 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2359 109),Z5777,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3052,Z6656,Z3052,Z3052⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z4559 u39 39) u103 103),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1763,Z5478,Z1763,Z1763⟩,⟨Z2574,Z5859,Z2574,Z2574⟩,⟨Z3452,Z6801,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,(R (R Z7033 u64 64) u128 128),(R u1 Z104 1)⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4730,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z1976,Z5611,Z1976,Z1976⟩,⟨Z2784,Z6170,Z2784,Z2784⟩⟩,⟨⟨(R u8 Z366 8),(R Z4276 u84 84),(R (R Z7387 u64 64) u128 128),(R u8 Z366 8)⟩,⟨(R u12 Z1416 12),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u44 (R u12 Z2246 12) 44),Z5701,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z2982,Z6442,Z2982,Z2982⟩⟩,⟨⟨(R u80 Z709 80),Z4450,(R (R Z7814 u64 64) u128 128),(R u80 Z709 80)⟩,⟨(R u93 Z1536 93),(R Z5404 u84 84),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2420 109),(R (R Z5795 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3102 u108 108),(R (R Z6708 u64 64) u128 128),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u24 Z1006 24),Z4595,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u44 Z1820 44),Z5495,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u113 Z2612 113),Z5980,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3496,Z6843,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,Z6890,(R u65 Z21 65)⟩,⟨Z1128,(R (R Z4627 u39 39) u103 103),Z1128,Z1128⟩,⟨Z1848,Z5538,Z1848,Z1848⟩,⟨Z2668,Z6034,Z2668,Z2668⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3876,Z7126,(R (R Z191 u76 76) u84 84)⟩,⟨Z1336,Z5110,Z1336,Z1336⟩,⟨(R u109 Z2110 109),Z5636,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,(R (R Z6231 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨Z502,Z4332,(R (R Z7565 u64 64) u128 128),Z502⟩,⟨(R (R Z1464 u76 76) u84 84),(R Z5357 u84 84),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2314 109),(R (R Z5730 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3005,Z6550,Z3005,Z3005⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4494,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1638 80),(R (R Z5435 u39 39) u103 103),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2514 113),(R (R Z5826 u39 39) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3208 u128 128),Z6738,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3677,Z6930,(R u1 Z38 1)⟩,⟨(R u24 Z1158 24),(R (R Z4648 u39 39) u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z1906 109),(R (R Z5561 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2736,Z6084,Z2736,Z2736⟩⟩,⟨⟨Z282,Z4148,Z7182,Z282⟩,⟨Z1369,Z5158,Z1369,Z1369⟩,⟨Z2180,Z5658,Z2180,Z2180⟩,⟨(R Z2889 u88 88),Z6288,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u15 Z531 15),Z4386,Z7703,(R u15 Z531 15)⟩,⟨(R u93 Z1492 93),(R Z5375 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),(R (R Z5763 u39 39) u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3038,Z6588,Z3038,Z3038⟩⟩,⟨⟨Z941,Z4531,Z941,Z941⟩,⟨Z1736,Z5464,Z1736,Z1736⟩,⟨(R u49 Z2531 49),Z5844,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3328,(R (R Z6763 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,Z6995,(R u65 Z70 65)⟩,⟨(R u24 (R u8 Z1209 8) 24),Z4702,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z1953,Z5587,Z1953,Z1953⟩,⟨Z2772,Z6136,Z2772,Z2772⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z4183,(R (R Z7331 u64 64) u128 128),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1402,(R Z5316 u84 84),Z1402,Z1402⟩,⟨Z2230,(R (R Z5682 u39 39) u103 103),Z2230,Z2230⟩,⟨Z2959,Z6412,Z2959,Z2959⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4422,(R (R Z7762 u64 64) u128 128),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u29 Z1508 29),(R (R (R Z5392 u39 39) u84 84) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2363 109),Z5782,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3061,Z6668,Z3061,Z3061⟩⟩,⟨⟨(R u24 Z994 24),Z4567,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1791 u39 39),(R (R Z5482 u39 39) u103 103),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2578 49),Z5872,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3458,Z6812,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3823,Z7055,(R u65 Z118 65)⟩,⟨(R u93 Z1281 93),(R Z5075 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u8 Z2045 8),Z5616,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2796,Z6182,Z2796,Z2796⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4284 u39 39) u84 84) u103 103),(R (R Z7397 u64 64) u128 128),(R u1 Z408 1)⟩,⟨(R u12 Z1423 12),(R Z5336 u84 84),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5707,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z2986,Z6496,Z2986,Z2986⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4458,(R (R Z7836 u64 64) u128 128),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1557 29),(R Z5408 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2470 80),Z5805,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6715,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1042,Z4602,Z1042,Z1042⟩,⟨Z1825,Z5499,Z1825,Z1825⟩,⟨(R u113 Z2616 113),Z5994,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3503,(R (R Z6855 u64 64) u128 128),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,Z6896,(R u65 Z25 65)⟩,⟨(R Z1143 u88 88),(R (R Z4634 u39 39) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1856,Z5545,Z1856,Z1856⟩,⟨(R Z2677 u84 84),Z6048,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,(R (R Z7144 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1347,(R (R Z5119 u39 39) u103 103),Z1347,Z1347⟩,⟨(R u109 Z2122 109),Z5642,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2847 24),Z6244,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4340 u39 39) u103 103),(R (R Z7604 u64 64) u128 128),(R Z506 u76 76)⟩,⟨(R u29 Z1472 29),(R Z5362 u84 84),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),Z5740,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3018,Z6560,Z3018,Z3018⟩⟩,⟨⟨Z906,Z4506,Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5446 u39 39) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z5830 u39 39) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3234 u64 64),Z6744,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,Z6953,(R u1 Z42 1)⟩,⟨Z1193,Z4660,Z1193,Z1193⟩,⟨Z1927,(R (R Z5565 u39 39) u103 103),Z1927,Z1927⟩,⟨Z2749,Z6092,Z2749,Z2749⟩⟩,⟨⟨Z292,(R (R Z4158 u39 39) u103 103),Z7216,Z292⟩,⟨Z1382,(R (R Z5166 u39 39) u103 103),Z1382,Z1382⟩,⟨(R Z2185 u108 108),Z5662,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2893,Z6352,Z2893,Z2893⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4394,(R (R Z7711 u64 64) u128 128),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1496 93),(R Z5379 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),(R (R Z5767 u39 39) u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3044,(R (R Z6600 u64 64) u128 128),Z3044,Z3044⟩⟩,⟨⟨Z979,Z4546,Z979,Z979⟩,⟨Z1751,Z5468,Z1751,Z1751⟩,⟨(R u113 Z2551 113),Z5849,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3341,Z6771,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,Z7004,(R u1 Z89 1)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z4714,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z1963,Z5594,Z1963,Z1963⟩,⟨Z2776,Z6150,Z2776,Z2776⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4254 u84 84),Z7351,(R (R Z352 u79 79) u103 103)⟩,⟨Z1408,(R Z5320 u84 84),Z1408,Z1408⟩,⟨(R Z2236 u108 108),(R (R Z5686 u39 39) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2969,Z6420,Z2969,Z2969⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4434,(R (R Z7775 u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),(R (R (R Z5396 u39 39) u84 84) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),Z5787,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u44 Z3072 44),Z6680,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z998,Z4580,Z998,Z998⟩,⟨Z1811,(R (R Z5486 u39 39) u103 103),Z1811,Z1811⟩,⟨(R u49 Z2588 49),Z5960,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3464,Z6830,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,Z7064,(R u65 Z128 65)⟩,⟨(R u93 Z1293 93),(R Z5081 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2050 8),Z5621,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2818,Z6194,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z446 65),(R Z4292 u84 84),(R (R Z7500 u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R u12 Z1427 12),(R Z5342 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5711,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z2990,Z6512,Z2990,Z2990⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4467,(R (R Z7845 u64 64) u128 128),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5413 u84 84),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2492 49),Z5812,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6721,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u93 Z1077 93),Z4611,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1829 44),Z5506,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2646,Z6006,Z2646,Z2646⟩,⟨Z3563,Z6869,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3642,Z6906,(R u65 Z29 65)⟩,⟨(R Z1147 u88 88),(R (R Z4638 u39 39) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1865 u108 108),Z5549,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2682 49),Z6060,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,(R (R Z7166 u64 64) u128 128),(R u65 Z239 65)⟩,⟨Z1354,Z5133,Z1354,Z1354⟩,⟨(R u44 Z2150 44),Z5647,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u24 Z2856 24),Z6256,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z510,Z4366,Z7618,Z510⟩,⟨(R u93 Z1484 93),(R Z5366 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z5752,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3029,(R (R Z6568 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨Z927,Z4515,Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5452,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),(R (R Z5834 u39 39) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3259 u128 128),Z6750,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3738,Z6962,(R u65 Z62 65)⟩,⟨(R Z1197 u88 88),Z4679,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1943,Z5572,Z1943,Z1943⟩,⟨Z2757,Z6102,Z2757,Z2757⟩⟩,⟨⟨(R Z296 u72 72),Z4163,Z7266,(R Z296 u72 72)⟩,⟨Z1388,(R (R Z5171 u39 39) u103 103),Z1388,Z1388⟩,⟨Z2189,Z5668,Z2189,Z2189⟩,⟨(R u113 Z2928 113),Z6378,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z567 12),Z4404,(R (R Z7729 u64 64) u128 128),(R u12 Z567 12)⟩,⟨Z1500,(R Z5383 u84 84),Z1500,Z1500⟩,⟨(R u45 Z2339 45),Z5773,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3048,Z6616,Z3048,Z3048⟩⟩,⟨⟨(R Z984 u84 84),Z4551,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1759,Z5472,Z1759,Z1759⟩,⟨(R u113 Z2555 113),Z5854,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3412,(R (R Z6778 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R (R Z7015 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z4723,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z1971,Z5605,Z1971,Z1971⟩,⟨Z2780,Z6160,Z2780,Z2780⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4262 u84 84),(R (R Z7369 u64 64) u128 128),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1412,(R Z5328 u84 84),Z1412,Z1412⟩,⟨(R Z2240 u108 108),Z5694,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2975,Z6432,Z2975,Z2975⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R (R Z4439 u39 39) u103 103),(R (R Z7796 u64 64) u128 128),(R (R Z693 u13 13) u16 16)⟩,⟨(R u93 Z1532 93),(R Z5400 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z5791 u39 39) u103 103),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3093,Z6696,Z3093,Z3093⟩⟩,⟨⟨(R u24 Z1002 24),Z4588,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1815,Z5490,Z1815,Z1815⟩,⟨(R u113 Z2602 113),Z5968,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3489,(R (R Z6838 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z141,Z3855,Z7089,Z141⟩,⟨Z1321,Z5092,Z1321,Z1321⟩,⟨Z2070,(R (R Z5627 u39 39) u103 103),Z2070,Z2070⟩,⟨Z2831,Z6202,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z471 12),(R Z4302 u84 84),(R (R Z7521 u64 64) u128 128),(R u12 Z471 12)⟩,⟨(R u12 Z1432 12),(R Z5347 u84 84),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5716,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z2994,Z6528,Z2994,Z2994⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4478,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1581 93),Z5420,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),(R (R Z5817 u39 39) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3180 u64 64),Z6728,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1095,Z4616,Z1095,Z1095⟩,⟨(R u44 Z1833 44),(R (R Z5513 u39 39) u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2652,Z6016,Z2652,Z2652⟩,⟨Z3574,(R (R Z6877 u64 64) u128 128),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z6885,(R u1 Z18 1)⟩,⟨(R u24 Z1111 24),(R (R Z4624 u39 39) u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u44 Z1838 44),Z5529,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2662,(R (R Z6028 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3873,(R (R Z7106 u64 64) u128 128),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1330,Z5102,Z1330,Z1330⟩,⟨(R (R Z2081 u72 72) u103 103),Z5633,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R Z2838 u103 103),Z6220,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z491,Z4318,(R (R Z7556 u64 64) u128 128),Z491⟩,⟨Z1452,(R Z5354 u84 84),Z1452,Z1452⟩,⟨(R u45 Z2299 45),(R (R Z5726 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,Z6538,Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4487,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,Z5427,Z1606,Z1606⟩,⟨(R u113 Z2511 113),(R (R Z5823 u39 39) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3205 u128 128),Z6734,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3671,Z6921,Z35⟩,⟨(R u24 Z1154 24),(R (R Z4644 u39 39) u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z1870 u108 108),Z5556,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2720 113),Z6078,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z263 8),Z4138,Z7175,(R u8 Z263 8)⟩,⟨Z1359,Z5150,Z1359,Z1359⟩,⟨Z2171,Z5654,Z2171,Z2171⟩,⟨Z2878,Z6276,Z2878,Z2878⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4376,Z7694,(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1489 93),(R Z5372 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),Z5760,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3034,Z6582,Z3034,Z3034⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4524 u39 39) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1733,Z5457,Z1733,Z1733⟩,⟨(R u49 Z2528 49),Z5839,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3318,Z6758,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3759,Z6990,(R u65 Z67 65)⟩,⟨(R u24 Z1205 24),Z4691,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1949,Z5578,Z1949,Z1949⟩,⟨Z2769,Z6120,Z2769,Z2769⟩⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z4178,Z7309,(R u15 (R u8 Z302 8) 15)⟩,⟨Z1395,(R Z5313 u84 84),Z1395,Z1395⟩,⟨Z2209,Z5678,Z2209,Z2209⟩,⟨Z2946,Z6406,Z2946,Z2946⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4414,Z7742,(R u44 (R u12 Z575 12) 44)⟩,⟨(R u29 Z1505 29),(R Z5389 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2360 109),Z5778,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3054,Z6658,Z3054,Z3054⟩⟩,⟨⟨Z991,(R (R Z4560 u39 39) u103 103),Z991,Z991⟩,⟨Z1765,Z5479,Z1765,Z1765⟩,⟨Z2575,Z5861,Z2575,Z2575⟩,⟨Z3454,(R (R Z6805 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,Z7037,(R u65 Z115 65)⟩,⟨(R u24 Z1223 24),Z4731,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2030,Z5612,Z2030,Z2030⟩,⟨Z2785,Z6172,Z2785,Z2785⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z4277 u84 84),(R (R Z7391 u64 64) u128 128),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1418,(R Z5333 u84 84),Z1418,Z1418⟩,⟨(R u44 Z2247 44),Z5703,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2983,Z6444,Z2983,Z2983⟩⟩,⟨⟨(R u80 Z712 80),Z4452,(R (R Z7816 u64 64) u128 128),(R u80 Z712 80)⟩,⟨Z1553,(R Z5405 u84 84),Z1553,Z1553⟩,⟨(R (R Z2433 u79 79) u103 103),Z5799,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z6712 u64 64) u128 128),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u24 Z1007 24),Z4596,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1821,Z5496,Z1821,Z1821⟩,⟨(R u113 Z2613 113),Z5988,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3498,(R (R Z6847 u64 64) u128 128),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,Z6891,(R u65 Z22 65)⟩,⟨Z1131,(R (R Z4628 u39 39) u103 103),Z1131,Z1131⟩,⟨Z1850,Z5542,Z1850,Z1850⟩,⟨Z2671,Z6036,Z2671,Z2671⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3878,(R (R Z7127 u64 64) u128 128),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1337,Z5114,Z1337,Z1337⟩,⟨(R u109 Z2115 109),Z5638,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2843,(R (R Z6232 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z503,Z4336,Z7582,Z503⟩,⟨(R (R Z1465 u76 76) u84 84),(R Z5358 u84 84),(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u109 Z2315 109),(R (R Z5731 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3006,Z6552,Z3006,Z3006⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4498,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u80 Z1644 80),Z5437,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2515 113),(R (R Z5827 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3209,Z6739,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3679,(R (R Z6931 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1167,Z4651,Z1167,Z1167⟩,⟨(R u109 Z1917 109),(R (R Z5562 u39 39) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2742,Z6086,Z2742,Z2742⟩⟩,⟨⟨Z283,Z4151,(R (R Z7187 u64 64) u128 128),Z283⟩,⟨Z1376,Z5162,Z1376,Z1376⟩,⟨Z2182,Z5659,Z2182,Z2182⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z6290 u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z554,Z4388,(R (R Z7704 u64 64) u128 128),Z554⟩,⟨(R u93 Z1493 93),(R Z5376 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),(R (R Z5764 u39 39) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3041,Z6592,Z3041,Z3041⟩⟩,⟨⟨Z959,Z4539,Z959,Z959⟩,⟨Z1737,(R (R Z5465 u39 39) u103 103),Z1737,Z1737⟩,⟨(R u49 Z2532 49),Z5846,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3333,Z6765,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,Z6996,(R u65 Z71 65)⟩,⟨(R u24 Z1210 24),Z4706,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z1956,Z5588,Z1956,Z1956⟩,⟨Z2773,Z6138,Z2773,Z2773⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4184,Z7344,(R (R Z349 u72 72) u103 103)⟩,⟨Z1405,(R Z5317 u84 84),Z1405,Z1405⟩,⟨Z2231,(R (R Z5683 u39 39) u103 103),Z2231,Z2231⟩,⟨Z2962,Z6414,Z2962,Z2962⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4426,(R (R Z7767 u64 64) u128 128),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u29 Z1509 29),(R (R (R Z5393 u39 39) u84 84) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2364 109),Z5784,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u44 Z3062 44),(R (R Z6670 u64 64) u128 128),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u24 Z995 24),Z4575,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1799,(R (R Z5483 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u49 Z2579 49),Z5954,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3460,Z6813,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3824,Z7057,(R u65 Z125 65)⟩,⟨(R u93 Z1286 93),(R Z5078 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2046 8),(R (R Z5617 u39 39) u103 103),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2810 u39 39),Z6184,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4286 u84 84),Z7490,(R u65 Z434 65)⟩,⟨Z1424,(R Z5337 u84 84),Z1424,Z1424⟩,⟨(R u44 (R u12 Z2252 12) 44),Z5708,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z2987,Z6500,Z2987,Z2987⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4462,(R (R Z7839 u64 64) u128 128),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u29 Z1564 29),(R Z5409 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2476 80),Z5806,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6717,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u29 Z1044 29),Z4604,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1826 44),Z5500,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2617 113),Z5996,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3505,Z6857,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,(R (R Z6900 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z1144 u88 88),(R (R Z4635 u39 39) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1857,Z5546,Z1857,Z1857⟩,⟨(R Z2678 u84 84),Z6050,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u65 Z226 65),Z3882,Z7148,(R u65 Z226 65)⟩,⟨Z1348,Z5126,Z1348,Z1348⟩,⟨Z2133,Z5643,Z2133,Z2133⟩,⟨(R u24 Z2850 24),Z6250,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R Z507 u76 76),Z4342,Z7606,(R Z507 u76 76)⟩,⟨(R u29 Z1473 29),(R Z5363 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z5741,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3023,Z6564,Z3023,Z3023⟩⟩,⟨⟨Z907,Z4507,Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5448,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2519 113),(R (R Z5831 u39 39) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3235 u64 64),Z6745,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3726,Z6954,(R u1 Z43 1)⟩,⟨Z1194,Z4663,Z1194,Z1194⟩,⟨Z1936,Z5567,Z1936,Z1936⟩,⟨Z2750,Z6096,Z2750,Z2750⟩⟩,⟨⟨Z293,(R (R Z4159 u39 39) u103 103),Z7245,Z293⟩,⟨Z1383,(R (R Z5168 u39 39) u103 103),Z1383,Z1383⟩,⟨(R Z2186 u108 108),(R (R Z5664 u39 39) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u49 Z2895 49),Z6358,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4396,(R (R Z7722 u64 64) u128 128),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1497 93),(R Z5380 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),Z5768,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3045,Z6606,Z3045,Z3045⟩⟩,⟨⟨Z980,Z4547,Z980,Z980⟩,⟨Z1752,Z5469,Z1752,Z1752⟩,⟨(R u113 Z2552 113),Z5850,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3392,Z6773,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,Z7007,(R u1 Z91 1)⟩,⟨(R u24 Z1214 24),Z4716,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z1966,Z5598,Z1966,Z1966⟩,⟨Z2777,Z6152,Z2777,Z2777⟩⟩,⟨⟨(R u8 Z354 8),(R Z4256 u84 84),(R (R Z7352 u64 64) u128 128),(R u8 Z354 8)⟩,⟨Z1409,(R Z5321 u84 84),Z1409,Z1409⟩,⟨(R Z2237 u108 108),Z5688,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2970,Z6426,Z2970,Z2970⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4435,(R (R Z7786 u64 64) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5397 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2385 45),Z5788,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3080,(R (R Z6686 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z999,Z4583,Z999,Z999⟩,⟨(R Z1812 u103 103),(R (R Z5487 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2589 49),Z5962,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3465,Z6831,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,Z7066,(R u65 Z129 65)⟩,⟨Z1304,(R Z5087 u84 84),Z1304,Z1304⟩,⟨(R Z2051 u39 39),Z5624,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2820,Z6196,Z2820,Z2820⟩⟩,⟨⟨(R u65 Z447 65),(R Z4294 u84 84),Z7512,(R u65 Z447 65)⟩,⟨Z1428,(R (R (R Z5344 u39 39) u84 84) u103 103),Z1428,Z1428⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5712,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z2991,Z6516,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z819 80),Z4468,(R (R Z7847 u64 64) u128 128),(R u80 Z819 80)⟩,⟨(R u29 Z1568 29),(R Z5414 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2495 49),Z5814,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6722,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u93 Z1082 93),Z4612,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1830,Z5507,Z1830,Z1830⟩,⟨Z2649,Z6008,Z2649,Z2649⟩,⟨Z3564,Z6872,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3644,Z6909,(R u65 Z30 65)⟩,⟨Z1148,(R (R Z4639 u39 39) u103 103),Z1148,Z1148⟩,⟨(R Z1866 u108 108),(R (R Z5551 u39 39) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2708 113),Z6062,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z244,(R Z4126 u84 84),Z7168,Z244⟩,⟨Z1355,Z5138,Z1355,Z1355⟩,⟨(R u44 Z2151 44),Z5648,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u24 Z2859 24),Z6260,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R Z511 u76 76),Z4367,(R (R Z7622 u64 64) u128 128),(R Z511 u76 76)⟩,⟨(R u93 Z1485 93),(R Z5367 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),(R (R Z5753 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3030,Z6570,Z3030,Z3030⟩⟩,⟨⟨Z928,Z4519,Z928,Z928⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5453,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R (R Z5835 u39 39) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3260 u128 128),Z6751,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,Z6966,(R u65 Z63 65)⟩,⟨(R Z1198 u88 88),Z4680,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1945,Z5573,Z1945,Z1945⟩,⟨Z2762,Z6106,Z2762,Z2762⟩⟩,⟨⟨(R Z297 u72 72),Z4164,(R (R Z7271 u64 64) u128 128),(R Z297 u72 72)⟩,⟨Z1390,Z5174,Z1390,Z1390⟩,⟨(R u44 Z2192 44),Z5671,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u113 Z2933 113),Z6382,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z568 12),Z4406,(R (R Z7731 u64 64) u128 128),(R u12 Z568 12)⟩,⟨(R u29 Z1501 29),(R Z5384 u84 84),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),Z5774,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3049,Z6620,Z3049,Z3049⟩⟩,⟨⟨(R Z985 u84 84),Z4552,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1760,(R (R Z5473 u39 39) u103 103),Z1760,Z1760⟩,⟨(R u113 Z2556 113),Z5856,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3433,Z6793,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3799,Z7024,(R u1 Z101 1)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4724,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z1972,Z5608,Z1972,Z1972⟩,⟨Z2781,Z6164,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z360 8),(R Z4266 u84 84),Z7375,(R u8 Z360 8)⟩,⟨Z1413,(R Z5329 u84 84),Z1413,Z1413⟩,⟨Z2241,Z5695,Z2241,Z2241⟩,⟨Z2976,Z6434,Z2976,Z2976⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4442,Z7803,(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1533 93),(R Z5401 u84 84),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R Z5792 u39 39) u103 103),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z6698 u64 64) u128 128),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z1003,(R (R Z4591 u39 39) u103 103),Z1003,Z1003⟩,⟨(R Z1817 u103 103),Z5491,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),Z5974,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3491,Z6839,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3857,(R (R Z7094 u64 64) u128 128),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1322,Z5093,Z1322,Z1322⟩,⟨Z2073,(R (R Z5628 u39 39) u103 103),Z2073,Z2073⟩,⟨(R Z2834 u103 103),Z6204,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4306 u84 84),(R (R Z7530 u64 64) u128 128),(R u12 Z472 12)⟩,⟨(R u12 Z1433 12),(R Z5348 u84 84),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R (R Z5717 u39 39) u103 103),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z2995,(R (R Z6530 u64 64) u128 128),Z2995,Z2995⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4479,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1583 93),Z5422,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2507 113),(R (R Z5819 u39 39) u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3181 u64 64),Z6729,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u24 Z1096 24),Z4618,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1834,Z5516,Z1834,Z1834⟩,⟨Z2653,Z6020,Z2653,Z2653⟩,⟨Z3575,(R (R Z6880 u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3614,Z6887,(R u65 Z19 65)⟩,⟨Z1114,(R (R Z4625 u39 39) u103 103),Z1114,Z1114⟩,⟨Z1845,Z5532,Z1845,Z1845⟩,⟨Z2665,Z6030,Z2665,Z2665⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3874,Z7120,(R (R Z189 u72 72) u76 76)⟩,⟨Z1333,Z5106,Z1333,Z1333⟩,⟨(R Z2082 u72 72),Z5634,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2839 u103 103),Z6224,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z492,Z4322,(R (R Z7560 u64 64) u128 128),Z492⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R (R Z5355 u39 39) u84 84) u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5728 u39 39) u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3000,Z6546,Z3000,Z3000⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4490,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u24 Z1617 24),Z5433,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2512 113),(R (R Z5824 u39 39) u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3206 u128 128),Z6735,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,Z6923,(R u1 Z36 1)⟩,⟨(R u24 Z1155 24),(R (R Z4646 u39 39) u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1871,(R (R Z5559 u39 39) u103 103),Z1871,Z1871⟩,⟨Z2731,Z6080,Z2731,Z2731⟩⟩,⟨⟨Z267,Z4142,Z7177,Z267⟩,⟨Z1360,Z5153,Z1360,Z1360⟩,⟨Z2172,(R (R Z5655 u39 39) u103 103),Z2172,Z2172⟩,⟨(R Z2887 u128 128),Z6282,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4378,(R (R Z7696 u64 64) u128 128),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1490 93),(R Z5373 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,(R (R Z5761 u39 39) u103 103),Z2329,Z2329⟩,⟨Z3035,Z6584,Z3035,Z3035⟩⟩,⟨⟨Z934,Z4527,Z934,Z934⟩,⟨Z1734,Z5459,Z1734,Z1734⟩,⟨(R u49 Z2529 49),Z5840,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3325,Z6759,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,(R (R Z6991 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u24 Z1206 24),Z4698,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1950,Z5580,Z1950,Z1950⟩,⟨Z2770,Z6130,Z2770,Z2770⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z4179,(R (R Z7319 u64 64) u128 128),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1396,(R Z5314 u84 84),Z1396,Z1396⟩,⟨Z2215,(R (R Z5680 u39 39) u103 103),Z2215,Z2215⟩,⟨Z2947,Z6408,Z2947,Z2947⟩⟩,⟨⟨(R u12 Z579 12),Z4416,(R (R Z7747 u64 64) u128 128),(R u12 Z579 12)⟩,⟨(R u29 Z1506 29),(R (R (R Z5390 u39 39) u84 84) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2361 109),Z5780,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u44 Z3055 44),Z6660,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z992,Z4563,Z992,Z992⟩,⟨(R Z1788 u39 39),Z5480,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2576 49),Z5864,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3455,Z6807,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3820,Z7042,(R u65 Z116 65)⟩,⟨Z1254,Z4732,Z1254,Z1254⟩,⟨(R u8 Z2043 8),Z5613,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2786,Z6178,Z2786,Z2786⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4278 u84 84),(R (R Z7394 u64 64) u128 128),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u12 Z1419 12),(R Z5334 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5705,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z2984,(R (R Z6448 u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z714,Z4455,(R (R Z7817 u64 64) u128 128),Z714⟩,⟨(R u29 Z1554 29),(R Z5406 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z5800,Z2435,Z2435⟩,⟨(R (R Z3104 u108 108) u128 128),Z6713,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u24 Z1008 24),Z4599,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u44 Z1823 44),Z5497,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2614 113),Z5990,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3500,Z6848,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,Z6892,(R u65 Z23 65)⟩,⟨Z1140,(R (R Z4631 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1851,(R (R Z5543 u39 39) u103 103),Z1851,Z1851⟩,⟨Z2675,Z6038,Z2675,Z2675⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3879,Z7137,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1344,Z5117,Z1344,Z1344⟩,⟨(R u109 Z2116 109),Z5639,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u24 Z2844 24),Z6238,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z504,(R (R Z4338 u39 39) u103 103),(R (R Z7587 u64 64) u128 128),Z504⟩,⟨(R u29 Z1468 29),(R Z5359 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2316 109),Z5734,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3009,Z6554,Z3009,Z3009⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4500,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5442,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2516 113),(R (R Z5828 u39 39) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3211,Z6740,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,Z6946,(R u1 Z40 1)⟩,⟨Z1186,Z4656,Z1186,Z1186⟩,⟨(R Z1920 u103 103),(R (R Z5563 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2743,Z6088,Z2743,Z2743⟩⟩,⟨⟨Z290,Z4155,Z7204,Z290⟩,⟨Z1380,Z5164,Z1380,Z1380⟩,⟨(R Z2183 u108 108),Z5660,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z6292 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z558,(R (R Z4389 u39 39) u103 103),Z7709,Z558⟩,⟨(R u93 Z1494 93),(R Z5377 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),(R (R Z5765 u39 39) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3042,Z6596,Z3042,Z3042⟩⟩,⟨⟨Z960,Z4543,Z960,Z960⟩,⟨Z1749,Z5466,Z1749,Z1749⟩,⟨(R u113 Z2549 113),Z5847,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3337,Z6768,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z87,Z3765,Z7001,Z87⟩,⟨(R u24 (R u8 Z1211 8) 24),Z4711,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z1957,Z5592,Z1957,Z1957⟩,⟨Z2774,Z6146,Z2774,Z2774⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z4187,Z7345,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1406,(R Z5318 u84 84),Z1406,Z1406⟩,⟨Z2232,(R (R Z5684 u39 39) u103 103),Z2232,Z2232⟩,⟨Z2965,Z6416,Z2965,Z2965⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4427,Z7770,(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1510 29),(R (R (R Z5394 u39 39) u84 84) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2365 109),Z5785,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u44 Z3066 44),(R (R Z6672 u64 64) u128 128),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u24 Z996 24),Z4576,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1800,(R (R Z5484 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u49 Z2586 49),Z5956,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3462,(R (R Z6817 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,Z7059,(R u65 Z126 65)⟩,⟨(R u93 Z1287 93),(R Z5079 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2048 8),Z5618,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2815,Z6190,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z440 65),(R Z4287 u84 84),Z7495,(R u65 Z440 65)⟩,⟨(R u12 Z1425 12),(R Z5340 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u44 Z2253 44),(R (R Z5709 u39 39) u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2988,Z6504,Z2988,Z2988⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4463,(R (R Z7841 u64 64) u128 128),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5411 u84 84),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5808,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6718,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u93 Z1070 93),Z4607,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1827 44),Z5502,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2626,Z5998,Z2626,Z2626⟩,⟨Z3506,Z6858,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,Z6901,(R u65 Z27 65)⟩,⟨(R Z1145 u88 88),(R (R Z4636 u39 39) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1860,Z5547,Z1860,Z1860⟩,⟨(R Z2679 u84 84),Z6052,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R (R Z7151 u64 64) u128 128),(R u65 Z232 65)⟩,⟨Z1349,Z5129,Z1349,Z1349⟩,⟨Z2136,Z5644,Z2136,Z2136⟩,⟨Z2852,Z6252,Z2852,Z2852⟩⟩,⟨⟨(R Z508 u76 76),Z4358,Z7608,(R Z508 u76 76)⟩,⟨(R u29 Z1476 29),(R Z5364 u84 84),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2320 109),Z5743,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3026,(R (R Z6566 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨Z908,Z4510,Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5449,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z5832 u39 39) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3237,(R (R Z6747 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R (R Z6958 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R Z1195 u88 88),Z4670,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1937,Z5568,Z1937,Z1937⟩,⟨Z2751,(R (R Z6098 u64 64) u128 128),Z2751,Z2751⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4160 u39 39) u103 103),(R (R Z7247 u64 64) u128 128),(R Z294 u72 72)⟩,⟨Z1384,(R (R Z5169 u39 39) u103 103),Z1384,Z1384⟩,⟨Z2187,Z5666,Z2187,Z2187⟩,⟨(R u113 Z2921 113),Z6362,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4400,Z7724,(R Z562 u76 76)⟩,⟨(R u93 Z1498 93),(R Z5381 u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),Z5770,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3046,Z6608,Z3046,Z3046⟩⟩,⟨⟨Z981,Z4548,Z981,Z981⟩,⟨Z1754,Z5470,Z1754,Z1754⟩,⟨(R u113 Z2553 113),Z5851,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3393,Z6774,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R (R Z7008 u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4719,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z1967,(R (R Z5600 u39 39) u103 103),Z1967,Z1967⟩,⟨Z2778,Z6154,Z2778,Z2778⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z4258 u84 84),(R (R Z7361 u64 64) u128 128),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1410,(R Z5322 u84 84),Z1410,Z1410⟩,⟨(R Z2238 u108 108),Z5689,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2972,Z6428,Z2972,Z2972⟩⟩,⟨⟨Z671,(R (R Z4437 u39 39) u103 103),(R (R Z7790 u64 64) u128 128),Z671⟩,⟨(R u93 Z1530 93),(R Z5398 u84 84),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z5789 u39 39) u103 103),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3082,(R (R Z6688 u64 64) u128 128),Z3082,Z3082⟩⟩,⟨⟨(R u24 Z1000 24),Z4584,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1813 u103 103),Z5488,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),Z5964,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3467,Z6833,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R (R Z7067 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1307,Z5088,Z1307,Z1307⟩,⟨Z2067,(R (R Z5625 u39 39) u103 103),Z2067,Z2067⟩,⟨Z2822,Z6198,Z2822,Z2822⟩⟩,⟨⟨Z455,(R Z4296 u84 84),Z7516,Z455⟩,⟨(R u12 Z1429 12),(R Z5345 u84 84),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u44 (R u12 Z2258 12) 44),Z5713,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z2992,Z6520,Z2992,Z2992⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4470,(R (R Z7848 u64 64) u128 128),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5416 u84 84),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2499 49),Z5815,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3158,Z6723,Z3158,Z3158⟩⟩,⟨⟨(R u93 Z1083 93),Z4614,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1831,Z5508,Z1831,Z1831⟩,⟨Z2650,Z6012,Z2650,Z2650⟩,⟨Z3566,(R (R Z6873 u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3645,Z6914,(R u65 Z31 65)⟩,⟨(R u24 Z1149 24),(R (R Z4640 u39 39) u103 103),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1867,Z5552,Z1867,Z1867⟩,⟨(R u113 Z2713 113),Z6064,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,Z4130,(R (R Z7169 u64 64) u128 128),Z247⟩,⟨Z1356,(R (R Z5140 u39 39) u103 103),Z1356,Z1356⟩,⟨(R u44 Z2152 44),Z5650,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2867,Z6264,Z2867,Z2867⟩⟩,⟨⟨Z512,Z4368,(R (R Z7626 u64 64) u128 128),Z512⟩,⟨(R u93 Z1486 93),(R Z5368 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z5754,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3031,Z6572,Z3031,Z3031⟩⟩,⟨⟨(R Z930 u84 84),Z4520,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5454,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),(R (R Z5836 u39 39) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3261 u128 128),Z6753,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3741,(R (R Z6970 u64 64) u128 128),(R u65 Z64 65)⟩,⟨(R Z1199 u88 88),Z4683,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1946,Z5575,Z1946,Z1946⟩,⟨Z2763,Z6108,Z2763,Z2763⟩⟩,⟨⟨Z298,Z4167,Z7278,Z298⟩,⟨Z1391,Z5184,Z1391,Z1391⟩,⟨(R u44 Z2197 44),(R (R Z5672 u39 39) u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u113 Z2934 113),Z6384,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4408,Z7733,(R u44 (R u12 Z569 12) 44)⟩,⟨(R u29 Z1502 29),(R Z5386 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2357 109),Z5775,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3050,Z6624,Z3050,Z3050⟩⟩,⟨⟨(R Z986 u84 84),Z4555,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1761,Z5474,Z1761,Z1761⟩,⟨(R u113 Z2557 113),Z5857,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3434,Z6795,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3813,(R (R Z7026 u64 64) u128 128),(R u1 Z102 1)⟩,⟨(R u24 Z1219 24),Z4727,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z1974,(R (R Z5609 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2782,(R (R Z6166 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z4270 u84 84),(R (R Z7376 u64 64) u128 128),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1414,(R Z5330 u84 84),Z1414,Z1414⟩,⟨(R u44 Z2244 44),Z5697,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2978,Z6436,Z2978,Z2978⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4444,(R (R Z7807 u64 64) u128 128),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1534 93),(R Z5402 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),(R (R Z5793 u39 39) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3100 u128 128),(R (R Z6700 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1004,(R (R Z4592 u39 39) u103 103),Z1004,Z1004⟩,⟨Z1818,Z5493,Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z5976,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3493,Z6840,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3861,Z7099,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1323,(R (R Z5094 u39 39) u103 103),Z1323,Z1323⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5629 u39 39) u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2835,Z6210,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z475 12),(R Z4310 u84 84),(R (R Z7538 u64 64) u128 128),(R u12 Z475 12)⟩,⟨Z1440,(R Z5349 u84 84),Z1440,Z1440⟩,⟨(R u44 (R u12 Z2262 12) 44),Z5718,(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z2996,(R (R Z6532 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4482 u39 39) u103 103),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1590 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R (R Z5820 u39 39) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3182 u64 64),(R (R Z6730 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u24 Z1099 24),Z4619,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u44 Z1835 44),(R (R Z5524 u39 39) u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2654,Z6022,Z2654,Z2654⟩,⟨Z3589,(R (R Z6882 u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33479 ok33479)
