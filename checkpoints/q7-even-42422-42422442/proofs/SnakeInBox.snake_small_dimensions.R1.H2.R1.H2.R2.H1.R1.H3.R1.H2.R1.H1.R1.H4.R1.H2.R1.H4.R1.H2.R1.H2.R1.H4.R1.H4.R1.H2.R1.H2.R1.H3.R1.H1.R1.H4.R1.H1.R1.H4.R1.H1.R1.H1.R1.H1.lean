import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s36361 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490135) (lf 1071934784022380558) (lf 57349)) (node (lf 127555698237576) (lf 7379481341585722294300) (lf 9076897092324469669996) (lf 127555698237576)) (node (lf 8560262138234951729288) (lf 12214452278) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150634525732254580904) (lf 108862053597232) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1188989884648439812) (lf 10940022812) (lf 118757322784790) (lf 1188989884648439812)) (node (lf 12282388627) (lf 7896017198347805163550) (lf 12282388627) (lf 12282388627)) (node (lf 16443449493) (lf 698136016694919176) (lf 16443449493) (lf 16443449493)) (node (lf 69826975260727) (lf 1107994370387132486) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10134659219) (lf 878300895061114926) (lf 12348686374) (lf 10134659219)) (node (lf 417835) (lf 1008916278968844360) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 140754333827084) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902398014) (lf 8707538817509052563464) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10478164998020038606860) (lf 963880284506996808) (lf 129754720993360) (lf 10478164998020038606860)) (node (lf 1153027620231151800) (lf 819750794927980590) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 1044920335768289302) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 76971182964748) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204363) (lf 3342691) (lf 101165002178580) (lf 1204363)) (node (lf 26941055082509) (lf 9150449837458353291292) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 963875879145553984) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906676909) (lf 17181138992) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 918841536971112478) (lf 1044925280483065892) (lf 1155085)) (node (lf 103915996881045) (lf 105563719991326) (lf 103915996881045) (lf 103915996881045)) (node (lf 12617996332616565440534) (lf 85221278613512) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 140204310323383) (lf 17181139024) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10537312389) (lf 13087653934) (lf 140753058463782) (lf 10537312389)) (node (lf 2056347) (lf 1117015864165466208) (lf 2056347) (lf 2056347)) (node (lf 1810589) (lf 138003205963790) (lf 1810589) (lf 1810589)) (node (lf 17249018081) (lf 1071957875511640072) (lf 17249018081) (lf 17249018081))) (node (node (lf 12953313437) (lf 123156241842254) (lf 1071964470836330564) (lf 12953313437)) (node (lf 125907840344261) (lf 112161863598126) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 882795697320525860) (lf 7852564549) (lf 7852564549)) (node (lf 3309873) (lf 1153030365653811212) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630814725) (lf 3277173) (lf 1153049057888632852) (lf 4630814725)) (node (lf 26941189349415) (lf 9150593952646429409308) (lf 26941189349415) (lf 26941189349415)) (node (lf 52232238784527) (lf 8265105225299742343240) (lf 52232238784527) (lf 52232238784527)) (node (lf 1144045712696983726) (lf 135252279517302) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 95118293049477) (lf 105564391891008) (lf 140749837729828) (lf 95118293049477)) (node (lf 135802102669491) (lf 136350046027806) (lf 135802102669491) (lf 135802102669491)) (node (lf 8191327264458147414166) (lf 698136016963354636) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956300021) (lf 1130537662458789992) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 118208171532435) (lf 1144021519816441908) (lf 118760543928368) (lf 118208171532435)) (node (lf 1564735) (lf 9371756731943835041836) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 882790749048438804) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 1044953869933412360) (lf 3514795) (lf 3514795))) (node (node (lf 55528894341157) (lf 1144050655733727352) (lf 1098987168514834502) (lf 55528894341157)) (node (lf 127008023044231) (lf 9371765743541136310324) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274567) (lf 1098968479434702884) (lf 7047274567) (lf 7047274567)) (node (lf 3408193) (lf 738668407435853838) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1543626759) (lf 3441023) (lf 82468741185558) (lf 1543626759)) (node (lf 1071961176664260750) (lf 6641602572536254922782) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1513262256791076936) (lf 136353133035596) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1675405039932162148) (lf 1130537660042870852) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 11745222795) (lf 819749701120606252) (lf 1062939679261327396) (lf 11745222795)) (node (lf 106115288703145) (lf 11678318638) (lf 106115288703145) (lf 106115288703145)) (node (lf 778333) (lf 891797947766325260) (lf 778333) (lf 778333)) (node (lf 141303956185273) (lf 140753864188020) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18790662152) (lf 918839888039215168) (lf 140753461166128) (lf 18790662152)) (node (lf 12819292319) (lf 11543363628) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 1130493676490096662) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 666609716033650700) (lf 3408153) (lf 3408153))) (node (node (lf 8412490009117514285188) (lf 918826693429919772) (lf 1099005860212703312) (lf 8412490009117514285188)) (node (lf 57729796874249) (lf 9371909858729212428340) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621361843598311524) (lf 16846094374) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3375433) (lf 78070694674446) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 548871) (lf 3490139) (lf 1071975468100337678) (lf 548871)) (node (lf 90068884478223274941366282) (lf 9150368772665060474908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302231115) (lf 9371909859828724056118) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 14496784432) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004101) (lf 1144021518205829148) (lf 140751985098774) (lf 13490004101)) (node (lf 64324987297813) (lf 7527091324072197799966) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854691524) (lf 738675560167014408) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 140204444672243) (lf 14496784464) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1220629) (lf 900815593925050414) (lf 140750642249766) (lf 1220629)) (node (lf 1548459) (lf 963882481718313036) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 85221680922638) (lf 1728667) (lf 1728667)) (node (lf 140204310388927) (lf 1153011673687425032) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10551816850382935736334) (lf 13423370312) (lf 17181638840) (lf 10551816850382935736334)) (node (lf 680003) (lf 9371765740242601426990) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1130534358420930582) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 118756651433996) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3309929) (lf 101165002522644) (lf 1597587)) (node (lf 59926403915789) (lf 109961632350236) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629957) (lf 9150548936441364922432) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324303) (lf 108864000450630) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 42334217805837) (lf 1008895937332641822) (lf 882795691481890852) (lf 42334217805837)) (node (lf 9002857885867424759956) (lf 918821190637289502) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 1044920334828765192) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372063017957968363702) (lf 129756868862060) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1237015) (lf 864790095440904244) (lf 12348686384) (lf 1237015)) (node (lf 4362575917) (lf 1144050656069271672) (lf 4362575917) (lf 4362575917)) (node (lf 6510338127) (lf 1071941932995690510) (lf 6510338127) (lf 6510338127)) (node (lf 3162371) (lf 972885280778911752) (lf 3162371) (lf 3162371))) (node (node (lf 1843357) (lf 639043) (lf 1062968272469459012) (lf 1843357)) (node (lf 13758931077) (lf 11677581358) (lf 13758931077) (lf 13758931077)) (node (lf 16443580645) (lf 891802894427799588) (lf 16443580645) (lf 16443580645)) (node (lf 3391797) (lf 140746884251660) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 828752501456273430) (lf 13221568645)) (node (lf 25841409253391) (lf 139648446742556) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197523471) (lf 9371954905720602493000) (lf 61028197523471) (lf 61028197523471)) (node (lf 17248919785) (lf 891820488761327684) (lf 17248919785) (lf 17248919785))) (node (node (lf 1171471) (lf 11275624526) (lf 8560172045895129923620) (lf 1171471)) (node (lf 855785096552530070) (lf 864785697729937452) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9076798001593970114710) (lf 698140415009931276) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956299993) (lf 1130534364192292972) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 118209782210711) (lf 107214598160438) (lf 14496170032) (lf 118209782210711)) (node (lf 8523358271) (lf 7896071249239915102252) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348688) (lf 85222083919892) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211529) (lf 8707908112678497615880) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414894044026257412) (lf 756691609286066204) (lf 1071975471858434118) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 105565196386356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798663) (lf 3221536795) (lf 7986798663) (lf 7986798663)) (node (lf 3522881) (lf 738668409583337486) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764917767) (lf 711654507528044572) (lf 882806692101259286) (lf 4764917767)) (node (lf 1369129474381430828) (lf 7895981169550786134046) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1761491) (lf 15033172046) (lf 1761491) (lf 1761491)) (node (lf 16443662517) (lf 140754334285892) (lf 16443662517) (lf 16443662517))) (node (node (lf 96217938911371) (lf 918841537910636588) (lf 140748494864420) (lf 96217938911371)) (node (lf 864792845495992488) (lf 98967321428020) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761883) (lf 118757658820620) (lf 761883) (lf 761883)) (node (lf 9445854497302812360888) (lf 8707493781512778776584) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 253979) (lf 963875884313002048) (lf 118760410644548) (lf 253979)) (node (lf 17114325151) (lf 123156845821996) (lf 17114325151) (lf 17114325151)) (node (lf 843843) (lf 85222217875478) (lf 843843) (lf 843843)) (node (lf 3375389) (lf 972859992279531532) (lf 3375389) (lf 3375389))) (node (node (lf 10846928735012479320070) (lf 6715389547731715719196) (lf 140753461166160) (lf 10846928735012479320070)) (node (lf 128106595147973) (lf 7896071254737473241142) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361843598295112) (lf 138004547862566) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3457357) (lf 101164599869454) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 1153052356020912142) (lf 1138821)) (node (lf 11745452171) (lf 9371756723147742019612) (lf 11745452171) (lf 11745452171)) (node (lf 1053954476615417994) (lf 8265042170506912530496) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040943787) (lf 129752774836272) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 774706001822973982) (lf 1153051257046138902) (lf 1006739467)) (node (lf 101716973740181) (lf 9150404802561591132190) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269451923604) (lf 85221278351368) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 140204444672183) (lf 129752774836304) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1946329093) (lf 95668451000366) (lf 127550328799270) (lf 1946329093)) (node (lf 1564843) (lf 117659019165774) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 138001058480142) (lf 1810525) (lf 1810525)) (node (lf 9445881521099197104318) (lf 1062924286098194440) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 86441664369572064459407374) (lf 112163272900684) (lf 891820483728162884) (lf 86441664369572064459407374)) (node (lf 1728707) (lf 9150449847353957941294) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 140747555692566) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 1062950676525318156) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3309933) (lf 1153030366190682132) (lf 1409359877)) (node (lf 130304812884133) (lf 112160655638556) (lf 130304812884133) (lf 130304812884133)) (node (lf 990904631520952460) (lf 123158187999296) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503516619794991923246) (lf 16846094520) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 13758472331) (lf 13087522846) (lf 1044925280483147812) (lf 13758472331)) (node (lf 1499191) (lf 963857187447881758) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 1071941932593037320) (lf 135804250415303) (lf 135804250415303)) (node (lf 9372058511608756486326) (lf 138005085618292) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 2080563207) (lf 963869287243235380) (lf 135252279214128) (lf 2080563207)) (node (lf 4094009373) (lf 7527055302971760164908) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 738675560972320788) (lf 8523604055) (lf 8523604055)) (node (lf 3227907) (lf 891787498379329544) (lf 3227907) (lf 3227907))) (node (node (lf 319523) (lf 14362001475) (lf 9003056050843736145988) (lf 319523)) (node (lf 56630687948871) (lf 9371909855430677545006) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676933) (lf 118758262923300) (lf 15906676933) (lf 15906676933)) (node (lf 3506487) (lf 1153049057351761932) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 8560027923010472411158) (lf 11074183301)) (node (lf 61026049777679) (lf 864783498035593246) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644899552838074382) (lf 963882476215320652) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17181802728) (lf 118760410406980) (lf 17181802728) (lf 17181802728))) (node (node (lf 43432789794823) (lf 136352529449080) (lf 8560181053094384680996) (lf 43432789794823)) (node (lf 1107989974287310998) (lf 963864889532268588) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 123709622509769) (lf 85221546704908) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775325369) (lf 1130538762238869612) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 963870386419851410) (lf 1116992774085738550) (lf 17180524592) (lf 963870386419851410)) (node (lf 4228243487) (lf 7527172396562072010796) (lf 4228243487) (lf 4228243487)) (node (lf 193520556818512) (lf 1130531059751780372) (lf 193520556818512) (lf 193520556818512)) (node (lf 3457291) (lf 9076861008551869251592) (lf 3457291) (lf 3457291))) (node (node (lf 125906229469349) (lf 7526983236581629083676) (lf 9076861042636729712710) (lf 125906229469349)) (node (lf 57729259987013) (lf 109963242962996) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 16845832230) (lf 16577798375) (lf 16577798375)) (node (lf 3227973) (lf 8781388847497343172622) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13355786375) (lf 878297595318222876) (lf 1107986673470193686) (lf 13355786375)) (node (lf 167130062790700) (lf 783713201815928862) (lf 167130062790700) (lf 167130062790700)) (node (lf 14430134419) (lf 136353804124246) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 138003206422598) (lf 16443547829) (lf 16443547829))) (node (node (lf 1171597) (lf 963864884029186092) (lf 1108004266595762212) (lf 1171597)) (node (lf 1116998273120764072) (lf 100066833055798) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 104576584825608356753915930) (lf 1062934733606715404) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445854496202495295672) (lf 6051207670890045292552) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1269907) (lf 12886237248) (lf 140750643200068) (lf 1269907)) (node (lf 175926223028284) (lf 7527082325669036064814) (lf 175926223028284) (lf 175926223028284)) (node (lf 1892581) (lf 101165137092630) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 828752500785184780) (lf 3490077) (lf 3490077))) (node (node (lf 88859811120685952352403462) (lf 774704903049543708) (lf 1099005866923688040) (lf 88859811120685952352403462)) (node (lf 128106595147913) (lf 8265042165009354391606) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915945) (lf 138005084799014) (lf 136904835915945) (lf 136904835915945)) (node (lf 3211601) (lf 972885281181564942) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 828752501322055700) (lf 1138823)) (node (lf 1417261) (lf 9371765730346996776988) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 7896125303430559924288) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726093) (lf 134150821412912) (lf 15906726093) (lf 15906726093))) (node (node (lf 11476770955) (lf 819744752982736926) (lf 882795691481808932) (lf 11476770955)) (node (lf 134702859493557) (lf 864777995108745246) (lf 134702859493557) (lf 134702859493557)) (node (lf 47834326425623) (lf 882790748243132424) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310421719) (lf 134150821412944) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99516339626131) (lf 1008901984982138926) (lf 127557845188646) (lf 99516339626131)) (node (lf 1466523) (lf 1008923975550238806) (lf 1466523) (lf 1466523)) (node (lf 1843421) (lf 1130512367651176462) (lf 1843421) (lf 1843421)) (node (lf 141304358969537) (lf 140746615554056) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 12819095695) (lf 13690830915) (lf 1153030369411907652) (lf 12819095695)) (node (lf 97926681079912863791333380) (lf 900815588220796974) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 90170355744804) (lf 7047258149) (lf 7047258149)) (node (lf 3457327) (lf 1153029266142167052) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 1044953870738718740) (lf 2483134469)) (node (lf 1062944631225090188) (lf 1144000075715428380) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097415308) (lf 918844280381472840) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040911023) (lf 130854233006190) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758472325) (lf 107213927809068) (lf 101166076264484) (lf 13758472325)) (node (lf 11437512784544503578646) (lf 9150548917749667250206) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804653068487) (lf 1107970729612066824) (lf 135804653068487) (lf 135804653068487)) (node (lf 206716307161204) (lf 1130533264412213352) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 30238650327059) (lf 12080930868) (lf 118760409694256) (lf 30238650327059)) (node (lf 12685058221) (lf 7084360466799689891884) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 85222083657748) (lf 8523603999) (lf 8523603999)) (node (lf 3326211) (lf 118756383260680) (lf 3326211) (lf 3326211))) (node (node (lf 1400995) (lf 15033983072) (lf 1153056757691367492) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 139649654702126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15369543845) (lf 1062939682415673380) (lf 15369543845) (lf 15369543845)) (node (lf 3473723) (lf 6051207674188580175886) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1006706695) (lf 3416479) (lf 82468741103638) (lf 1006706695)) (node (lf 131404458745999) (lf 963862689837924382) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750395977) (lf 117661435084876) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880275) (lf 1062957274601717828) (lf 16577880275) (lf 16577880275))) (node (node (lf 9961593105863866925062) (lf 783720904101576748) (lf 9076689887159191650340) (lf 9961593105863866925062)) (node (lf 136901614297269) (lf 900815594260594734) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711950553) (lf 101165472776204) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238745) (lf 1130538762373087342) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1543675913) (lf 13087719478) (lf 135254426697776) (lf 1543675913)) (node (lf 12953575599) (lf 112161729380396) (lf 12953575599) (lf 12953575599)) (node (lf 15101305049) (lf 1130534358286712852) (lf 15101305049) (lf 15101305049)) (node (lf 3211535) (lf 6051171644292049518604) (lf 3211535) (lf 3211535))) (node (node (lf 125905692565637) (lf 86871887822876) (lf 129756868477008) (lf 125905692565637)) (node (lf 57729259986953) (lf 963869282075787316) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 138001997414438) (lf 16577781959) (lf 16577781959)) (node (lf 3211591) (lf 78070694592526) (lf 3211591) (lf 3211591)))) (node (node (node (lf 891795199122014343) (lf 900827138327379996) (lf 1153029266813255702) (lf 891795199122014343)) (node (lf 92487031301390908245950482) (lf 9371729702649489375262) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14161584277) (lf 139654620758136) (lf 14161584277) (lf 14161584277)) (node (lf 69827109511255) (lf 1130533262130511942) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1204243) (lf 11543273516) (lf 5369102374) (lf 1204243)) (node (lf 1007677) (lf 1144019869743693888) (lf 1007677) (lf 1007677)) (node (lf 2056413) (lf 1098963530625744908) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 7231799291609604079624) (lf 2056435) (lf 2056435))) (node (node (lf 51129237020685) (lf 1144021520621748288) (lf 1071965575314260038) (lf 51129237020685)) (node (lf 17248559295) (lf 98967723868206) (lf 17248559295) (lf 17248559295)) (node (lf 1876131) (lf 891797948437413910) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 972867688861040652) (lf 3473695) (lf 3473695))) (node (node (lf 128105521160329) (lf 94568469331996) (lf 140753462034542) (lf 128105521160329)) (node (lf 128107668906121) (lf 112162400469046) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835899561) (lf 12349300784) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359063) (lf 1153030365788028942) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 90117) (lf 3539287) (lf 140747018469390) (lf 90117)) (node (lf 1044936279962452104) (lf 7527055294175667142684) (lf 1153056760375722092) (lf 1044936279962452104)) (node (lf 1044953874296258696) (lf 1144014369366589494) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1925227) (lf 138001997414448) (lf 1925227) (lf 1925227))) (node (node (lf 11342520455) (lf 10469531676) (lf 1044917583902015510) (lf 11342520455)) (node (lf 16308953267) (lf 98966650126366) (lf 16308953267) (lf 16308953267)) (node (lf 16443482309) (lf 1130481580922486792) (lf 16443482309) (lf 16443482309)) (node (lf 65428660084791) (lf 1130538759688732742) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12013723795) (lf 819750800632234030) (lf 14497021990) (lf 12013723795)) (node (lf 94905178124558540946620442) (lf 1117002670025932872) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826971) (lf 698140415144149006) (lf 1826971) (lf 1826971)) (node (lf 14093884496544365527102) (lf 1153003977105915912) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10537312397) (lf 1117002669690388552) (lf 130854232637520) (lf 10537312397)) (node (lf 565315) (lf 7896026214343152943150) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 1130531059885998102) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 101164465389580) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335435) (lf 3178857) (lf 140747420778516) (lf 1335435)) (node (lf 59926672416805) (lf 105563585773596) (lf 59926672416805) (lf 59926672416805)) (node (lf 130305886871749) (lf 1116998268757852224) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 17181925424) (lf 15906480301) (lf 15906480301))) (node (node (lf 42333143932939) (lf 86866653634590) (lf 1071946878649942052) (lf 42333143932939)) (node (lf 134702322458773) (lf 9371810767442782191646) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856248672278) (lf 137997836746760) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310192311) (lf 17181925456) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12147990677) (lf 1144009973803499566) (lf 1108015258624950310) (lf 12147990677)) (node (lf 9224227824150015983770) (lf 15033761888) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 14832738461) (lf 1044920335231418382) (lf 14832738461) (lf 14832738461)) (node (lf 17249018049) (lf 140749837500424) (lf 17249018049) (lf 17249018049))) (node (node (lf 1581215) (lf 136350381572174) (lf 1098986069003206724) (lf 1581215)) (node (lf 15369576645) (lf 9371864819434403758126) (lf 15369576645) (lf 15369576645)) (node (lf 7852564517) (lf 1130511269615927332) (lf 7852564517) (lf 7852564517)) (node (lf 3277107) (lf 118756651696140) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9463472261) (lf 3309941) (lf 9076861015148939018260) (lf 9463472261)) (node (lf 26941189316623) (lf 123155772080156) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028331806735) (lf 117661166649416) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960233) (lf 138005219573878) (lf 16040960233) (lf 16040960233))) (node (node (lf 112711552835717) (lf 109962438402120) (lf 7305793448880598712356) (lf 112711552835717)) (node (lf 105015777091735) (lf 139648580960286) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 1130481581190922252) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775554793) (lf 1108013062084804712) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 118209782145171) (lf 864791194952532022) (lf 1044943972181000240) (lf 118209782145171)) (node (lf 4362592311) (lf 819749695416352812) (lf 4362592311) (lf 4362592311)) (node (lf 17114587295) (lf 1130511268542185492) (lf 17114587295) (lf 17114587295)) (node (lf 3547567) (lf 1062968268442927112) (lf 3547567) (lf 3547567))) (node (node (lf 10773132750418740527108) (lf 17046986878) (lf 140750776565830) (lf 10773132750418740527108)) (node (lf 1035945575462789314) (lf 7527136372163099492404) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274535) (lf 1107975678689460260) (lf 7047274535) (lf 7047274535)) (node (lf 3440961) (lf 828752500919402510) (lf 3440961) (lf 3440961)))) (node (node (node (lf 2617368583) (lf 3506559) (lf 118757322522646) (lf 2617368583)) (node (lf 130854635823246) (lf 7084324430306089467934) (lf 130854635823246) (lf 130854635823246)) (node (lf 1513262256791060552) (lf 139651667968076) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 13724918087124272316468) (lf 1107993270875504708) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10671480967) (lf 864785697394393132) (lf 1071946878650286116) (lf 10671480967)) (node (lf 136902151184565) (lf 1144009974139043886) (lf 136902151184565) (lf 136902151184565)) (node (lf 761939) (lf 1130512367516958732) (lf 761939) (lf 761939)) (node (lf 141303956054201) (lf 140754334679156) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 18790645768) (lf 918841539252813888) (lf 140753998102576) (lf 18790645768)) (node (lf 17114325175) (lf 117659287601196) (lf 17114325175) (lf 17114325175)) (node (lf 876645) (lf 85222217793558) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 972858892767887372) (lf 3424537) (lf 3424537))) (node (node (lf 8412526037914533249156) (lf 11275567132) (lf 140753058463824) (lf 8412526037914533249156)) (node (lf 12101424440460528091144) (lf 123157382692916) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1621353597059760200) (lf 127553751547942) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3457353) (lf 118756785651726) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 155659) (lf 3318163) (lf 140751985033230) (lf 155659)) (node (lf 11745468587) (lf 95667980976156) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 123157516910646) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 16846094384) (lf 15906726091) (lf 15906726091))) (node (node (lf 110512261111941) (lf 92369916772382) (lf 8707908120375079010326) (lf 110512261111941)) (node (lf 11363716799950764785700) (lf 819741998834958366) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 990910679371776148) (lf 1130493675550572552) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 136905775538391) (lf 16846094416) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1946329107) (lf 900827139535339566) (lf 108857020432422) (lf 1946329107)) (node (lf 1548443) (lf 1117004869049188428) (lf 1548443) (lf 1548443)) (node (lf 2056395) (lf 137998239055886) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 101164196872200) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551960965571011592206) (lf 1144024267454660680) (lf 1071986466035187820) (lf 10551960965571011592206)) (node (lf 1614019) (lf 7527136368864564609070) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1107970730551590934) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 140746883989516) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 118759605043220) (lf 7158066364012550996100)) (node (lf 90673421238059478307651620) (lf 918820091125661724) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793800333) (lf 117660629778496) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438324271) (lf 138001998348358) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9887797112474035109892) (lf 1116982328389730334) (lf 891802890870849572) (lf 9887797112474035109892)) (node (lf 9002839869819446395028) (lf 9150503881753393463326) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 1130531058946473992) (lf 119311441748119) (lf 119311441748119)) (node (lf 9372063017957968232630) (lf 138004548747372) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 2080563219) (lf 900827139937992756) (lf 14497022000) (lf 2080563219)) (node (lf 4362575901) (lf 17047027838) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 1130534357884059662) (lf 8523620447) (lf 8523620447)) (node (lf 3187075) (lf 8560172030501967134728) (lf 3187075) (lf 3187075))) (node (node (lf 1843393) (lf 1597518) (lf 1071975471724216388) (lf 1843393)) (node (lf 8412634141899923931268) (lf 1144009971320078382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 1130512369127571492) (lf 15638241477) (lf 15638241477)) (node (lf 3359031) (lf 1044953870201847820) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 7305649325995941199894) (lf 10000375941)) (node (lf 61026049810471) (lf 774711505488019486) (lf 61026049810471) (lf 61026049810471)) (node (lf 100949364644900102929465414) (lf 136352864600136) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15973843176) (lf 1130512371275055172) (lf 15973843176) (lf 15973843176))) (node (node (lf 25840603750411) (lf 13087604814) (lf 1153029267752779812) (lf 25840603750411)) (node (lf 1107989974287311026) (lf 900814494748966956) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 15101272279) (lf 1130485979237498892) (lf 15101272279) (lf 15101272279)) (node (lf 141303956299961) (lf 1099008061853302892) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 118209782145159) (lf 963870386754863158) (lf 127550328799280) (lf 118209782145159)) (node (lf 4228309039) (lf 9150449846254446313516) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 137998642053140) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227913) (lf 1153049057083326472) (lf 3227913) (lf 3227913))) (node (node (lf 99517413531813) (lf 6346391615862070296604) (lf 140751985492038) (lf 99517413531813)) (node (lf 1035945575395639430) (lf 9371810779537410097204) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 10402267174) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 972867688995258382) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4765048839) (lf 107213659275292) (lf 891813891356016662) (lf 4765048839)) (node (lf 167129056133164) (lf 94568603549726) (lf 167129056133164) (lf 167129056133164)) (node (lf 1990867) (lf 16643981390) (lf 1990867) (lf 1990867)) (node (lf 16712114405) (lf 108862053679174) (lf 16712114405) (lf 16712114405))) (node (node (lf 96217938911367) (lf 94568939372588) (lf 1044953871812460580) (lf 96217938911367)) (node (lf 1116998273120780468) (lf 12080971828) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778323) (lf 138003205947404) (lf 778323) (lf 778323)) (node (lf 9445854497302812229816) (lf 972855593964519432) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 221195) (lf 963877535526600768) (lf 1044942878038360132) (lf 221195)) (node (lf 1581121) (lf 9372062976718496792620) (lf 1581121) (lf 1581121)) (node (lf 843811) (lf 82471626866710) (lf 843811) (lf 843811)) (node (lf 3391773) (lf 1153003977374351372) (lf 3391773) (lf 3391773))) (node (node (lf 10847144912193109418018) (lf 7084324429206577840156) (lf 140753998102608) (lf 10847144912193109418018)) (node (lf 110514274869385) (lf 105565330604086) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016103) (lf 130852286480422) (lf 16712016103) (lf 16712016103)) (node (lf 3359055) (lf 118759604994062) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1204357) (lf 3473761) (lf 972859992816402452) (lf 1204357)) (node (lf 15772016811) (lf 7527091322972686172188) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 109964048269376) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 138004547862576) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 783715955963707422) (lf 1153052356557783062) (lf 2885787659)) (node (lf 99517816152213) (lf 100066161770526) (lf 99517816152213) (lf 99517816152213)) (node (lf 1098999269854576788) (lf 137997836484616) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 136905775440087) (lf 138004547862608) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3557007381) (lf 107214061289518) (lf 129749620490278) (lf 3557007381)) (node (lf 1564827) (lf 136350717116494) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 882790748645785614) (lf 6510321741) (lf 6510321741)) (node (lf 9408965512754617893054) (lf 140746615472136) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671546511) (lf 1008918477656555596) (lf 972886384317087812) (lf 10671546511)) (node (lf 1613893) (lf 105564793733166) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 140754333909014) (lf 7315726437) (lf 7315726437)) (node (lf 3260715) (lf 1071957875780075532) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483101701) (lf 3162479) (lf 118757188567060) (lf 2483101701)) (node (lf 130303739076749) (lf 9371864809538799108124) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 136352327729216) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114718443) (lf 138004280049768) (lf 17114718443) (lf 17114718443))) (node (node (lf 112710479093899) (lf 1144003926154002462) (lf 140748494602276) (lf 112710479093899)) (node (lf 65424633258023) (lf 1116979577060179998) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 1130534357481406472) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 135254427000950) (lf 2039929) (lf 2039929))) (node (node (lf 3691241495) (lf 1008905283517022260) (lf 17181376560) (lf 3691241495)) (node (lf 12953559221) (lf 783720898397323308) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 1130493676355878932) (lf 6376054815) (lf 6376054815)) (node (lf 3260675) (lf 972886380290555912) (lf 3260675) (lf 3260675))) (node (node (lf 352291) (lf 14362894422) (lf 1153049061109858372) (lf 352291)) (node (lf 47834057990151) (lf 123156980039726) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676901) (lf 138003206144036) (lf 15906676901) (lf 15906676901)) (node (lf 3359035) (lf 9076861010750892507148) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 1153011674626949142) (lf 13221666949)) (node (lf 91277957943850287122169870) (lf 900812295054622750) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523156041) (lf 1117004865827618892) (lf 44535523156041) (lf 44535523156041)) (node (lf 7986913395) (lf 138003206406212) (lf 7986913395) (lf 7986913395))) (node (node (lf 43433863667727) (lf 1376419) (lf 8707755005684329529380) (lf 43433863667727)) (node (lf 1107989974220161174) (lf 11544100908) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136904298930391) (lf 137998104838156) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956283625) (lf 140754334613612) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 963870385950048390) (lf 12214255651) (lf 127557845188656) (lf 963870385950048390)) (node (lf 8523341871) (lf 109962706092076) (lf 8523341871) (lf 8523341871)) (node (lf 193520556802128) (lf 1062934734143586324) (lf 193520556802128) (lf 193520556802128)) (node (lf 3195149) (lf 1153051256106614792) (lf 3195149) (lf 3195149))) (node (node (lf 125905424130181) (lf 711654508266242076) (lf 1153051260267364422) (lf 125905424130181)) (node (lf 40136939708425) (lf 918833285265195060) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 107762541953062) (lf 15638257863) (lf 15638257863)) (node (lf 3293509) (lf 9002749776382260445198) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134610055) (lf 810737553593761820) (lf 140749837615126) (lf 10134610055)) (node (lf 1466419) (lf 7895990176750040891422) (lf 1466419) (lf 1466419)) (node (lf 14564352197) (lf 139652339056726) (lf 14564352197) (lf 14564352197)) (node (lf 1117027414004498612) (lf 1044943975603830854) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1171593) (lf 1008900885470511148) (lf 9003056033251550101540) (lf 1171593)) (node (lf 516157) (lf 12215189558) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 1130533258238197772) (lf 1827037) (lf 1827037)) (node (lf 2056315) (lf 675614713446580232) (lf 2056315) (lf 2056315))) (node (node (lf 1269899) (lf 12885450816) (lf 108863999836230) (lf 1269899)) (node (lf 1441187619047702576) (lf 810743595673223214) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925349) (lf 138001058545686) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 7231862344203410636812) (lf 3359007) (lf 3359007))) (node (node (lf 101716168319113) (lf 7895981168451274506268) (lf 140753059381352) (lf 101716168319113)) (node (lf 128107668906181) (lf 109963377180726) (lf 128107668906181) (lf 128107668906181)) (node (lf 16712016101) (lf 135250333057062) (lf 16712016101) (lf 16712016101)) (node (lf 3244369) (lf 1153029266276384782) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 7305649324896429572116) (lf 1204359)) (node (lf 26941055131685) (lf 7527136358968959959068) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928551661581) (lf 9150503900445091135552) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726061) (lf 138005084799024) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476787339) (lf 864780749256523806) (lf 891802890870767652) (lf 11476787339)) (node (lf 101716973625493) (lf 7896071241543333707806) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003799) (lf 1130511267736879112) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310421687) (lf 138005084799056) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10537312403) (lf 1116988376039227438) (lf 129756868476966) (lf 10537312403)) (node (lf 2056371) (lf 1117010366607327318) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 85221681266702) (lf 15101305037) (lf 15101305037)) (node (lf 17249067233) (lf 891813890416492552) (lf 17249067233) (lf 17249067233))) (node (node (lf 105014031999119) (lf 13691805772) (lf 118760409792580) (lf 105014031999119)) (node (lf 11953940559313576148996) (lf 8265042160611307880494) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852630117) (lf 137999715532836) (lf 7852630117) (lf 7852630117)) (node (lf 3178801) (lf 891789697402585100) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 1062968269248233492) (lf 4630618117)) (node (lf 1062952877763674252) (lf 9150548916650155622428) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523139599) (lf 112163608428616) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718383) (lf 138004682702958) (lf 17114718383) (lf 17114718383))) (node (node (lf 11611119757) (lf 95668787241006) (lf 118759605174308) (lf 11611119757)) (node (lf 11437512780695877238806) (lf 117658348077086) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976533143) (lf 1130538755527983112) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693419988264583272) (lf 1071984265065775208) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 47832446984211) (lf 12080144436) (lf 1044942872669356080) (lf 47832446984211)) (node (lf 12685058205) (lf 7527082324569524437036) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 101165472841748) (lf 15101321431) (lf 15101321431)) (node (lf 3350935) (lf 1044909887320621064) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 16644333688) (lf 118760544010310) (lf 1466531)) (node (lf 98531217821735768159698950) (lf 7527091336166825705524) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 1130533259848810532) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 675618014800035854) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1543577607) (lf 3359103) (lf 1107967979624382486) (lf 1543577607)) (node (lf 104465350082702) (lf 1116985077168799774) (lf 104465350082702) (lf 104465350082702)) (node (lf 12396644407632502292552) (lf 9371909871923351961676) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16577880243) (lf 1130533261996294212) (lf 16577880243) (lf 16577880243))) (node (node (lf 9961593105864873598986) (lf 878297596391964716) (lf 1153030367264423972) (lf 9961593105864873598986)) (node (lf 106115288719529) (lf 918829992770109486) (lf 106115288719529) (lf 106115288719529)) (node (lf 16711885001) (lf 138001058463756) (lf 16711885001) (lf 16711885001)) (node (lf 136905641238713) (lf 140754334629998) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 153933104447496) (lf 1144014371850010678) (lf 17181638704) (lf 153933104447496)) (node (lf 12953575583) (lf 9371864818334892130348) (lf 12953575583) (lf 12953575583)) (node (lf 17248821469) (lf 1130538756333289492) (lf 17248821469) (lf 17248821469)) (node (lf 3244303) (lf 639588118269378572) (lf 3244303) (lf 3244303))) (node (node (lf 125906229436549) (lf 9371657643955939688476) (lf 130856380121168) (lf 125906229436549)) (node (lf 57729796874309) (lf 12080234548) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365787996358) (lf 10402529318) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3227975) (lf 118756785569806) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 918841536836894748) (lf 891795194960723990) (lf 1122313)) (node (lf 12282405043) (lf 7084360459103108497438) (lf 12282405043) (lf 12282405043)) (node (lf 14832836757) (lf 129752774959212) (lf 14832836757) (lf 14832836757)) (node (lf 69827109511223) (lf 1071965573368102982) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1543675923) (lf 13087637548) (lf 14495907878) (lf 1543675923)) (node (lf 516147) (lf 918844286421270600) (lf 516147) (lf 516147)) (node (lf 1810587) (lf 1130537656284774412) (lf 1810587) (lf 1810587)) (node (lf 2056427) (lf 7305586267904576503816) (lf 2056427) (lf 2056427))) (node (node (lf 10478020865789331144716) (lf 918844288233209928) (lf 140750777417798) (lf 10478020865789331144716)) (node (lf 12953559225) (lf 9371756733043346669614) (lf 12953559225) (lf 12953559225)) (node (lf 1925351) (lf 1130512368188047382) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 8560027917512914272268) (lf 3490079) (lf 3490079))) (node (node (lf 101166412497032) (lf 9371720694350722990108) (lf 140753998905462) (lf 101166412497032)) (node (lf 1044953874296258756) (lf 9371864823832450269238) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16712016073) (lf 16845832240) (lf 16712016073) (lf 16712016073)) (node (lf 3408215) (lf 118756785913870) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 1044953870336065550) (lf 155653)) (node (lf 1400875) (lf 783712102304301084) (lf 1153056760509939822) (lf 1400875)) (node (lf 1044953874296242312) (lf 9150548930943806783542) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449976939) (lf 10402529328) (lf 7449976939) (lf 7449976939))) (node (node (lf 13490004103) (lf 13087506460) (lf 1062931982679932950) (lf 13490004103)) (node (lf 16308920467) (lf 9371756724247253647390) (lf 16308920467) (lf 16308920467)) (node (lf 14832672917) (lf 698140414741495816) (lf 14832672917) (lf 14832672917)) (node (lf 69826975031351) (lf 140750777180230) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14161207443) (lf 864786796906020910) (lf 107757508788262) (lf 14161207443)) (node (lf 1564861) (lf 13423149128) (lf 1564861) (lf 1564861)) (node (lf 1728715) (lf 738675560569667598) (lf 1728715) (lf 1728715)) (node (lf 115457101795695841518534718) (lf 738665111048454152) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8117414155484147122316) (lf 1117002671837872200) (lf 127557845844072) (lf 8117414155484147122316)) (node (lf 581699) (lf 8264961095818015064110) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1062934734277804054) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 891789696731316236) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597579) (lf 3211625) (lf 140747420860436) (lf 1597579)) (node (lf 33538393350157) (lf 9371810766343270563868) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713566560397) (lf 12885540928) (lf 112713566560397) (lf 112713566560397)) (node (lf 1067481769849749676) (lf 107764488822852) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 24740957888517) (lf 107212987547678) (lf 1107975676205776932) (lf 24740957888517)) (node (lf 6936804533563976614036) (lf 109961766567966) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419007622332438) (lf 118757658787848) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 135805189939383) (lf 127557845606504) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12147925125) (lf 819754099167117364) (lf 140753461166118) (lf 12147925125)) (node (lf 1548349) (lf 1144037461929738336) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1130531059349127182) (lf 1826911) (lf 1826911)) (node (lf 17248821441) (lf 7305793433487435923464) (lf 17248821441) (lf 17248821441))) (node (node (lf 1843359) (lf 639011) (lf 140750642348100) (lf 1843359)) (node (lf 13490495621) (lf 963865983540903982) (lf 13490495621) (lf 13490495621)) (node (lf 6778560549) (lf 891802890870751259) (lf 6778560549) (lf 6778560549)) (node (lf 3309875) (lf 1044912086343876620) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 738672804811276310) (lf 10000343173)) (node (lf 61026184060967) (lf 136349911810076) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028197556239) (lf 9371909869724328706120) (lf 61028197556239) (lf 61028197556239)) (node (lf 17248936173) (lf 17181376667) (lf 17248936173) (lf 17248936173))) (node (node (lf 112711552966797) (lf 109964250382408) (lf 882795692287361060) (lf 112711552966797)) (node (lf 135802505339063) (lf 783720904437121068) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076770979996205891734) (lf 698139315498287116) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775554745) (lf 1130538761970434152) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 100615985488007) (lf 878307492667850806) (lf 1062958370958917680) (lf 100615985488007)) (node (lf 4362592303) (lf 100067101294636) (lf 4362592303) (lf 4362592303)) (node (lf 1144037465621446814) (lf 891797948303196180) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3383707) (lf 1071975467697684488) (lf 3383707) (lf 3383707))) (node (node (lf 10773348923200854310916) (lf 17046683715) (lf 1044953874094161990) (lf 10773348923200854310916)) (node (lf 963880284776317062) (lf 7896071253637961613364) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927751) (lf 140748495478820) (lf 7449927751) (lf 7449927751)) (node (lf 3473729) (lf 7231862345302922264590) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4764852231) (lf 3539327) (lf 1107967979624464406) (lf 4764852231)) (node (lf 1071961176664260750) (lf 7527046288075924013086) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839151123) (lf 14362001486) (lf 5839151123) (lf 5839151123)) (node (lf 16712114419) (lf 1130538759554515012) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745222791) (lf 900814494413422636) (lf 1098968476817162276) (lf 11745222791)) (node (lf 136901614280873) (lf 900818892795478068) (lf 136901614280873) (lf 136901614280873)) (node (lf 761931) (lf 85221547048972) (lf 761931) (lf 761931)) (node (lf 136904835801273) (lf 140754334695542) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269787) (lf 105564055650368) (lf 891820490707484740) (lf 1269787)) (node (lf 12819226783) (lf 9371909854331165917228) (lf 12819226783) (lf 12819226783)) (node (lf 876647) (lf 137998775926806) (lf 876647) (lf 876647)) (node (lf 3490073) (lf 6051207673089068548108) (lf 3490073) (lf 3490073))) (node (node (lf 8412526040113556504708) (lf 1144006674798854172) (lf 1108015258624950352) (lf 8412526040113556504708)) (node (lf 99135754491495030974873608) (lf 139650057355316) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 13282196222757368004680) (lf 138004279394342) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375437) (lf 140747018207246) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 1153049057485979662) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 9371729701549977747484) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 136351656640566) (lf 13758980235) (lf 13758980235)) (node (lf 15906726059) (lf 127553751547952) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490266249) (lf 107213659291678) (lf 1153049058022850582) (lf 13490266249)) (node (lf 11363716799950764785684) (lf 7896026205547059920926) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1098999269854691476) (lf 85221278269448) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 136905775538359) (lf 127553751547984) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 3556941843) (lf 918829992434565166) (lf 118760543928358) (lf 3556941843)) (node (lf 2056381) (lf 13691584588) (lf 2056381) (lf 2056381)) (node (lf 1663131) (lf 85221681004558) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106302) (lf 891787497707978760) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10551960982613777399830) (lf 1144024269602144328) (lf 1108015263054217324) (lf 10551960982613777399830)) (node (lf 1630403) (lf 864786791201767470) (lf 1630403) (lf 1630403)) (node (lf 1597603) (lf 1130538756467507222) (lf 1597603) (lf 1597603)) (node (lf 3227943) (lf 882806691430170636) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3195245) (lf 140749837598740) (lf 1089541)) (node (lf 130303739125925) (lf 7896125283639350624284) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 9371909865326282195008) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438291503) (lf 12349300816) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9887797121270128132100) (lf 10940039198) (lf 90165322580004) (lf 9887797121270128132100)) (node (lf 9002857884217955877012) (lf 112160789856286) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 1062934733338279944) (lf 122610110881991) (lf 122610110881991)) (node (lf 9150697582724241866934) (lf 130856380489838) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691175955) (lf 918841538447507508) (lf 129754720993328) (lf 3691175955)) (node (lf 4094074925) (lf 6641611587432091074604) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 1130538755930636302) (lf 6510338079) (lf 6510338079)) (node (lf 3195139) (lf 8707745983091911983112) (lf 3195139) (lf 3195139))) (node (node (lf 123158188507292) (lf 139651063988302) (lf 140751985475652) (lf 123158188507292)) (node (lf 1630279) (lf 9150548926545760272430) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 90170356006948) (lf 15638241445) (lf 15638241445)) (node (lf 3408183) (lf 1062968268711362572) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 738672807629848598) (lf 11074117765)) (node (lf 61026049810447) (lf 783718704742776862) (lf 61026049810447) (lf 61026049810447)) (node (lf 100948774286038799349235726) (lf 9372062992111659581512) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17181819116) (lf 107762542051396) (lf 17181819116) (lf 17181819116))) (node (node (lf 43432789794827) (lf 117660831776854) (lf 891802891542118436) (lf 43432789794827)) (node (lf 9076653869361651925142) (lf 918828893258481708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384969) (lf 738675560435449868) (lf 14564384969) (lf 14564384969)) (node (lf 136905775456473) (lf 1130537662727225452) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 819742003734659206) (lf 963870381587324982) (lf 129749620490288) (lf 819742003734659206)) (node (lf 4228309023) (lf 105564659515436) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818524) (lf 118757658886164) (lf 193520556818524) (lf 193520556818524)) (node (lf 3293449) (lf 8781713103371979554824) (lf 3293449) (lf 3293449))) (node (node (lf 125905692598437) (lf 6420178592157042720796) (lf 9003056051943247773766) (lf 125905692598437)) (node (lf 1646665) (lf 7527172400960118521908) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 16844718118) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 8560027918612425900046) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9597689991) (lf 774708756574732316) (lf 101165136740374) (lf 9597689991)) (node (lf 1369129474381430828) (lf 9371720695450234617886) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1728659) (lf 17046683726) (lf 1728659) (lf 1728659)) (node (lf 136905641205941) (lf 138001997496390) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 783713206178758790) (lf 107213927071788) (lf 1062968270321975332) (lf 783713206178758790)) (node (lf 1116994424628740264) (lf 900819992307105846) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1007711) (lf 1044920335097200652) (lf 1007711) (lf 1007711)) (node (lf 9187586568371679461560) (lf 8707502788712033533960) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1286299) (lf 1008911880586788928) (lf 1062957276547874884) (lf 1286299)) (node (lf 1441187619047702576) (lf 139649520484396) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 942147) (lf 137998776008726) (lf 942147) (lf 942147)) (node (lf 3440925) (lf 738667307253137420) (lf 3440925) (lf 3440925))) (node (node (lf 10847144907794593103878) (lf 7379472334386467536924) (lf 1062977069904658536) (lf 10847144907794593103878)) (node (lf 128107668906183) (lf 9371810780636921724982) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257865) (lf 138004682096678) (lf 15638257865) (lf 15638257865)) (node (lf 3457359) (lf 1071957875914293262) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 738671705299648532) (lf 1335429)) (node (lf 15771984011) (lf 7896026204447548293148) (lf 15771984011) (lf 15771984011)) (node (lf 59928820162629) (lf 9371846814931498893376) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 130852286480432) (lf 1941613) (lf 1941613))) (node (node (lf 80396297311661228071944203) (lf 810737553727979550) (lf 90163175014436) (lf 80396297311661228071944203)) (node (lf 103916265447589) (lf 9371765731446508404766) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 101165472743432) (lf 1761367) (lf 1761367)) (node (lf 136905775440055) (lf 130852286480464) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 3556941829) (lf 963865988708352046) (lf 130849266335782) (lf 3556941829)) (node (lf 2056383) (lf 1376334) (lf 2056383) (lf 2056383)) (node (lf 6510321693) (lf 1130511268139532302) (lf 6510321693) (lf 6510321693)) (node (lf 17249067257) (lf 101164196954120) (lf 17249067257) (lf 17249067257))) (node (node (lf 12819095703) (lf 1008918479804039244) (lf 8560181070686570725444) (lf 12819095703)) (node (lf 11953940561512800755778) (lf 9371810776238875213870) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852597349) (lf 90170355662884) (lf 7852597349) (lf 7852597349)) (node (lf 3457325) (lf 882782498147827724) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630585349) (lf 3244399) (lf 1062930883168305172) (lf 4630585349)) (node (lf 846771849111306380) (lf 963856087936253980) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472097464460) (lf 9372062987713613070400) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943791) (lf 129754721378412) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552835723) (lf 1144021518340046878) (lf 882806693040783396) (lf 112711552835723)) (node (lf 65424633159703) (lf 10603839518) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 1098963530357309448) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440393833) (lf 17181925592) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838725143) (lf 1116991674574110772) (lf 891820483057057840) (lf 5838725143)) (node (lf 12953559213) (lf 95669054717996) (lf 12953559213) (lf 12953559213)) (node (lf 8523604047) (lf 85222083575828) (lf 8523604047) (lf 8523604047)) (node (lf 3293443) (lf 8560181037701221892104) (lf 3293443) (lf 3293443))) (node (node (lf 417827) (lf 15033720928) (lf 9076861041537218084932) (lf 417827)) (node (lf 98530627489893313900199942) (lf 136351119769646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16443547845) (lf 1044925283906158628) (lf 16443547845) (lf 16443547845)) (node (lf 3391803) (lf 6051198666989325418510) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 101165136396310) (lf 13221798021)) (node (lf 91277957943849737030778894) (lf 918826693564137502) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53331750412365) (lf 13690847308) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986896979) (lf 1044942876092203076) (lf 7986896979) (lf 7986896979))) (node (node (lf 9961448981879698046982) (lf 139649252352126) (lf 8781541981979301953572) (lf 9961448981879698046982)) (node (lf 106115288719541) (lf 819750800967778350) (lf 106115288719541) (lf 106115288719541)) (node (lf 136903762043081) (lf 85221546786828) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956283609) (lf 1130537662861443182) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 963870386419851398) (lf 12215148598) (lf 129756868476976) (lf 963870386419851398)) (node (lf 8523341855) (lf 8265060173910305767468) (lf 8523341855) (lf 8523341855)) (node (lf 15101321433) (lf 1130533258775068692) (lf 15101321433) (lf 15101321433)) (node (lf 3244301) (lf 1153055654153191432) (lf 3244301) (lf 3244301))) (node (node (lf 99517413499013) (lf 7895918118056491204636) (lf 1153056757825585222) (lf 99517413499013)) (node (lf 57729796874311) (lf 112162266251316) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577847527) (lf 138001863180326) (lf 16577847527) (lf 16577847527)) (node (lf 3342661) (lf 9076536752677232869390) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355835527) (lf 819744752848519196) (lf 7305793441184017317910) (lf 13355835527)) (node (lf 3691421747) (lf 9150368773764572102686) (lf 3691421747) (lf 3691421747)) (node (lf 14564352149) (lf 136354475212896) (lf 14564352149) (lf 14564352149)) (node (lf 2023543) (lf 1130531063107223622) (lf 2023543) (lf 2023543))) (node (node (lf 1155209) (lf 1116987276527599660) (lf 9076861023945032040484) (lf 1155209)) (node (lf 499763) (lf 105564391194688) (lf 499763) (lf 499763)) (node (lf 1810643) (lf 1071941932861472780) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 675614714117668872) (lf 1040507) (lf 1040507))) (node (node (lf 1286173) (lf 13087801408) (lf 118760544862278) (lf 1286173)) (node (lf 175926223028272) (lf 7896017207143898185774) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990885) (lf 882790749182656534) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 7305649320498383061004) (lf 3408159) (lf 3408159))) (node (node (lf 128105521160357) (lf 8264916049926136627228) (lf 1071986468182671468) (lf 128105521160357)) (node (lf 119310502109321) (lf 918834384776822838) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241481) (lf 138005219033126) (lf 15638241481) (lf 15638241481)) (node (lf 3342673) (lf 891790796914212878) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 738671708118220820) (lf 1335431)) (node (lf 24741897609229) (lf 864776895597117468) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827939109294114947140) (lf 112163071557696) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307900154029) (lf 135250333057072) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624270987) (lf 878307491057238046) (lf 90165322498084) (lf 13624270987)) (node (lf 134702591025317) (lf 8265006123018195828766) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 891797947497889800) (lf 65426780905495) (lf 65426780905495)) (node (lf 135805995245751) (lf 135250333057104) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12147925139) (lf 11678277678) (lf 130856380121126) (lf 12147925139)) (node (lf 1400987) (lf 14362673238) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 137998239399950) (lf 15101304989) (lf 15101304989)) (node (lf 17249067201) (lf 101164197216264) (lf 17249067201) (lf 17249067201))) (node (node (lf 8191210140077751713934) (lf 1144026468625399884) (lf 1044942872669454404) (lf 8191210140077751713934)) (node (lf 11953940561512599404548) (lf 109962840309806) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693637) (lf 101166076878884) (lf 7315693637) (lf 7315693637)) (node (lf 3211569) (lf 972886380558991372) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 140751985082388) (lf 2483200005)) (node (lf 1062952877763625100) (lf 117658213859356) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 61028331806791) (lf 9371864833728054919240) (lf 61028331806791) (lf 61028331806791)) (node (lf 140203773485231) (lf 134152767889524) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13758603405) (lf 107214464679988) (lf 1044936279626416164) (lf 13758603405)) (node (lf 11437512784544503480342) (lf 9371909846634584522782) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804116066455) (lf 140747891343368) (lf 135804116066455) (lf 135804116066455)) (node (lf 206716307161192) (lf 1130534363923857512) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 47832447049751) (lf 13087703092) (lf 140750642249776) (lf 47832447049751)) (node (lf 12684992669) (lf 810742496161595436) (lf 12684992669) (lf 12684992669)) (node (lf 17114603743) (lf 101165002874900) (lf 17114603743) (lf 17114603743)) (node (lf 3449251) (lf 1062924286098538504) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 16643981379) (lf 1044943972181082182) (lf 1351717)) (node (lf 127008023060679) (lf 7896026217641687826484) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 1071946881670430756) (lf 7449944167) (lf 7449944167)) (node (lf 3350935) (lf 1153003977508569102) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3383707) (lf 140747554996246) (lf 2617319431)) (node (lf 130854635823274) (lf 11275583518) (lf 130854635823274) (lf 130854635823274)) (node (lf 1513254010252525640) (lf 9150593979034708475980) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 9224480056519836713138) (lf 1071964473856475204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9961593105864873598982) (lf 810742501865848876) (lf 118758262308900) (lf 9961593105864873598982)) (node (lf 136902151184567) (lf 95668786544686) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930377) (lf 882790748511567884) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641107641) (lf 1108019659154571380) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 18790662164) (lf 900825489529700416) (lf 140753058463792) (lf 18790662164)) (node (lf 17114341567) (lf 963864884029276204) (lf 17114341567) (lf 17114341567)) (node (lf 17248821465) (lf 140747891441684) (lf 17248821465) (lf 17248821465)) (node (lf 3326223) (lf 1152999579327774732) (lf 3326223) (lf 3326223))) (node (node (lf 6641602578041397330052) (lf 819747501627588636) (lf 134154915053648) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 1144013269854961716) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 16844980262) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 140747018125326) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4899020807) (lf 107212853329948) (lf 8560181045397803286550) (lf 4899020807)) (node (lf 12148170899) (lf 7527082316872943042590) (lf 12148170899) (lf 12148170899)) (node (lf 16443449541) (lf 698134917183275016) (lf 16443449541) (lf 16443449541)) (node (lf 66528440148023) (lf 1130534361642156102) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3422724115) (lf 1144008874291871788) (lf 17180262438) (lf 3422724115)) (node (lf 516123) (lf 109962437705800) (lf 516123) (lf 516123)) (node (lf 1827027) (lf 1107970729880502284) (lf 1827027) (lf 1827027)) (node (lf 2089087) (lf 675614716265152520) (lf 2089087) (lf 2089087))) (node (node (lf 10478164980977407000588) (lf 109962102161480) (lf 14497022032) (lf 10478164980977407000588)) (node (lf 17248559293) (lf 7084369475098456277038) (lf 17248559293) (lf 17248559293)) (node (lf 1990887) (lf 85222218137622) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 1153011673955860492) (lf 3522847) (lf 3522847))) (node (node (lf 127555698237604) (lf 6715398554930970476572) (lf 9076861061328427384936) (lf 127555698237604)) (node (lf 972888033719779464) (lf 963870381587415094) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16712016041) (lf 107762541953072) (lf 16712016041) (lf 16712016041)) (node (lf 3424599) (lf 1044913185855504398) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 90119) (lf 3391835) (lf 1062968268845580302) (lf 90119)) (node (lf 3154485291) (lf 7895990175650529263644) (lf 3154485291) (lf 3154485291)) (node (lf 1663051) (lf 117659958689846) (lf 1663051) (lf 1663051)) (node (lf 7449960491) (lf 16844980272) (lf 7449960491) (lf 7449960491))) (node (node (lf 11342520453) (lf 1144003926019784732) (lf 140747555340310) (lf 11342520453)) (node (lf 1482805) (lf 7379517371482252951582) (lf 1482805) (lf 1482805)) (node (lf 16443285653) (lf 1130485978969063432) (lf 16443285653) (lf 16443285653)) (node (lf 113038991888536552793096246) (lf 140754334302278) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 7748434236364146507923) (lf 878307492130979886) (lf 118760409694246) (lf 7748434236364146507923)) (node (lf 1548467) (lf 1144024267790205000) (lf 1548467) (lf 1548467)) (node (lf 2056403) (lf 1130493675953225742) (lf 2056403) (lf 2056403)) (node (lf 141304358953199) (lf 8560027915313891016712) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1302559) (lf 13422362691) (lf 135254427238518) (lf 1302559)) (node (lf 614467) (lf 100067235512366) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1071941933532561430) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 76971183046668) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1335443) (lf 3228009) (lf 891813891221798932) (lf 1335443)) (node (lf 59926672416781) (lf 7527172387765978988572) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871693) (lf 1144019866924728384) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 138001864130628) (lf 1957999) (lf 1957999))) (node (node (lf 42333143932933) (lf 963859941058854942) (lf 101166076002340) (lf 42333143932933)) (node (lf 9002857885867424759972) (lf 9371846796239801221150) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104422856248573974) (lf 138003205914632) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9372063017957968363734) (lf 138004280311912) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 810733704834072708) (lf 878301994975412276) (lf 108863999754288) (lf 810733704834072708)) (node (lf 4362575925) (lf 16644374648) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 1062934733740933134) (lf 6510338135) (lf 6510338135)) (node (lf 1157564758855778496) (lf 882780299124572168) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1581213) (lf 1335374) (lf 1044953873959944260) (lf 1581213)) (node (lf 15369609413) (lf 1116988373153202222) (lf 15369609413) (lf 15369609413)) (node (lf 15906709733) (lf 891802896575283236) (lf 15906709733) (lf 15906709733)) (node (lf 3375413) (lf 1062926485121794060) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074084997) (lf 3342711) (lf 738672805482364950) (lf 11074084997)) (node (lf 61026184060943) (lf 9372062967922403770396) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232104501263) (lf 123158724870216) (lf 52232104501263) (lf 52232104501263)) (node (lf 17248936169) (lf 17181925560) (lf 17248936169) (lf 17248936169))) (node (node (lf 7527046286980775231620) (lf 112163273637964) (lf 972885282657959972) (lf 7527046286980775231620)) (node (lf 135802102669463) (lf 810742502201393196) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 1130484879725854732) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956300009) (lf 140754334580840) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 118208171532423) (lf 900819991971561526) (lf 140750776483888) (lf 118208171532423)) (node (lf 4362592287) (lf 9371765739143089799212) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 1130512368053829652) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 140751984984072) (lf 3178761) (lf 3178761))) (node (node (lf 10773348927598900822020) (lf 17047249022) (lf 1062968272603676742) (lf 10773348927598900822020)) (node (lf 1035937878814244998) (lf 9150449850652492824628) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927719) (lf 140754334023716) (lf 7449927719) (lf 7449927719)) (node (lf 3506497) (lf 7305649321597894688782) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617434119) (lf 734173611149213724) (lf 140747555078166) (lf 2617434119)) (node (lf 35737416622125) (lf 774706002561171486) (lf 35737416622125) (lf 35737416622125)) (node (lf 12470512451469747699730) (lf 1144031961552699470) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905641320629) (lf 140750642962500) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11745353871) (lf 918828892922937388) (lf 1107975676206120996) (lf 11745353871)) (node (lf 136902151184553) (lf 918833291304992820) (lf 136902151184553) (lf 136902151184553)) (node (lf 1007709) (lf 137998105182220) (lf 1007709) (lf 1007709)) (node (lf 9445854497302812360920) (lf 972854494452875272) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 237595) (lf 107215269249088) (lf 107764488208452) (lf 237595)) (node (lf 17114325167) (lf 9150593961442522431532) (lf 17114325167) (lf 17114325167)) (node (lf 942183) (lf 82466593529878) (lf 942183) (lf 942183)) (node (lf 3522841) (lf 828744804203675660) (lf 3522841) (lf 3522841))) (node (node (lf 56628540203047) (lf 6641602571436743295004) (lf 140753326932048) (lf 56628540203047)) (node (lf 119310502125765) (lf 7527136373262611120182) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621361843598311496) (lf 129752774836262) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3391821) (lf 891813890819145742) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 9076861011850404134926) (lf 1106053)) (node (lf 15772000427) (lf 98966515908636) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 139650191573046) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 138004279394352) (lf 16040943819) (lf 16040943819))) (node (node (lf 900812293645844612) (lf 774708756708950046) (lf 9076861016248450646038) (lf 900812293645844612)) (node (lf 101716973740197) (lf 8264961087021922041886) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098997070428668052) (lf 137997836402696) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 140204444672215) (lf 138004279394384) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 29139004465171) (lf 918841538044854318) (lf 14496170022) (lf 29139004465171)) (node (lf 1564851) (lf 1144026466813460556) (lf 1564851) (lf 1564851)) (node (lf 9224371956932425629850) (lf 137998239137806) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099733975230) (lf 118756382916616) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10551960982613777399822) (lf 112161125417036) (lf 140753461772398) (lf 10551960982613777399822)) (node (lf 1663171) (lf 7896071250339426730030) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 140747891458070) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 101164465651724) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3244397) (lf 882786896194338836) (lf 872488965)) (node (lf 130303739125901) (lf 9150503880653881835548) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097464516) (lf 9150593972437638709312) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826438094895) (lf 16845832272) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11610988683) (lf 10603749406) (lf 118758262046756) (lf 11610988683)) (node (lf 9002857885867424645268) (lf 9371864810638310735902) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 1130533257969762312) (lf 122610110881943) (lf 122610110881943)) (node (lf 9372063017957162926262) (lf 138004682965102) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 5838659603) (lf 107214463942708) (lf 130854232637488) (lf 5838659603)) (node (lf 4094074909) (lf 7379481350381815316524) (lf 4094074909) (lf 4094074909)) (node (lf 6376054863) (lf 140747891392526) (lf 6376054863) (lf 6376054863)) (node (lf 3219847) (lf 1153029265873731592) (lf 3219847) (lf 3219847))) (node (node (lf 303139) (lf 14362632278) (lf 8707908145663846449220) (lf 303139)) (node (lf 47834058006599) (lf 117659421818926) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443613413) (lf 137999715794980) (lf 16443613413) (lf 16443613413)) (node (lf 3424567) (lf 140751985016844) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 972867689532129302) (lf 13221601413)) (node (lf 34637770711055) (lf 810740302507048990) (lf 34637770711055) (lf 34637770711055)) (node (lf 100949364644900102929465358) (lf 139651399532616) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17181819112) (lf 138001863278660) (lf 17181819112) (lf 17181819112))) (node (node (lf 43433863536651) (lf 136350717468792) (lf 972886382169604132) (lf 43433863536651)) (node (lf 1107986675685277846) (lf 94569274916908) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16711885015) (lf 1130493675819008012) (lf 16711885015) (lf 16711885015)) (node (lf 136905775456441) (lf 1108015261108060268) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 963857191810515078) (lf 1008906383028650038) (lf 130849266335792) (lf 963857191810515078)) (node (lf 8523341879) (lf 9371810775139363586092) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 1044920335634071572) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326217) (lf 9003074032256896827400) (lf 3326217) (lf 3326217))) (node (node (lf 99517145063557) (lf 7084261378811794538524) (lf 1153049061244076102) (lf 99517145063557)) (node (lf 44535120453701) (lf 8265042163909842763828) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 12349300774) (lf 16040927463) (lf 16040927463)) (node (lf 3195205) (lf 8707601871202370748430) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10134560903) (lf 783715955829489692) (lf 118759605059606) (lf 10134560903)) (node (lf 167130062790702) (lf 6715398556030482104350) (lf 167130062790702) (lf 167130062790702)) (node (lf 16309215443) (lf 123159664394326) (lf 16309215443) (lf 16309215443)) (node (lf 16712114357) (lf 118760544624710) (lf 16712114357) (lf 16712114357))) (node (node (lf 9597722761) (lf 963864889196724268) (lf 1071975469576732708) (lf 9597722761)) (node (lf 1116998273120780456) (lf 918834390816620598) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 680011) (lf 1130531059214909452) (lf 680011) (lf 680011)) (node (lf 9445854497302006923448) (lf 972858892499451912) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1302683) (lf 1116998271643877440) (lf 1071964475802632260) (lf 1302683)) (node (lf 1441187619047702576) (lf 6715425586424339398702) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 106994141370981130044981282) (lf 101165472858134) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 738667307924226060) (lf 3473693) (lf 3473693))) (node (node (lf 10847144912192639614982) (lf 7527046286976412385308) (lf 1071984269159415912) (lf 10847144912192639614982)) (node (lf 119310502125705) (lf 7896107283534492270646) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257833) (lf 134150821412902) (lf 15638257833) (lf 15638257833)) (node (lf 3178833) (lf 882783597659455502) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 738671705970737172) (lf 1597573)) (node (lf 8633859947400709554314) (lf 100066027552796) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 918839882334961728) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429720636300764741676) (lf 138004682096688) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9597722763) (lf 878300893987373086) (lf 101166075920420) (lf 9597722763)) (node (lf 103916265447573) (lf 7527136360068471586846) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426781003847) (lf 138001058430984) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775308983) (lf 138004682096720) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 29139004465157) (lf 963865983540813870) (lf 17180524582) (lf 29139004465157)) (node (lf 1466539) (lf 139649252048974) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 891797947900542990) (lf 6241755165) (lf 6241755165)) (node (lf 141304358969569) (lf 118756382998536) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 14966579351) (lf 13691543628) (lf 9002902928456405270596) (lf 14966579351)) (node (lf 11953832472922519257092) (lf 7527172397661583638574) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047258181) (lf 137999715450916) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 972885281047347212) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 140747421122580) (lf 1409392645)) (node (lf 1062952877763674276) (lf 10469621788) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854107422429315212) (lf 139650862661696) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 138004548485228) (lf 17114718439) (lf 17114718439))) (node (node (lf 11610988677) (lf 94569275613228) (lf 891813892295540772) (lf 11610988677)) (node (lf 11437260579116744491030) (lf 1144001175227056158) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 118211661586583) (lf 1130537656016338952) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693419988264583272) (lf 1062977065811017832) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5838921751) (lf 1116999922052169780) (lf 107757508788272) (lf 5838921751)) (node (lf 12953559197) (lf 6715425585324827770924) (lf 12953559197) (lf 12953559197)) (node (lf 6375989279) (lf 137998641709076) (lf 6375989279) (lf 6375989279)) (node (lf 3318163) (lf 1153030365385375752) (lf 3318163) (lf 3318163))) (node (node (lf 1351843) (lf 15033172035) (lf 1153051260133146692) (lf 1351843)) (node (lf 98531217785703672605851654) (lf 9372062977818008420398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547813) (lf 1130531060825522212) (lf 16443547813) (lf 16443547813)) (node (lf 3440955) (lf 1153002877996924942) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1105927) (lf 3219847) (lf 891795194289373206) (lf 1105927)) (node (lf 131403384971407) (lf 92369580572702) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412361) (lf 1144026463994495052) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 1130531062973005892) (lf 16577896691) (lf 16577896691))) (node (node (lf 9961593097067773902854) (lf 139651064332414) (lf 9002902910864219226148) (lf 9961593097067773902854)) (node (lf 101717107974313) (lf 864786797241565230) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101272265) (lf 137998104920076) (lf 15101272265) (lf 15101272265)) (node (lf 141303956283577) (lf 1108016360619688046) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 7896026205551422750854) (lf 12214362166) (lf 130856380121136) (lf 7896026205551422750854)) (node (lf 12953575607) (lf 9150503889449974857772) (lf 12953575607) (lf 12953575607)) (node (lf 17248821471) (lf 1071941933398343700) (lf 17248821471) (lf 17248821471)) (node (lf 3162383) (lf 1153056753664835592) (lf 3162383) (lf 3162383))) (node (node (lf 125906229502117) (lf 9150296715071022415900) (lf 127557845188688) (lf 125906229502117)) (node (lf 44535120453641) (lf 9371864822732938641460) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 108862053597222) (lf 16040911047) (lf 16040911047)) (node (lf 3162439) (lf 1153011674090078222) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 864780749122306076) (lf 882787995705966614) (lf 13355901063)) (node (lf 7717953587) (lf 95668115193886) (lf 7717953587) (lf 7717953587)) (node (lf 16443400389) (lf 139653010145376) (lf 16443400389) (lf 16443400389)) (node (lf 69827109511283) (lf 1062958374113345606) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 9530605704) (lf 11544059948) (lf 12348424230) (lf 9530605704)) (node (lf 499739) (lf 12886278208) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 1130534357749841932) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 828744803935240200) (lf 2089211) (lf 2089211))) (node (node (lf 33537050976269) (lf 1144019869408149568) (lf 1044943977549987910) (lf 33537050976269)) (node (lf 175926223011888) (lf 9150395804158429397038) (lf 175926223011888) (lf 175926223011888)) (node (lf 1876163) (lf 1130511268676403222) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 738667310071709708) (lf 3440927) (lf 3440927))) (node (node (lf 128104447385737) (lf 9150359765465805717532) (lf 1108015265201700972) (lf 128104447385737)) (node (lf 128106595131529) (lf 7896125297933001785398) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241449) (lf 17181925414) (lf 15638241449) (lf 15638241449)) (node (lf 3342675) (lf 972886380693209102) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1153011674492731412) (lf 1597575)) (node (lf 33538393350181) (lf 7896071240443822080028) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344237589254090412032012) (lf 9371864829330008408128) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676941) (lf 138005219033136) (lf 15906676941) (lf 15906676941))) (node (node (lf 7453250302387237781643) (lf 900809546275553310) (lf 118758261964836) (lf 7453250302387237781643)) (node (lf 134702591025301) (lf 9150449838557864919070) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856248672326) (lf 1130512367248523272) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310323415) (lf 138005219033168) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99516339626117) (lf 11677491246) (lf 17181638694) (lf 99516339626117)) (node (lf 2056363) (lf 1144031964371599446) (lf 2056363) (lf 2056363)) (node (lf 1810637) (lf 118757658837006) (lf 1810637) (lf 1810637)) (node (lf 141304358772929) (lf 118759604944904) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1302685) (lf 117660831105102) (lf 1062957271447371844) (lf 1302685)) (node (lf 13758963909) (lf 918829986730311726) (lf 13758963909) (lf 13758963909)) (node (lf 7315693605) (lf 138001058660388) (lf 7315693605) (lf 7315693605)) (node (lf 3244337) (lf 8707754992490189996044) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3195253) (lf 8707908119275567382548) (lf 4630683653)) (node (lf 1433647) (lf 9371909845535072895004) (lf 1433647) (lf 1433647)) (node (lf 44535523106831) (lf 13422411848) (lf 44535523106831) (lf 44535523106831)) (node (lf 140203773452463) (lf 138005085356148) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13758734477) (lf 107214598897718) (lf 1062950678135930916) (lf 13758734477)) (node (lf 101717107957911) (lf 123155906297886) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571270) (lf 140754333794312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 206716307144808) (lf 1099005862830047336) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 100615985488019) (lf 1144013272338382900) (lf 108857020432432) (lf 100615985488019)) (node (lf 864795044384964764) (lf 98967589650476) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114587351) (lf 138001058529300) (lf 17114587351) (lf 17114587351)) (node (lf 3482023) (lf 140746615816200) (lf 3482023) (lf 3482023))) (node (node (lf 29140078338053) (lf 16644595832) (lf 1062958370958999622) (lf 29140078338053)) (node (lf 118210990497927) (lf 100067638165556) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 1130534359360454692) (lf 7986815079) (lf 7986815079)) (node (lf 3375425) (lf 738668406764765198) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 3408255) (lf 101165136478230) (lf 4764803079)) (node (lf 130853629149326) (lf 1144006674933071902) (lf 130853629149326) (lf 130853629149326)) (node (lf 1513262256791076940) (lf 123158993305676) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2007157) (lf 1130534361507938372) (lf 2007157) (lf 2007157))) (node (node (lf 10671480971) (lf 878300894926897196) (lf 1044925280483409956) (lf 10671480971)) (node (lf 136901614297257) (lf 963865989043896366) (lf 136901614297257) (lf 136901614297257)) (node (lf 1117015867454570696) (lf 1130511268005314572) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 141303956185305) (lf 1130538762775740532) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 153933104447496) (lf 900827140743299136) (lf 1108015258624950320) (lf 153933104447496)) (node (lf 12819292335) (lf 1008900880974069804) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942040) (lf 140754333892628) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375385) (lf 7231790286609372577804) (lf 3375385) (lf 3375385))) (node (node (lf 8412526040113757855906) (lf 900812294920405020) (lf 17181638736) (lf 8412526040113757855906)) (node (lf 57729259970569) (lf 117659824472116) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004680) (lf 14496784422) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3342663) (lf 101164599607310) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4899020805) (lf 963859940924637212) (lf 1153030366324899862) (lf 4899020805)) (node (lf 16308936883) (lf 810734799580200990) (lf 16308936883) (lf 16308936883)) (node (lf 14564237461) (lf 1130480481410842632) (lf 14564237461) (lf 14564237461)) (node (lf 69826975260759) (lf 1130537660177088582) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5570207763) (lf 810743601377476654) (lf 108863999754278) (lf 5570207763)) (node (lf 1007679) (lf 963880282695057480) (lf 1007679) (lf 1007679)) (node (lf 1827019) (lf 1130538755796418572) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902529118) (lf 8559964864919107715080) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10478164998020038606868) (lf 109964249645128) (lf 127555697705040) (lf 10478164998020038606868)) (node (lf 17248559289) (lf 7527091332868290822190) (lf 17248559289) (lf 17248559289)) (node (lf 1892547) (lf 138003206029334) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 101164465307660) (lf 3178789) (lf 3178789))) (node (node (lf 127554691563656) (lf 7084333436405832597532) (lf 9076870070726705397868) (lf 127554691563656)) (node (lf 1044945627757707400) (lf 1116992771199713334) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638012073) (lf 138001863180336) (lf 15638012073) (lf 15638012073)) (node (lf 3473751) (lf 1062927584633421838) (lf 3473751) (lf 3473751)))))))
set_option maxRecDepth 524288 in
private def p36361 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10942875361870a1e2c42b87cf0735180e2aa84de8b37437c2cd8602a6bf1684872535d8d12163a2cdd35121c21674862859b21ca11f486e47378e6e1f4a9adc5d307d24d662d5860090731f74318880b10714d5e9a690b8a6ab068c1775353892a0ac40a94603a1be180c9a8c64921d1180e86f8603268643729a7c383006a0e6a9a6c6e121d14d2e3b58774a693084c19152b9a5721f3a9a3c1b10b960ad40f753438ba60e341f683c68c07438486f90cd0c06437299fc1b10b9a07ba263c4c721c5180e301909ca67b11fc1cd90c48c07017c34180810e9a202c3c7874f0f7a1f7c1c281b10b9a4cf4873930d03de413415886028d0700d401893428c07439c2e681b1070a36bc3a4874f0e9a215c3de880b103a1f7c3c783b903de07b424a8683047e05442b786030c0a438c2e786410c8e0da42a1870ea67b017c99f904d267a4d160408159006a4d0e80e934188fe431299ec5cd03621d34405933d21594cfe2e681b100be0e1425a90b9058e05440a980f902024074018808125561d243a6885710161cb43c7800d03da033c0c98fc8a67b1e3c0f682452677438c32390e8a673090c0f65337847e03b299ac7dd265207b2999c0f902a54cc62ae84dea6234c443c8532f8d6612d4991d32309bd4cb609b83b8a65748ec3ec532990161e3a993c6e321d14c9627f842ea647157487444af8b061902255c4af0956143a990d29d10454c7e22490e2a63b09140f6531b870616841cd531983260542263c70721d1131626284fd098d4c5e23484c2a62b195c2da858ea6270ad497a53118f7a20ac2f0530f879a0f9c2f2859721894c362e4849d07714c2e405874ca61301bc04742d18bb201c41e442cf859e0c3c16853078b521b6430053058b521b6c300530380c2024400652f583624bd2980c1b1048607b497fc0d525fb1e343adc8450eb54bee25983c8a5f3004c007814ca5ef003c0a752f58b86019c0f752f38cae1b1435643c3871a0f0a978c075078d0abe0e7812505570abc18382aaa5df05a437a852b06aa1c04906818ca5db12c41e1415597920c9c1948b3e82a3055400d8150a5d71a4424152e9836e01340ee52e78202049a3cac83d0f294b962e085e4a5c7081c12952e18b72079223cc4790a1d4b7e32b8672a5bb16d433942c58c82192a160c2c505820c8a96dc35f05914b66080814ea5af314409a8aa8a5ab1ef441541c5835e00e411481c4a5a7048c15452d18c121892967c101012e00aa357c6f70e4d1aae355857d0d5d213e15c88610f5f213c3d752cd8baa1c1c35452cb88d61972964c825258f215c41f52c58372083401552ab80be4aaa961c01d0b1d4b062e683b7870a0eda95fc38500d60ee2420c83710814af613d8322a5771f243a352a987ae4aa23c0c0810f024ae642b8748a56f209c3cfc8450f3d4ad62f192b383da4ac63e48822a55f21543cd52a9a5424aa404052ada53a1fba955c385076e02043eb92a990aa1d1a953c3e107aa327a952c20b04b54a8e2c786f90cb2143a950c38503621e243eb81ef0cfa0ee21b7c34506dd4a7e1a28370909b0cac1b8473d8e7a21321ccc38307313d7e01c80411ebd4a7642a87d6a53713ec2868430a53306bc0e252978706165c1ed8398a52b1d543c152938a860da43885285a50a1532948c51f073e10c2947c6f70a7e1a8c387528d82d20d34099818ca51705a41a880d3031d4a262fd8650a50f1bd433c86fea50b0dcc941c815102e1f1a940c35d0e21002e25187fd0eed00160058005082e02aa93fc1b7008e16dc14e81f303c549f6006872f8e5e1cb21e5c077079549ee37b86890e1e13f432e52798a9e1c0c93bc85b10191d8e427876287970e3425e85d9079549d61b38712a4e716f42f352558b320712241c3630e1911de23b84830a1d0026004800124a949c61418322a4df147c21a526d8cde1bb2935c27b059549a642a8822a4cf04040a947138dee1c4a932c38b036e0154015526388d2143a421c3e90f0d20ce42a88328e6f1cdc42152619a5634a4287525fa4b2209292ec5b900aa0eaa92dc80b0fa5496642b8780a4af0a1c17547878ba6492239dc73b0f0d027e0b9809ea4ab165c2f292330735494e1c683c4a4930e341e34b5f8a5a14dc5af4773a4921dca928c62704c1493e226924d8e7e1de2925c1010299492642e880ca48f048408d802aa48b082c13052438a3e122a920c38d079548fe28d84308eab21143aa523d8e36317a3f5c85d0fd520be422882ea477215c3e747f990ba1fe23f6c76b101d1cfe39f87ec9003205c40047fd8e7a1ff291cc801102e1ec291bc7d310161e1291ac33524511c3637b870ca4671f3c42b8824a463082c12e522f8baa1aa2916c2d3062e0992915c1b903760c8a914c20b0475489e206850ea44b1f043b5c8590ed5488e0e5833904691ea642c87a8a4430e3c1c8850ea43f01dc1e3521d84f6486290dc32b14514866105833906451d163a287f90945485e13a82b890371dfc3e4c8550f111d0e3a187c88e571cac40d856e8f3320f43cc479790ba1e5a90ac1010055484e234848ca4231efc907c85d0ee54836431877b902e1dea42dc85d10b51dc618382ca8e830dcc1bbc85b10ba1efa1bac7410ee10bce1bb82f306e9482e0b38515065605fa904c1690a5a0d1c0c64553881610ba2a8c55309c21542903c34306e9) (ReplayFast.packedGroup 6 0x3c1486e9357106a1d3480e90b9272200c40ac904d26464c3c87380810eba1d3a987c0770bb24dbc163837b05da054c979810305591d763de882b0eb91d3641a90dd26ae3c141e390b90e9a12c425990e7209a16fc02d938d16064e04987538d878e1ad487290e9053e0dfc178474da1ba42e441a93571e0a0f1c3a6904d00ee04040a982b1058e427487381b10b8601740f787910f7a20ac3ae8b030902207635a90e48e9b0f1c02d909d0e9a17642eb848121ce438c87286b526264ac4939474d903a1d340405381a5f60f9c862474d878e170c3a6880b0f1e4e349c0539180ba42729c7c5c326714e3603a9240a6bf165c9aac5bd0bc520d686e8f05078e43341ec883521721b4436e90e721ca4e4c414880b0e9a4d54359935ea7034ce47e4535f80be0f1c1ec847f26be431497d92e4906b3c14866805f078e0f642e0838526ae427485c8835092a0ee43ee880b0f1e4e4499f4835a17243341e38f0507b24d5c2ee9381209a20d480e803126460ffc9c690e7271e4e4c23e90e4a727165435a92e4a71f017c1e383d925a94e369c6936e906b0f1c2ee8834a7033c141e385dd02b2407441ac83526454d569aa901ca6af0f1c2ee81fea6ab017c1e383d9267700c4040532fa65e439a97dc03525ab20a486fc80b0e9a020241ac47f07fd207601a93408ebb0f1c1f390c50b2e0f342df85e289571d3c96a85e289274b543a743c7a1be12ac2e9838d09260f343ae83c71e091d7686f84ab0ba60e3424983cd103a1d7484e82b5106a439a3d0c74d04d6202c3d052798f2215bc3de8820a43f01dc97d447588ea143a6d6c5d310770e3441d475d8eba437240ed21f20991d7684e81b100ba20d487385cb03de1e2c42b881d21be12ac3ae8077209a056480e848108fe439486286530b420e0c6d64835906a4372870c38d00ee12f41e44835a1be12ac2e9838d106a124a6d7c51f09190f1e03883c690770f341e34835879a4bb23aec4ab09260f343c390de8d0714ac93c44ab89564d5c86f44ab8d06015c866838521be12ac782806f00da413484e8fc9036217343ae85cf0ba2438c87382510892127415a93548ebb42b42558f052172437c24990cd03f20f3430085a721c21a0c0368fc9213a01bc82680572676090c2e681b1070a11246d78835107621143de87db0f1a1d741dd81f1027a03726d7c4490c0a18c26d6c56f21d2191c324938e8957433424983d3218a4374341801f001e437c2d583cd08e60eac28f847f203a015c6d78dad215a42742e68159209a01cc7e4824326721e2442a879b04d612ac212842327023dda416c85710591a0e86f93570d054d560f8932907751f4e2d086628d07433485c868321b91d5e42a87568f9f211441a4683870a124c1e690df215a1a0c0fc9345011e40740168049008643147bb87cf0b76173c2e8909d21c6439c12287d326aa41329c2c2270b3a106c9b5535581e64d547e482b108924e123e9c1b1070a01a407d82b503e21e2c42b872d26064dda3e7c493079a437c30085910b4e4384113841b0f9e1f4c40588310c2e181499d4683a15a3c149c990df09260f341e990c50b56427402f9399009e3ddc07b8011213a42b40c992f905624cfc3c488550f361a0c07653998b9a0e2c02f8daf1b5a0eac28f8473095610942118f7721c2089c9cc8fc904864ce49ced2af04d54e660c993990f1221543cd809d273703b4301c23f04d512ae25586030a1d4e662e6939783624cfc0f682b1047e05349cac02101d94e4e24983d3218a4dd623f901d26a30564826534d83624dd29a2c045011d4cf631887910f7a20ea3e7c5ab218a164401f839c8f6721743d983028d0708fc9a8938104d5124e86f84930d0601d47e480711e0a01dc826909d00ae007c86e90ad07da174c9a2874d10161e3c99c85cb25da439a2fcc5f90b1d1a0e24990df219a42e4341934d21ba42740368fc9215a090c02b806f209a17340d881f901ea3ddc99e901d26be1f3c0f8939185620bbc9c6c37f21d14cf607d803726791a0e24990cd213a1734782938d215a01cc7e4805726721e2442a874701021a0c86e538fa1c61814870533983624ce29c6cf05209a437434190cd213a015c9c5c0810b9a0e143a7874d0f7a202c3ef878f077204dc99f53898cae1a9a2cdc5c508920eda249c59b1e0a437c2499387871a174c1f883c6a70b06c407a80f31eee3f24048824300c607c49c1d2fd01b14c7e34b82ce8927437c9ab931e891f123c27a8492a63f43342cd8f0521be42e49c29383209a42740fc808f0092431401681f90b9a01ac0d8935501e60ac48568fc9048607c43c893610f7a16443ef86012582173c98f5383a7064e161fc90dca70707e4047802d008a010c80e8f7701f603cc8568fc9267a42729c0c22721c14d569aa92f8a67b173403581b1070a024412193030e721cd439687bd1016215c3ef878f0eb20ee40f8813d01a91f3e1c2878b10ae1f3c99e847f007643129bfc3b726fb03649bdc75b0fb54de618b825aa6ef03cc7e4537583da09bc957d2af0f114dce184825aa6b30fdc9ac53638716013c9b1535f88fe12049af90c4a6e312d41638150a6df0b1c177536d852e0a44191536b8c0a185a97dc5d3071a0fb497d53698afe16040155367870a0ad4986933f26534ca43ee5365871a169c02783e926c710b41d5442b8856)) (q (ReplayFast.packedGroup 6 0x4bf67e683db1f894bc62e083b725cb4ab423052e180c6090c0f692fd01b94b2e80e92c9a65243123b8c77107014b062ae86df09bd4ad695984df0dbe436a959c55d21b54aa621f92a1848602442e690e2a5274bf40f450e79f8e3dd4048909b2156090c03190e701b204043ad81530f1a0ac40f4528f882e4a5a864c3d5079e4322945c7911f9642bc84f92878b9a090c42ec85d20394a062e085e71046209c94e87b7076e117403284131eb2105c20c8fc51f9e49762d883aaa4ab00dc93e50e986be0b2a873d0ab1f8e426c80d8f750362090c0318037012203643ac875b0f1a07a40f682b10ad2054c07c927ca02b4b243314fb58f22405c7da901521cb43742e6824310b93f4621f843d1fa1438e06c92fd03d9438686783d521d521763ef939103d9216686783cf218d215e9c181f090ab0ac40a848458c0a4cf241ec5d3079120de2e592a89043018c980481f86c6098a40bc5c3256920562e192b290171714987480980b24e3a403c05d267120161c593148fef01ac9b347f3870a4c323f4c1af24a91f2e298928682ff059c0bf418982d206220c7c169031d07260d781c8838706bc0e141c7835e071a0c0c167030105ee0b3817a82fb059c0be439587060e521cbc383072d0e761c1839c832305a40c8418d82d206320c5c169031507c60d881f083d306c40f443b9870a0ee20f6c1b103d907ae0d881ea8e0b1bd438247018dea1c0237fc6f50dfd0ed61c283b487770e141dd47038dea1c0a3bec7cb0ef91d9e3e587668f4b205c3d247bd902e20523b2c8170ec91ce63de87388e9f1ef43a7473590161cd23eec80b0fb9025641e80948fcf20f43f447e3907a1f8a3d1c8590f451d4642c87508f7321643f344f190ba13c23d5c85d0f551cce41b87328f6f21143f9475390ae1d4a394c8550e5115be410856e8f6b207c2b744f1900a13c23d2c80909e11e8e40384f088cf1fdc23343038f6e0c0a3c9c7b906051d463da830284f31e9413c47338f4609e2104c793041102563a88094801b1ccc00647318e620032394c72900191cd639a800c8e731ce400650dd8b9a01ac21f83b6a19b175c1e1459b80ca166a862c06b267d0b461c682d0a1730e34978509d836e4b82826c6f9259507162cf81c4a03b01ac9604f5f807a3d7a7e4c53725153dde37b9280820f05c4083465d8df2197210bc1b9042d1c2e37b870a8e1f1bdc38747118dee1c42208c38f082106160b6818483cb06dc0f241e3836e078a0efc1b703bd07860db81e08c271bec30943c9871a0f220eec1b703b906760b7819c87570e2c1d548478bb24382415c363251d207637b92928f770e2c92e479180ca01ac7df43c5862e0c44165410d878a433408680650f210f1e23484be878b1d341e283ef21b90f161c6874d078e01bc1e284b321b91e469c08fc8847b0b1c979423984720c2411e472d87d649221e3d04d213a0f1c86e46878b2e178a2b6c4f106061eec40443c78e9a4ddc3a683c700ce043426390e70b860ad497a87910f7a20ac42390b9103a1ad4872856d0f16215c39686870902407240ed3990bc20f1a343c74d036203ec07a932d1eed15b61e383830ada4314343847d103942e63a683ef00e20e3424a83c4a15b01c4924483f80e21e262eb9248898f0fbc1c684b105a104361e390cd021a1e2426383cd07a24374862847d21ca1ad499744c7a1ba42b40869399078e43342e084c721ce427495088551046178a263d39921721e2408686b3078e43342e084b5058e427435592b5098d1e2608686b3078e43342e083850e9a41343c4901d01f6437441f83d1218a11f487286b521ce43a484e81b101e603d47e48f77006e4c0c39a90ad10161e3c8715269a6560eda41fd04d21ba4e6441f909c8f1343341e3878907a24d0486e4789a09a0f1c84e8789107f43341e385c1070a4dd43de8791267e04dc1dc87dd101620a49c947d78b824d4c93492e4821b043486e47898b2a165c87284872189043685687d7021a4072397c5b126c504363c4874d078e43341e890c50e5e427423e90e521724e640d885c1070a03d40798f771f9200dc0488243260207b40c3878b26e2215c873872d0ca60034086883e8e5f42741e381b1219a17041c2874d209a03ec07980f51f923ddc121803703da4c0c397878aa65b00dc98147d7878e43343c483d126811e26856874d273242740d883c7219a1704972882310aa1e240f6824326ed07be0d885c1070a4b9441188550f121f5c99681eea43b0d7c90e483f907e198a3ddc8170f754e661e385950b2e439423e90c4a1c70f1c97a82b121c54e4e1e385c10bc54e463de8790a71b1c1c355535383620e143c487d703de4d4c1dc52cd8aba1942959c1b124e6091495950e3836207b411f824521c6175438384af25994e06079874c9e0b17547825375878e170441585e2a56b06c412292b4a6c34ac42f1535780920fd498453518a7e49d299ac03f26c14c8699085e2a6631b8c99852ed8bb24bb21cdc3830b2e0e6a242d22506d911e624284788e9b1d348565327836209440f6532387060e6a98ec1b103dd4c3e0d8859b04a24cd2782c7070d4d060e0c18126906b14642af474da1ba1d3499390b88ebb06c498e474d906a437478283c70e9a0f7c862875d09664dd23aed0dd0e9a0f34991474d906a4374782874d203a1d7425993508ebb) (q (ReplayFast.packedGroup 6 0x42de86783eb218d42d6558813317f942c62c985dea14b01bc96c50a38bae490284bc4432482175c8775045853e12227ebc51909153f5603190e49f9f0fd48614fc38d964e327dacfb526593f0618b92da9f73195c3608f049ee7110c92085d72145310691d839a950f42c485492691edd17a608e810682f300ec947400582f2043400290cb0bd23f1c7e08c411fa2173c7b980f51eb22a1c7e18fcb0dca137c9ac86430ab23f3c11c8439044e2d42620c5e9000a432c7e38179021a03d47ac8c41150f104c20b90e11f8917a60028179021a17a4543843f15f93d9607a8f64950f001486592b5219d208606c87570fde11722f4c1f90bd210fc84b8065250e429a2f4c1f9219642da168c137026a2a1a002c179000a20847dc8fbf1f9a019c2e18fd515fe0b4409b81a5263a3f2c26f87c90d6617a27eac82103fa3f2c9988fd69fa704dc1dc482182f2001408690d91fa6118407a8afd087e434484d90ab1eea170c0488aff026a20827e9d0d902f200140868fd3087e434484d90ab0b864cb43e488230d0e178c861859521ae11f48674fd388c201840fe808701ea3f4c7ea83b50fb64a743db8823208a42847b685c126564264825c45d0bc6104c9b35045a59604cc9994fd580c212749458fd5214242942e086d1076e137c3ed854726293f56965813d26653f4e868909b21563dd47bdc5c310b3024485d4461a09610fc82242d195fe04d4529417988c23efc00284611f722164086806705a2432c7e381790b9a16ac87084131ef63f4c372937109be4d647ea85470b9e12747e883bb255a117a7e9c4611f853dee00284611f72043442c82d11ee707e47e142d1a61a3f3497e82d10b8611f47ea8fd3056a1ad42ca931125e9118642c8005021a43642308f7b258203d48298061256a0f3c21f90b50dca137c0d582f105de0ac49498f732152024484c88578b9a090c42b529384f611f42d5847f26e20ab4878c30505a542d684b810d10b243642308005258203d482992b5216a043421f8385258211fc85981b100c2090c7b89019012203ec01b87318e620362870c049218316ac1d54f7b88c207e442c92c1218136a694980dc88c3436408690f121e6043442c846108fa43840028da900c203d47bd93010122090c85d81ed087e1f2486888230b2a178435992b309bd43ce2e185cd21a143c684d83d52141438687983d521ad3dee7bd83d51ee942ee12190e290b33f2c0868859000a42ec86c90e1209e16ac0fc806101ea42bc7bc809126e2433c21f909f21e21734121849d01b24dec1dd53718ba21b3c30053678b220eaa822d04500c6412c9439046a16b42dc1e790b4a6c72e9409e8b808d8717443619388a6a715841cc47318eb61cc2995c03b0b824a3c99583b8a683147c99fc48b267b1414218526980764a3c2e09268a5cb1edc3e8485990b201c441e90c707b643aa950c3ab0b6a12322f4c8230bcf17a42b085e6a45b03ec01b809124f94356221843f21a943660389252a19701c441e50c98a860672828c40d013d406e6d38dab0a1d36a682883d5209511061af922c844b0c5c16940d78e6a1e3a002c10d00de0894009802d0092010c220814f02a6061c158800501ae3d647e284170f223efc2e6931d0f16369691d839698833efc80e92a10fb5035e21f933301ad172e20b839881af019421f8f6d21324a0404880d70eb21d6c91d87db0adb0e642b083b6800b0894009806f029e061c0a98005107a010c8558fc71eea0244158909b216e018c12182c701aa43643ad85cb25c911060378005107a0894024810d10b24b0408690db079e432a21dc6d9092105e67e383cf1f890016112801300de43240a78153056231040c3804500860124016810d000a3f347e38f591f8a3efc94787cd02ef1f248624005887e10ec22090d11b4a36a47ba90c32036426c0488383251e06c403187cd0fa21ca43ab875501fe03f400280d502f205dc124824f0ad94a863db845c98834a84112810d0092310457e533380ca43743ed875b01ae037404882431edd31060378c40a5cb1e340f852a1810e0892940cf6d082e4262864c06f24a5425691986869f6b4ac43434c41a4a6118686490d107b6430a112c06f021a494c112808f03f2429c84b8fc3216e17340318243087e3ed2112c06f011e01bc929810d212a03d409481fd08c2089421f8fcb250231042ae8fd69883137c62082df0da21b8c5f881511faa1a140ca81970e1e3122940c54709be1b8c7eb4225a1a23f1c84d90ab1eea170c220806304864cb4048934d0f1a20841a3879f031a09ac90782250f7e0dc2873c6870b2e00fc41290bda4764c8a84ac06f24a60434870930d217a4c0407a92a1087e434484d8f7507b64cb42e1809121861f24410847d1046061c86b93710b2a4c0c86c4fb583da1e343ad80d9012203d47b84461a1ce3ed423092810a8e1acc26f928a9f6b425497292cb1f6a0ac49335281a6664a047e653338f224a1c94090a0a5cb1e441c28fc1212a3dbc0d8901d2596024401b87df05624ccc39c52a1a61a4c0487383d50f2242849508f7a88c311847e38fbf25ca4072230c4610fde1f2494e933d21a24074850533da65a426c3c8932f8b820eda996c063271d4ca62e181eca62b1edc230530f8bae0f2285ed0bd07aa42da986cfcd07aa3f1a981c6b50bc14c0685583d52161) (ReplayFast.packedGroup 6 0x48ec2b0932281ff4ce48af40fd819e4ddc8da40cfa6f6410c8fb90c31ea20564807929323fa430c7a8803100b2448c25680810e8e1f2499481b10b864c7412780cf23a2158c2eb908f00ee12cc92040cf806201640408747253a1d241c292ab0772111c067927d01f603fc07e82b92472128a949d0c31ea200c4891900f00b24a4c8e885cd22be4ce43c7930b21e602029dac36b05d54ece0289366a763014415081dd067a4b9a9d7c0510b6e0a8c0f153ad897649029d5c59921a942f685e8748a75347f43239202a74f1e7c13553a58b820f6401993a38b3212aa9d0c611042d4e1e2cc85bd202e435295bc02f215301640404563a152430c7a89333270e430c7a885631f6647fe0178080a15347dc9858829270e47fc95b91fd0b7a178c34390a8a73f00bc2de84ab895602029c3d2b723fa12b686193871ea112a625684a90a1d158e95b91fd21863d442b1938787c247929c0c4130731208686180811ea1158e9c090c31ea203c48078059010203c480791ff256e47f42de8747261620cc414915f0bc6158c9c38820a597430c7a8815925954e661289328a70347fc8f29381088603c48075381a56e47f48618f51006643d401a91b50062410c24392010b2a4e048e891ff0b7a178c41387b708ba104c3dd939387ce47da9c7c29b024d4e068ff92b723fa16f48618f51075a017c9c092ab005a00d401891b520864794872860d0b2a100c2409200a1cb16f421e90e4a56f430c7a892b723a243cc8ff92b723a2457c891885d23c94e0621e91e4a56f430c7a892b72667017489152b7a56e4ccc8f2807521863d449c0938f006a210c8da5381a1863d441ee9380a71f457c8ff90c31ea202043a387c90eba448a9c6c5ab25011d762e3875ca7070b4c1755333a2be47fc8618f51201e4e0c3e4933322454e1e22191e4a70746349ba90c31ea201643a3808124d24744949904326ee4e068da937b88fe47da9bbd0c31ea20f748f25375a1863d440168033006243d4821936783ea16b49a6c29b03c54cce2e38806a66301dc3c3532b88264c862d283988b9716942e552a98b8a00bc95453158816184a988c27b05994c3690093018b424bf699192f18faa1d3c04052cb8326423a95bd29320854ad604092bb03d94ace2e292a9887a4aaa949d0c31ea20564847921f23ed4a3e0ac908ea517430c7a88159231a0a6c821528187d20eaa934d0c31ea243ce1eb91e4a1d7056482150c381ea43cc04690f3231a448c8af90eb211e019c0fc91fd0b8607cc87a8fb3007208843f4877f0f924ce4807806d03da09148ff9259104a430c3c491d123ca49561ea85e2a1e747947d991f724aa43cc04783cd07de0fd41fc91d124d246d2879cfb322be012402391b521ea08e411090f2a4ab457c02b807100da474489192a9201d43ae7d991f721d64d5c8da9255079a0fbc1fc91d123ca49a68fe85c108f549567d991f721d64d5c8da915f2612011c87a823904424794879c41708662b32875d18d23ee457c0f981f921ea47f489185990442170c86a878324b21e7c41291e50bc609ac1e683d5048a47448ff84b32199439699083b690b3018c42c50d58072088494c50d187f2011c0fb9308a18747dc2cb90a98b2a46d423e9200a14316dc0f1509f84f60d7c166509b84d64adc2f350998ae2492284bc047011d425619c9228a09702fc21950478b5a078280bd259104a178a7e7c43f25e13f360fc808e9f9701ac2e6875c9f8f018c12185c326993f162dc81e29f7f0c4411d4fb58b7207827b9c071270d3dbe03887869edb010499144398b863ed2219c43309ee10e242ec5cd00d6091421e885c9ecb00fc1cb4f598c46192a306c5c107aa0edc3ed929d0f6e208c825447ba12a05e223ac47b08e908be0c381ac813308bc3068098950f0d5c1c0456d8076105c2b648558a9a1e8c407456d88ba1fc43f7923b253a15b22cdc0650b36091c9be428384f60a92109c28320990376109858e81b7037400380da8bbf20942ef4821848e18c2230c6110133026410b400588c23efc086800510aa3f1c2e683cd1f960fe41fa8fcd10423f1242ac3cd07e20fac7e68fc50b8620863438825247605e407a8f5888c300141e6810d104210fc0328461213e0fe41fa90a10b820edc3ed87b701ea4a0422e44619042019400283cd021a43743ef93910b9a118412181f1087e1f6c3ad80dd026620840328005079a043486e87df272217342308243087e1f6c3ad80d9012221547b244619042043400283cd1eda411c23083f7215203d486e87d90362019421f838526663dbc048803b025649f2230c005079a208408690dd0fbe4e443ed875b0b9a019421f83ad150e090c06e81f110aa04cc2304a87800a0f34410810d00ca10fc85783f501ea2a1a7b6d0dd0fb206c4032843f070a01bc07a93331ede061c04892d9029e405c07c925490ab215406e4821800a0f34086882121360fc403883eb1ee6428407a909925023db422e92e502f13dee91d83949043043400288211ef643547e7864721b5208608680051ef63f3c1fb90c321560f3441080f51ee92086121806310413f3e85583cd21a243cc99687c910461a1c7e74f7b80c60fbc1f880f51ef243ac85790971ef5208604884171041435e0c390c78a8e06b242ac18710aa07c284bd0cf00e2425a85bc415252d3f3e85b83ef1f9d)))) (q (q (ReplayFast.packedGroup 6 0x163a9fac6190c3e163a9f9c5b10b5e12229f8c7af0f854fbe28a91e4a7db05040a3802aa7d711a426453e988d2133424553e785464f2a9f2c21104c110862898420a7c714ac87993e1a4ee15329efc5270a5630b29eec40507fa174c92047ff8e7e1ffa879c34f21e54f6e3f6854ca7b31fb42a753d7831e4f563b9854ca7a714ac2968aa29e77467479d83d323794f461e783dd1e354f3e312864aa79b182c20853cb8b6e0792131c68f0a7e1c3a12fc2630622097a9e4c71b278b18ec9e253c7878a09729e2c3670e214f0e2388106a78313d426153b98a720d5434293b8a77f0d5429c8702a77b14fc7bb53bb8b6607829dcc13d03231c149068190a4a3032492853b78b66077a9d8c6910e1d0a2e13a828aa1e714ac8794421881210829d4c6270e054e5e34d86a1272b188430d858ea4d314c4934539386921c029bdd0cb09454dde05b80af00554dd60e581faa6cf09ec154533589fe10d235dc5dd0d754cce29c9122a61b141421a53018f5e1dda965c63b06ce0972949c85b0e054a3e072825aa5171d0c42952698cf21c0292bc53701a60642926c4690981113e204844ea47307cc84b52158c4602fc11d5203a49a113a900c3550e0248340c751fd8bb20f0a8fbc62f0e054796089817ea3a31cf443051b5875e129a8c6c6850e01457e09b82b8a2470d3c879c67b0e01432e4008862a187176485650578b6e077a35fc73d0d7d3d46208850e9e1b1dac3b04ef380a64972573c05103b92086094867505991e4e2d681de8ac701dc9294447888e158c03580691de5158e2238f0d00ce3bea223c05b00ba017c82b424f8b4a43520e1c5ad0337011c0f040fd87e2432a067d15f1042033c8618f51049e111c87980810e961e7c138822115cd033e2b180cf0f2603fc8e880fd0336463489185cd22be093c41090f3088e430c7a8836b0bfa02043a4874724b21f2486281ed0562099c92b81c29043066c41080fca1eb01cc90a50f383364dd48c650df820249923c9c19b0f260fcc8fb4fb38b9a07b23c9d15f21863d4422383cd236a00d43c990f50b4a423c573cae71f65423e3c090d48f27066c3c980fca08708fc158883b892a055a410d0f50f2707d48c64447a1864ccc7a8419ba1863d4499990df23a2111c82185630bae033c03a819a888f430c7a890df23a220842238fb3005e47f42b185d7019e01d441d8081261620a42f344478ac6033c07f8447272646d2223c44721ea01440db838d019e01d404b802b0202423c2b191fd0bae20ec8618f51006a165c3c9930b105243ca410c6b3231a111c87a805123fa437c8e885630bae033c03a883b21863d4414d912322be170c9008823104e20a43e4879f26164c7415882eb06d6208401a91e4a40347f489185c321be47448fe85630bae033c03a883b0d0e178c8da8595090e48028f2d1b5213a086413850f3a3fa158c2eb80cf00ea20ec2f285c32245437e8618f5121be00d48da803126f6410a86fd0c31ea247f41ec85c110421d1c3e4929d21be0ee2875c6b30bcd055e0c98073272a055a86fc49521d643cc84780cf22464314158815124ce437a879c137218a448a875c0cf00e6448c84781372189094e2cc80330e921d1c92c87c90fd2071c994832d040e094a86fd2cb2085403e019878127551e4e8618f5100b60202223d0c3037a07fc07e42538b8601749948253263903f607e915e84a709d41a582530f321e4a07ec24f21863d442b180cf2246017407e90f5006602043a49259088e03fc5738fb321aa4eac2d291fd07d246d2768c5c31d9f16642f14447888e4742573c0f1019d111e2b18447275112b629e870e888f03f487a912321863d4402e93a4849f033c2b183cd01fe49a48e840ff80ea1e2207ec56321863d4407e80ff079a1e2487991d081ff03f42b180ff23a2175c3c49241099a47da0cdd24121863d448fb84b3251d03fe07e80cf2246430c7a88ed11d9e03fc8fe85ad049e410c018918d088e12b48478ae7051e0a7414a9201201e078486f931b236a0e2c962832303360b0c0a650dfa1863d442e6805d019e1f343e4929d218a0ee415884952596055a807d0c31ea200c402e8055260246d2573d18d21863d441279043006203fc8fe85ad224601740f18055009a46d49868fb3236a1b6c8f28433082e2b9c1788113034e2782256d0c31ea2093c8754447a31a430c7a8824f208603fc8fe85ad0ac6173c06780fd036e3b44767801303c60a3c14e8295251e00a401081050cba163c308832304b2066c07642ed8326055a127c0ff23fa01449b3918c81ff463406791230b9a03f48618f5100ba03fc945829b211e410c965939721863d44018912300ba07be86f878e81ff033c89185cd21863d4402e80ff211e07bc82192cb23ee093c90085b70dba078c1768055056246d498e85972669093e84791230b9a430c7a8805d0b2a093c0f1805525f246d415893352639093e2e685b921ce46d20f7c0fd036e033c02881012762078c0ee857700564b1404b823a81ff430c7a8912300ba0564821805101fd03f68618f51019e448c02e800f00ea01cc8e8908f01fa47f41ec918d251603fe0f1859103de1acc178837f240503f60678073211e003c2d6928b03c5033e07e90c31ea2403c02c80cf236a00d404087470f92448c07f80fd21863d448078059019e46d401a80810e92) (ReplayFast.packedGroup 6 0x9b60e9826d0f9e142427d89e78092011424547cf84da279c6524587812202b2136c30b063a08ec0e987cf13ce2cc4113802d0a1a13ec2c384351942106407b826d28323264a098b5101fe32741ea8ca9282f191c65e54138b3e0fcc1f38ca9193a170492a925f038909b6113841902de05b40b9859d28260f341cc87d10f3e03b411f826d06d6135c0d6541396a203fc1e78c9c8b0f2cc428684fb009210dc02482270b0e505a598c02d18fa0124023804519ba4fec6668b3119da173ca128b5b07f24c1c0fc8cd896b713ec284848a96631fa43c2925b216e33924f3c7cf13ce2cc467085d703a605c427d817316b64994028924927d249025adc9e700f6074c01693fb199a167c5ad94129663279c0e98b3107ae3392598c02d00be02043a4923b24b22cc4666859f28252cc6016817102e649945985413a7f64a646664b5f80be164c1ec85c10955299672a8b551ba5279e4f3822700f6074c53284190b0e3a3402a810d27562d6e3c1879f04d608fc9fe80f694cb504c28684fb086a279c03d87cf03a600b4185831d047603dc5328e8d1cd603fc1e68ddb16ab01742e1940894cb0324113816f14ca05b44f7807b02e61944a148b51284210142ae8b5516be03b428a93d70c760d545ad5429879a0f8407f8e72a8430e945a854138a1a13ec21a89e7044e01ec0e9830b063a08ec1d6941328420f5c5a883a507fd508602f83ad00f605c40b98e8d274a0f640868b5124ca0ffaa09c05f0832161c7468055274a04324f3c2270f9e074c016830b063a08ec286816d09f60c64a0981bd035e167c86a877f284210d4a14838500be423c1e983d71c9a3a6402982ad1a920a244f38b3b0146042c394542980f600b4a1483cd01ee03fc3238e84a853167c86a878526161e0c3aa8227211e4adc00380ad0832161c68d8e6b07d203faa10c59f21aa1e0c3aa8227005a50840568007211e0f3403d80f701fe191c75083d71d09508e73783d71d1150862c3841908fa3a22a09c7cf044e074c185831d047614340b884fb02e6504ca10926500a2073c0fa8437284650a2a15c16d022627baa14c16d13de2ceca13c1131a75509627d85090921508e20d8e24a8271f3ca0994218c8e3712a09c1d306160c7411d850d02e213ec284817324ca01442d684372826077c2485413844e504c712541b80f603da3e7c31d062609743e748319062496c1cc5419a83201540248c88a83332640238da0a74f4e9c3c14b3199ba16742c383988f9f074c185831d04761f3c9fd8b312832506c64494151b29507e29693d6a837507c185831d0476074c3e78b310c0a4fec2cf81c50f0620bc30b84190f3e506c0b9816f01da346aa0fd41906160c7411d81d30f9e2cc49fd802d199a31f42cf92990efe1f24668805d0eb95076662815919915066185831d0476074c3e78b3127f65064666859f00921814016941d2531506627d850d03a6012421b830b063a08ec3e78b310c0a4feca0c859f038a50763c1882f0b0e185aa0dc24704d550660248da10836505e0438acc96634fec5988dbca827106c5664b3199ea00b428684fb038a1e0c3aa84351d2a1064286850309f614240b9816f1662299405680cb01da49823e7c1d306160c7411d850d02e205b427d817324ca014421b87cf1cba33d46ab841b044e27bc56681cf02262cea3e7c1d3008e05cc0b89265005a1f3c11394131932374ca0ac2450b8e017413592af03d9504e20d859d270a20c492d839c8f9f18140238c7d19a205cc0b782450b8e01740f6878d0f9e18c40768cc108863392a08c05f281f02042498686a7f7503c9fd8cf0a81f08841138db8a81b503412382431bd55036286850309f6142468493ff848a49829fec17302de03b20e9c30b063a08ec28684fb03a6384466a93fd086a366411488e7083238129feccd51c220c2c18e823b0a1a05c427d8173036e49949ff802b086e37f41c6841b0b3a00ec700940d12f60e6404687d519221d3c9fe540d87a20f4c70681f71921501e6e982431a254ffe0b88173280d074e9ff830b063a08ec286817109f605cc0e98223044e33340db9265005610dc66e838d0aee33840f0858719ca0f3c4bd940b811a17fc1ff540982e605bc076823f2569501e0f081b70aee00aa0e9c30b063a08ec9ff81d309f6143421b858711cd50061a3837091cf05c40b988e711d200aa2c3c5870832105466e458799ca106c72641d386160c7411d817102e60e2c0159401116e023445b85870b02162c0b8817303a550060b98171071600ac2bc850d09f650229ffc30b063a08ec286817109f605cc6789401005606dc2bc8db9044222dc9ff8e59280e502621a83aaa80f161c2c0858b02e205cc04681d2a80b49241f583e903fd4ffe185831d047606dc6dc8cf10442143427d8393086e4ffc4735403811a07faa00c30b063a08ec6f38cf102e605bc1c5838d1cb239dc01d85cd00d650046dc82210b4a4a64a01877ea803379c1c68e7700d617341c58e59007615dc0b9816f03c2500475b81f7195a0f4c040874728071f2499c933783da4cdc69354019bce0e3473b838b1cb200ec1e885972802496c99154018b9a20a492a8e90a7ff105c74853fd80be020280bd0170fd1236e0b8817311b6236401553fb844633329fcc1350315077e14e81dea7ef02a40c041d38bfe07fc0db802b03a6)) (q (ReplayFast.packedGroup 6 0x39746ab84171ec95086a0c817302e20e340db802b00a234d669a81591ac6487c6ef5419805e50646ed8dd31b2a172e12792370b955066017805d01021d243a392590f921d746de824f1cb9210e4218a65875a1f3c045817102e633b46548e8d1bc600bc02e94191d76299472a92651b6a03dca14908f0ac25022532c05d005e105c1ee80810e921d1c91d87c90732158440381ed14ca348aa0cc05d005e05c40b982450eba1e343c7879f261609ac040822107ba36d49328e54a82709749fe5411805e00d466e5295a52a02b2a07c2d905513336019802f19994f9e02893e6a74b1f244038d229b8732741e88c988f9f370c3e783cd274a32841ea893519394e963e78dc3079a0f841ec89351cd5370e3e7817102e6370c9328e999d320f7c1f08e4c9d3332841ed8c989b871f3c045816d02de370c63e8c8904424eac3c18ca50f3e09c41b581ad0aba32f26e1c3e119ca3a54086822127561e0c3cf826b048a376a532c23f27f924d607f80f68f9f022c6e187cf005e24d45328e990b82017c6fc92ab021a10fc68294091b293a66286850309f6142480d900f1c3301746eb4d039c9237e46d04a65805e1774286817109f605cc932843107fe340c7248e4d0b824aac21f8a651a25340e0178d031cd61704a084d03836e05c40b68173082e11ec4bd8afb144e170401581cf00a22f340898d44926b370c04587cf02e213ec2848173071a340c70c8db1036e499449a4e19a01e01746ef4d0383a6022c6e187cf0bba05b40b78d031d32193c70c855d035a0dfc6ce4e1983a6022c6e187cf1d320e340b88173036e499401580511c32350469c81591ae93a762c186249c330e3470c88252476503c0bc81591a7235f270cd35f0d0e16ec2df8e191dad3a66681838d005e05c40b986090c8a175c9d28749261648ec4148dc5036e16cc932858f1cce05e4343931b0b7e3a6432b8e9ca81f05c40b981b724ca00ac0288d4902f235029d2c02f0102017402d8d391ac5340e11093ab201e1e0c02c805b0f3e09ac11f8d3927fa340a3e7cce9274a504c66685990066503c3a4930b247620a4a0c85e319ba16f42df83e719ea1f3c258930ea833333401985992645503e040805b281d504e9d2838d02e205cc0db802b00a233140ac940f9a7233229d2c17102e6338495b85c100be499466e8035281d4ade6668ce11bf3017c9d24dc39b8637e464c8c7d0bba05b40b78ca10c9e05e420b87d10f6e32542318547256d4fee0358816a6d30244224859a9b87370c0e94e19896249026fccc7d0116074c0b8817324ca32249c38cb11b87191465e49358056014424547cf99fa370c807805d1be5022e3e78e0d126a022c6fc8c9107c238126fcc0491bfa0f6c7024d3982e205bc259814e81171f3c706893526d200b466a850d02da13ec6fc8049008e01146fe8d991a7238142188179082e1f5439d81c7022627840458a269bf31f3c706893526d200b47048c911bf2386404053698b2e16646fe80551b3138663a49259247600b49918dfd00aa38646cc50bd83aa08d26fcc05d1b9524d670487cf1c1a33540b881731c0a37e401581b71b32372c01c85990b8642f449a85e3104a496470cc1c708fe11f469c82891c3124d60db8d991b4a0c2c18c83cd07c20f546488e0108fe11f426383c91a720ab470c8e1d099e0a2435a8934a66f157495bc37f035942f67028cd51bfa3b2e1ed847a9bf338143e78e0d19aa143427d838b071a37f42188e0107b6105c4bd83ff02f21f443db841707b603cc22e843f1a1936960b8817326d12d6e12e80ec967715ec3124b31810236943a447cf83a61b663248e2084db0fcc372860083a7074c13686d91bfa382402a805319aa38446cc82291a720c2c18e823b0a1a13ec18c84351c0a106423e8e19055a0a2459d46d984da335470881d30b3a106c36c82291b3238240238c91005a1f3c1cc87cd0f922cc25aac5b709212cc60288d39008e32440b8816f02b235a497c814f056212cc6e590c51c011f3e1e683df07a61f3c70646d989f614341c9843704da3354708841b03a60c2c18e823b0db201446fc8b311a720a74a158b3a96630e4ca1246d984da335470881d3005a1b646cc47cf8f0e380236cc41b0b3a0e743ea873b038909b60e9830b063a08ec28684fb04da33c43e784371cb21b64656804727f62cc40448e771d22105c1e78b50966309b40e986d9195a011c6dc87cf1cb233c40168b3116aa3adc1ed8e9096ab09b40e986d9195a011c6dc87cf1cb233c401694129663093c3c2925b16611b6613681d30f9e3964678802d284236e402886d91d6e0f7c5ad8b551bcd2d6e13681d30f9e39640168cf1284236e402886d91d6e0f7c2cb8d27217a4ada36cce590db20f341e987871ced1b6672c94211b72354ca1687490e8e48ec3e4931b1d96506436c8e771bce05cc0b785cd100e4cda36cc5ad0ba62d6c36c83ed0c0250be0fa8e34a85b05640408ea91b0a017c90f8e76a843093c3c2930b28423adca098e7700be0f4c0405421849e1e1498583df0102506602e8de6a827093c3c2925b1b5a2cc62e58e908f9f00b402a804900a64fec6dc8cad1aa61f3c75481591b0a2cc475b87e90efe1f240b8816f25f2053c15884b31cee43146f34b31805a05646c2921f1cee017c04083d71d211f3e3a492592532168c765847d1d51) (q (ReplayFast.packedGroup 6 0x438e2d5850d09f6028421a93fd21c60eaa9fec3f31d514e7695b8cad005e172c70852b79666349c05092b6966702849ce8cad166610fc73b807103a52cce6f380c90a1a13ec0508435063a0c2c0b683130476384412d8243140a2e7c0548b32a747105c1e7808518714e76064938f8142506a940c50d09f610d41eb83e107ba39dc75b8e590b564a04871c00f03a51d5e1eb83e11cee3adc90f8ea88ad309442e3844321c504e60d887570f9207b40f480d50ad204e4394537f87c2170c9d153338a72063a95bc06d03a54a6e03a93fca46f4b941cc4fd18b26178a74ace051d2a1d746ed4fcf89ae157a7e1ce05087a38026a7c13d0d0a362a660cfc9197b48441b84a5395fa2b640698a52996b348c1ea8d16992b31f43e2c443087e39ea3cac7950f8931f6286850309f6142468d9261087a345a566c43f15b9263e1ea8fce922714e4999920d2519244695b8cec91cf090c56248db87ae4aa223dc08b192211ec46d8057195a31f41139417191a32444648cb091b7299423d48c9848a4e743ae447b811623246408075193a32342e68073190a31f46488057003a32a446d8245196232841ea87f708f632e464c85d511ce18244028cb50b2a495441187c9253a43141dc8c95056212547e18cbc91cf022c4648c8100ea32746548ca107aa324463e850d063a0c2c0b684fb02de08ec6568435044e10645668b510402100c99b865091b732046468c91195201d464e85cd00e6015c00e81ed0f161e343e4923b0f3e208c46d8cad01ca239c4888ca10b9a495442e81790b2a32c464c8cb50c1217544024911993a0f5465048e7990a323464e850306260c642848cb905a6132424e82b51705236e113826a9193032407b484382e205b40188ccd271e3312127c0410b4a210c12748b989864362421d23707311fc61ea83db1c911f3e9d393aa800f10f420b80068117236c04547918a1a140c27d850919c2088480d408b8f220c2c18e8913046a1fc43e7808b03a6239c421940d0c86232401c8221121a4eac3c187850eaa496c45c8179280d22e62d88049117202341d584130b0e345c0248da50e59243669182431bc523266ca82431a09210e04588e706260c7412d87910616244c11a87cf02da210c2c088d910de08840548da7121a1cb494d48438fe20c4c18e825b0f221f3c286817109f605cc487843110862324015490f82e205cc1c580490055239e189831d04b61e443f887cf011633846688cc104860e340b88173119236940158fd12491232628684fb009210c4044808715ba2b642298ada8f231fc43e7808b063a05c41898173121e236c12d879119a2330421f824315ba2444043802a8f230c4c18e88db04b61434487830b122608d43f887cf0116074c27d8d4f119210c4a09841711ce1e44110808916a11e466ca87911a0a173421f809104864dfa473c17102e600ac473941d131d2326189831d04b6353c0b88173009200ac464808d11ca50744be48c9916e2324a0ec221087e34127e8c08d1175353e0b88173079e504c024802b1a9e190ca0688d9122208847e854139b42344c6e98221087e090c5994d4f86160c641ea8db51d4a11f423f82211d7e353c156828911b942ee18e83132825243e46d831d03a6143427d838b08621fc40458313121d2d6e2e083d508f5244e3f887cf0116074c286831d02e20c4c27d8173036e499402384310056210c46d890f84b62d6c487940d0c86244c6f18d091ba60f5421f80650ad9244e2e682431a260f3c23d8d22921f243c4898417087e344a5adccd11982289e21f82431225236e07987ce90870e343e7808b19c2392420b80f3071a375c18e831304b6345c121890e8fe31f3c0b881730fe239ac1c68843036e011c01548439bb633943e7808b063a0c2c1898235021a0884079825b1a36090c562808711b51fc66ed87cf0fe23394045884303a522e60b88173116e22e401548438b9a01ac0b9816f01da346c04890bb08923a543228ea08fe30c7418980f304b51d4e6a481591af9001e1e7803b08ba15b43f880070ea602b23e7c31d062605cc0b787cf16b603da3e7c08b03a61f3c4218643144d50663218e7a9c5307d4714539b887a117270cc05f1c3136b66bc81591a892f363218dbc944f05c40b98ced19523a34739802f07ae017c6d68a27044236d49328b311ca9289e6768ca91d1a39cc6d683d70a1a05c40b684fb02e64e6c6da81b724ca10c41ff8a2716a225ec015805103aa353c0898bcca73736b402f83d7005e020484787490ac21d4c2c38d232812378a6d6c05f07ae00bc0b8817302de105c72a92651b6a0884040908f0e9615843cf92ab087e4e6c69145cb87ba172a66ece5107ba3a22644c16d02de06b2532c6491979210e5328dad03a629943218843191a31f4532808b063a05c4185831302e60974658824519ba49941f48235191208845974cdd994231f428684fb0862326420b8adb0bfe2e5a421c08b14ca074c4218cd100ba3374a0c941101021d1c3e4875d0c8633d2a0cccdd1086334402e808b14ca05c40b9926507d224d46668cf52577020495d875c99bb210c6728a6507ba3374674847f243e5072421ca651b5a210a7b2cddb07ba374a6abce9507ba3972421c08b14ca074c4218643005e0e340b88173283206dc01580512842017404087490e8e48ec3e4875d1d2a) (ReplayFast.packedGroup 6 0x376a63dcb331bb6017470285c32812202668d81ef1011310602e8816966731ec0078c4107362ccc040805d00b6358c69c8dde96671fcc63d804d009e0054620839b261620a466a8b3300ba4dfa599d30b10521d2491d838d0276374c59986090bae4c6c3438def0b7e16bc6f986570b1d33566d08d9519a3165c664c5c30bc531ee620839b071a1fcc09d817102e63324209842d19a2335404087490e8e48ec3e48c7b252e36846e981b7101200ac03a891099ab05c40b9805700ba00ac0db8d9499a31fcc6208cc919a204ec21684130e924c2c91d8829252e3b446e94cc9873631043f9816d02e6031c10c8cc90fd21e149858cd18102017402c80f11a11332609d817302da031c1198d991b2a01742e180810e8e4c2c3e4882910124ca43438cc898830e6c3f9807b027605b40b9802d006a00cc0188c41085a1cbc06383e7046636c2664c911047e4a6a620cda11a8216cc4e4823303ca0a6c100439b8fe601ec09d839b005a00d40198031188210b46818d410b6608cc0f2829b1c4931060b68173018e08cc6d08d310e5e11fc201474d818e08cc3a6439b8736310409d8e6b00be02043a4923b1992104c6a989de9993017c040874924b204ec0b68173018e086411987e902190e6e620839b0e92020402f805901e2345a1cdd23b24b233441cd8cc899a301ec09d850d02da140c27d850902e610b439780c7080611f410c82330fd2406c6e0805f0b821654040849324a9332609d8d031c9206f42e092ab01e210fc4884c41809a013c62087491c320202620cc411a0531ee209842d1c0a4a5c6fe49df885a3932488c16d02e6344c682842d0466031a421c05d001e00b4a0447f398f61fcc678884319a2375c6f592a91bb5210ea0d87f318f633c44218911282200bc0188cd519c233d466293fb0b2a121c67c49118b86022c02b80810e8e1f249948911048a38047e192aa9223022c02b85c301021d1c3e4931d05624a7418980730a0639ec6c38ead0fee0ee476b84951c721b443558a270e21210e04580571c1a33b46f18ebb005e4aea3f9c13b0c12022ca0d807318f6015c3f9891101ca210a488c08b18f6007400f807b027605b49fa858f0b6216cc31083ff19e207fc48889df159602a457d47f38baa1fcc7398ce11bae35e47358e81005e0f840f793128fe7332401787f31a4e378c6c087f71d851fce2dd83d901021d1c985929d1052179c2f186870b2a1fcc6b18d7d106e362a3f9c7f31d66398c23e8edc999333b46648cd119fa0f643fb48438116003c6c2802f108633626c2c08b00ae31eca0d8073027619147428d851a4e378c9c58d809bcf1f2494e8db99fa643126c2c57d02761914304808b00ae140c18983d90b82020498588290c82178c38785950cae3b82697c6451a5d354e2cb839899e333c41ec8d2787ae3a32678ce7307c239aa656c449255531ee045807b14012cce6f18deb26be374a500c07501ed272602689c88fa710b406347378e6e1f4a4e4c5b3046607823e2c08504a51d5e077808a8e970944224936314e109be00780430115094e07a808a8437140c094850909920c4c18e825b1c0a34347008dcb1c2a38743e28251093a2e920f4c50d09f610c4045806d00e238146868cd51bfa380421f93a2827704ec74841d3879a4c8a0b2c05f006a4bf209dc165027603d46784165995a094c0b9813b19e22724027816d063a1d5c1858237018e104c6dc8e1103a6349c02c803318f6059418980810e921d1c3a592590f921e7c3db8b331cee118c6f3825b265a4ce41218eb70ac207a4137826b07d2071c13a83290686086c50087b30a2a1da40c04b339c22074c6938059087e4a1c6f349c98eae36e472c85a5008213ec286842f03a6349c09d8cf1139232b41ee805925f9289e0b6816f266d272618e830b02da05cc0218237018d1e862d280410f031e0494c4757827633c40b88173036e01346f387570f4249940158e59071a39dc03585cd139203bc65680352811272609d8cf102e601340b887a11c2206dc015838d1cee379c18e83131a4e096c51347a18f4236145998e108f431e8473b87571bce04a40e98d2713923842599c7a11cee1d5c6f380731faa349a4e4c31d0626032421f824300f2096c0428b988f43015c3ab8de7027633c4026850d02da13ec0b9807100ea32b469389c91cb210bc01a80c70432384412187a10101272603a8d2700e232b402b87571bce0c7418989c91c22096c1218ad907ce3aa24e4cd270eae379c09d8cf1009a50bc75b8e351c22090c404878d0f1e1e7c985826b01020864018909d0536354a3abc9c9195a094e1ee87571cb23aa46c2847f04a527264e483cd027633c402680711cee0f541e78eb71cb207dc82380bf21c1272609d8cf1009a06dc0b8817324ca00ac1c68e59079e39da129c1591aa5074e09d80f119e104ee9408de704a64adc6568b331a4e02848078eb703a600bc02e80810e8e4a743e487490362143427d80a1086a05b40b7807500e639dc6c28e35070a173486283b903ea04f409d8a551392028c93e500fa56e32b4017805d01021d1c94e87c90e9248ec1298b331a4e05c40b985c302f24c7472c926500ea01cc73b8fd31b09094e95b8cad005e2ccc63d81651b72438c75b83e10b32379c02e939f0102403c12950e39b724e748718e58a5034adc65680a12501))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6602e93288d9b174436686008b8b01bc933459b826a04dc548456182e205cc404450989621aaa27dc5bf0d6a179223dc289038d10e603590e484df003c92441e9a6c207b2001c00303d209bc652439b843209aa137c26f00da1d5a137c313063a07a4129825b010601c47378e091a3e377c1218acd1d11086e7378e51079e3a220f4c21b03d201c4129421b8006086c0f483e719320fb46548c91079a32342e184390d0e320441180750f9209bc2eb929b248208fc25981ed00ce3212137c0752175086e001847b01e2000c09d81e9043632a4650921f190a32441c6831d06260c64640864319620984221824725da32e416985611919086e001847b02761cbc74c800308f604ec10d8ca901e232046508c91063a0c4c646825b0486190c65884431731086e001813b08f61cbc64c8c91191a03c421c8c8083d309bc001839b03d204ec23d872f1b8632642cb8c9d0b82328492a882510464a7410d923b0b2e00b4991421b800611ec27d805704360eda27dc4fb043710fc10d426f84de094a27dc17102e625f44bf802a84df09bc0f4839b02760c741858313063205bc036825b0b8a13ec6eb8e6b1a2e4cb4121878d0b361e7c3f8826b0b6211f439782190f2211fc0f081e503e60aa227dc39b03d2171403685030a1a04ec27d85090db2346c68483d510ba34bc93046d9873607a42e28313063a01b412d806f00ae05bc2cd838502760f441ea8e4d1bb635f439781b1265a11fc672878b245a35222e2c313063a01b412d816f1c02381468683d50b37020c52941e983d239cc0018ca91c1a0c741898e8d04a601b42cd8cb504b6243421f808315b90e6e3e2839a8b3701b46f18fd51a450e6e1e6800308f6324464e8ca1191a3f5410dc0f1190107a6001813b03d20fe453241ef8082169494c41e9800604ec18e850306260c6428486490c861c440f485d10bde09740f7808b08f601b403784c905a60e6ca06821b1ad10e6e0b78a4d15c62b7c6a78ad483df04ec3218003073507a609d8643000607a4045872f217607bc7008e051c2a372c6fe8d0d00d60f3c40541ef83de022a0f4c13b0c86000c0f4839b8e5e07bc07a8c9083df03d464e8ca11962326464683cf10b907a609d86430626140c32487110b4e000c23d806d03de07a4a068313063a01b412d806f0106180457186cd0dca05bc189831d04b62934185831905920e046448ad509a6353c56f41ef803a003c00f83190a1211f492e93f50cba1b3404193588007000c0f794230276000c0f783cd00f61d34397847f011603dc039875307ae36b20f7c07b03de280404541ef81e204ec1cd864300060f341cd9331071a1b64a068313063a096c00183cd02761cbc18c8f6519ba355c97682d303de0f746898d751cc6110c2b0c2b5170107be7168a271d41000e00181ef0b8a04ec1cd85611c5227222b0c1ef0006375c02e86d902760e6c6d3803301021d1c3e4859a83df171407881ef00ba016468441ef871a158436c817302e21fcc01581b70b8a0e6c09d93650c8607ba3f9c5c5073604ec9b285610db205b40b9805700ea190c0f789c9046607d406384131c4a00d459841ef900e1fcc7268e95006a07ba403c16d02e636f472e80330f42020410c8749018e48ec99547f382da05cc3f98219018e104c403875d0f1a1e3c3db930b08ba020422180351a25201e6ca8dd300664bc499047f3919236543d08dd28b8b01ec0458a010db2000c045805702760e6c670802f01021d1c3e48dd70b371d74a0c40038736171401780310006333466293b319b1000e09d839b0ac21714019803500061b643f9810d01e2244421f859b17991fce09d85610b8a00d436c816d02e608cc063842d13be374c7ea80f11a2517163f98b330db203c42e283ad255631f464a88071bb531ee00f92c28b8b17142e68dea9667017c04087470f92022c1cd807b0276190c07b80731d2a4acc94e87c900be37ac6c385cd1b7115862b086d982761b641cd484381e2022a3f9c39b0c8604ea2b0c7f30ac204ec1cd8643001e022c0278dd31bae0f4c0168deb217617146568d088fe7158409d839b0fe6190c016800f2176201c68b8d1b10ba34a2403c05d01021d1c3e4929d0eba3a5486e8e7a8fe7003c045804f0e9b1d341e983dd1cd51d3672483d71c991586007808b073615849a1804f19ba0174016813b01021d1c3e4875d0c863ab22b0c39b001e022c0258d34873701ec09d87f307360f343978e9907361fcc09d83cd0e5e39541ee8e8c87371fcc1cd8e0d0ac2395401a8de3100e39cc3a685cd00ba020442193a50e8d1d361cd8de300ba1fcc70685611caa00d403d813b0e9a02046da87490b66272411981e52476080414e931b1d7d201e1cd8de300ba1fcc70685611caa00d409d816d02e6201c00780750e9a348c0408db50e921d1c119923b0f92031c99c841326a5201e1c6839b0fe605c40b988071b6a20260db804d0055201e3f9839b1bc6383402e85611caa00d4040874924761694991474d8ac239542d2803502da05cc04087a10e92086491d9381018d158609d816d02e6013c216872f018e08641198db51bc600cc03d805d01021d243a392590f924a642b085a3100e07b475f8d23047e11f494d840287371fcc03d813b02da05cc599839b005a00d401989df0e990e6e599839b18f6015c03a8e051012) (ReplayFast.packedGroup 6 0x14e4995818d019204a47e0cfc10f893f4e32f8fd2a7430d5c38c86910ee126564ca876c9cc71c54731409b84ae026a9cfc34f0d0a213c53253818b664e029cec04d273316b40f1538b8cca41329c0c04703c54dfe907885b10420c5c6f953658bba19429b1c5ad047119ae33586650c7d37ce1aa8df299eb0d3467a53618ae219ca9aec76b02fd4d6602a8fc4a60304f429982b9260206329a9c5a90ce54d461ac8380a69319ac2c7534387220e2c244500fa01e1efa115c329045518fe31e863ea673051417d5337855201441535335808a07ea999c53906aa0632995c35526654ca61d48125248510de28f84370a0a1242990c04908651d963b28160a62b0dc49088e50a5fb13f40ce52ed877a100a891c3490a6a0dc41bb9122a5d7189c969c0c904bd4b0e2c1857b0d594aee2668469256f0e7c92141db828a4b6a08fc11f03b60aaa955ce110e054aa60dc825ca5374b6c039825ea14f44b485382291f054a1e15290e303c14a0634287048cdb09ec3368694a4f71bec9a4527788d21334931c51f073e1222930c145027e00aa92ac51f1fa5354e37c8d52a4a3147c931409b81364e828afc67d22bd48b6865849ea40311c428751f786520dca8f2c777132b1d8c0ae499393262654015518d8cde36e286ec66f0a424372410c53906aa483c42d8820a1cb0d8c9d850e3854a16dc15450e180ee054a67cc27b19f143760918fd2a1930a9c2d98d94a1771ddc3b1815aa13b218c38246e99c4a1ba2812cd750645406e431877b0fe5403e42d8acc9fa7133c9094fd18a8206727e1c5fb0de13ed628f842e9f6715040a4819c86eb0dd44314f6586ba1c741c04f198bfa194271ac6331c693c3628384f909153b862a192209d53173c7544edda44a0dc2005c53300153b5e78681629ce70ce40ea8e729c1b19d40948e0c9af335e43bb4ec38212056a35bc8610e7a1ada333c46f0d16199c6cc4e0986aa14e470493be9d7f0f447984e6b86aa39aa75dc27b05913ade78c902502b2419a759c5ef0b1d3aa62e887129d330a9474ac317046933b62908cec9d2317443544e818a660d54532813d1c1139ee1a9926885270a4c1914e499c9239de03781529ce7010c11a4e6b8416096c91880c90c4e39ac9994e6f82120ab2735d20d277d398e34887909cbb0d9490c4ceb8c4233aa72cd3a904bd395609982b89a1b14846864e518a724a32726c34306e1392613e8101054938e635187129c6b186498a4e2d992a0aaa714c5d50d61389633a86270e0938760e582389c33188c11c4429903a18cc2144e158a6a47da708cd0310c938365668e09a41a0632410cacd10420632702c1bb1b01380610592ca9bfb18ec40e4df3a77e49449994def8836459a6f5c4f32669378e37d820f0645376e313864a9afb177410040c5818a35f26ebc71525d5374e2fe81cb03f9372e0b8827d243136860758da09b870e7c9f441198232047c0154d278a3e349a6e0c347197a1fca6dec39f086536e619d92d29b6b48440c74db18c1208da6d6c13702b936a618b8309063a03726d3c31706120a9a6d0c0e90055366613f865c8e6f1cdc6564d95854e0aa46c5c05103c11d963b287c69b0f09fc333927a9b0b1a3c9a84d8184fa00aa678c51f073e33c42444d7d8a4606126bcc76302c134263508d089aeb102c206821681bb48ac06e8322951f0d1c1a18a8e970b0d145c24d69a44a0bca3b3c76710a5358e1778d57839607fa5c2c3431709354e13f83229a9f0e2c1c683fa9a9315d42b886ac9a830c8c915820f0b1d34e60eb82389a6b32f49464d31a4220db2697c6590b1d34a620283fb00e24902693c39f085d348e0ea82389a370a3c1914d138a860da43894d0d8246061231fc63f0b1d342634d858e9a0b083c98a4d038e860dc267ec33d018a08ea67cc361064533d609e853303191d5e19c81cb0eae0ab2678c505085d33b619c8123018a061234ac2cb0d1b1a3434a858e99d70ce40eb820b046d33a631a86390b1d15b61e7856c99cb018c6d4485780d6215a341c6f50d0510e61ea84388ad3018c2b44ce18b863f4266ec3d521c933662e09254966319bc59844fb8b2a13ea23dc5a308f5172e01985ca884311542104cd58a664fe2136c5ab04d9333629c9200998b0cbc8f24cb980ba4e62233c063267109e61c4846682d706d413c409582d60252399c1b50e6508260d98208990b0cc46424acd8a722b32532c34f14c932d60209320996301ac7d941df8b6e077a656c03f263532762eb93ac99330e3497642338b6608ca64ac0551f69070e0fb81c299230fdc8704c8d80aa4272644c355241e216c29c8acd031a19d409484c2990b145c9fb4c818a2e0dc491293f698fb14545e6c32f0a9a1fb49f74b3382420612598c27b0246503a566c3550e012996298918c94a714f41b1870e944f146c2af4a018a5615324efc66f0919244638e8f76840717f4101490d82664822405c5270a2a1532404c63b0e2a2072403cceb19d2143a005c00b03191fce299813503191fc62a692770e011f161af825a8f23150c1b4870e8f1b4a0c2a74757862e0c1c0e582368ea7188c11d474d86ce18ec3864497892e1e8a214c3690a862074387863726b9080e05d833d03960b949118203062e020c04382a502324b1217dc369219108ce026823303c90af621184290a1d0aee15e82fb0575)) (q (ReplayFast.packedGroup 6 0x547e73683d11c9d547671583d51c5d546e0f981f71c65546637d86f72a29545e2218b80aa1b07cc0fb8e3301e607cca868dfb0f9237449968d10aa2b175c320550d83e637ec41181f303ee543471955118baa1902a87c6fb0df206dc1c585b90b1d543637d850b0642140427c81b72a1a0e3466885b92546543a668cdd119a2389aa86d50d2a22544c3438e26aa2717042e18dd8aa231bec37c81b7071616e42c785d52a1f38c4721847d09f638faa86ce2b1c76374442e8e2e9a433784705932d1a4148de2cb85951cc1206e20a859d246e118a0f7c5cd08ce206c0f7550b84464a62a84c063048607a27bcc2231ef1541e2da9212aa0b1c8c17193508bcb170c2f2533d8a3e4cf424841e98b8607a284ec53906a63f24317877b2139540e50092831c995406311864ca9ff04cc8f2928ca9fb123c23494fb091213cc92654fb80de4d1225cc4b923f953e615890c4a9ef3d1c8e583d723bd4abea7b91ca84d301ac122875d255e09a2a7bd1ad079e477aa7ac0bd086505de1588176a9e7017404052bf8b9a4afa418c41b007620c49c254f1875e3092242c485241538467089392a9df141427b8488a9db14ec92654eb8a321224a74c4fd0abd539e28f8488a9cb04cc1a68db4a42714642659212a9c733149a587f2a73f09d49cf54e18a9e340e6818818a9bf0dc4a6ed4430f8d536e1b3870ca9b3174c1e154d78aa2535694193fca9a70d5493454d1864e0dc2a67c5270a99533633c84a6a9970d4c3f84dd385ca374a4c7c065131d52f619594bc9c2b0d4c70a4b3186762cc223dc03d08f54fbe19793ee993b01dc64e54c9863a000c30a830b04751f5e03587d68273018409c483780d620daa63c3a50bd200aaa62c34f16f952e619594b8850b05c414252938a564a4c2a6544f86920d141a18b88a23b3ca41ed8f40890f0a9c24382a49fb743ec7ed9009048a3f8a87dd11d289e43eaa61c515110953061988180a97f1534406880f10b61dac37f817d13c952f61988b4ca977006400780c6a9733b740c054b78a5614b42938abca96b11fc7da54b388fa0aa2a58c3470fe552be1a3884ca95b520430054ab901e153a3b9c7730a9d52a602783aaa91b0d543414215842a184aa45d48b1e5252347a0547fa8fe1242a53c50509ee1232a28d45110c552962958a0106924a4e949880ca94714ac9c954a18aa2527e94182f2a91f06dca47549d89b6100aa4dc3490d0552662898b0ca92f1454514427d802609f408e92869a1b0cec68654958c021b342e993eaa70f0f849c345e988da17a2a36c27f28d9524e1ef919a99f305bc67c4c8186623202a48c32b0301522ea4591a707a64712a47c1b9046d52361e88f32a9170f641ef9192a91316cc3125459a8b245327d3c22304423e9aa43c5a90b5a0a9a908c32914d547de90891f6a90b0dfc39347f18a561fc274ec5751d3951d614d9474a9070d446da5481836e07eaa3fc7bb055551f61a28920a8f7298c64289cea8f302e401554758f7651d22f4c27d0bd14f5628a89e2833716cc0cd4b3b8ae22cea569cae104ce2b4a0c5c52d27aa062aa3bc049075551d614e8490a8d31eeca3454738ce20a9aa38c0270b1d51be28a8513146151b6334904ca8d73254a34c48b054612226a0c3391a81519e45d8267116d37be6f79180a8cb306c5a58c851441518e3b58c8497170d445c55461a376475c1ec8f38a8bf0c3c18282aca88b5114528545d86560ca44fc47738ee606326dac52d27aa063268dc3471b690a5614a8d1aa8b70c5c18482aca8b33e1c20d9136a8af144c5565455865223daa29c513183936069158d81064551463de854ea23b091c121911ca89f09448ab544d9f1208a4857544b8a5a0d1ca24c54f0ee6063aa23ccbd031d5116526826714954f5e296834727ad510e3de8550a8831774325543f84ce44aaa1ec527093d50ee2c4857f0d5937ce42d920f04160d7c6f9418986a205a40c453498cca4d22912cc85244a47da15bc13523ca1fca0c4d20f0f561ecc0c48249056d50e62348c889cab0d3472a54378b6e19caa1ac5b303c94ede290848a9a5f4884697850ea60309d48e8c34d26012cce8e886bc818b0cf406240c18a420cf40608b32a5030d3c940537f8a824c5a82bc35f26fd10de82b93b725d232345738436a17742ec0c654338d2e053aa06c357281950c612890fca85f0c9c146542185025082a16c6750dcd50ae345869327e94a8e2ec92a2a853394433d8e558eee1ebc72a47518eea0cb6103832d0ea133f63118cfc9cab09d472a542580f60582a11c5b303f912be2be84aea8430b7c96d501b86aa406c9344e0d86be0d5429c92db1c1a0b2a6b4cd6919894fc672693f105753ace2fb8eb2a83b027420854078d1e501aa0dc51f0a1e10942485419821212429d8c35d0e324ec298ac355262939ae1af8e6aa5570d24955484f869e4a043428137109d40de79f903702b2421a142c6f9050a0c8aa0bd20f10b637caa09c32727f94a062989280a8233b74662540f836e07f2a06c2dd0701502639193b0a73f04dc9cf5407899e4c5a9fec34906e14fee3df885b24d1035e1c280d6a7f304d40ae53f78cae1aa29d8c2e7070138e61b18e38a75b174c2c753a9860e0b329d2c0c91f670d847d940d780d6035c65853a386be0b6c9d1877b10c62b349df86750c4e4f1a9d1c2db06aa) (q (ReplayFast.packedGroup 6 0x9c60ab890b020e08ce1768ca682af313448581570f1648ec1198d51189a055c3e4882319920f6465c8233921631340ab878f26161f244118cc907b234843ee92bf092a01748ff8ce1189a356411986b3189a242c37b82d704e21aac2ca86b519b23a7a119cd5b19b2165467d82331d99356e749823319cd35662f38c4c9a431be414e943705da1b5c75a4cc982ae1f24411878b247631342e1890b0df2332469083931a560a74a1b86b31d1654341f092729a5716e41c581b71a5616547584d219aa248dc6908e529aa31be414e94370dae39a4696c5971a4133260ab87c910461e3c9858c4d0b86242c0db82ed19920e2c2dc8d2b00ba164c2ca86d91cfe3b341f091ff07ce1cbc67d4d2b9a560f842f14d2b8df6142c190850109f239b474d92a326063a7a664c90b05da055c3e48823189a48dc66483e107be393a690c3df269d055e6268157079a0f841ec8d0f80ba332e703932d0eba2dae74b8e6d01fe347236cc5951d350bb637c829d0dba50da0abcc4d12161be40ab86d9053a50dc36b8e69006a0bb236ccc4d02ae32e4414930b1aa201744858c4d02ae2dac414930b10464a743ae932d0b864c7415886d9047e397c68a8ccb262635dc03995191c964afc24a9267010200c46a14ccb9cbe1bec37b95111cc932e691b8cc896d7170c02e8dff006a0bb470d92fb19710bb62cb86f9053a50dc3599323246617920abcc4d02ae0bb42e18cb916d6386a65cc5950bc52dae23e8e0a85db543c2e1805d263a0ac4411929d05da385c2eb85d51c06387c99793131ada54ac687843f1c0d0bb665c8d0f10524c2c02e8081005e03c466b415780ba31342e1890b03ea1d740ab82ed053a0a6c76a8d590b2a00c4249c5e3092653ca176c05d0eba4cb469585b90716170c98e82b10df6142c190850109f21bdc0db8b6b1db24a8c73e8cc323fe33dc1198ec919c2208c94e92bf026e362403982ec99871d1c985929d10524afc2f384950d661aaa5b5c05d0eba4cb4695950f0df219d498985db1b1201d41768cf723fe4c2c41484fb0bce3b54359943685db017411980971d924994670810110523564985933a82af3134996950f0b86017498e890b0df217548218edf23fe0bb40ab8ce109f609c4661823316d633ea661c6f91d9a2dae875943684e316e437d829d03963b3467d842d0c49055e626890b0b86017498e932d2a1e175482186d9047e3b7c176931323fe0ac437b8823104e4a743cf92bf092a19f4342815705ca072c1708b6b04ce30d20abcc4d121607d464682191996055c66182711a41332e6bf8ccb04e308cc32882710dc64ed2176c05d23fe0ac46968cff010200c46ad829b0466033c6708823253a4afc24a813705da363276fc5c30df21d1c985929d10524afc2f385e30d6619f42ca90df1dbd410ea8785d50bae4cb437c8d191d064c4c6bd9043261620a427d85e71cfe1acc86fc29d286d410e039805d23fe02046718031012e437c6a3474f8fbe1d3ca794d51806a53ca626d533121607d40838cab1bca01747078c4d1d7a1d743c788c92616086404080350062395c6a8829b1919313648581f5020e3a3ca99952d1bca1bec37c81b71faa31341c680750bae03fc2c792412a1e10142d984d10ca2360e1bf86ae989b07d40838e751b06543c9648c4d1d89360e0fa8e750b9a041c655805d036e15fc2ea8ec50fee360c6268055259e53cc8218746a6330ac498c52cf80e600bc0188cef259e3542626ce750b9a32ac747805d0dee395c1ff803529e620dc3a38c4d0f924a7498e8685257d3f566f28e0f0df60c7c18a86f704b634943208fd50bae39d2a99c90b03ea041c65595332a5e395aa9ac6fb063e0c5437b85d701fe096c3205533879a242c0fa8107195654cca98890b03ea37940838cab09f2141c9f38c8d053a0a6ca92848caa67242c0fa8d8303ea041c6558ea708fe05646a8552d921607d4a9655319cea0f5c747552f87ba3a3aa96cec70dc63a9aa95d29d257e125498c53e7aa1e175c75e821900ba232470750e182024f9c37684b321c10bb6039810105d94b2637c86f70d4e1aa424a82b1259154a633c8ee4a5934b2495f5527896a1a9a9d6c6fb0df20e349d655218df6142c190850109f23994725838d254554760178031198d410e3e4929d218a07b482183b8aa3701dc25983e724a535f635a8e3108fa38fa485c90b1c4e543c6be85ef1c65242e0838201020e325ca8d8e2b07a606dc2d685ef1bf6374437d831f0df20c542c7951d04ba38ec12285ff121554763238e46aa371bec37c81b7071a35f471985ad275935f60838d7caa2b106c1cc550d9ce2394c75785d72a1d35ce25886b0977b39a41e98cbe898f329c73883d31ca5041e0f9950d2a36131c08348b99ca60f6c74544c79c62131ca8e4107aa42546ca8683cd03e6041c71888b91c560f4471348b98a02141c2648047061a0c6c2dc83ab08fa11fc15481e5018a390c186831b05520c541648dd11ae638ac69f82b5093a2ef40898a14820f5484a8683cd0a02141c45c95212a3654340f98071071a011c37d831f0a160c5437b831b0a0e06dc07a80f304b6027c015810708fe54a4a8a9526aa530f6c71755279baa337c7278d151cbe548e0488568aa4354341e695212a4654962598562aa4707cc7185521aa3654340f9951caa3f547c1ea83db1c95) (ReplayFast.packedGroup 6 0x27242d08ecc80db4ecc2d682650012140418a86f70636141c1fc90d1160e4d1436684c900da0b3457f819d15da0b443428d8c82cb09940048d21139205946574d6d8b5a099400486fb0df206dc6b2c41515f6231c6acc5ed0b1d353e6648d4f1d1e4ecc7174d4f9992353c74985c100124ebc74d85a104ca178c412923b269e35446ac8ca29a9f09946a78ca304e309c40834d5b81ea08ea6acc0f519cd354601d95149a9f00244e48ce71c0e353c74b86451d45353e132936901e6347269bc6491d4534b642e8ec89a43099463f8cf3006a190c9598cf6999703d466d4cc989f2141c2488f0d05da34fa65cc5fb1a9d32c694e87c90df61be437b88c5160e163c2ea8dd51cbe40743178cb0990f1b8c6c14c2d89f2141ca0c4bb780a24d323a5cec70d6a3b8a263c4c70adf141c27c8488898f00249d78f0c8877091456c4265879a15bc21d87bb04ca131c1eb83d31c9d131e65183cf193509962b783cd08761eec1328c9f1c960f74736443b88761d2c00480510b5a078405f84c688771d2c2d683cd00120c3427c86f70636141c21d86010b9e131c4e4939d0ea619345db848d05521574a424bb78ade099414e847d1c561f7665383d71d151d4e00484c71392142c27c842e898f002428584f90ea63254218443b8e9615bc132800909f2141c3ee93590876131a3eec30d09f20c6c283866f091a1b941544753863e0c343a9474b8e9615bc132953119551d2e132856f0db34a9c65183d91cd915be1328009008e15bc9cc93590db2547c73a46d9801215bc9ac804727320994a8f86d88adf15bc036826500de007c1e680090df60c7c37c8315063606dc12d8bb70782547c3a58e6d1a3237646bd8e031cea090c2d686cd0b1e0b4c74185cf056a545c73e474b8ade09945db951f00de01b400f83cd00121bec37c84f90a0e06dc36c81c30b5a163c3ee94750ae2547c1e08315063e096c280819d079a0c6c28382c91c5e0f3c72b8d770d9a173c264874a976f0f340048c950f761f7618f830d24291d2e6888dd10e9638ea36cce57079e3a3a2b7c3cd1991035e0d880d68783394c73883cf1d1509961e682650ade0f020eec009063e0c340ee81e30b6608ea2b7c009176d0996132890b0ade395c314c90b1bca00249f38c948adf09941e683e10ade18a435986d90fba1ad46be8cb91d351f76280838d036e13e437d850b064216e49518e9e8db31acc37c86f71ca619fc3ee8e648cff1acc35a8e2719723982331c38d0df6142c190850109f206dc72f85b9254611f476c86b51da918a67278ddd2a1e16ec2f0805d10461f241d68cca8adf0994727800926b21b6414e847d1c610f06132890b079a00246558c9b192a1eec1e085930c4632ba1e0c1b704ca326c2dc8501071a13e437d850b06424a8c65d890b1956543c2dd800926b20a1c653847d196e1ad43298663258e20942f04265871a1bec18f850b0df20c84280831509f21bdc18d81b7070630b42cb83df0ade4a8c2c785bb0bae348402b807700ea01c41e08c8705a609946418c8f197632cc15a825103622e0c5c08b8903e218a433f92789a4330b41ef83cd07b6328c664c009212d313603188c88adf30b41ef83cd0b6e16cc2b8859707060c5418d90b92132015c03b8071190e323c6538caf196e320c2e1953519661814128856f19760e6c164883a8adf06c432982b50ade4e440f84c2d8012242ca978cab079a2ede0389096921706dc2d693ac90771be437b85d91ae51b5e01a90b68a1330b43178b8e83db11fca5941078b821a1a004c107121631340048c8f03da37541ef83b92a261a1c412923b001231340838c8f03da34b46ea43b987be37841768df1073637d413884fa87371be437b86d10fb909c6412923b1a5907b60838009191e242c62681ed1bb23774119c501071606dc2dc84f90df6142c19092a31bea0f846f082ed07ce11fc6f88d3709f600c4414930b02b202046b28057077107b60838009191e242c6268de102af37741768df10b2a0f6402f8cd910524c2c040803108fe34da004cc4d020e055c0048cc902ae041c626823310461f246498009193e01ac3ae8cb3196208fc0f685d519764c4c64385c3265a320c69082b1253a20ec95f41ed8df61bdc32040098a12055c0838c4d0466208c3e485c3176e09c42eb95192a1e08fc64d800903d909c60ab8107196632fc083890b02ae324c11988230f921d74000824504e20b945db88270f3e209491d86d7196e4c6c64d839b19192ede0ab81071926313411988230f924cb46418075079a03fc659875d00ce321c65383b98966494a138c10702ae329c626810702ae242c2e18c930466208c3e4932d19063484284929d04e232ec9898c87176e327c0359319092a33241dc4bb780e612cc8518c93063e0c5437b825d196609145db8685175934860f590c5047e091464f95191965142611988230f92041c4858157192631343598cb9196e1ad465d8ca704e309c415882c725ea321a138c6f90dee14249178c9f1f9632ca119c1071216055c62685c30df6142c190850109f206dc1388c9b071616e411986b3197232dc2ca86b50bc632ec9518cc9a54e328a65cc6f921bd08ce0ab8107121631342e185e10b2a08cc65b4271820e055c62685c30b2e09c465b85e1194e1be437b86b30d6a32ec34383d1193e1f762ec84b10d4d)))) (q (q (ReplayFast.packedGroup 6 0xd42ce841503d60e62000c1df121600fc13280011cb63ae401a8597072b37a4190c5c30925000619081df12160e3401f804d0ea6099400486f9036e27241ca93950bae000420b8cef19ee335c6698597188100060db81df0b66242c01f800104ca395c30195211bfe375433f805d10290c860ef875300120c7c18a83210c06189c6ff825d1baa091456d432183be242c1c6803f0ea6099437c81b7006a0c8475c8395272a383c2dd85d71bca3af4263c24500d90c8601f803500f6077c485804d064210143a9826500121bdc2cb92970f9a48ec3e48825161e131c9aa86c2898f165c0ef803f04ca37a42e1805d0bca4c74158867b1076033a190c75304ca002457d41df807e01ec0268753000209940048e4b03be0ffc1908e791392338c20b8afa8643000472581df009a00fc03d83ff0ea60994004841515f5077e01f80011c9600d40268265098e39e42ce841507321f4441781df04324dac2d08e7c83bf0004725804d098e39e420a803f006a09942ce83990f9a16b41c180090df61be40db8793208e005c2c783211cfe0a74715403f809a1d4c00082650df60c7c37c830d036e077c2d6890b1c96327c0e184c71cf208ec20a85a11cfa00fc07785668b43191c74344c78002242c3248e8683bf00040ef84c7193d159e2218d18898f00040268e4b1cea131c07a8ce2898f544c76541df809a00242b381df098e32bc64d89c90d8631fc2de8eca898f168426346c3871a013400486fb0df206dc4e485b30b1e16ec2eb8ecb19ed180e1c686fb0df206dc72d8e5f0b66175c2c745a180e2011c00485a083bf159c1c6804d0ea6099400486fb063e1be418a84f90a0e06dc75c8e57195627242d98cef0b1e383c20b8de50bae3af412e8245172e0fbc71981df0911159e2b38615071a002437d86f909f2141c0db864b0bae163c2db848900e213e428383ef268a12422d0c3ef011d159e2b3838d009a099437d86f9036e32ac6598c9b0b26175c20a858f0b6e32dc2b685a12162177e7bd88248b4332ac2e18c8e8adb1ad465d8ca70736325a2b3c6151bb50c862dd85cf0ba239f47418dd90c0a194c0d8872a83d301740f441df80124ebc0ef42ed848a323a168cafd0c4e18bc12e8ad883d74ae4a79406d80ba4ad2026c00104ca002437d831f0a161be41908501062a13e437b81b71cda393c1c6890b1d1e01340368e930b664e549518e070b76175c6ee825d1d3e3a5c122935f15c62b6441183bd0f922b7c34281ea80db37740008e6d12163a3c0368e9b04e2393c4858e8f0b2e09942f28825247635446738e072a1203c468e406d80124ebc03641df85da3c32026c0011cda242c7478753009a339c1ca8e9305a2077c74d42d185a238ba1cac6fb29110b461388e4f0836197c27c85071d460b44371848885a32d5c1138e06809b0004736890b1d1e393c1328009009a4ba40f082870b6e3a6c1388e2f0536352c2cb8cad0e6e48ec2b385de84e31ad474f8e2f07363a2a0efc00903be38ba0b2c065087e15b2083cbb719b500fe61c89911ab1000613280090002393c01f8d43275e059472b85c1246e041c66f85e310464a740ee80f11a290776032843f265d041e0508001007e350c02881dd0536389a01fc001075a099400481b704e2396c4e485b319be37fc083803f07fe0b4472f936901e63452083c10705a319147344107820e393a138c1090002099400486f7036e059472b85c10b26178c4118271072a32c4168439589f2141c5aa427182ca000472b85930b8209942f1882300121bdc13882d19cca3754166d29d0f92431495f8685165509c61d6816507f6185437c86510c961b242668f0482cb00041328009036e16b401f8e4f0df61be4462858f0b9e041e72f843d15f900fe72786fb0df217b4734858f0c8e397c21e88ca800f17ec2f688d10b1d00063a9826500121bec37c81b7000e00fc2d68d6500020424616806d9e1a0bb4717403f8002042427c850716aa0004132806d000e167430a8001007e1d4c1d6826500120c7c1868e8f082a2bec1cc83ff0fa2011c41781e104324dac75e823b01de3f52003c00104ca001c7498d3700da3a3a003c00102123c3400081090ea6099400484f90a0e12440368107000e059457d84db161505960048265020e001c138845502c909c61388b0309b22c02138c4db09ae2c820b2cb1309b62bf2083c4cd09962bec580845515f9001e359826500121bdc003810702ca2bfc26b8b1908aa2c420b2c6f70cf22c1c26b8b2508aa2c5a083cb0f0cf22c22003c5b704ca002437d81071392189410c81651d8a33fc32180071db1059637c86f70d861a9c7078de50baa217475e41078dee3ae436180ce80db170487340018ea6099400484f90dee141c66493af0912353c000803b082e2bec4638b0f072e136c26687cd16162c243e48679020e2d6c03641078df61be40db85ad1ab101b637b8ec50d5653e46f240019a9e002466493af0a0e13e4244875304ca1be437b806d02ca000430a841515f62c3c1ca84db099a48ec5858b09104a19e40838ec71d8a3c14325400180124ebc036816504ca1bec37b8271176e0a6c2b885b315ce3ae410c8e1319b22094413923b0f3e4c8c0008cdd1d92180c320427180da332c71b82650012272463f827119dd05962cb85a11d8101b600493af075a35b40368d2102ca) (ReplayFast.packedGroup 6 0x1242465c8c7162e25d457e8885065e232c4ac4b25834622c258bcb1712b225d430b893c962f2d5c58b8b2496af231c1c58b298c46412a592c8c716432bf44424b1985c60e0258bc8fb118e25d419888cb834622c428a838f071614b494687750ed6060405085a0918f232c4c8845712f6159c463461785aa185a465c45908aa25fc2b388ca8f271e4c4b14b11a9ca26e243dc5150a2621ea587c0bb24512c2e37b8ee09613058c3b187c306e12c0ea58813523c92bf61c7838b0a4202f42184afb817a3432573c63b04c12b8e29b94fe861f0c3c1c04adb8a4602f40c24a87864e3702462c349118927261c58391276d242e16a8a8691a302ec686485d86662172462c32727f64ff2460c2750cfa474242ec27b05aa0aa241dc27b05aa0d5c164483985ca072c15548298fda1542413d4d51401205e10d84d7131120561a487f08f9b39a41e78ea28f6f04a433a84c48f2711544b3475383521d4c0d589748ea71d4c38d853d10691d4e4e388850ea60d243c985fb071a0e4419589ab137e14d41b887bf10b64e4c93486750f0226ca28ec1f703c5124e0b6851d09251e4e1c6838b07f61d4a3c0c53b097d1d4e2f3898887730ee48a047478a76130239bd145215608a47c2472b86b24a921cec41307391b5e37086008d87167ca8546538a76157a2f3c38b0ca61b5c2f386c303f245a41e7917c8ca70e341c591930dae179c8dd83db0ca51b5e2f383cd003e005c04746c984423eb2361c6c323360f448eb46c387aa0f3c8d341a18342053233fc53f0a1d185e1998f6483cb15dc00b861727620ccc0f245e7871a0e2c2f38f291e660f3c79c45e7871a0e2c2f383d707ba464a2f3c38d0716466c1e991ba898f18ec4588fc91241086e33f838d071e0e4410d85e70aba15542ac83cf1d0a3a1c287421b871a0e2c361821b098d1b0e1c6838b0781131e1c6838b098e4aba33fc38d071e0e2c1c8867f255e156c2ab83c10436143a33fc38b0aba15542ac8e691cce4882331c22103dd194e8e281f922e918a61ef8ebe8c2f0cd49d84603866654122f3c55d0aaa15647508ea3244117961c7838b0b43147c218456d8bf60fea2b3c38d0716502a2b2c55d2349131e2ab855b2441124e37b853d244111762828fb487e71b6c33943b9a2b21274831437581ea0bb67d1810d04424522166c4670aca185a132c05f00661e02127d481118108ce36085af25bd07ae20b824e809b089c464403f8b4608849d390d480134a842454001807e38bc026800900024d642dc84f90a0e07aa026c00900024d64186831b03da05dc751803f8002002464a831f061a00fc02683f5242a1eea026ce31007e00042dc800909f2141c026415787d64362083c2d924d9013693f804c807f00042dc800902ae041c5db82cd007e18a4000950f0b76099473a8d470b9e00c47018e7d098e376201fc2cd001200042dc8107176e4d6414e815704ca00fc73f8d470b2a00c41908dd8807f0004166810704660004a8785d700124d641668107053a055c01f85bb192a08641c9826500ba0dd4040930b105234ac2f185e70b2a198c4648e1a859b00240009359020e0a740ab8c950432543c1328c9f196e242c2eb8c93195632cc2b682ed2135041e64b8157007e002471b89c91c560004a8785bb04ca175c0838dfb1c76131c6e841eb853a01320bbc55d190d055e000950f04ca055c0bb8e0f1b9a173c70b843d203a1f6c3db845d1c16104c166417784ca0004a87815702ee017c1d6803f0012325437b81eb0b9e175475c8de51d8a27240838081106e1d1c3e4929d218a4afc31186850f76527459441eb80be0004a8785bb04ca07ac6f28ded087a0edc3ed87b72736104c6f082cd87e61eea0f5c03f0002543c2dc8009192a099437d86f9036e21747648ebd139217441668ed9005e20dc00386230f7505de18f83151926323c65585cf04ba32cc21e82450bda2e620abc26502ae05dc6498c8f10ba32ca0bbc5dd075a0004a8785db007e002413286f700be07ac0bb8081005e0b344e48d2d1c2505de3a3817719850b3666b885d19ed07ae01f80091bd237b44e488db19a5055e00081eb059a37840ab8dd0859b00fc1ba8265059a53ca1bac0010b7200240188107139235545db8e36859b0004a8785d504ca1d1c98587c9253a20a486292bf0bce19f476f8e42820f00042dc8009005e041ca8e41eb8002543c2ea800926b20a1c1328cbb192e0a7465b86530d6a13ec2ca9014807f0004a878615007e0ee42498375193e002400082652a1e00fc1dc84931956164c2dd86f7075a323c0f585d50bc632ec1668822892700240008c950c2a0c7c1868d5a877300240008c950c2a0c7c186823b007e543c2dd82651216173c0f580bf192107ae64f8c931966323c302843d048a20e480e403f8c2a00fc000950f03d6242c1bac5d70c9507ae0048001192a0c7c186823b2a1e0dd42f681ea86eb00240008c95063e0c3411d807b080607ae05f87ba83d30dd470a41df976e36ba026cbb7091900fe000803f07e618549668001007e0fcc30a800926b20c3418d847d08fe0aa46438650807f18540008009192a142c27c87bb017e10d2000c00103be242c01f804d04ca07ac2c983b91bfe375402e81e9102e08fca8c8e5e877301340008265007e077c48581eb0dae48ec4128ce1077233420f5ce571bca)) (q (ReplayFast.packedGroup 6 0x18bc40685671872241c64482f120ae0e3a1c6c9c902461d4c4dc838d09321efc4068afd0a9a144ca09892c8933483c42d92090f6e4e4a10dc0070ea606b44e481231372232c44e88b5112e0d2457e8327114a22841b885130f19007e00f88b08053340c2a6401f936605a4299801f005226e426c84d70436261480d898c805314cc0038547035a2bf45ab854d101a483ca5888ec803f00a400f814f000e15dc2c48753137206b42a2816d0a4227244cf9221024619cc57e8b5719721bcc3a989b90bce0e3473884991afd23b60038979113a13144b548e98dbe1c9a46bc3530c5e4a4a45fc53d0e1521ee4d5887b138d222619593fc910b0d8c38841e583ca26e243dce15124116361ab858c90e30b54935486b8a5631f2418cfe52862458237fc0bb0469001e00386ff0e4606ac4dc844b2a0216144bd80070e4608641b5844b071a470c8a891e904d2445a386d45121e51bfe0d381ab137207944df89c70a56530c2a6880d135606ac4dc800710b643cc70a8959124237cc59245e5821205fa2c6c2d5262113161aa87f2871f15fc2c486a9071a00a400f814d098a15121c5c7230bf61bba063c35d0e19005e43e88891c2a21c2003c0c7000e0e3c94881ab1372079400380c7138e26ac00b85770ace07841e6841301e216342a8810d101a483c42d80f5034622c499593bf08920e2a2c6c1ab137207940d380c7138e159c05081a311620d542c6844327aa507a2c6cb17110916162fd864e87170e341c591911e623fd465a804100b24bc2063c007071e0e2c7da8989035626e45ad8989018e03d42f280068a9314ac37f40c7871a0e2c43586491731001e0d589b9000e25ec47d899b035626e45ab81e5138e14ac2a4880f0ed632140d38884804b08a4110914c800f23a40d589b9002e00940f281a7018e21ec47680070c9216141fc80f70192324a2c2c017004a031c1e6844b0716466c8ec914923b620c47d1400791da23a400b81ab1372069c43d8025018e477c00b85770ace078408681ab13720f34014838b07f2001c48581271ebe0e341c591c31f5246948a88f3f0b4a017c847400783ca16342c285770b12001c46b93e3117d20c62ce883091d306ac4dc88e911da0fe458c80c906d625d40f28c93834622c4a0f8355138d2c6600b8025163203da476c44b0b0a15dc9e748e98b0a15dc312838b071a0ff41fd81c3035626e422588ed135611544748c93087a450411190ce9927455c11190ee91db112c1c68017004a47d48aa91c721da10f447682211f5a2c660d380c6961f000408682231c0d25fe18f8b0e928b0f541f08f24902f112c1c691eb240a10f48ea444b8896125c4dc4683800208d224bc8170ea5112e4bf89451632189c5ab844b092e067c4c84497834e112e313894512fe2c645ab949b08961a0c1aa8b2488972c6443d897f128a14ac31386830a9e0d541a98497089622744838c8781ce3eca620c52b06921c0ca21886292eb21ec0d389749323526ca46889c92ff2c6462089450c4e068c0cf879310f652924bdc97b132211644bf497b88aa115c4bd4c41928a2c6431388a506aa2d5c94948a5914a11544504c3989aa32e2616cd312961120624082a4973346948e183d31e7d26b68bf916707a245ca4a2c1e5138d1bfe29489ac892f0d241a7894488971bd4313880d101e216c3f587030dfe0bf41a4896312d6259c20484970895242e199890a9643088c7be482990524fba58ccb211632079431389c70a2a4a4c1a481a312e92d6e22b89aa963314540f28627138e22c41aa9292962f145445889c7277e217c47d876b29812c4605d8184961f000411b4b0b821202840be4ae7a7b232124cfc521268526061938e4c929314543f6493d86662c62466c33d161d21ae1c6838b10d63cec1e888c787b23c9a435c38d0716464431491bc8adb0e341c585e70ada262224cc97b130225fc204849910a9131e09a8db483cb21ac57e899b16ae21ac46385211356115437b816d244214942a7880d03ca483c26348c7833e21aa45ec36715cd07960b68b0b08aa14a40f2854f101a483c458944b1f92032412f8920911b11542a7486b83ca0dac37b8547035a05bc5858511135614a4442832b18fa153449e880f10321dac3a1818110d602842f2486b865606044cd8e4d0152256447d8371243a51f23dcc36904c507964ba87b903ca0b9e19982e31ec907964ba87b90e3a068c014801f06ba098c0a78b5b03ca069c43541e58bfa079417381fc90d722349ea886b117e23341a694e311791ee64ba81a70aee00a400b858907160e443dc88c7024e19cc24848c792ea068c00f80250c2e2c5c31d80ed116225d438e81a7118e252443e887101a6400a4a4c5470a2a2c444ac47b992ea0d7438e81a70346232c4638577071a00a400f8017004a13cc288851f278a1c3c07689490666185c7b2814d28760b8492684cd292a023c328854b01ee1854406880f0142483c3dc899f114a1084450499f91964a3445f49499196152c406880f241e1dac4588b99251a0d447e489490fe620ac4cf4b9990e24fbc4804b97901a15425abc51313352c5e38e835d12221c3429f943a919714a429688a48fdb152c3f693ee918f2c5c14388c70aee00a400f80170b122bf446589750e3a20ac09381a3029e2d5c5adc36305ba1a449d4940c96af19cc1c583910a3e) (q (ReplayFast.packedGroup 6 0x191472f8dd504ba0914597443980b600f4000831f061a08dc21c8da31cb6088c5a98e5708cf05dc45c443980b610e427c850b085e000418f830d046e130423385bf0b8613ec6ee841516a2088c6cb44fb87b6547c45c839b1d3d130601e805b08f705dc75344678b3a000423d83d107b60f7c0868b0f194601043f4877f0f061f2441784c10836339c07784671a391306587936b16d6119e2338ddc88f71674000847b021a10542ef85e288f716740208223202d10e67498eb907b63ae421c85c31bd110e60008dbb058f1694343808181022092035c227199d016e01e805b0c8e174c37084f90a0e05dc035935b260a1222035c17703f219247058eaf000236cc6f08ca71d56088ca0a405b807a05dc01e8647007a016c035826d03f20c7c18a825d000e1bec37c86f70bde17dc3ee858f131625f4484862f1d5d09b62838501097e000418f830d062a191c324825d046e382c6f0826d058e091456c8add075e2b7a163c0011b7e088c764426d959e2b2c1d78ad080d7000418f830d062a36ac6ec806b0c8e192412e8e7d046e39e4701824504462b12035c0011b5607e464f8e03006601743248e790b3e088c94c877f0f921d743238e7c80b71b8428085070bce10ec1638177098100f601e8ec71c8e16241368eb508f600f47638e4700b63a1c03587cd0b56140437b850726e23b9427d8d930992127458f426d80d600f4763805b1d0e391c2808507087217442f3843b058e130423d826c887301ac02d8e870a02141c21c84bf099211ec3e684fba6ae13ea23dc05b1d0e01ac01e85911d8d10e621c8ee484db09b43e64439887201ac02d8e871bee1d2c58d867b218a1e2c92c8eb500d6016c74387cd000211ec6e3474b807a3b1c02d8e870b23391c0fc84fb997e0f5c751443980d600f4763805b1d0e391c0008dc7092a37dc21d8ee50d0a10e475a90c503f21e2c5de925908f711f423f8ee308f6357a21dc6f90dee1744353443980b63a1c03583af0cf22c4a035cdf7000e391c01e8ec700d6162437d86f90dee10e476d85cf087617dc2c784fb131516263728eb489f7125437c86f70d4e54a44c1443b800e00f476384391db6173c035849500b63a1c0008dc70df61be437b88c3160e163c2c885ab1cd202043c590c505621a143588ee4887310e4313831f062a388c12e843a8873001c313803d1d8e1bec18f86f9062a388c12e824512123aca035c05b1d0e10e476d84fb0fbe4e446fb806b0eba388a21cc007007a3b1c02d8e871c8e00046e386fb0df2173c21c88c30b1e16442d58e6901021f6427dd2bf1bed10e60008dc703f237dc65f92bf00661d3a01eceb500b63a1c3a98e47007a1b446fb80011b8e166402d8e872592175476d84391d4500f602d8e87007a32fc1ec80011b8e170476783d90002371c02f803325a900f6772878d00b63a1c6fb8e471c461e8401e8e690b123a8a01ec06f0002371c2cc85dd08fa3b8c3a584fb0fae20940809259007a357a3d0c05b0ea63a1a3c6cee500b63a1c6c98df70fee1d4e1ea8ea280b7391c75a805b0ea63b1c2e9921f08fe09b46c98d5f03f2056465f47539c8e3ad402d80011b8e16643c68d5f007a496441287531dca16fc0008dc70b32177423e874b0bc100f60008dc7007a1be40e3847b050e3b8c36e92dc8f1b016c23f8eb4810348ec7b6405b8f6e32fc3c680011b8e39a42d280411d6a388c3e78ec7243e364c02d80810f421d24111923b1da60e6420986fb0b4e190c3128df71db6086446447cf8f6e32fc3c680011b8e39a42d28041064237da3dbc78d1cd23a8c71185898002371c0f585888f1b39a43c68ec707b63a8a3c9c2450ad91e36734878d197e0f74751478d8ba63ad472384f90a0e01c40fc9345260e12423a9ce4707363ad2379c6f9062a1bdc18d82cb05921744a93448180021be4186831b09024d4a2f3c6f90dee3a422c4c0f51a0115fe23484cb091115de18b83090549015602a8c95212a3f122b6c2210f9d159e00380b128f1158600385610115152600992f68a8b15142a48fa3082a3e5a2a4c4190836466a2a2d1d91f5a105c8d444979c2a48347e4444b865639321c6c27b1041079628a801f9402005e9418888800f007c00380e70896097a003c007092e136c00f81a51372067c0f2838d10fa005c43c886308ae510a1c6c01f034a26e40f285490a2a4f841c644978ada001a1c6c01f034a079443d4007800e007c0d289b9071a07942a4819f02de112c2bf85891356271ca618727137e1534406885b10f6039c1b28261063e48842a086a7102e19e44d9449381ce0d94922438d803e06940f289b90a221524225854d101a216c43d821b81ce097a00fc01f0436124c0f2421b800e125c0d6401f803e086c26589b9000e13340d685670aa2203490789c708960e344b3889d1f924cac9698906871b007c10d84cb1372133c00384cd035a159c2a888190e86271c1a4854506e20c9c194838d112d15162b3855110321d0ca008327065215141c6892a8acf2bf44bd4545864e0ca41c6892f126e237c22b89130aa2249c620880d0c5e37cc480438d9a1a02ec47d421b800e1d4c4dc81ad11962724091821b071a25e44a0832715fa26742898391a8020e3e941854c871b086c0038753035a272409189b91196179c00f8391071a259c4af8afd12c61e4c28989910a9a) (ReplayFast.packedGroup 6 0x38122c8c0071b01046600381188b1f001c9a44589800e49822b7c00728551476003866c89f7001c31f44c1800e19aa240c0071b41037600380dc88f7001c6d44429800e10a2233c0071a1110ee00393968407001c1014439800e4e521e0c0070d290e760038ce88737001c3464395800e4fb218ac00727e90b460039246858b001c9bb4271800e4b12136c0070b1d00ae003802a846f49242bd841083d707ac804843f239107ae21e84431fed060e038872c82ef0b64935403d808e1472019c18302ee00cc01e80f3192e0f847174183806600f42ee8001063e0c540fe825b1ba234446fd824315c105de01e85dd006600040fe8b04812f2cb459e80d314c102060808182807b0204019803d0df61be404b827103d605dc36f8649049e37ec64b8237034211fc7178b0507ba389a11bc001063e0c3411b8ae5158e10e41ee83d704da088c6d1935b1b5509b672d935b1cf1093e00394811d6505de37c803d006609c40f5826d058a1be437d817700020c7c18683150c8e0b4495486490e4608dc6fd9467049d0b4600386f90df617ac2c74177800e52040bb426d807a00cc37c827103d609b4162c5ab0add09b600386fb0df209b2138c00700021bec37c830d06360a9ca4386d3090209b613893ad0b1e17442f7826d1c5509c62c094ac83d71b4c9a941a18002367c71f82891a7d01ae000806b1b36335c1148e12812f020401e8647007a07ac01981a1012e0c6c18a82cb0d8e10ec0a18149108e1744037831f01ea142c27c86f704ba03cc1388649086a32441e0889f1316242424b897c84e3001c18f850b013e1bec37c802b0b1e01242d4856e812f1404283809704e20b143579331097e068c0a842c58df61be4162800700de023c0d2814d0bde17dca3842c5834a4be2138c09700de14042838271002600540a984bf0be64eb2138c06f0bfa023a132c0270299068603780f50002142c18684f90dee0c6c28386df0aba12044748649054e10d46488491008a040497386f3034107ae01e80330a020c5418d850703d64b0416480971ede13220f5c0331c6105de2f885f8812f1b1c2f34081806638ca02dc32d0f8100ce01e803302ee382a019c05b007a02040f582710e5e19140198001063e142c1868501062a13e418d850704ba09946778ccf19a633dc04b8245100e1b8c1cd847d08fe33fc1568cfb198e1ad41448b7684cb0c7c18a825d00020b1426082650442091459a42c580023af474b8dbf1bda16641ea93ab0b863abc73e9259073611f44128ed926063b5204bccef19ce0f54671403380b60204138872f007a191401982c5063e0c5412e80f3173a091c04b8d0a858f492c16b92e6858b000475e8dbf19ee37b49d5925f1da109c602d80810066012437d831f0a160c5427c86f701ea03cc21a825b075615c4162426582ee378204bc50b0a0213e4283824327fd00ce04081eb00b600f40008033012e0b1c132810d1b6e0e746454265800209c47478eb9195639d42cf83d704c90b1e04b81eb0e5e19141638e8f195633bc73a88db1d790b1e00082718db20b4204bc001012e1cbc3228271021a322c6d58ccf11b636fa138c22119de31fc6fc8ce2812f000421c8395012e36ec75c8df91cf1025e003839500d6013c00082231b6e36ac1f0859319b2170402f8b5f10461834018843f1a66341c04b81ff1b2e230c6f390f51ac100ce040805b007a000413882c7072a00cc6db82231d710e560008c8b044632ba019c03d00b6020413882c7087200041f084671b761664019839488cf10e41f080010b26088c6cb95090c9603fc6834439961e3a4a163c3ad00020b1c21c810d194600cc3f4877f0f92343c6ee443984e210e407f864a88730b1c0f584391906000418f831503fe096c4738c8e887300041cec3e105a307fc56542c7858e09c40008db71d7232ac2cf803325321e0c3cf826b05a203c469242d184863792163c271058d01ae00082d100d636ea168c223044233ca163c9350c9509c60f580010e5e19140ff8271058e04346738e970f263772163c31f062a09741638001191e365c6f6938719a50b1e00085c3058e0b446458dbf199e0f84122806d805e01b2168c599044213ec63f42c795962b141f08245196509c60008db7195633bc75e8de5044250520f5c001063e0c3411a872f12fd020602d808108f600f2040c439007a00040f5810d1c9e16943228e970102000408686451d2e0b1c2de8e4f0b4a010418a831b2a3e22e41ef839b0dc6328c13893ab038e339c14380ef1a3a377486c8fc709660dac9c14271800204342d280410df61e1492c925b104a17841388e9b0b5e0e7431242c780020434727804104321fa43c1879f1bba091413541eb887200f423382d10c8a0f6c16380f503d50b1e00082c7098305dc6d942c78b7a0f6c16341eb800236fc0f58cf685a300f421c8467007a016c168408181024d7a168c3db00020c7c18a86f703fe1304583864505a237b2260c3db0b2e000418f83150c8a097456c82451b7e32cc020832088cf00046d1859908ce088466f8dd50982326c27dc3e100660c82260cdd50002368c2cc84c12a1203bc68a44c19baa547c45c86e301de34547e3836b0d5e132c86c44678002368c2cc846719360f8401983211ba9119e18f830d0002119c11a86451cbe37540778c4d1a29119e233831f062a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50fc14642b3a87e224a132c1b706c609944498267214e1924899426586820ca41328267051b248c29c868684cb0d04194876506d9079e0c8812929020074079807b281e06e401381bb03ce053c0a6889b0f8a241413282cb06c625dc6bc933284cb19d4351828d12ed079e4b783cd01e606e40db8187034a067c0ca896d10ee096c28a890504ca079c0a484df06ea115c4b241e781e616042c581b70d5a250c25a912b06ea440c7f5845703ce4b82132c1bb0596250c9f18977043f344c32387908323520407980f5281e06dc13282cf032225bc4a1821f0266226c0d282fb033e25b44bb88770a2a4f8a0c8c2cf079a17740db83290566087c16481910606181c099826711260d6e31d825e860706dc10f82cf0b02007444c8135129614fc92493ea8323255409988b30cf60642164c2cf0372069417d819f0606181c13382c906ca096a181c95b129e079443a42c99232248c0f2886e85670b3c0dc81b712a2181c133821f123604cc12d836511550996a4080f301ea503c2ee81b9037619d413287c505921d3c351834106c20acc18189c11156246c84e89a286070ca40afc15f06e10ace33a897711362414146d09d12c9099633a85810b1606dc35482fb04ca250c146889a84cb06dc13288ab12a20a36099821e84cb0ca40c8421fa0be41241108f6683231af442987431c9a500444c415fa5161af2049d00f111101ae035837d02be0c141718507034e024a0afc50706fa01ac1ac835706ba0d6c1a083050b020074013858b0d52064447e892302be053430382e111a9057e4598169040e06ec0db88d505c25204152807b04ca04240999055209241c46b8815f0566087c3b183028323162c035835d06ae1604354850706fa0d641ad8341003a009c14682e1029a198444585391176233c33d813320b6090c12281908cc3222c467867b02664192303d13120be0ad487b4265803a0992146c8d3036e01ac182837d03760a9c32f850706b60d0414685dd115a14e44dd867b0d6e1c02283c06b06ae255227cc62f01a64ee21bec06b06b20d5c1ae835b068223dc4e18939115a25541be891c8703189c4188247048a3f721bec27502d21bd419687751ca1094e239842a80d706ac03582530dee069c4da89c3127221ac44043378af2162c33984f90a0e00540db80231b8e388c11082231a023b4c3e9849080d70cdc129830d11a60b84a4083810c9203d403588f6866f234c146c2e1281d094e47b828d066e06e400e81bb04a60c8a19bc37d051a0cdc07a81b70c0e2c847c58607836e08a411390b2851b0a343038337037206ec19181b71c42371411188f68c0f0dfca4088d2866f000c19b922a86f7039c12d4379a17e44b41108f90866f0a3419b833300f6220449c81ab136a14540898ed719890a360db88d306f607ea144c1bb21d109261a18345120509061a383491165068612081a9034a06ac3908249022624a444a84d9043a0cac49894b1241e1efc0d089290bce3934492424990e621dc43384d9043a0c9c1254241835206ac0d2824110e621dc43384d9064e092410e824b9b8221fa124c32709b21c5c2ab94011b82221c3df943910fd09060d481ab004e0054093893912e20694456832f04821c5c2ab855d280237043df89c3287226ba120c1a5003a009c26c821d135e053c09a9012843b146432942098a3213642af41a1911224fa049c7531272024c44041998bfa503a049c113004e00543a98127205a09d401380150ea6049c14486b3037206ec0db81a106460d04124888102ce044c1978d3d203240844e181990e5a222427087bf0f82216c3d9876b0f521c04381817b285e1a041258607043a024c2d18661108208220ccc9c3273e044c8108d3d065e059c13a837912d206643b487a7198a0a342888fd283330de41a0920f0f66394444d836503320904482472d865e5042124c35d0e5906860d086d51c61090612482411fbd1cb61b4871703591b0629f94068513005400e802702de05b43a981270e5a05343ae8289112a04cc6b74289804e00740b7872d029a06dc6e78d9d1ade34ec15a82891c8238f43608e448ebb009c396801502da1d4c0938875284e2492396c31302de007401381bb0e591d4e0dd81b70cde0a9a3a7c5810b1606ec16482cf06c61a9a1c7c38f05e51d2e46e811310d91cb616494330595120e23384828db318ec38944fb8d4614fc82684fb24e91a361ac820b0d1a1b64a6446f38de6144c22a8a5729ca2bc2379ca5515de2784370c133069a14546da46afa0da40a40ac8f1c8d1b1abc34646dfa036303a346c68d06b248641058333046a075436f859301c2096a36fc35901ca4a92357c35904161b6234ac26125521202346c33306b20e0401986fb063e1be434686af0d2a1b6403586df2552192c2f6826c8dbf000437c839d0c8e07f445b46d981e2096a34ac31f0d291abe18f897f0d2b191412e468d86360004a394687997a0632336c34504ce4892335d3fd19121efa1b7c26706dd18fe23881410985189634f869904d918361a4926906ee22222fcc515140108c68f2818c845b08b411883228be3174432d826c815b089c05643c18af60b6413d85710781066e64a819b0865179e3488a528bc701d492945df89ba17ec37343c78a760f1a2e0c52d0ee516f632b86c10d59001e00394c68b3b001c6a04593800e) (ReplayFast.packedGroup 6 0x341228ec001191512661af851c88f70d34a1444298b4e508a14ac0010529108616e93a087030c7c23d428d8e2a10a2131c53f0c4a1c3a120c4570aa106e61ae871904c506de0db8a5d293214544f184e1017a069c6868af715d60d1c19386871b8204a40998b1d15e606e459586c10d460bc416741b9836e2974a4c851513c6069c57b80bd1a1a2bac1a394d10f7e216c9df84e1241e063c3e387bd162a110c2a841b78a2a067c4f14027841633f200ec0bf1c310056354801d0029008e1c090110486449200ec335037206dc11a80bb004606e40db8335046a028444080bf132e145c00e817d0212126417088d28047220449c832f037206dc19a8235014202fc4cb8517030200763b787e7037206dc19a8235017e265c050948f0c2a00740d589b4803b10844d34015803a1aa40db8023291e08e419e897101422204120891d068a02fc00a4023803a1aa44b88623132e24740db81b90d6e220419583450b02234c2f2837101421f04911876b27de24e200ec0230d5206e40db8971066a007439540238d5206e40db86b7110206dc0dc86b70656008ca0087c70f7a160428a852d0a99008e14688ac803b03c411a4015802a007401380232972179428a89928d6f0cf437f46a980d622da340c249280119869958247277d181e01c92952531179628b94b8890b0cac24245c186be0b4a2c5c32b0a2e05fa2c0c241136912660dd81b706720a921bec76b101e202a120c37d099612640d28241138622041be832b06e21efc0d2853b08d2322445645798a6a4e4a283d3c10abd1266159837c87e71c5c29e820886fb22044d7832b1b8206944564337834a053a0cac53d03290b2635184c285671464265853d0e36157a144c53d279109263df81e7a41e216c19b41958e36289a0c8d067056a458a035c1b7032209240ca819f03ce0b7c36d86dd03fe03d403582c912a901ae013801d029a01ac0db88e31286226c0998f69209e088483141e7849215e42c581e70ce50996289854c83cf06540d4819f0492064403582d7053e0a6456d81e7128625b444d896102660d3428985c108aa25920f3c191032a0b5c0d4819f28aa26d415983710f7e483c4568955034314b49464199a8721efa0cac1910332065417289ba832b01ac0c8824912e251742bc858b036e19cc1f9833f0d8a1b740d081ff035a02340b7828d136a00cc132922b032a4dfc14481e710d90a2628a880b05110666124819100d615e42c586b30ce60b5c14c819912e251741a383710f7e483c4aa928d0a6e269a0ccc971115a06940cc8881136a07944e143618cfa1ae20ccc16f03310cde99592eb277d092e7a3908902b240f2124c24b049206944da4265901e20643b5874306e20d1413288fe851321fc49888ef122a099c6b442498496067c2a3824b02de0a240c8806b002a009c12482eb024e0cfc1b0819924561c9c6af83370e950926125828d0932064416b824928ba22041b887c70f7a14542a68529134d0ace1a383431131092e12588ac843b132c10e424b85120644035824b06fa0bac0d4849905660d1c0dc94010f7e483c4da852d031e03243e2891d1f92269a1bec24b06760df2125c19100d606b412582d7093251746e094010f7e1f04907876b12aa22044d7928d242613842f2424b89320acc0138015024e01ac0d692130496484c2c081130a0d16066e089308a0f2c0c90989ae893301ac4b8437d837606dc09182ac8607094412390f8851301ac1448970851b06e41b2837a8513064417282b305be0684144828d00d606b4013801d029a16040db82c911323704296940112961efc2908469099e1b04244895b280a1262164c19105ca0acc16f81a1051a009c00e814d068639343df87c1241e216c4868895111e09d41648893060604dc453837d0d8222ca1bec26704ea0d0c37a94a3065a0ad46e442c9859222cc1be852b1cb10df60db80f30bfa07fa181c267040e35ac6b387b2859306e496542b3864e0ca446e428d9266253c54788a9064e04cc343853713410a260c882e503420b7c0cf81e711c2237443688f3068614543964265a7de21ba0f3c16f033e01ac0c882e5067e06844da81b9037606dc2fe81ff011a00cc191834106520dc43e0876b12724fbc44041998dee0da49154191a90201ac0c88199011a25720ccc265033206440f39481281e06e404680f501e6260c14682671212097c144825b0c76251c1b2898b1226227a146c1b721ee44a47c190a71fbe02443218569225d09960cc819103ce5204a0781b7011a03d407982651212099c87b90a71fbe0944321912e84cb06e42c5825f0f8a18ec91741e7a902023447241918332520403d940f0bba01ac0dc80f30322238c47a81e70cea0994447819f10da0cac0af8341068a096c46c42658cea17741328133026a238447786a311fa2ccc5664265868e0a320f3c1e7111e0d1c132828d82c21d7c907818d0a6e23aa132c12902660b3c47041e7834a067c479886d03ca087c47e4191a90203cc07a807b281e06e40dd81910252079c1948265034a065412d828d059605843b187c305e6099c7268902851b04a41e685dd036e19d41468267056642bc7c48fe3045243ec3219154856712d426f428d92361af43b3816084cb0ca40949481003a03cc07a807b281e06e401381bb029e05343e28265059612d435182410566)) (q (ReplayFast.packedGroup 6 0x18ec918485d868a2ec242ac34b242d214e2fe926c908f0e7c26f94a690831c8c49e48358a2a28f2417d34b27dd20960998c04904714ac22a84091f92034c3179202902f395494648058c5e4aaa3a0c3490652385413387408fcb1154317949a8fc30d1c13391f71f911a4e13d82d71c190e3608d92b6871319d4094858c870f1c8ca0642ff86ae0b541c642f98a3e159c1d4933e85ef1764349417582ea0bdc3f2851502ce0e241c387e110aa0bfc17c802912e51f863f087e48fc718943fb47d78d4605243ee47b98e2a1ee20ccc7e304d905d60ba81a3115d05d617b87e50a2a14b40cc87d70a9a0bfc406880f1b6a483c3b5812902ea25cc09a8cc5251a26c449d89570d4616320ccc805138905d61b5818705ee05d40cc81ac902719bc93b48058fca14ac17b851507120e1c37a816710a91ffe2fa86508ff719bc42e4693a4820f2c03a82fa8d171a4c345826c8fd308442c447e785aa1a323f1c46f1b311f7668984690a860bec3f484c28f6f1a8c30e471f8a624aaa2b7c33d16210f8e2a0839503390e16107820d1ea10e0e2fd86ef0ade4a2217bc71f1362220c0d387dd0fca14ac44189730706266428982f687070d242958383024624ec19394d10f7e1f1c955920f0f7a15443db932b088626a21c1c52307060e141c38dc3130e26a422b8551101a204c3f587e3089a0f8c064807b017a03da3f2c199136d1f760cc89b711061f743f387e48fef14fc2348369072a344c0ce937f0fd3132426680fe8fcf144c27089c51332069c4b989a90a7e0e141c387e712ae1a8c71c861d0c4e247c1a28afb127653443df920f0fd63f2422893a5115d1f9e1a187e729a20dc449d832919da23e23f3c7bf241e4a343db47e59106069c4b982f70fc314a44d447dd8e3e26c23ebc389070e05a429688548fa7042456d42fd81c6037c01542f787120e1c2a682fd101a0be417b84f085fb0e241c3802905fa0bfc42a471f91061c7c3dbc19f115d1c7e3db8883034e25ca0ccc1990e3d1e969df844326551bfe205826c86db1ffc2284199834a22bc4d487d303320cac37f89c505121c6c3db82b30a6e0d1c0c38385070e245c7e480d30ef2483c39f87bf08a20db431382672a02201237fc537068e1e943eb84970dfe483c42d818f031a4efc56680c90252189c33a872b0cea245c22087dc8e5714ec3954199833226623d2c9bd033226640d287f70a36134a3d1c0330a1d19ae1e192530ae2003c1d5441f8756020220ec71b078647f43fd4199833214f438d87e710690f96193866a8593145c3964199834a27140cc89870592114c4d442c985921fa43f287e1102e0e0c1c3841d083e185405081a907ca059c0b48868859314e416443e58dea0e241c387a50f46218c3ba88af265603241c18385277e189c32580f70bba01ec1f247e98dea205c1c483870fd222ba40bc5170fa5201e2ec90b8900b23c43db88908fcf132c4d887b70fcd1fee31b88be8fef26c43db88ae8fd305a429c84f08fbb1f7433d894c8fcf069445747df8a7a1c6c3984199834a066445747dd86921f5a3ecc2f522bd1f5e1c483850a6219e49169268859314d4451419983320b2410e89b0893f14e438242c98592271429e81990e610b2637a849f137a04d470486270d51066616489c50dea06644d8849f0e4226f20ccc1990e3f06ac4b941998592271429d84d70fa6066444442c98e3e25cc3db82c913611ede29994b10eee1ff43db42c985921f4e0d48882859311a438f89730a7a135c19582c90a6e26a2164d4010f7e483c1a38687251a04a41648956893f0e1424f816907120e1c29987a30ff61eda3e7c67d069a04f4005449f893e432ca6947cd90061df426247b787120e1409a84a08f4f0ccc95e41838bb2060a2c9c52105a21242269c4d30b251986907885b0cc1127e27184e10cf2127a3d0cedd02f51e7e2fd8404804b3e9c012479386be0b6c9e3478d8c4648d2305c1a5154d03a62d7860b04d9005600a80e884c7005413144fb802a13ea241c0150905189600a8624878300541e04567802a159a3c5c0152759001e00a80068f0700546974119802a04622c7c0150b1d162600a85888adf00542b74499802a1262260c0150981120600a8480851b00541464467802a119a21dc015087510e600a8438873b00541ce439b802a0e6a3b9c015121d0e5600a8394862b005418a42d1802a0b42162c01505891dbe00a880484db0054136402b802a00aa3b3c22d03c1019e033934680d7349c28292b6802b234c035821900291d962ff94028ebb14ac01447539b7a023a3a7c3130a061c423a5c0910c0d1cc628c8fce8e5711a426584c28ca7193c30486508b271c8432940eb83aa164a074c0eb01d200ac2c494208e3317f407dc201008e07f2030c0fb00c21ca238bc06101221cc2381c57107551b0e3618223274d1bae33786ea83e70a7485041538026003c0a941dfa4fe07cc0ef47018a564aaa1bec37d27dd1bfe3df88888dbb082c45e46db84724d6421946d9a056056478f4025804a3e1a35cc5312999126616c84988d531c842c245df8e42177a116c001045918a60b78e5c8be30f6c31441bb837617c21e3c4cb078d18fe2a0863e8c3b0d9c36c457f86ae21c2040c5190afd012e025808083bb0f540ee438186220e022f3c7170bcd00f62d6803c861b0c344bf45818c3a) (q (ReplayFast.packedGroup 6 0x115449387d711a9249e28984550e5a32045ed892716c1252e55094e517d5250e1a8893b81a6507a49ac017183a233e22a8c2485e732145a7401792960bcc4a188cf11ce005c53b83470a5a153c40c874329a22de41a388d1126a2cd200bc8e71276239c53c8017139924ee296854f10321d0ca578a0a85e7252c46782f30a26515c631849718a90bce49d834512a2233c4ab852b2936153c317880d10321d0c179852b0a9e20643a194d114fe4374295854f10321d0c44489d292af255c49d49599c2a30924a8c94b119e25444ac895b28ae52843308b9692b7144c631495992a2233c4ac852b2936153c317880d156a1984a5042f38cc20bca4acc95112af252c4678ac3289625560698c6c92a3252c46789510a262a5c60f8497182d2546467894b27a6153c406895112aa19842a3872722a125564a58951119e4f4c2a7880d241e3f246134951919e252c9e9854f101a216c5518e151531252e4a1894b0a5a0d1c4a888e70a9e203440c920f0e860634094890d068e53445c38b790d460d8c45649519286252c4aa834712a251bca50826729be2d6419380bb1a1a2f524aac51312a3250c4a583470a5a153c406920f031a04a440c87432896034c4a888958d460d8c44a48af90321d0c94f4895912a22bc58a49518a5a153c406920f121a512c0698c009297233c53b8943119e252a4a7c2031505252e1a2894b126a29aa4a5c345129525360468402929714fc52e94df064e0cac54189d9039602ec11c86b70c42186c1888625128f1c4c322870e928724ec5c94941901a483c9468bea9277514c467893b0a9e20349078aa11f92309249fc9cf198a29ea49dc5290a5a2a62471c35111c524e6a298c1d186e288c5a6852b15cd24de80191170486454249ac32929bd24a66428cc51671233e46789291742315429489350a9e203442d8e1518c524d60cf946e9253233c4948ba092631f5c5bf4929919e24a44988b5904ce5282498c8cf1252067c057834528de24c42948a2b0e5a24945e94931a8de0d142a788190e8653440578bd5126a2c32467c929033e233a490c80f0ed624da429c4cf10a5233e4678513124224c450585130a52223440c874311122ee2490c921146e0d14289832b18da14aca704921868a144c29487e5111a20643a1884d1491233e46789211752144c294888d101e1dac5058937990a2cd2490d45d1241233e28980af119e24dc50287d711aa1cb44928b72926f28dc1958921a9ba4a7a467c5130a52223440687eb124220643a1880f0ed6233c5058cc5015e112c4928b6e919f144c294888d101a1fac49088190e860d14a6880af06e20cac46789e3126b22cc70e493386524ff2498ca051756005e29580170a9d24be1948e4c9253067c6128c1d172624a429494530a9624b6407876b144624ae6428b4c925314a4a298929111a203442d8e15186d24a6a2985290a96203c3b58927144633145e44927924a02be1b480b7015e03c41f14925867222cc491823b03aa075c106820f0fc524862a08e391f66189c490436f86520dba491c8b304712486064844e8e1b14ac386440f86860d145c34215881e085248fc50d1f69247626693169237240c328490f921e190248ac047008a15dc739488b8c662452418c88b20e5008e0118830889f14a4227491984e208d248bc5f704d924561ae826291df175c477490f841e36c2484c53f0e0e1322483c295046919fe37b867e920b29340d08ad49207169c9b1490189e64c9247fc53f1c7123f655794e517f511be23782bc91f702749e648f980de01c492648f7981a539456048f58002143a479d331097d23c60e58da7244523be32786530c8123b6367865091d740cc79c8159210123a60a5931e91cf144c5d048e5865e288a471c0d31185238629f93c491bf193c32685eb0871214e172885291bb083c71a45818e0e160244ec671113901de23484bf00ee4c5a46cc34906862a5246ac343068a2e022c0c5810c491136294840908aa11323dbc53f0f6d22ee28a8a22896312c445d48d38c5e2872467ca0f08962efa465c32b1491226e024925c82e305c490040b5913602d401548c781a64f5a461c52d289122ee68980ff05f522e6307941c916f052c0a1802a916b089411d48b386d2186c310862504c622c63228d12915f0b5c98848ad84f60b4a44dc89b005522ae352869d18f522a620682d08dab1b5437182a88527000414948a79e7617c44639190914b0d241a994c49147051c1ca8271013d228611b850e913f45c479183d322f522761d394e6913709c48284899804211c47a8489798d643cc6004895a9a22f6a449c63b1b0922461df83fc911f119c3a6488b82b240b23dac39d0c99070616b86aa837f06fc0e087b485030a04015438d88da0e32443c32f0301220e9078fc9184121761a4885c91031c749e2487d8a5a21f23dac7350f6921fe2948c2090fb14a4558416b82d61eca43dc4d719e121e629a92aa90ef0d241a18c0890eb1be4938487386920d1c55e417588ce1e42030c17500c11c5e0ba8716801b05d4006473982ea1ce2394c1750e511ed60ba87b48e6b05d439a487182ea49f2437c4dd1f851a5619a8386861b4a345fe40c386ca05bc3118339041633ac84a8d53061a030c1ce8dcb0d2921b61fd85d91a511e7e1cf84db0f3d21ae26d8cf090d3188c6de486786ca) (ReplayFast.packedGroup 6 0xb849a846b78c72097a1bfc37f20ad08b631c8972831f063c11689670aa108b64a086b7031e274c00b88190e8608b429f861d0d321a7c466889995264844726422d9132262446c85130459226640c874311b2534405d8d0d1505053636080771132053235bc941031e274c00b851301821edc561852b069208b64988a6a81830d7c0b6833d041602ec35b922912d203041164941831e26a4550411b8242046c140c0e101ca00aa112c2250f89030606080e101ca0a020c7c9410a5a144c00b89e10a9a18ec1a3852d101a483c969818e93c32504296801713c228ac132880d241e4a3460749e1868e14b42898a0304ca2034907818f019225a4014832916d9250629689a9002e28e43db894113c1233621c88cc947326a461b8a2b802e280e4f081e710192786296826493a726a486349c985b2427a4e3c81915421d0c46c8371138b0cac4ec49c38a5a203440c920f0e864a345f594af142d0bce1798a249353069c4d449c1901a203c907876b251a33146428b36937f2034407920f0ed64a346628bbe93771dac4d849a9935206e400b89bb13b226243018a8327de1dac407888b156926ee4d481b9002e26ec52486030a2614b40dc89bd979a2f924ddc9a9002e26ec28989bd29ca285a4dec52d0e4625c4406888b146d26ee29687230c0606e41ac8513134e0c2410594091342222c58a49a1901e518c4d049a78a5a0d6428994170ed22034662888b17b5266e2968513134e266c2a549b998fa2a0a4d4c9a913b226a400b899d149214b44d485130a9a14b4406920f251a285c00b93a313c526a600b899d13522b0c29588f704ca203c3b58c8514d526c66628c8514c123de295851304ca2034407885b0ed633144d88a9321e623da4d8c7e7150526a600b899d0a5a26a44d88265101e26de3b589b5990a2db24d8c017133a26a429689b5241e26c494685130a9a203c3b58c85168926d62968513136720342a649b1802e26744d4852d20ae0b54289854d0a26203c4d7c76b135733146428b3e935314b41ac8513041609944069417134f203c3b58cc5101a483c9468c0f0fce2f924d1ccc517812686406880f241e1dac9468cc5168225c459b499f931209924cec53f110125ee26a897a933711546364991825204cc5fc83570d2e0b749d4838692f71a5c4bd48fd93222abc29688fd1332242c0d38bd718fa28ca4cbcc7d13a10e265fc8a310b1a266a00bc3891742005c4c881a3132d266e63e8bd493331c746314997871231544a18aac931b14ac6298aa912262fd448581a71319264e5b88cc5140526460d3946e931b28ac63e8bd292f70b741c54661834e274a1c4c3890cc211545d44389802e198422a85130712068c55a8c6d12f6262e38e882a8713068c0d3852b156a28dc63e897b2906532c1c48bda931314a42958ab692ff144c4bd497da41e3f246364661802e198439184cf23bd25c61ab82dd281a0c1c410489794fe4fbc4e94661802e198444b81a314ee144c4c148978cc21544407876b112e005c4b8898b12fa0ccc0d18ac30a7e3ddc0d38f6509620b844bf8985149632144ec49858c4234e24bfc0f1126d25f64b881a7131125c6289897c8cc3225c00b890b034e25dc0d1882b0aa2203442d8661130a2b0a330c1a310561544406920f0a263f244b885510cc2203244bc97f002e1c7444b898d1322068c53c49918a26068c537870d14e9263600b897f131a225c0d1871d1585263644b898b8aa2203442d85131c2a068c545870d1565225e2898897130753945c348978e3a144c44b8982930f539450c4983a9ca303a44bc551101a483c7e4885b112d25fe00b81a712fe1544406885b002e068c38e8983130e2b0a4c4c1a312f1260e4bf80170aa220344c1920f1f9228dc4148bda9307483c7e483570e3a0b544c149878346261670a8ab4930709ec4108c6c92ff005c0d1871d034e005c1bf8bb914ee1544406801706ae208413d8977941620a45bc49238aa2203c3b589768607248c1818fe1048a3f624bec551101a483c7e4897ba9ca30024bcca83105227624bbc829190a2cb2330c66122a125d650c8c85168d25ce2f6864e92e32adc29694e50a9a300c407890b0ed6069c5ee8cc5147125bea5d80f692db14a44454247a3b645241238ffa92d72e24a728a789247453c88a824320012256a68836f112922361948b588fcb02bc49147678a261f922d9c5b30ecd222e289888c89631c74445444f88aa113a150c4b309610a4e150829290df1c8443741c78b32071a3d3c3570f4d239619388e491b30d1c46c496984161f121e0c35f07811a1e1a3868686430f84190493587ae4aca493c9d103ca2aba3aec34506920d1c53c4017802e315449a875d002e2ab45d083471f92483c3df94d106de50044b1889597aa23445ac4017802e24d43ae84550a26259c2968347112a2ea463692930a9a249ca0f4895868e14b4289854d1b6a539440c812918021d0c44a496788aa2ad24afc513005124c61948028924f091ca4f475d924e24d4498895f033e51bc4b189670eba315a4b3c96328de257c4b2c5290051258e1958a309263249c62a8927126a067c4b18345068624c24b1d46f146214a44a8496186564aaa4afc34506922e8a4aec5150051256e1a289578a2a25461958028924f067c00b8455126a249c51b845503ca31b2493c455146e)))) (q (q (ReplayFast.packedGroup 6 0x1a54124880b101e26fc4bc876b097f115444b424998e6269c55d411f802e047c511818f8346292428985091479047e00f8513002e047c0b7836501ce063c9ef854d101e1dac662824905e62f2c10583532489092628993df0a9a203c3b58c85198a203442d80e706ca05bc12484bf28ca1f2c290c62704bd12fe10592450c4e1f2c5e3835399d60ce46a9839c849330a45e28b4927c633ac19c820b248a2fa443a839c831f068c08fc01f0a8e06b408f880b031e203c3b58c8516da266c561418f9016203c3b58c850a26130447b8a6a823f005ca5b8513023e31f42a684bf17c2203c3f389b6823f005ca5b8513023e1534407876b0491047e1ac94b70a26082c08f8c710a9a4f8c40694171519047ea5b87e704ca20346f989b8803f144c00b801f023e068c51289ff06a6234c949411f8a26047c0c785130a132764260c355098d047e4ea8a3f140e208c51a401f802e007c08f81a3186e1304405880d10b6068c5c981a312b113060d18c2a823f52dc289811f0982144c639880b101e1dac27d8cc5098e04841a08b9510822dea08fc513023e202c406880f241e216c2628a65152613ee3b58aa107831c8c34a890b1361047e08f83c08933217c3ba93bf251a189c2c28bee89134a3460343c19576144c2a6880d241e4a345c185130a9a203442d8e15061b483c186411f8a261534406880f0ed6321461587230d2a25c4534401f8a26005c00f811f09320f0427d8488893352dc24c854d101a216c284898713b514269f189fd1cf6285224cca09147604844eb411f802e007c2898499023e0dfc27dc52b27c61534406885b09f639ec0d18b7c89f7068c5f444998a2652dc24c84c192d612fc0908ac2897f3024a728abc8933144c24c93e30a9a203442d8c07203639ec537449998e2202c406920f10b629942628a90849332145b1401f802e092400f4489834628921e0c1a314410926124837f834630da15fc527052714a463342498a26047c124835303462e4a124c52b0a9a203442d929324d2068c2848c20823f068c619401f8a26005c00f811f147e063e506812113b5047e08f89d5139a275c0a6c6792995047e1aa84c71479007e00b94b7003e047c561412186a2131a08fc017296e007c2898bb906a2131c639401f8a26007c2a6880d10b62b0455d8e7b14ed007e2898355098e31f43f88db50cea04a45ef858d1855005e124801f002e067c08f8d850c7a0484347853f0dee05b429084cf029904863478d850a7e11a429084cf0d82130424684bf00ee12240908789271a0e8c37682bf09f5047e08f818f06fe007c0cf8927111a233208fc017003e09244c6869706be05b419d82d9078209ec33389c911d249ec13681430932438c08f802b054e0844149498d831e0dfc00b801f18c6067c5ea94130f7e079c556418584220c24290818504be03941684927802e007c0cf82491126005c00f824906fe063c06088cd064e43745ea48cd97f22ab498a8c628493007c0cf818f06fe092400f8017124e318c29f89910c3a1a6434f88cd111a26324c8c343068e2a224c6c3710f7e483c5fc890d155925ee1a38d34924f31845fc8913155909261bf801f031e005c06087b7111a318c41393fd0492515a1bfc37f031e30723f6d45329ca2f9a1c8c32b0a2a14b41c84377998a2f0a00fc01706ee224c0c7837f18c651bc60e801f14610e264e189c686ef005c0c7837f06ee0e241b280e712823ecc7e88c1f14662fec09485150686112ca5c87c301421d8ca1280f68dc328cc55786e117f50dde00b818f06fe1fb41c480e71f66249c28a8a1b145e284c4f7832921e60ddc9fe49278a56153440c8743124e4f8c5f388891425249e40c8743101e1daca328889145d23f64938a968fdb005c4d48389a18e0dfe0d381a3002e26740c787ed14660dfca37860317ae33143b4920f07122abc296928d17f625ec61e845718ad1fb60d1801706fe180c0c787ec86ff068c0c7837f002e267447e437f8346280c1bf8389031e26344c88515145e27444898a12932326444174a0386fe242c1c4818f131a14ac4cb946f13230d549498443283d0dfe0d18017031e0dfca37882f18c2244c5fc482f95564f8c544437fa8de14ac1bf8a030a990dfe295899728de14ac2a6837f10191fb65188aad13222f5441793328713069c1c48017031e51bc3918603133a068c5158aaf14662f5c29687ec945714ac2a7880d101e483c3b5870d12e24a344f0cbbb27de284a386c9d1198a29f21c4c18f002e26740d189e111fa068c29581a728de1544406920f0e1a14ac2a8880d10b6483c0d381a30562242c5159333159a04a433a838893c3068c0d3818f002e267447e852b28de153c406920f13c21c36386928d17f11c36555870d15112786295946f0a9e203c3b5880d14062782515c9d1105229f2501c80d05aa415c55649e1a8de28c4662837f14f9265e4cb8a7c93a7189c31a87050b1e50b2467c73d0d79063e467818f002e250631d821a927314a42958c26919f24e422a88cf002e063c4d48c6d031e067c1a48941190228da4a0c18f002e067ca2e80e71f66144ca818b429273233c00b818f01ce3ecc0cf89a91281233e0c781a3119e005c0c781a3033e24e44d4c0e706ca4a924bac80f12d925ce1a194b892cf0d240144941a8ba535ca6f85510686203c3b589749263) (ReplayFast.packedGroup 6 0x1534406920f19aa03241ad84c6849308f40d38017185508f60c78017047a068c2898c2b0a4e1534407876b1252288a11ec18f003e005c124823c84cb25fc55a42498a26149c2a6880f0ed6203490782490c76099422a897925a63352132c513135628da124c513049211544bc81211246282a124c513156a04845d4423d90fa144c132880f0ed626ac51e418f831e2344124818f0526007c8638017047a09a638a828d0be61884328423d8a2630ac293854d10221d8c40687eb067208645f58137184a2bdc0e58269066a05840ae82f300f604243c8881d1aae4b0c6a485d5037608f415643359c9207ea179c54306d205840ae807b0212355c75486490c8e1d5c2de8d1284d3115417d80c9089e113482c826920c10a4e0d381a3003e3804149801f06721c747b282e1066a04dc1794335802e0544379908685e7144c293854d101a483c482851302422a4a149c01f1c02068c00f801706723d9417082930a26539452c42938a262e0c5fe8a8d08aa238a0c7c249002e0a4c0c78513033e252a0c7c4fb031d0a4e1498e01003d0a4e0d38249002e0a4c28985270a9a20443b1880f0ed6068c25f812129ca4fe44fe811316dd0a4e0d38513034621f431e880d101e483c3b583c105263f2417942498492234419a8249003e431c0ebc1d50dee0ce467c820d06c609ec0b78de303ae0ab433486710b3a119c31b8d1283af049408e858905fa0bea0eac6f7067233e4106836304f605bc6f181d703aa119c2c488ac866b092430b801e849309240608249003e005c19a818f0a26149c2a6880f0ed6203490786dd0192039c66a893e86a71dac4ba8c20866b092400f820b066a1bdc31d871d1eca536c3a782c08493005c1a981a70492067c28984c7954204845c94249971e09242968265110620321a9c01706a6131c1a981a309f7144c293854d101e1dac5e493ef1445131e0d1818f943e063c5e243898e2a43920c7c18f10510d4e1a985130a4e1534407876b071212fe25f89788713144c293854d10221d8c09093f9098e11541c444c78a2604844bb438996e6044c502435386a621f41324353901a203c907876b06a62a049f789d486a7144c1a9845505250d4e296851306a63f24149ca35198a2f6205dc75d29a1007e1498389003e144c00b80bb098e13ec293854d101a206490787432962067c536892f152913ee5b2832910ee30241b887bf241e24340cf8abc898f2344263819f11b1131e28984fb0a4e131c01483270d1d13ee5f0868309f502ee00b801f07120a4c28980bb0a4e1534406920f2962067c56140bb81762d9434a819f10e51a56341832912bd02ee28980bb0a4e1534406920f29621a5408c819f14bd1a5606080bb0a26149c2a6880d241e52c440c87430d1e53440cf875c8d1f067c54240bb81761a0c34784fb1a1a2f8208cc0bb05ae072c9118577041a046404193748d1f217443980e712d11a0e0cf94b689f753443e387bd1116319a149c38914920e2400f801709f60a4c28985270a9a203c3b58389136918a6293858c852728fc5b28293190a1dac407826489f7144c31484fb18e6149c2a6880d241e52c4341868f13b626a4506468f865600a41a18c0e8d07149c2a6880d0f560d142c682f5065628644f2915f1ba6291a2c6c8af0a9913ee27d85270a9a203c3b5858d0686268c50c44fb90ee13ea314c68f18e6292419585130a4e1534407876b03020284406920f29621a5413d8ac317720ce410586830c511a561a2895114911a3e3478a490a26149c4de468f8a262f8451f8cc50ed6203c4b68c668b1b153440c874329a2213450844fb97c21cb451f4389803e144c50088190e8624cc00f838909f6163428984c1033e29aa2c6c513140220643a1945d27f913ee1c4801f002e144c27d893316c513ee3e387bd1401124e16c86ea871313ec00f80170b1a124c28988150d0a19e41c48c0d04062bca1c4c5131402203c3b588150d0a19e46068a1715e60b9433783888927144c2c688150cf2130424980c10d1e080c34a819f14ed1a563b38b148d1f067c56044938a26280440c874306924a4c313868f1112282c24989d88d1f09ec2898a01101e1dac19c87670d1e0b6458a81cb054a04242c58a368d1f0ce45228b270656482c0c081cb05ae04240508e988b1b14ac2c687c70f7a18f64458c648b1b23444448a3c8a9f2c741018c7089f7007c289801709f6280440c8743282613042a7819f1505153e2898a0110321d0ca09850983ca283a27dc4fb08aa319227dc52b0a26153c40c874328262f7a00ac2df0e3200543e287e91f81126620c8ee688b31a149bd43c197064a345394389839623c458582aa86a72dd44a48a0685e727546628a808493067c54d418f88aa308208fc08501ed007e00f819f002e007c0d38c2b186e144c2608aa0803f005c00f811f0492288c00b818e849309249ef82f30782202c407876b12550bce17980e706ca05bc289820b248a30ac405880f0ed633141a98bc885e70e2422c880b101a203c907876b28f613141794459a7be0f062898b4927b632121c4c5131856202c406880f071213ec6f98c368493068c39186030a2652dc28482491016203c4d0858d0ed60f02124cc73296e1c8c3018513049216342a78459135e12644cf458d901e27044dd42498c060e1c18482488a1352dc30185130416)) (q (ReplayFast.packedGroup 6 0x1b86044808500551b7605b8d228d830c4410782628d2b17541364127801e049a347c49d02b91a0e12782008c7b03849f244fb826e13ea2dec15120e516761aa920f10b64cac99980c90252097c71281b48b1b159c1154265822609940ae454f991a10ca289c40d0fed13ee0898dad0cfa14bc132c25d04ca1d7a115c433086a0ea4206802a844b081c1b78795045506d61af8224836706cc0da87b2801b1ccc00644bf8a321232244c2c50471046608c8cf488770d8c529871108761a6c3508633122e1942233c46714a50cee19d83c280b70d1413a805b06dd11663b5835a871f09ec156435b8a2e524219dc5e30bae097a19ac4050ba60ff2076c00f01d9097612e8cc484d319f409b8527240e0e3c3df826589c61d1200fc33508b2007c00b826904ca0cec0cf8c590a4e13ec4c88bf9155a539469a8b030a2222340848b1084cb0994a378269003e533c40c87430b1a28c42258c1c84d309a419a82e705e909a622c801f002e09a425f8c5917f2067c09b848909c6515c1ad8c60897f069c134c459003e005c2a784bf0b1a51bca6788190e8620343d585270a2609a460e45139836144c517458d803e11645fc44bf97ee28b460c8343097e255a2a7c1a328de007c22c8bf929ca2ab2289c34312ad131e1ad84e329c90f062968c7c866b131c0cf946f098e116400f8265299e203c3b581a307820cd2263c4c708b2005c00f8c5917aa069c27d89910a4e2a1c1939457005113ee3f68a96898f116400f801728de3164a67880f0ed61c34a7289e088b3131c0cf8458890715c424144c7803e2ab400f84fb05ea005c263845918b2144c31d8d0d01e2097a289c513241e1efc40694cf28a6239c1a3889485a70d8c1694513a9622e2c3f944fb803e005c2638c590912515ca298a8717a91226a67880d241e1222263c1a708b112fe2948c50890718dc2414459803e28c425f8017003e0bd422c8c590a4e30744ab834512822e8225fc459218d122655694b1183911660d18017003e0bd462c845905aa0ccca378aad0e3a4d440908ba088b351bc00b801f05ea3164a67880f0ed62034907870d024233544c984558192113e31d881e869f14ac1a78685089e138c3f8444d8a2a130217ac01f05ea318a1adc34d0cfa002a17ac01f06b6138c17a844d033e2ab2227ca65026e1162226c017003e316409a84c506aa483c00587bf0cf21a146308bf916622f54a0981a718390dde193882686b7007c00b837706b6316ca67880d241e52c4557819f05e90d6e17a819f003e005c1ad8c5886ef007c63182f5003e005c1bb84c1033e069c54b4377834e306217ad46f05ea007c00b896306ee28b4519852712cd0dde0f28c6285eb007c17a81a318390cd61bb8a1a85eb099400f82f528de533c19a880d101e483c3b58cc5089a2ab4a67880d241e13140908c1f0c062e8a226c70d098a2f5a17ac265003e51bc22782f50dc2130441742f5803e005ca5b946f05ea1134485444f983e130447e444d8a8e1c9c4cc835b89822ab219aca330982274217ad4cf101e1dac406920f132e13145198cc517ad099600b801f18b1097608989948493163c26d86e6831f064c07b41198ef6218c940401f802e007c0c78249023209740cf851304ca144c17a94cf101a483ca5883350c76375c44c433594d60dbc53b42f585ea18ec5b18dd70652393460342f596c60dbc5d7425d8492067c08c8249031e007c00b851304ba09963e387bd12da533c632425d9c02144c12e8baf0a4e1534406920f296229da12ec513068a534412e8121129e297212ec34529a21acc2a78bde823309240c7801f002e0464132819f0a260bd4293854d101a2064907874329620dbc44c8a7706c618ec12f825d01e2061217ac3290a2621f401483471575099608c8249031e005c0cf851316c6149c2a6880d241e52c453541198492067c132818f0a26092400f85270a9a203490794b10232380453b41198a4e1534406920f296220643a187ab068a534419a802905ea2974541811922be2a4a19ac5270a9a203490794b115810996124818f003e005c0cf851304ca38045d742659576231c63242498492063c00f801704ca0cd41ad844d1282282a226c18f0492005c00f8265066a0d6c4a085130a4e24842a6435ba8ba144c314433598ca14a419a8941175d0cd6a2e85130b1909a61a187d91c99092600b801f031e092419a826906b50f0640c87430782285c4c08a0e878320643a1880f0ed60cac6628e4d177d0d6e28985270a9a203490794b1101e1dac4ec920b198a29740848a830cde20e21a9c34529a10996132818e866b007c7008513002e007c0c782490a4e153440c8743101e1dac1328335141633142258b7903ae2e1a19ac5130a4e153440c8743101a1eac1a294d1066a2914507802905ea457c0eb8a16866b144c293895084cb0dac86342498492144c4338265052714a4632426584ca254451e4265868a2eba124cabb072228f211ec13710a9063e0c78017047a0924132819f0a26149c496854c84cb2d240cf8a1f06a63212124c23d002e007c1498c2a847b068c11e8249003e005c38e861702a2099422a9087026e04d45494249847a063c00f8017034e185c43e8c6511162034407920f0ed612244ea8c8514d108f611e819f04910bce1e690a88493092411e81a7003e0a4e2938aa10a26) (q (ReplayFast.packedGroup 6 0x151c0cf80c3061e20d44a08727042e14a451e94bd0a9a203c3b5817f0302042405080f706fe402c8ef82e300e205da1bfc4df07ea08b46de933d0cd20c52187c0e706ca3f447d981470282159c0a680f707c6021c023804505de15dc12d4177842e05dc920430da5fe07c2173c20b067242f2171d00b239610fc8ef42319b4e096a10bcc21146a07946334177888610fc8fc85d7239505361089050829311a499441238aea15c435840b382ee05241ab80a50166048c0a682310ff50536090851501660b9c10b8a17069e2922091c149014a0d5c0bb80b302461c8c4854123829202941ab81770246053210bc72305c60ccc187918c829b2a4c1a78ac282470b9c059c01f092a053409085150246185c0598a4920362912059cced0165048e0a68351026a0484271800b0cea007c24a854702a2048c10b874518f1085e15086de82470ccc1ae871d1b1e4224063870f09be18dc27f8d2725220c5404c8d528167185c16a827b066605b468681231b7202cc14180010f4e085c2bd93890afd053618681a707060532186c37314b90536561814d15810bfe46881ac846304241a88527026a08c20dcc0bf10d105de1ab80a5029205dc0dc8abb05fe20d430b83510a5a1534a0f880d01a60c320dcc1a7029105de1ab814902ee069c0dc82ff85fe145451b849714910bfe1a8852d283e1534a7280d3101a300417f8c6c8373005c19986f706ba1c7429f89111eca1214258861f0ca216ac48f837e82ef05241ab80a5098e1c8c0dc82e3127a0d04561801702ee1352289c64d0c9e142e2f5831489ab14ac26a8aa5156a18bc22b854b101a216c382867510a6297226ad0dd0705131e0a48357014a131c0d383831586235c55a44c7802e069c1c1835d0e3a14fc1b984851eee1c3c25886750c3e19442ee85ab0866028452d86bd109621443b587bd0a9a14a433094c114cd0dce1998372890b0ce490a80bf130a1b02238c49718690ece188830524290e56319826d0be619421c1c51513b10d5e5bc80a50292069c1c18a0b0a2a29dc29694e50a9a20345c3835704f60b544108bb88707069c30b8a0b0a2a260c53b437385c23d92150c135098d0526052801f15f6431a052c1a3014a05245c940a583460292146c57d26c1029605281491791063e1d791ba81f707f407d943482ef13541c140a582ee0524052818f003d029605282d3003e02e6264856706e50296146819f003e068c05c8a230a2a52f4150880d101e20443d587f90ed61d8c39e8181186630945f58b4d1856029433e83610a5204dc8da84a70d7a0aec0b085cd0766165425542a18a2a202c43f854c81d3141424240b98a3e150c1b486f702de4944238840d0816133415083950026003c05c81250752163499e861f0cd203a43128ea90c6e176a1cac3950bf20bea146c28d003d128e09b867d0945121628f884709210dfe28f925108d219c41d38d7526da12420bbc14902ee068c0cf8a2282ef05dc0a4837e8897142c812437f8a2a235c1bf41778292068c612414982ee05245bc4177829205dc1a28515065625940a48bda85fb0ea41d387e282ef067c507414982ee007c0cf814914150b4e071933882930bf40a4832b0a2a0b4c40788190ed61d0c0c0844b01422e1c1b9c69b0f22344c31b86450de619a4109414985fa05241958b8717520d0c24242fd83ca2ee2169c5150a9a202c2948ba483ab17a408e81051b5d05de0bb81d5003d09a60e5801c83ab075417e8373033e28dc51e82690c4602fc70e89e284d314a41a2945d13f2537c014837104ce081c28884e709c613a43df82690f661e5c3fc8a1704e60b4c33a943d087e10f497142d38f22344c1698645027e05142c64373868a067c00b863f28ba0dcc00b84858a52067ca6f802908ae525c266847086e7067c51b42fd85fa0cac28a834512ca0cac28a83450052149c63242fd83aa0d1400b82fd103a18dc3c88699062a19d4195936502bd0bf60ea82fd0cea1a7c3838699002e0c5419583452882057a17ec1d51a26191400b85150a861bdc1a2816f2972028421992510752144a0eac6b306d6151c39381d505ea0ce43119501242a194410785cf0c8107560cf945d03aa0bf413389f885fb0d141b987bf10b628dc70a8a4883ab51740ea852b0a5231b20eac34512b905de2428176831f150c1b480bf0c46007470e86dd03aa18fc17e801b1b7a17a4047818e8c7f02fc4924485803e0a34242819f1489132609f85e882930da43518149115912164ad852918d511c62a186f702de4944206840b08d2227431287f700ee18fc17cc12505f10a3614687150be611b630f865082ef007c24280bf06720dac2a38623242a37ac36e8985062e0c44107820d0d8e19042ea85d70b9e1944393847102ee11b417ec2fd01ee39dc0ce446d8cde11b408e86d51b5d11c61f18395099211c417e46c7aa023d6439385eb0d8e1b4c826826c8bf317a417e4485833e12144fc8a490e8228da242d45d003e12145b687010c5e2d82242c5f918f20dbc3e387bd10160d1413384850a2a0424399834518ce14a494245f986de1f1c3de85f88e9f14545074745869e3032399c66f24a91b6e05f86230db51a861a38c2c8d371a8434d8719862a1bca386c35124ad1bfe31d864e8de710cc93783a70dfd1bb618390f08dd7447479c46e780a60eaa076c01101d9) (ReplayFast.packedGroup 6 0xc1c09a92ef1c1219d4313938b0a2513261be8527064e2a1c52489d92556189c51b862f0436282a1c4c37d0712069c5228a492036131e0d189d887130e240cf844b093730dc5438ac28897112c550901b1865112e54388c515810e261be8a23148a231452442138e2a375c1c48691089618cc6f5858f04260c5219dc6231e321b6a07dc0270bfa0b7c0fe80fb191a53d20c2c1851179063e6098c250676063c6154471954a2ad419d818f15750d2e4528b9506962fb2222c471184509e62968347288d034638b844501a2033427887390936195413c4491837251ba21bc623003a10dc05f9094844b099c112422b8a3e08aa246c51f0b19120e29791b48903010c99044758c3e1ffa21bc6db086d0c3e1a3830e85cf02dc173444b8af6120a059c287016510be0a088a2804b0094086429195ca0d5c1488ae8885b10b4a2682271ef110b687686c922a9109e29684810a990dfe1a28a7686b30cb413a8bea861f0d541a88b9485ff1c5431d874d0d12144a157c7690ed60abca5542f984ea1d42176c39d04bd0abe907885b0f49063e22b818e8543139c274805a85230d440698457118509f64588790846330dc7408bea840b125c61241db8a1a112a0eacc2b18660a845f5413d985604f45f541978c2a000c15e418195262b0c5328aba82a71c549e2414988e60af2072c52d131100562a1861c801b151c14380b3002a003400f82ff0672082c1ac868d017e5324483400d803e2bec0a981a7029214b414380b30666180c006863b0e3a22044ce83731eca185ca6d84fd09e613fc6a486ff0ba24dc4979839f25221244050810901ca036e5228a17054228f2006c149050e02cc1ac83330c06003413d82d5013e036c28a8a451492406c9d18821106a09f44068551146e115ca4b839f099a060206dc2d504f614b4199854d101a203c82b876b14922db42a5810926ce438c334839d1076097c09480c9031500360a482870166180c0cb851501b60a1c0598603032e14541ac800c832f29145248913142d060618786e111210036296816929ca15346068a17181e30044a9880d101e0cc4a0b86f506aa1dac1028db5283e1fc42a5810b0f6604c40668677022200320a4c1a7002a0a1c059860315820e0c0c08ac30c761c744ce814929b6153433a86ff102217744674181802a29ac4ec833107060a1c059860315820d64199852b27c61534549880f04f60b543b5854b0302042405093670506438c3348001073a4a6c045927b01ba097c2bf883b01e61a942a48683250d054e00a90c681cb14549ed817c81630394421409f8422038420680b1013d053651e8cf5142d0526293887c81b753945a240c38a924a1a00ac01f050e02cc061801480b3136c9314015803e0a1c059851f08260164404866f06ca05bc00a82d905ca039c0a4815306fe036c0ce84fd0a021adc0a6848d027e2274148936d073e0e049c586cf09aa10b407b800503b60bb20a6c6e30da21b94328946d0629036e0b783650cde0b9416c80e70292054c1bf825b063e516c2e286b701ee065c06d813f084a11e209fc51f29ce53bc264842e81b71b8c3728475084e194200ac2870166016433780db055e075407384c7067600542f4814d010601e200ac0e70bfa00541b2937904b619bc18482a90b8a080206dc2870166147c02c866f06ca039c06d819d09fa04fca35823083b7133c17c41458c8e477a09fc2870166016407383650cde04fc06d819d028a4eec118414589fe2404a5a8e2c81b70a1c059805906ca19bc073813f03b620240a4937904b60c2406d8da704fa43241548145192a438473b886b05f2229c267c45716291326235831489034d74407445d873e0fea1bfc51f051e0a6c2d98c9508ba12420a9c51f075204940a992fd09210bb67fd91d723ba0bb47d180910b2a181a17cc2f915fd0afe29582be83b7039c13d84c903b605360a6802a827f04fc12d4149899e05240bb41d58cde0d940b78541099e204c0ea803309020dfc92844d58d9623b2263c2e50bfa0234100431787ae471217ccaed069e2c1a0eec4f5261905de07383651fa2051c0a083e3029b159c0a641458246365418b827f1c52098206dc3170612036a09fc31706124cda06dd4871b29016600f82870166039c02c82b10afa37f40bb849506ca061c11f80db201604fc0ce84fd115a097c88f863919ca4e2417194e7073e0cea09fc4c901ce05142b3814d05f2162206dc2870166039c02c813f0afa05dc29384950a8e036c26f413f827e131a06dc51f073e176c235866909220424a3686750aea030c0d1819f01ce37f41b28d8b01b6067427f92910142097c31381b7297d036e9b7823080b315f414380b301ce37f40bb8495030e05bc11f85470d5651b42ed84df00660cec8ef91fb201613548e582e3032e054c2e4806501b61d6c3ed805903ba0edc07a8e7700de47cc9578105011e17bc15e86f28bb708b418a87ff0f6915f62a38287016625040d187268aef51b4136454b866214540bf4059a0163d1c02c91cb05c653dc2e483b689ab12542a384d4898f0b5c7e0413f8f8a051416b813f0422131c01544d589be42248e5849d23f5131e0e793350aed121619d91ba82ef068c0bb42fd88d205bc28f867f08160bf2187c4cd25760524187437f881a0f8a187c11d0055085e199893082ef007c14380b301ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2c5068bab0a2a4fbc29493da817b009c0d180bd0a56009c05280b301960c9ca0992ab0f8218bc3b593ef146d03ee3c3864a8197032c29588bb0a99032e406880f1032216c3b587431c2a4fbca098a1c818b068c01340bd804e068c0058027014a02cc05e83530f821dac9f78a48817b002c01380a5144a24e463e40b3833e009e0138a77004e02cc54180c5017a009c4ec8ab503d24fba062c0b3004e2a0c05e852b004e03140d38aa0818b0c9c26792aa817b009c05dc00b1585009e01383570a5a31f40138a0b004e0d5c00f800b00b62ebc00a80bd01761efc3e3920f0f7a2ea40c28550817b069c5c940278166009c28a80bd092e2f6c1978113084d02f601380b300162f949f7897d0ed1009e01380bd092e28da05ec0270053002c524402786a214b40b480b3003e002c0d380bd004e1bd424b805b184a31945ed89a508d20c9c05d93150f7e1a1c95594471802216c0948131025618b431580cb049a2b343d9867504ee00a45b081bf044a1854a7a8deb191211fc3768ada8053216c5668675003e02f4311833d076622d2013c1a706a214b4059800b186e2f941938955288d005605e8014802f0d5c63e89fe8017003400580171282029200bc00b1506016c062801f024214b4005801700522f7c01387b702aa25ec5df40c580160d5c541812100b6007c005802917be14fc5ed87e1167e188c00e86db01f6031467e94f5039a1604106847f00ee0b42090c00b002e2f22014ca830722283a00ad291081a05da005c015033e00a40058015003e048405e853f0c3a1a7c34c871882430484a6887bf241e0c9ca6f801f017a14fc0b686f708d249442068177030a2ad4296827912f61a1c0648c01025223fc41589090c6e492403880f6830b115c5ce8fc9154905de95d84cd073e0e34370889105a104861a3837e805300540cf800b002a0484014801f017a0c9c13c80c90c760612090c00b031604840bb418b975e2a1c53b4121868a53443df920f024105de55a8a8718c904867e4802980b62aea005c017002a002c014819f154100a629f80170a5a00a45c987b7024219d430e4029802a007c29f816d002e1bdc9288c25081a3f24907880d0aa2115c60992bb099a0e7c16888f91121002e00b800b1855005600f805b03aa062c0b7853f0dee494400a840d05fa2ca400f4015831605bc0db805b03aa14fc00b88e5003e1bdc28f84690fae49442058029002a039c0bb862505f6004c00784b527e61232014c1db13f228dc5058a170a520d14150802883b714543968c7d0a5223520eaca3d052631f20dbc017144631f40c7c5291849062e8638017834e00340d1871d002e23840c5805b17bd062e38e863b278a14943a6867511c2007c02d864d0c3e18644478abb18fa205c50a401783161d3c0c7871d00b62a0400b8a4e831f007c02d83570e3a063c9de8017096211d4148418f86a224ec5ec418b80b6062c55d871d002e29720c5c71d00b60d7429683c1031620ac29f80170e1e19d440b89dc8317281c41a8943146905363b588868243205c5f54017a77a005c258811f8bee11b208dc8b90a1d0456079800481f723741d986db003a073413140db862a0e5432640c785ee1e4204fc6370c9d02662fd80bd0f3e0e7c26d929108ba01c4454934080b70264005805b001a007c541809f141e069c5e48dc116060c943e9409f826a003428a94e50242062c5df845506ad0266005800d0132069c5e4800b00b600342938a8317ca04d4a5884c11c121ddc90784e30ffa20342508551087a2f6a04cc00b00b600345418a0f089a2f9202dc00b014a2504005800d033e068c5e4850917c9002e143801f01f6026405e81a7033e002c38a82ff0676016c5c98aa1184a2d341a8812102d23f24273877504260d6202dc527064e2a1c53b8a6b068a00a427384e900b6084c549400b892a03ec04c81a7003e02f42a3800b013e2a1c0ea869b0c3a13fc94884df031d027e00f80fb001618ec04f8367092a02640cf80bd050e031c1cf8dbd2522141427f93c50e2608cc99e85930236047a063c54709be11c2005c099034e007c0cf85230a4e031c5c98aa118660d4409081350fe60adc27187790eee483c084811500161e643b187fd101a15bc6128161094215445a680d3087a081c41b8254818f03ec04c801f033e02f42938327150e2b0453b83450c52537ca6884e30f7e1fe42518a9306c61a6c55a8457154a36f494884ff128d026624a80fb050e007c04c837d13b205a409a8a8714461c7406382ff08420cec5058151142e05344fc83511b220be2063c49501f602641be89d9150e288c51b871d003e036c0638a0b0e9a113c078869a818f1c741ae8135003e149c1a881210e1a138c3bb800b0ec61ff433a81610942031c387807b075a0ebc27f9497073e0ffc3218d268133068c07d894101f60df44728a23003e28dc1b4816f0dee0a1c50583450c52537ca6884e709d2115c3e0949709220cfc4fc832d04e6076c19192910132349a07dc387034e067c24d801f070e08141c481a7050e0d3c0db8beb01f62bda0dbc34f003e0e1c102819f07120a1c1938a87104e2a4c07d81b6840b0e1c0d384c9093613241c381a709aa2e4c1028aa089ab13242938327150e4aac53b84cf8c5e2ad2264c19f070f0df41c4801f0992288c3918a49069e285c0d1838713b2) (ReplayFast.packedGroup 6 0x5360058b68827b002c5b3412180162c8a08ec00b13e9045e0058a40821f002c58041078016117a072c00b18d103860058abe81a7002c62340d1801631da065c00b189103160058bce817b002c5cd40bba5ce123a03bd3d122d1005e0058c31002e01dc2658c2a80ef002c61880bb017a08c400580bd17d60d3424a813d0a66005c0628c1318621c6c3f987770ffa53c403b40bd818a304ca78800b186214cc00b80bd0e42179c61b81350f9a01da05ecc25001604d42998017186202f461b871b051201dc5c988030efa1c3205ecc330f9a02f203bc00b1862129c33a84d9186619e433e8c3714a62faa00bc00b01962a846188017183a065461b835500ee30ac612852f018a304c1d781a914461fcc09a87770ffa128435c84a709c630cc33a868529c61c845f584931791005e0658aa100ee30ac0628c13184a0ebc2298017090a2e4a03bc00b01a230c40d48a23018a304c28c84690102122c32f8109043a01dc05080f5001a17743698c3301a6307428b817d0d7e1db2069c00b1862034410e80c5182601dc07a800d0c8e028428c8469091604240d48a23034a2a8429d80bf184a52f429b817b0ed2483c644928d186e23fc5f54077801630c4068851908d2122c0d28aa10a76031460980d3086210cc612840d08164fcc03b80e509860f1c998924b001a011445b40d3801630c410e80d10a3211a424581a914460694550853b018a304c60e85170e3630dc64485450ed219246428cc5001a2d345e488f9008a023c08e8271244503460058469186214640d48a23034a2a8429d80c501a20284078804f006603841d38425085630940b88e891a3e159c22180d300ee3ab431a8b9281c3002c618821d08d214ec60e83ab0a2e16d4909810902fa1da4644871b186d0346005846918620694550853b018a00cc0708053184a03441d5810700ee039426183c7020249242468da5057903960058c31034a2a8433a86250d1630dc6198497122633345c98beb01920d7c352869d022d01de0058c310a76039403b41078b0615ec30c86f281cb189434588ab186e30cc4898bea81a3002c618851927e616e406840e1984a002c61881a51542087490981a9144603840898bc90cde30cc0058c310e3630dc24b891317262fac3498af681c3002c61892130b6a031410e803308d214640d28aa10a7635348198f6301c20af461284d30e3630cc61b849712262e4c5f58e6b01a240ac14e8c8c81c3002c6188519182630741d5841913ce40ec777864907c240e2068c42d04722d32062c00b186202ec0628c2b01c2039461b40c58016034461884d3018903860058355184a14dc61880c509ba17ec0d487f314461dd43bc87770ef61dac39f876310c603845c980d30c5e427427c867517d6041c5e48cc502261394347845081c3135c39085fb0d5208b44e940c5801630c426b80e5186e309461980c51446043c615853b08d2322424b89130ebe1da45c98beb0242053406480f301c2333433a891d116e0e9420285ff15ed0536176800b186214ec34e891d28da04a45e4832f022605ec9c7815a8243002c61884d70bea0e8c202808d15ed045e1ce838104c1043e61980e5203630da072c00b0fbe30c2068c00b0a3230c2065c00b034a30c2062c00b035230c205ec1350d7102ee0d28aa081671be437d826c814b0c147df409986f2088c1138f7080b700d42cb8320804f1ce43fa401f8cda2ed200bc5331f9210241d7845301a6493a00ac707042a1892006c6eb001a475c1ee91a6801b0f84a49400b801a016c0d18017003e016c04c80150a2a059c013823f00162a0c5f28b3f0a5a0cc45ed82af02fe5304088810b017626ca02dc017016626a400a8515004e002c5f2805b190e2f240aa9503177d016e02d81e5178900560138015141d026605f878c805318642a94027804e14ac63e8029002a131c01480270a56005400b88e5017a039c04c88bb0a424aaa04cc027002a23944138a22804f026400580270a2a4fbc3b587c1101e15342948c031302063c0d180e48053026400f80150a5a00a40528a17069e53fc0d08a3d0212483c95d880d146e090451440a58a5a05a400b823f0a2a0cbc213854d022e043c406880f01760532014c015078200a204cc0990a5631f405240bb90b6483c37a835526564ccc9df8acd03660342052c0a50176068c05ec01513b102ee00b80a501324e8c00a89e2814b026400a8017017a02ec6438383014902f602d8099002a20d41bb8a1e8177005486b40b3802a431a052c377139d0266013832f0a2a005c00593ef02261dac213880f0a9a14a404c8c87156d026600582be804f00a400ac19f004e0034541801700160bd402d8099004e00345ef8bdb002a079c5e8880d04810266013800d00162f92013c19f00160bd401380a528261f1c3de805b01322ad455d801504822a92052c0bb0133009c19380170d02002c17a8027064e50043e387bd01320054005855118da115c62740998016009c5438c72804f069c00582f5004e02646098c2508ae1544406920f033e029455081a117d5009e0cf8c33004e002c17a8aa1089611ec6158beb184a029400a880d0482304a052c017004e14ac0cf859d1541009e00581a7186d005e06280bd004e029405980cb002e504c3e0876b27de282a00bc0cb0a5602cc05e8016819702cc05e8027014a)) (q (ReplayFast.packedGroup 6 0x41aa036c03102fa005c03680d0812b080c0d6406d9ca2483c3df813306860dc47408e09065205ec313814d0cce237a018c17d036e00c448980d0806306dc0be8133002e0d0c0c4823f278a23843a6852502f619d4072928d056e1f3c8e887790eee13bc23283010ec61ebc3fe81610576129c24180310762035c03680cd0129062600b81cd040e1efc1b78189029a0cac468818e8313062400b415d90921d7c0ae8161021201ec15681ff0cbe1aea0c4c1cd02fa0d0c0e7415b802e0554193817d04ea04cc1a1819929a21a1c0ad87bf09da06240e64199802e0554193817d262a03420a3c147002e05f40cc81b70e2a034498a8e8106560c9c0bd818f21ba05520ccc17d028e005c359872702b607340cc81d183d205320ccc01702fa1acc393815b039a0d0c0cc81cf998203920ccc32b064e063c468815482b7056c1948e010299056e4bd853701c9051e38e872301a205f448981b6824b51840a3815b1e65037677a82231de1011609a81371515007e0d58121034e063c00f8155008a19d40d180e127460344351817b026a02da022c1ab008a0b6c09040c381ea12043a94045835601143c98120808b0d7c022877081630264853405186be4a3a022c1ab06be0f1412d80f30242191c100401f8afe01440d581a312160b5413d83330fce0d7c75d80b10186007c7dc90a50a920a9c38387230c8e1a9c100857503c1007e1af8ebb04f61a7425e84b5073a191c00f80f3008a096c10888b6803f007c2dc8486818709ec16a81a300a20494058c5d50d4a4a6c96c405183460b5419987e706be15fc02885d504be03cc2e880c280a30ccc13d857f05aa0aa432b90e300a20d7c06e83810162096a061c27b0d4a3aec10080c2824b09ec16a929b06660d7c0cc827b05aa4a6c0d1835f0c7a4b6409288b6803f100400f419980a20a0c15490e30ac219a406e41858c4e18ec068887901c905e620b817925ca06120bfc17f083d062e2e3932682ff02040299212815f0cac057416d953e11145c84167a11a3d2c0ac904082b70f547a0414787c20c5a0a0ca5115ae2bd424b8af8827b0bc419c838e823b1524984410f821e229c2f88944822f45b48c084171f21043e453810f07ba0f3c79a410f9e560f5c8ca40eb9932433445f40e3863a0e12062c32b1b8102f633c80bb8692384205bc26509c2097205ac7bf08d2132c64440af833e063a03bc0771396069408e4077823a01dc0d589ea80ef02bc4fb80b513f6406c4f9811d099601da05ac11d0e36047403b80af099627dc4f889f3068e047409a94b10eee1dec3fe886324d227ec26b89ed090619d433e8a5313d102be03b84d9023901de03b89eb068e0474a2e8dc106e227cc3df853b08d2322415989fa80ef06ac08e40518636000415240158bfe0802005c3690a82067c0d1816f0f72002c0ce814702820054689827d0c3a087c31b863300a201dc09081ff01ea08ac0754077824201dc07b820108c20a54175407781ea011c03b80af191a10cc05e40af83a2066203bd3cb0b6e15da028c541002a344c3198637043e09f41b4800b033a05040a3812903461ee40cf87e5015e06f407b807b008e09c405a842f0476141427b8307064a0ce417592e700a209b40f1865d011a197c92487bb02c21d843d481a100ee26b422980e480ef05fc14580c480a316e45aa401586d21504005819d0282051c0cf84b500ee207407187e5116602bc0878015130a07642db80ba802b038c45987e500ee20741b485410016067425a8699028e1ee437b816f0c4a005410783e3016e184c0288673294d043e93285b90029038e1b48541001606740a3814101c61a7c34c81a10ace0c5411540e38346067c07140eb8342038e0c7814d0a2e02a40b8897302f902f60d0818f029a02a40b8840f0bc901de1b485410016067425a83cb0252068c3dc863b0e0e18cc312807705d60bbc2fb81d10fca07fc03d808d01be19442d7848f0212056c3b187c3255e05340b6836f017901de31986250e0e0da42a0800b033a12d41e5807701be038c1fd86510b5e10a4a7e40e38bee16a42fa94fc80ef18cc312870706d21504005819d096a0f2c06f83fd003e17dc087807723bd037e2d585b10ca1007ea458201021d002e3dc83690a8203cc0718ea9043e1a6406f800b103a18cc312824f0bea16ac08790b9113d002e3dc80e3043e037c34c867506d2150475487070c9204842ee819301e203cc07381a3033e07ec2ff90b9088e1bcc3dd801f043203ac005918a81d703ac46490ff1efe440446d8f0a81d73c548938f8311b644a2005d1831f2645e48b78f2107ae00ec00540e383261f7407987b901be080409040df8326068c07980df01c60bac17780eb03fe0a3c14d81cf278600aa075c1a305de1a7c34c8675033e03c407385dd03ea17dc3f286250c662074324801f8de603ac0c58167022e007c09e40eb802e0794a2e815e816f0ce4191859101d602dc10642138c9619340fa85ad0dad08361838e94840f483c7e480e4840b162c0d041e98fc203920f3c3dd0017002c40d41e580162e120edc00b131d0756005923c839b002c5d941bf8016116a0dbc00b18e906860058c5e831f002c521418b801631720c2c00b08c505fe0058bf082fb002c605417b801631ba0bbc00b153905c60058c3082db002c6084167801630ba0aac00b17c5) (q (ReplayFast.packedGroup 6 0xabe23c81a18ae2068400c9248855300343248432854f3a241018ea4854b469479f822523c509f60d7822900ee028c085872881b71c6c06d426785d616f2117cf43042a471a0ebc20d20f507568fe90cd0ac611020d6c1ad040a085479741ad9e6e087c8cc4187843e46a208bc59f0b4a467a074c117030e03a20d0c573074e10420cec3e708fe01741e441779f5647b420c91d682eb3ce424c8f4282c7477c8d6821f043608147a391f31ee6472a05cd1392292087c78b40b7817202da0b0cd1b295d031e0708dc102f502e60a381ac816f0d8c0c780b9035a150c7318171039a05541a28161105620743c880c701ca05ec0ba8675016e04a40ce80f301e21a6c06f81a101ce17d40eb416185a6044c73194d103120b243e180a103aa1d8c3eb869b1a2609f40b18dbd00f6137c0b040b9831e05dc00b81ad05a605340e68267068a489405c81a083af088c0be84df237505de152822f03ae05da152c1cd031e0cac1a281d7039e0382150d17f053b459c103917285373cfc10691c2852b0c149b94293887a10fc7f642918b2e00ec0e941758c6605d2147c0df29510a2e7fd8ff7041e4012144c4670c662212141d0cd01cd062e22185c70316094442240b580ca10fc13980b484f314ec9284277817a1d1a139d2ad037d034e1a880d284cb41bc8ba849d230d08d608489de841709ec19c94c904160b9c84a835f0b6608d20c4c32b0f41014e00680530311098e37886ef04aa193a130c7230d52137443792890c1209541c5401585ae0052127cfd7049e12fa12ac6570d29093e2ea876e8483012402e423d98da0a245d440098a32002211dc20f040e468a119c339047506fe1e681be84630f341cb422d879a0e62115c3cd076d02d61e683b480ff01fc05a422587be02d2111c4530169087e1ee80b484370f6c05a407d80fa02d210bc3d9016908561eb80b4841f0f5405a420d87a602d2103c3d1016908161e780b484070f8405a40e3863e038a0bcc3db02f1079e01a81e6802b023400a418b80c6062a100d44f069507a638d88be812b40d404a8f6083cb4364a6c800c824f16ac373401b8036049a0f1d31708d223ca0f0c2190a9e02c20ecc2230b3e090c135879d0f3620b43e482cc83a3358c17541bb828617a20dbc4b709760af20ccc087010600aa009c0130036023a0c8c2c51231062636c906e801b003420280b4830f10646f74185801e004c19b417d875e02d207dc78901f5058632390a30249057678d906b02b2409a0adc73702b63dd41118f9e82b7088411390d282a711bc18a41258806049405a4147834a067c0d1836504360dec105817128ba0612087c2bd24b903a608b8f8d082a3e3a073c3ff021e02d2065c4a709d6129205ac0b50196304a06dc69b14a5034e08982b6819706ac06940b5816a034c0d4921b034a036c38d821d154a1a8462140b5816a039c5ce80d301b61c6c29e86f71896099c5a98b0501962fcc08880e90c9e03343288637187618543108439187e000c0a386250e12196462181a5154a23045e885190672038c6a9414781a606a4514871b0a7a1e443878aa506223f243ba876b0b160d6c050922302262f42074c0d30e3604440658bf3035228a429e80e90f221c3c3858c3f154a0c1418886431f92485411d87751876028422c41118c3618cc32640e98cea17dc2f780d304da18940dd8657188606945528cf526021ddc5e887630672072c7378dac81971c6c29e843a816b02d4069872101960fcc06940e781a60a2406dc0b5189d032e10e80ca819b188c32840b581b6033406981a901a614ec51480b51111033606680db81a6069455240d7832243f2066cc4301a603346e040cb988a035c51480db182a032c062860a81b706ac06540d78352032a066c1a9243502f627a94e8815f14ec283409588361064817406d8a6202f202ed507075500c603a90a2801705f403681710062038402e800b02f604dc0cf818f012a034434280af016e0552057c17d031e18340db866f01ae4a04066886506ca1d0c05740d78c4e086c0e6862f01c903360be8137109e4a04139886110ca1d8c3a180af01ce096c18481210bfa0b9410082a900f63b0a057c1cd02420dbc6e9814c812b05f40bd813702de0d0c2a18369103a1e446fe86330c6e039433a81cd024202bc11e82b902aa09cc066814d012a374c0e583390ff205740db40cd82fa0d0c0bd86f704ce0dbc91287c303421d8c28f80cd1a921ab46d687830cd2042407440cd9b0e036a057c13702421eb43d887af0ed620043e1836f029a02540aa811309f6081419d81b6812b072c3b2848301a5002e01880e1033e00c4070806d031e002c04a81710656061410d409581ca034429a8171065620140e6405d80da00c4070809501a2002c036803101c202540688715036e05f40b8834302f602bc09b867d033e063c72693f102be1efc3e185c30ff21d8c39e8dad02c20d84088805d0b2a12ac24180e4812b067c072853502e2063c19592ab0c4e18bc10d81cc80db00c40d180e08063051c018817d00da05540d3818f01ca044c571406d824205f41a682e1042e0dcc0e680d10a7239443bd886300da06dc33d909d01c901b62fe866f0dd2193a018c147030e005c0be813302b600c4036812105ca03340e6809503a1033631d889302a61d34072858502f6054425c80d3075e) (ReplayFast.packedGroup 6 0x13632386431bd60be2017c07524a601d407f801f0056002417b8ca7194a00ac3c3864b08d20af200fc02f00fa007c101805f0bc603c403a80ff011600ac004878722a647bc7d591191d4e01340db91ec80bf00bc2f188070629007e03e80f1005e01d404580ff00563a2c8a48fa323b6443c02691d90b62007c47586e7084609e42f1401fa3b23a2c0788075011600ac2f1821d036e007a017c02f042a03c47d1812501da08548a491d900be443c026814523b503b632491de805f04948dd802f045e19248e5402f824a450430a80f11f3a00bc01580d10202191c17081a91bd61eec0e290cf01da08fc3614101a28203c47ce82272392505488640d59e723c5c7a18f451e6610f408387ef1066091478740818b4a088409e402b810200ac06c816280ff01fc095812d061901fe0d8873510e21e3c3ac81f102660352015c02b066e040407a80f105ee083417c85d30c92191c11d8fdb00fd040607a81e504190206040802a8173090c04880630172043411086c31192467c32191a08173090c0e181f7008e0864984826b20ee04e43cd402b801a05ec038802b01f61e2400f864e805705ec006807101ea16840f290c30a0a13fc20684c3028e490c4f38101005501fe05c807f0426091c8838f29235601f40c5804d1fe203c47cb4213821a084c1984247843e3c3c7a2818b21723baa03fc07f0d8508ee8d481fb8572476203fc07f00823ca2040c5d305c2031ca6c82f7043a0c1c040832905a216a43008f730f0e078c11d801b27ee0b5c0fd423b86520204151801a83d704dc09989d483a341e41029086838b037c1d5416780f640dc1018166834b0874929419d8e0606720bac175034a086c10291cc834b465c10791b0830b44dc89d820f226905de89f8207226d05d68f0823b2381014e88582072209007e0298649003d014e0bb8649018205d40298649029a0694060889b215a430c0e6828d08d20ca498b9469053e07f4a7d41778c92030486c817480a7192406080530ae216c4856800c827b105c3a540538c9203040d581cd02fe014c59d83c280a7436400687bb1de649740ff818500a604f40e841758012003200fc0c102f6226c00f41279f3a083c7d540d98182031c06c820d024a1eec86081270c9200b4027842d04722d640ba807d02ee3e8c086903323b2071413e877e82ef08bc10a84191f39036606080f501b207ac0bd87bb00924974216823916b205dc1078f9d0832471a0f5c0d901e603d40608c910c8e07ac324854504be3f6c5cf40d981e603d4060914923763e8c7fd806501220a9c64886472336091c8ed844901b21d6441693850c920b32153cffb229205ec8eb87bb021a4eac3bf87c9265a443a0d0c1eb0675002600482a70f0d0026335803308d20bdc170819f0a1e06841d586e7001e002219dc17d23750cde0a384330862192427f81a8823b034408e420d841a0cdc79482051e650cde1068215043e464a199c06120ed00261708009033e00444504173828e05cc91341718b5e05c2194c4690649060e194818306290cc68be9169043e3c7a197d1ef23b6083c8e4417b82f6466c8c9820f234d05ee0bd91bb040e475a0bdc20504364712005c17b00150cb643d800a833b067400542bb8576002a06dc0db00150b4e169800a85730ae4005424f849e002a120c24100150ca6a76800a84ef09dc00542898512002a130c26100150c9e3a3800a8013002400543259fae002a13cc279001508f611e800a864312fc00541e983d2002a0c2c185001502f605e800a80bb0174005417f82fe002a057c0af001503ae075800a84130824005431f8aca002a18dc86f00150c5e20e800a862b1cac00543098e62002a183c4d300150c16256800a86031aa40054195832a002a10ec21d00150bfe2ef800a8103020400542fda426002a17dd4eb00150be6513800a85ef14ec00542f58996002a176c4d900150b9e26b800a85cb134400542e18a32002a168c71b0015073e29e800a839b1c8400541ab8e4a002a0d4c55f001506962ad800a82ab1564005414d8aae002a0a3c51b001504862aa800a81cb00cc0a440e18356002a069c781001503460d2800a818f06a400540c18aba002a05bd07720f6081c841401f80161574092400b8016051c05b80c1003e031a05bc0c1016e051c4c580d2818f038406881cd092e0392060c017016f0dac090814701c20d1c00580b7029a0ca406381cf0f6e073205bc36b001602dc0a380e1068e030446881cd02aa0b440e742db841e454a04fc5ef013d0b5606f9476854f003c860429b9ea6479c10a91d28243002c06880e50536051c0708497039a1a4c090429b81ca03440a380e10536055416880d1028e038434080168537125c0e64273895e1bca0a3c1470015098e1028efa835b09cc11541a7a30a083c8ba41a38c9606d4320419f854e32920c7c1ad053505ee28d83f707f2157c07a84ff247d05c63298262828f068c0a3819f016d051e0d1819f028e03440b8818f0656039443c862f0399034e0bd80e1001605c430b801f034e05540e680d3031d0b4e28c84d708fe11cc23e947e85a30c9c0b842cda3b246a410291c6857f106c114c22916b10a6e14d91a4848b181412285c70c6108368cd8f39041a46ea0c4c0a10212062215dd13d0aba44e215cc21f1ea615747a142b7953604cc5f442b38dce)))) (q (q (ReplayFast.packedGroup 6 0x47402980e105da01f40278ffd237a019405b914a809f0bb417385a70d9a180459d8e73122a0c44027403981820bb417a82e700fe01c407a80f30ca219342e786010b5a240c08a802516b251640548f951fde441401c80b8815302a415f8f9b1eb607bc7c040a9a37e3ffc0f7911280ff015c17382f5018201c407a80f3023a014c054914b20c23f847c3913721f244fc321809100761734181807e81530bb402982e705ea047407980f5018201c402b80b70b4e190c30083030b76445c18f908720063ea404880a8816f420c7fe8fa5233a46f488885cd0122090c054c03b00fd01f607a80f301c24e04178807d022a3e3c7f4916722e6198c880407180e202a2029c0c101c20bb417385dd0ca2193c07d889b00a60bc441f829c80a71774060864f0ca20b9c17a80fb023a226c05b82ed00a6023c038831f0203081c8e140fd9f5224dc2b64053850e0384007802d008e02a408a81c70efe0a743e482ef05624bd402940fb8182177432880d105ea0b9c072847f24ba03b62a4903681cb0a0c32740b785ce20fc05b40d980e2069206ac0d5024203041d3847305da0b9c17086010b9e193430a842300061e8a06ac2e701820484328861500060392069c0d3040a086c8bb40d3a2d6083c8b240c586160ab2054c0fd261e193a03ec2f1225101d60608650803302a403a821523b2006403e40a9803246fc117807d81820a6a03ac0191e7a08bc0608f5280bb06bc08580a901461cd43c281c88033006402e80c103f5017600c82b923cd006603a807d00ba00640049525211611fc0ac903e8033017400c807501aa04ec2e994d921720bd413c8425043a191c88d900723ea4764a918fac80bb01d48d794d900fa467c17a8186803301d406a807d027600448d794d90f0e00648cf8187018a104430780d2802319ac17b82b300ba00440079249046e15c423b817e81ab3ae472d85ab0f15034e8cf8187019f030432640c582760554254407d80ea3cb47a485ab0ba601f413783aa80fb051c2e98caf0276536485c82f71e223bb417a8279084a3cf40d48ee90c8e02442b48f4c80eb01d4796800905ea3c4479e82ed08fa3d3c2f18eed2a4a32648668f01019e3d3415a86b504a2110c5ff81d5174d01d600482030182479a02ac07100920672015c1772295007e8e782031e6d00260158009009a015444d86510012015400f90d901b1015606884130012007c01580f500aa13f40e78deb0b6201d40ef80d301aa031403e40d581a6002401580f500aa37ac2d884fd00ea077c20986c500fb0024079801f000a013486c828b01ea01f406a874b04420dd416d914081ab16642d191f081a7002407980f500aa053402691fb01a616fc8f940d3809a002400f90d90516456c1718faf10b2447a062d3890baa031202ac0d100aa031600480f301c2007c86c825f01a606840628fdb1719034e004801f21b20134197828b01a6097c7ed8ba481a7110c22491ba818b0024079825f018e007c86c81a11fb628140628a7080fb049c7d1405580aa0be400480f50c8a07340ca8627018e0384068801f00ea48e411c80d280eb002400f90d9009a069c8be40558c4e0be400480f5018e0384068801f21b200ac041806f032a19140e6807d05de1aac132906f01da035421b8055297a10b403a40d58c4e080406a82b681db07ac50a40d586560dc43df885b03024efc639407d801203d40a38645086a102c0ee81cd032a03cc06380e101a2013406a81a3036a0b3c2b8804f068202940ef842d00ee2b145258ac900fa2b3a06ac1cd0c8a0654313800901ea031c07080d1003e00ac78284af086e0154069c42d00ee52f403a80d31696298c80d8b4e81a71c7c6e08a6c80eb2d745a4887916c9017e1958686809f0bc445682ee809b0024026802b1922051c3218647009e06a2026c00901e6097c070804d0212034400f80fd00be06847ed8a7116062e3202fc00900563244079825f01c20654068801f009a042403d80c71fb6281c5398b8f061e0cac584404d80560024648804d09fa36bc03a805f039a1994285864c80bf002407980e1009a01d4069801f039e03f406a80c700bd03560a6802281a70024079825e80eb013401580091922190c027c0f51bd50136015800919220be407a804d0c920772026c02b001232446d780f305f21b4c323825f01c2031c00f80fd00e9007e004802b05ee013c64880d111f211a43b9803304f2007c0f194a708160132027c2f70056002402782410066051c47c84690ee6143c15e840b0c9603ec12780d280fb52f4660404f85ee031c0158009009211a447c80d1011e00cc00f87bb03fa0b1c19380090056012417b846911f20344019801f07561dcc157401f85ee23e40248173030622dc92540098012013c00f94d9039a01f200fc02b003e03dc004872f01a9013e004802b003e03dc397804f01ab0494866864a809f0024a6c804f00fb477c7a382152395013e00f864704be00ac00f80f7009e4304323800929b2031c07080759fb6065402fc05f175a06845d3405f975e06845028bab0c1a2e32004c02b003e03dc02782f708d2087401980092182191c21580031a3e3a24756818b1bbd00260198125033e10ac004404d8ba21dba017d3710d9e070200fc02f009a036400f8f46809b00bc092801f01e20134092805f0c923d1a02fc41301a9) (ReplayFast.packedGroup 6 0x18402b8b61008a011c23f802508fa517c3568304804b011c23f846b28da195c32d8025018a094a012c04708fe0ab418582bd003200940ad821501b9018600981cf0dee03d40cc871908d605ca02bc02d039e014c0388013023e0a2403d821d062e0344011c15100e20114023802300c211fc0fa8056808b011485a4061804607d477b4053818e28dc0308c6d184a0184038802d016e08f462a83450cda52e43968b6101422f6c170801300a6488c04f811101b609b2030c02d043a034403040798c9e433400f82d5007d018637e806080e300b410e80d1001201ec030c039009b31ac01ec2ed00b20022016c1cd18d60b4401680d100733194636901b156900b601c80c1005a002201cc1ab184900b603d8c6d029a030423480c7146e22243df8c8901a22ad2003c007002600b40fc80390b9e004c2fb80b302420b9c1708647007900e600380130c8e00b40fc82e7031e001c17394d8805b001c17394d9009a173c00380130bee02cc09082e70c8e0b84321802d007200f6860828f08e6003c045811b01ed00b6648803d0059013602680070026190c16985e900c2020c0fb80f5091201c2030c00705a6004c1738647018e00e407f883d26ea25ba026c6430c8e001c1738013243e17dc06885490756063c868802d81ea03cc0028239009a00b47d482bf234900b60168f99040a3e82026d1e723a608148db40078c8e038417080fd0b9e013405e81a90bfe17d4280850301620404177827b000e4dbc161946d04da1844191936d05320c82003c0b101fa191c070804d0bfe040417782e10352140c28085f500f602f42e78115049604245db829f052e0bec1f48007163a09ec2e0806101c203441dc944516060502003c6a7058212bc12b821100f2001a08ac2e107ee411424541018c8e4622058c64701c203f402685ff05e24622038c0b100e103f617685fb009903ee173872e81db110c7f340e9887a11247f440df96c6319455d87e1175d036e0e7831101c6196418240d785a2073c1448e9d16764b4435681e881ab166c4128ab880f70b440e7830880b3073402c81cf0411016602c80d505be01ea06ac1cd251217ec1768171063501ee0e6821d00b2035c00b80d501be036c362805905b22bac0688c73158614cc1a3807a81ab037c02c83010c4e034406b801701aa2aec29c896081ab016406882d901b6035c06f801715d60d24362853114ba01ee089830100b217ec0e682ed026a538c85d851100f606a409280d5006232740da40df818e278a06dc059039a17ec32982ed05fe1a5c1cd80df10d9035e0e682dd25120c6c2d7826080b3073410e8058815f2b0c29b8c6c80b30bb40e680bd0bf6036c09180d1018e0c04329825500b202bc06b40db81b60396070801681b70bfc2fd81cd06d60c0432982ed0dde19bc12482e90bae2532057c2ed039a02f42fd80e10602033431380af01ca005c0748c7318c62b0c52481352962145c12e877501b62f92074c0fb01d203b408c851718b103ee51e811913b103b617680e90266394408c825d0eea31645ef80db8ed6036c2c540e985da2ab455d9281109e217c13a82e10ed62a0c11a858a815f07342fd80cd0602189c07080af17f1036e08480da81cb073410e40af85da02f400b8a93142e303c46c8517015e1da42c58cc502122efc06dc2e113bd02be29c920f10b613140c6849f015e301a06bc1cd25120c0459d8e9d25a21ac42d782fe81ab17ec0e688ef0601034e1958a44817314dc0b040b78a2e3152057c1290cea02ba033d1c3239e086c8cc404f8b7e178495880668047008c02740a9843e086c7a540959e5e080c8d9408fa10e086c846407fa0da41ac1029068809f013c77d4023804641f4101907a808f011c83b81d71df9011e0238215043e41d203ec1d120fd01862e7890e80bb0bdc17281a880af1abc10a815c809f3bfc1078efc807f030402780c1007e081410d91ce809f0c7c08091e2808f098c77c4023842a085c841401f808e007c01182151e95011e8f191c3042e3cfa011c20f003d004e00980d5004500fe18f802ba332083c8d9402385ce0bb4070807d0046013c009804701b60b9c07080c100fa008c015801301a2033401f8ad3028100fe17a807f0026011c060802305da0b9c08e80f301c201f4027864f019a066c08a802b047e18e40da9389267a05d49a2805700c200ac02e803f1f61018607e80b6809f0bbc02782a0804701fc07982e705ea04740098047086601f406080d101c2048417685a70c862ca4366870b04be023c0309445004605b45ca901b171d023e5698061a2a2035c030914680ff01f4060803880fb011c06082f505ce178c06c80f6808f0bd4173804701825364866864e808f03d406082e7031e0354009402b808e00aa038c0e916b101861028ff305763e64884843f0122215a02ec21b041e4662029c6211235013e17780d2808f0614102821b2285004e1738013161a088c58a402d883208a2009c0c1002600b417382f501ca53640608013005a00e6173818e805b004c06080d105ea0b9c23f80ed0389004e06082e705aa0b9c17a80c100e203d4079811d0026031c01c808f268a00b40238115035e013c2448025022e2d6403b8095022607243bf8fa900ba014c7fa80691f75014e05183330836028c0309084809f0b9c01c808f05ea030403880f501e6)) (q (ReplayFast.packedGroup 6 0xfd48d28ea31d4200441728089010a023406880f502aa04840a78fa90042041401f841b0a1e104c9e691e6804b03d401240278b9a4482012c011004a003c1fa82e507f2021406880f3029e00ac07c8065087e076c8d98fb10076105c0488035004e06fa008c0f3004a004400783f507f203d401991e3234a400c7d480410faa0a42020d1e322a24e449969116807f024401d859722a208b43e887d50eaa1cec2c380ad275608648f393bb021900ce034802b087e076c8d98fb10076105c04880b5006a06fc09780278ad6009a015d00d1eba05e47f94025801e0fbc1fa83f9238646648e78179007d003e002802b00fa012401282050726003c033402b800a01f4012839300920814033804300da3e82007c005072601bc7e6800e804b0124002807d00660094015806f0ee60102012c00500fa011c10e8024808f001403e804900aa03cc8cc8ff300ca10fc08387ef253a011c24a84b5077617248dc4055800a01f42098c9100aa4662024c07f0092469203fc00500fa470c8a8820723c6434408680f51f5201d48e1822103de445a03ec06f034901260248055238501d6079900280db02841c9807507f2001410290d121b603cc036407581e6472c0b2900a80e30c9401cc21d2149002e002807107ee46b401c8277002203d407980d100163ebc171841725ad01c6079804f8072013c80691cf087e008a027d00b007201360ed91ca807f03d47d04039800a0fc41f580f523be46b48f981791f5d003e8bd820522e1001600280d9001d0016027800f043a00fc01c80f303ee03d4002804d00db46648e191471ff202047d0404f843a003c0248025809a0092024c21d02ad00960198e85004a0106004804908e604840878650804b01040fc917a801f003c01285dd003e08741e14025801e17740048011009e089410180252349013e2ee801f0bb23cfc7898f5704363cbc23e8f550b2a1ad4027400f801e01b402a8f3680db003c03c8f4a801f002400791e300da11fc81b4055843a0132007c055001e01b603c818e801f0854008800908fe003c20982ed006620c40ac8d5d20624d6c09081f520463adc03a901f01fe190c7db81d90031003e860800f043a056441e903080ab087c04a8009004b11fc0b34011a10e00441739088802301b4012907900224234101820f1e0641fc02a9088802301b401290791b1e364c64880111e06085483f406d804a41e4036807100fa41fc10a8f03008207e4839407d80e201b403cc21d29b101d60a4864c80e301b48468203041e3c0c83f883f0c9d00d6032803480db00941cf907880b70b9c05e9242806b10fc0d64025804a00d400480f51ed6016c1f881792119016e01280f51ed603cc7de816520fd00d60128393006a023c7b9807c806b0fbc1fc907f211a076c7de817901de3daa012cf03043e00d40f39091004a01b4781908d00b64172036c3ed20fe24d43219092804b419c7818035043e0e4c006824b23124ecc82985cb0b4a3dac0788fbd05e61d2491d802480c30bdc17282f8807f00fc0bd404d8012011c1d6804d01ce048403680710a3a01d41078ca100c2043203ac51d195201847834071809a011c0048013037a07fa036c3ad009a011c00480e70026048410a82171d1e3a340ff806180121eec0a48074809b011c00b83ad009a063a00bc0090026005c170812108e617dc2f780b30c2a000c2878197008e03ec02bc8fb01ed005e0048017000e033a00bc009002617dc2f780b30242015c12980bf004605f418e831301c203c412d816f01be005a02bc0c7008e03dc07080d10192008c0be803d802e28f405c803c80a701dc5a480b914d1011e00480130242021c041804708e611f423f877300a617dc2f78c9103f207dc059941b003a043c011817d16c60aac0f040538012004c04180470ee611cc043812100a600cc087405380ea0022023c04d01e6011a026c0c10011011e00483ad007e002407a801303f201340238022809b190c2198006808f03a48c7403d808e0b440228013013e00f40e7832b06d6013402b864f03d2221438885dd0bee19d4356834100a6099c0af80d480a70d041888053007a035c334922303960624a2f405780a60b4403d864300f1014e168864d000e1942026cabb008e073c168804500f6004c08f828902a203ac011817d20fe04dc5494047807a2b04561832b00da2aea022c0e1002e031c023804d069200244e2806d06e22aec3df885b008a008c43c8e150c4e097c53b404d801201ec5614047807a2b02022c0c701a20bdc17280591582276444487bf08d2216c02284c30cea15e4011404585ca064c06389c506920dc43e0876b01e603c417b807310862764170821d008a06e455682c90b162a0c084833927d20e940238a93028622dc0c8809d11e9011e8918022808b29ac6428aad073e0aa2014c5ed005101061fb80388053051c020802904d901062d485a7065900e60098008805b02cc1d08032804b074c02080351e11008e070804d005a0344011821d0071008e029807b039e00b40688071043a004c18b811f0512009400e80cd03ee008a012c04d0d6600b40e7805300e2004c08f8289004a0bac10e80d102a201ec18b86f716c2011403f8d6f20be11cc646842b057a0262012c02d043a014c06881cf00e2004c08f828902a2027c03d8317009a1acc37b85e904d2) (q (ReplayFast.packedGroup 5 0x31c52280e506560024003800500b237046384009800a0b9c00380e5068e016403d80c705ee11a406983710f7e322463c400781a20014173804480070394068800505ce011406380070c46517403d8003000a0b9c0638dc128021efc51e8a4905ee50e2001c003000e0014173839f001a0cd40148649027e19a4004400380060cac00380d1001603cc0608623008a19146e0825f01bd000e008800500c20b9417b80070c92000a008c0d1000a0b940228347011a001c079802300c21914195825f19822b82001c0070c2a000c002800d25da00b40a94009800a0e7c1738147018e002c02e805b00364f72003c0c7000a0b9c6de8007065a0e7c035800d005219a432b804b00360c549ee4007800a021404680c2800b002400880090182001400394d90025001e00382a501520252002c0090182004c259800480270024060800b000e063a008c0c10015001e008800700120304005801e80230024a8d8010800f16ac00480130bde02cc239812105c2001c30a80fb0c92065c001800b00ae143a003c0e10b56002400985ef01660bd400b847302420b8400380c70032007407b94c90472029406080d10192143c3dd81f52a02101c0028627004604a40398151029e040c01e82cb0a5e19d4010401d817e52a200ccc9103ee0072003c00901820384012800905ea005c005864d0032001c0788031228e089c7d040078c9a002400982f5000e04842d585ef0166002c07b84730856002417a801700f23a12012c009018216ac00482f502420344012828902a20012012c00905ea193400383a90242031c00585ab002617bc0598473004a0cfc013839d0056026c1408259050900ae07b842b06260c7412d402780120bd432680070b56009409080c700ee034400580130bde02cc00b847308fe009c07b842b00f2351468b8113012d009600482f50c9a001c23e8121018e034400585ab002617bc059847308fe009401380f708560c6418582ad03ea07b2013c0f104e5009631385ab0012004c2f780b305ea005c239812105c20bb41ce802328da09fc33a802f0d5607b496d830b052a04a428780c9080e014c297802186da032a008c0c10009003e011800f22e603a48c1400f852603b48bc400b801e002400883f7017a0344038800f0016003c8ef4011801e477c008800f01ea0024010915d1f62024401291cf00ca10fc01391210456090c9be4025801e002406880f3009e00e4010904101ea3ec401b801101220fac8d9841704621f443ea91210eaa06c403180ab02161ce2010c00f00120344079804f0072004405e804d07d60c92008c00f01e6402a007c02500ea003c1fc802523c6) (ReplayFast.packedGroup 4 0x1001203940638003000e0d1c002807b001629246408c628017001c07280c700025174a0087bf241e14e405d93330cea04a418a8011000200240728003000e0d1c0638a3d19023162000c0e50006001c1a380010022003429c800f0126017c33a8129062a002c1648c58801f0044006800505ce039400380c7147a283c17b846907c9003600380e5068e001403d8003018e29245f282c918c50026004801116c5002606380e528ba0014173807b000e0bdc23494010f7e32245b6400181ca000c00282e705c2001c1a3807b001a0bdc2348009065652bc3df87c119121dac63185e50b16028408493e905fa0e940078c0f037600041df814b2499003e072800500f6001c06880af12f5000633494c908d2087417b833900060b84002819104e200040e581f30466143c322843911f60ef40074009801a11a417b800300120b84002807b000e031c5248913142e008c07181bb092e282c00a820b00a20b12006c0c7001a28f4008c00901ca001403d8007018e370480d88ca801b0394003832b1b820a1c005800500f631ca005c0e50656000c0048007068e05a437a85391112406c48989610126058402f87bf0cee04c409581b318b2301c2f28df3014e028c5d78735049a05aa004c00500b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36361 : (runProg 6 (evenMask 217) (s36361,get4 s36361 0) p36361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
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
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h62 h64 h72 h76 h80 h83 h88 h103 h104 h106 h120 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s36361 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3722,(R Z7148 u104 104),(R u1 Z3 1)⟩,⟨(R (R Z1040 u83 83) u88 88),Z5105,Z7846,(R (R Z1040 u83 83) u88 88)⟩,⟨Z1868,(R (R (R Z5685 u62 62) u103 103) u126 126),Z1868,Z1868⟩,⟨Z2678,(R Z6458 u88 88),Z2678,Z2678⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R (R Z4182 u62 62) u126 126),(R (R Z7370 u44 44) u104 104),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1292 93),Z5241,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2178 106),Z5958,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3012,Z6594,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z434 65),Z4372,(R (R (R Z7580 u28 28) u83 83) u104 104),(R u65 Z434 65)⟩,⟨(R u29 Z1477 29),(R Z5377 u20 20),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),(R Z6100 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3234 u64 64),Z6774,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4568,(R (R Z7707 u28 28) u104 104),(R Z695 u16 16)⟩,⟨(R Z1654 u88 88),(R Z5524 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2514 113),Z6270,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,(R (R Z6963 u83 83) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3774,(R (R Z7216 u28 28) u83 83),(R u65 Z28 65)⟩,⟨Z1107,Z5145,Z1107,Z1107⟩,⟨Z1948,(R Z5726 u103 103),Z1948,Z1948⟩,⟨(R u120 Z2773 120),(R (R Z6490 u64 64) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z247,Z4220,(R Z7495 u83 83),Z247⟩,⟨Z1350,(R (R Z5266 u62 62) u126 126),Z1350,Z1350⟩,⟨(R Z2211 u44 44),(R Z5998 u104 104),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3043,(R (R Z6626 u64 64) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4416 u62 62) u126 126),(R (R Z7622 u64 64) u83 83),(R u106 Z503 106)⟩,⟨(R u93 Z1498 93),(R Z5409 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6144 u44 44),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u120 Z3307 120),(R Z6835 u28 28),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4630 u103 103),(R Z7744 u104 104),(R u80 Z806 80)⟩,⟨Z1750,(R (R Z5557 u62 62) u126 126),Z1750,Z1750⟩,⟨(R u49 Z2530 49),Z6362,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3550,(R Z7008 u64 64),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,(R Z7282 u64 64),(R u1 Z45 1)⟩,⟨Z1149,Z5184,Z1149,Z1149⟩,⟨Z1986,Z5774,Z1986,Z1986⟩,⟨(R Z2839 u103 103),(R Z6526 u28 28),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z290,(R Z4270 u20 20),(R (R Z7521 u28 28) u64 64),Z290⟩,⟨Z1390,(R (R Z5310 u62 62) u126 126),Z1390,Z1390⟩,⟨Z2237,Z6030,Z2237,Z2237⟩,⟨Z3079,Z6664,Z3079,Z3079⟩⟩,⟨⟨Z551,Z4468,(R (R Z7653 u44 44) u88 88),Z551⟩,⟨Z1553,Z5442,Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z6194,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3337,(R Z6863 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z901,Z4726,(R Z7773 u104 104),Z901⟩,⟨Z1811,Z5597,Z1811,Z1811⟩,⟨(R u49 Z2578 49),Z6390,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3615,(R Z7083 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3883,(R (R Z7335 u88 88) u104 104),(R u1 Z99 1)⟩,⟨(R Z1198 u88 88),Z5209,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R Z5814 u62 62) u126 126),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R (R Z2967 u42 42) u62 62),Z6560,(R (R Z2967 u42 42) u62 62),(R (R Z2967 u42 42) u62 62)⟩⟩,⟨⟨(R u72 Z329 72),Z4322,(R Z7541 u104 104),(R u72 Z329 72)⟩,⟨Z1450,(R (R (R Z5338 u20 20) u62 62) u126 126),Z1450,Z1450⟩,⟨(R u45 Z2297 45),Z6066,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3096,(R Z6706 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4518,(R (R Z7684 u64 64) u88 88),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1591 93),(R (R (R Z5486 u62 62) u103 103) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),Z6240,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3433,(R Z6909 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z932,(R Z5079 u20 20),(R Z7805 u104 104),Z932⟩,⟨Z1837,Z5642,Z1837,Z1837⟩,⟨(R (R Z2650 u20 20) u56 56),(R (R Z6424 u44 44) u83 83),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,⟨Z3652,(R (R Z7110 u88 88) u104 104),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3739,(R Z7154 u44 44),(R u1 Z11 1)⟩,⟨Z1065,Z5112,Z1065,Z1065⟩,⟨(R u45 Z1873 45),Z5697,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2708 113),(R (R Z6466 u44 44) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z180 72),Z4188,(R (R Z7382 u44 44) u64 64),(R u72 Z180 72)⟩,⟨Z1327,Z5249,Z1327,Z1327⟩,⟨(R u106 Z2183 106),Z5974,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3026,(R (R Z6602 u44 44) u104 104),Z3026,Z3026⟩⟩,⟨⟨Z459,Z4382,(R (R Z7596 u64 64) u83 83),Z459⟩,⟨(R u93 Z1486 93),(R Z5384 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),(R Z6118 u83 83),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3255,(R Z6805 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4584 u62 62) u126 126),(R (R (R Z7717 u28 28) u44 44) u64 64),(R Z745 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5531,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),Z6280,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3498,(R (R Z6975 u44 44) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R (R Z7240 u28 28) u104 104),(R u65 Z32 65)⟩,⟨Z1114,(R (R Z5155 u62 62) u126 126),Z1114,Z1114⟩,⟨Z1967,Z5740,Z1967,Z1967⟩,⟨Z2801,(R Z6498 u28 28),Z2801,Z2801⟩⟩,⟨⟨Z267,Z4234,(R Z7502 u88 88),Z267⟩,⟨Z1356,(R Z5277 u103 103),Z1356,Z1356⟩,⟨Z2217,Z6006,Z2217,Z2217⟩,⟨Z3047,(R Z6634 u44 44),Z3047,Z3047⟩⟩,⟨⟨Z512,Z4426,(R (R (R Z7635 u28 28) u88 88) u104 104),Z512⟩,⟨(R u29 Z1502 29),(R Z5416 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2384 45),Z6154,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3317,(R Z6841 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R (R Z4643 u62 62) u103 103) u126 126),(R Z7749 u44 44),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u106 Z1756 106),(R (R (R Z5564 u62 62) u103 103) u126 126),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2550 113),Z6367,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3564,(R (R Z7015 u64 64) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R Z7309 u28 28),(R u65 Z65 65)⟩,⟨Z1160,(R (R Z5192 u62 62) u126 126),Z1160,Z1160⟩,⟨Z1996,Z5782,Z1996,Z1996⟩,⟨(R u120 Z2877 120),Z6534,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z300,(R (R Z4282 u20 20) u103 103),Z7525,Z300⟩,⟨(R Z1407 u83 83),(R Z5316 u20 20),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2241,Z6038,Z2241,Z2241⟩,⟨Z3084,Z6676,Z3084,Z3084⟩⟩,⟨⟨Z557,(R Z4484 u103 103),(R (R (R Z7660 u44 44) u88 88) u104 104),Z557⟩,⟨(R u29 Z1557 29),Z5458,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z6202 u104 104),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3352,Z6869,Z3352,Z3352⟩⟩,⟨⟨Z908,(R Z5057 u20 20),(R Z7778 u44 44),Z908⟩,⟨Z1815,(R (R Z5606 u62 62) u126 126),Z1815,Z1815⟩,⟨(R u49 Z2589 49),(R (R Z6401 u83 83) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3619,(R Z7087 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4123,(R Z7343 u28 28),(R u1 Z103 1)⟩,⟨(R (R Z1223 u20 20) u56 56),Z5216,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R (R Z5830 u62 62) u103 103) u126 126),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u106 Z2982 106),(R Z6568 u64 64),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z340,Z4336,(R (R Z7545 u64 64) u104 104),Z340⟩,⟨(R Z1460 u76 76),(R (R Z5344 u20 20) u103 103),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2301 45),(R Z6074 u44 44),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3100,Z6726,Z3100,Z3100⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4530,(R (R Z7690 u28 28) u44 44),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1595 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2497 49),(R Z6246 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3451,(R Z6925 u44 44),Z3451,Z3451⟩⟩,⟨⟨(R Z957 u20 20),Z5090,(R (R Z7814 u64 64) u104 104),(R Z957 u20 20)⟩,⟨Z1847,Z5657,Z1847,Z1847⟩,⟨(R (R Z2654 u20 20) u56 56),(R Z6432 u83 83),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,⟨Z3675,(R (R Z7120 u28 28) u104 104),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R Z7169 u64 64),(R u65 Z20 65)⟩,⟨(R u93 Z1082 93),Z5126,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),Z5712,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2720 113),(R Z6474 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4195,(R Z7391 u64 64),(R u1 Z195 1)⟩,⟨Z1336,Z5255,Z1336,Z1336⟩,⟨(R u106 Z2187 106),(R Z5982 u88 88),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3032,(R Z6610 u104 104),Z3032,Z3032⟩⟩,⟨⟨(R u12 Z470 12),(R Z4390 u103 103),(R (R Z7606 u83 83) u104 104),(R u12 Z470 12)⟩,⟨(R u93 Z1490 93),(R (R Z5391 u20 20) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,(R Z6128 u28 28),Z2329,Z2329⟩,⟨Z3261,(R Z6813 u83 83),Z3261,Z3261⟩⟩,⟨⟨Z750,(R Z4592 u103 103),(R Z7733 u104 104),Z750⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5539,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,(R Z6291 u64 64),Z2522,Z2522⟩,⟨Z3506,(R Z6987 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3816,(R Z7264 u64 64),(R u1 Z37 1)⟩,⟨Z1139,(R (R Z5163 u62 62) u126 126),Z1139,Z1139⟩,⟨(R Z1972 u104 104),(R (R Z5745 u62 62) u126 126),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2810 u56 56),(R (R Z6508 u28 28) u44 44),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4248 u62 62) u126 126),(R Z7506 u88 88),(R u72 Z277 72)⟩,⟨Z1360,(R Z5286 u103 103),Z1360,Z1360⟩,⟨Z2223,Z6014,Z2223,Z2223⟩,⟨Z3051,(R Z6644 u44 44),Z3051,Z3051⟩⟩,⟨⟨(R u12 Z517 12),Z4446,(R (R Z7641 u28 28) u88 88),(R u12 Z517 12)⟩,⟨(R u29 Z1508 29),Z5422,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),Z6178,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3321,(R Z6848 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4687 u62 62) u126 126),Z7756,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1782,Z5576,Z1782,Z1782⟩,⟨(R u113 Z2554 113),(R Z6374 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3578,(R Z7026 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,Z7314,(R u65 Z69 65)⟩,⟨Z1167,(R Z5197 u20 20),Z1167,Z1167⟩,⟨Z2003,(R Z5790 u103 103),Z2003,Z2003⟩,⟨(R u120 (R (R Z2892 u88 88) u104 104) 120),(R Z6542 u44 44),(R u120 (R (R Z2892 u88 88) u104 104) 120),(R u120 (R (R Z2892 u88 88) u104 104) 120)⟩⟩,⟨⟨Z318,(R Z4304 u20 20),Z7533,Z318⟩,⟨(R Z1411 u83 83),(R Z5321 u20 20),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2273,(R Z6050 u83 83),Z2273,Z2273⟩,⟨Z3088,Z6684,Z3088,Z3088⟩⟩,⟨⟨(R Z561 u76 76),Z4502,(R (R (R Z7666 u64 64) u88 88) u104 104),(R Z561 u76 76)⟩,⟨(R u29 Z1567 29),Z5464,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6212,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3366,Z6876,Z3366,Z3366⟩⟩,⟨⟨Z924,Z5064,Z7789,Z924⟩,⟨Z1821,(R (R Z5615 u62 62) u126 126),Z1821,Z1821⟩,⟨(R u113 Z2603 113),(R (R Z6408 u28 28) u83 83),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3635,Z7091,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4136,(R Z7351 u28 28),(R u65 Z118 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z5227 u103 103),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2122 109),(R (R Z5860 u62 62) u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u106 Z2992 106),(R Z6576 u44 44),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4347,(R Z7550 u44 44),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1465 u76 76),(R (R Z5355 u20 20) u103 103),(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2312 45),Z6082,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3104,Z6765,Z3104,Z3104⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4546 u62 62) u126 126),(R (R Z7696 u28 28) u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5512,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),(R Z6251 u28 28),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,(R Z6948 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z962,(R Z5094 u103 103),(R Z7820 u44 44),Z962⟩,⟨Z1854,Z5667,Z1854,Z1854⟩,⟨Z2663,(R Z6440 u83 83),Z2663,Z2663⟩,⟨Z3690,(R Z7130 u44 44),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R Z7204 u28 28),(R u65 Z24 65)⟩,⟨Z1095,Z5137,Z1095,Z1095⟩,⟨Z1940,Z5719,Z1940,Z1940⟩,⟨(R u120 Z2763 120),(R Z6482 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4206,(R Z7491 u83 83),(R u65 Z226 65)⟩,⟨Z1346,(R Z5260 u103 103),Z1346,Z1346⟩,⟨Z2204,Z5990,Z2204,Z2204⟩,⟨Z3037,(R Z6618 u104 104),Z3037,Z3037⟩⟩,⟨⟨Z491,Z4402,(R (R Z7612 u44 44) u83 83),Z491⟩,⟨(R u93 Z1494 93),(R Z5403 u20 20),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6136,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3297,(R (R Z6828 u64 64) u88 88),Z3297,Z3297⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4615 u62 62) u126 126),(R Z7740 u64 64),(R u80 Z758 80)⟩,⟨Z1735,(R Z5543 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2526 49),(R Z6354 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3540,(R Z7000 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,(R Z7272 u44 44),(R u1 Z41 1)⟩,⟨(R Z1144 u88 88),(R Z5171 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1976 u104 104),(R Z5753 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u120 Z2820 120),(R Z6518 u28 28),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4256 u20 20),(R (R Z7514 u28 28) u104 104),(R u72 Z286 72)⟩,⟨(R Z1383 u28 28),Z5300,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2232,Z6022,Z2232,Z2232⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),Z6656,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z524,(R (R Z4462 u62 62) u126 126),(R (R Z7645 u44 44) u88 88),Z524⟩,⟨(R u93 Z1531 93),Z5432,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2398 45),(R Z6186 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3327,(R (R Z6856 u44 44) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4704 u62 62) u126 126),(R Z7768 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,(R (R Z5586 u62 62) u126 126),Z1789,Z1789⟩,⟨(R u113 Z2558 113),Z6382,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3594,Z7054,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R (R Z7324 u83 83) u104 104),(R u1 Z89 1)⟩,⟨Z1194,(R Z5202 u20 20),Z1194,Z1194⟩,⟨Z2041,(R (R Z5805 u62 62) u126 126),Z2041,Z2041⟩,⟨(R u113 Z2933 113),Z6550,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z323 u8 8),Z4314,Z7537,(R Z323 u8 8)⟩,⟨Z1443,(R Z5330 u20 20),Z1443,Z1443⟩,⟨(R u106 Z2280 106),(R Z6058 u28 28),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3092,Z6696,Z3092,Z3092⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4508 u62 62) u126 126),(R (R Z7671 u44 44) u88 88),(R u12 Z567 12)⟩,⟨(R u93 Z1581 93),(R (R Z5479 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2474 80),Z6220,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3384,Z6887,Z3384,Z3384⟩⟩,⟨⟨Z928,(R (R Z5071 u62 62) u126 126),(R (R Z7798 u44 44) u104 104),Z928⟩,⟨Z1828,(R Z5626 u103 103),Z1828,Z1828⟩,⟨(R u113 Z2615 113),(R Z6416 u83 83),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3644,(R (R Z7099 u83 83) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4152,(R Z7361 u64 64),(R Z139 u83 83)⟩,⟨Z1278,Z5234,Z1278,Z1278⟩,⟨(R u106 Z2171 106),(R (R Z5872 u62 62) u126 126),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3005,Z6584,Z3005,Z3005⟩⟩,⟨⟨Z406,(R (R Z4363 u62 62) u126 126),(R (R (R Z7570 u83 83) u88 88) u104 104),Z406⟩,⟨(R u29 Z1472 29),(R Z5372 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2316 109),Z6090,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6769,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z689,Z4552,(R Z7701 u28 28),Z689⟩,⟨(R u80 Z1642 80),(R (R Z5519 u62 62) u126 126),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2510 113),Z6258,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3464,(R Z6952 u44 44),Z3464,Z3464⟩⟩,⟨⟨Z1035,(R (R Z5100 u62 62) u126 126),(R (R Z7829 u44 44) u64 64),Z1035⟩,⟨Z1864,(R (R Z5678 u62 62) u126 126),Z1864,Z1864⟩,⟨Z2669,(R (R Z6450 u28 28) u88 88),Z2669,Z2669⟩,⟨Z3716,(R Z7144 u64 64),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3724,(R (R Z7151 u64 64) u104 104),(R u1 Z4 1)⟩,⟨(R Z1041 u88 88),Z5106,(R Z7848 u64 64),(R Z1041 u88 88)⟩,⟨(R Z1869 u104 104),(R Z5686 u103 103),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2681,(R Z6460 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u72 Z173 72),(R (R Z4183 u62 62) u126 126),(R Z7371 u104 104),(R u72 Z173 72)⟩,⟨(R u93 Z1293 93),(R (R Z5245 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2179 106),Z5960,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3015,Z6596,Z3015,Z3015⟩⟩,⟨⟨(R u65 Z446 65),Z4374,(R (R (R Z7581 u28 28) u44 44) u83 83),(R u65 Z446 65)⟩,⟨(R u29 Z1483 29),(R Z5379 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2321 109),Z6106,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3235 u64 64),(R Z6778 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 Z708 80),Z4578,(R (R Z7708 u28 28) u104 104),(R u80 Z708 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5526,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),Z6272,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3491,(R (R Z6971 u28 28) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3793,(R (R Z7226 u64 64) u83 83),(R u65 Z29 65)⟩,⟨Z1108,(R (R Z5146 u62 62) u126 126),Z1108,Z1108⟩,⟨Z1956,(R Z5729 u103 103),Z1956,Z1956⟩,⟨(R u120 Z2776 120),(R (R Z6492 u64 64) u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z256,(R Z4223 u103 103),(R Z7497 u83 83),Z256⟩,⟨Z1353,Z5267,Z1353,Z1353⟩,⟨(R Z2212 u44 44),(R Z6000 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3044,(R (R Z6628 u64 64) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u106 Z504 106),Z4418,(R Z7625 u83 83),(R u106 Z504 106)⟩,⟨(R u93 Z1499 93),(R (R (R Z5410 u20 20) u62 62) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2364 109),Z6146,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u120 Z3308 120),(R (R Z6838 u28 28) u64 64),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4638 u103 103),(R Z7745 u104 104),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u106 Z1752 106),Z5558,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2531 49),Z6364,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3559,(R (R Z7009 u44 44) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3848,Z7285,(R u65 Z62 65)⟩,⟨Z1154,(R (R Z5185 u62 62) u126 126),Z1154,Z1154⟩,⟨Z1987,(R (R Z5777 u62 62) u126 126),Z1987,Z1987⟩,⟨(R u120 Z2867 120),(R Z6528 u28 28),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z292,(R Z4274 u20 20),Z7522,Z292⟩,⟨Z1392,(R (R Z5312 u62 62) u126 126),Z1392,Z1392⟩,⟨Z2238,Z6032,Z2238,Z2238⟩,⟨Z3080,Z6666,Z3080,Z3080⟩⟩,⟨⟨Z554,Z4470,(R Z7654 u88 88),Z554⟩,⟨(R u29 Z1554 29),(R Z5446 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2424 109),Z6196,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3339,(R Z6864 u44 44),Z3339,Z3339⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4730 u62 62) u126 126),(R (R Z7775 u64 64) u104 104),(R Z904 u20 20)⟩,⟨(R Z1812 u103 103),Z5599,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2579 49),Z6394,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3616,(R Z7084 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R (R Z7336 u44 44) u88 88),(R u1 Z100 1)⟩,⟨(R (R Z1199 u83 83) u88 88),Z5211,(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R (R Z2056 u8 8) u56 56),(R (R Z5816 u62 62) u126 126),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R Z2970 u42 42),Z6562,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u72 Z331 72),Z4326,(R Z7542 u104 104),(R u72 Z331 72)⟩,⟨Z1452,(R Z5339 u20 20),Z1452,Z1452⟩,⟨(R u45 Z2298 45),Z6068,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3097,(R Z6708 u64 64),Z3097,Z3097⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4520,(R (R Z7687 u64 64) u88 88),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1592 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2491 49),(R Z6242 u83 83),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3434,(R Z6910 u44 44),Z3434,Z3434⟩⟩,⟨⟨Z933,(R (R (R Z5086 u20 20) u62 62) u126 126),(R (R Z7807 u64 64) u104 104),Z933⟩,⟨(R Z1840 u44 44),(R (R Z5645 u62 62) u126 126),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6426 u83 83),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3656,(R (R Z7111 u44 44) u88 88),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3756,(R (R Z7157 u44 44) u64 64),(R u1 Z12 1)⟩,⟨(R u93 Z1070 93),(R (R Z5113 u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),(R (R Z5700 u62 62) u126 126),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2713 113),(R (R Z6468 u44 44) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z183,(R Z4190 u20 20),Z7383,Z183⟩,⟨(R Z1329 u28 28),(R Z5250 u103 103),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2184 106),Z5976,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3028,(R (R Z6604 u44 44) u104 104),Z3028,Z3028⟩⟩,⟨⟨(R u12 Z460 12),Z4384,(R (R Z7597 u83 83) u104 104),(R u12 Z460 12)⟩,⟨(R u93 Z1487 93),(R Z5387 u20 20),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2325 109),(R Z6120 u83 83),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,(R (R Z6807 u28 28) u83 83),Z3258,Z3258⟩⟩,⟨⟨(R Z746 u16 16),Z4586,(R Z7723 u28 28),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5533,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),Z6286,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3500,(R (R Z6981 u64 64) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R (R Z7241 u28 28) u44 44),(R u65 Z34 65)⟩,⟨Z1117,(R Z5157 u103 103),Z1117,Z1117⟩,⟨Z1968,(R (R Z5741 u62 62) u126 126),Z1968,Z1968⟩,⟨Z2802,(R Z6500 u28 28),Z2802,Z2802⟩⟩,⟨⟨(R Z269 u8 8),Z4242,(R Z7503 u88 88),(R Z269 u8 8)⟩,⟨Z1357,Z5282,Z1357,Z1357⟩,⟨Z2219,Z6008,Z2219,Z2219⟩,⟨Z3048,(R Z6636 u44 44),Z3048,Z3048⟩⟩,⟨⟨(R u12 Z513 12),Z4432,(R (R (R Z7636 u28 28) u44 44) u88 88),(R u12 Z513 12)⟩,⟨(R u29 Z1503 29),(R (R (R Z5417 u20 20) u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z6156,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3318,Z6842,Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R (R Z4644 u62 62) u103 103) u126 126),(R Z7750 u44 44),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1761,(R Z5565 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2551 113),Z6368,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3572,(R Z7016 u44 44),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,Z7311,(R u65 Z66 65)⟩,⟨Z1161,(R Z5193 u20 20),Z1161,Z1161⟩,⟨Z1998,(R (R Z5786 u62 62) u126 126),Z1998,Z1998⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),Z6536,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z314,(R (R Z4284 u20 20) u103 103),(R Z7530 u64 64),Z314⟩,⟨(R Z1408 u83 83),(R Z5317 u20 20),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u106 Z2269 106),Z6040,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3085,Z6678,Z3085,Z3085⟩⟩,⟨⟨Z558,Z4490,(R (R Z7661 u88 88) u104 104),Z558⟩,⟨(R u29 Z1564 29),Z5461,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6204 u104 104),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3353,(R Z6873 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z920,Z5058,(R (R Z7781 u44 44) u64 64),Z920⟩,⟨(R Z1817 u103 103),Z5607,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2590 49),(R (R Z6402 u83 83) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3620,(R Z7088 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4128 u20 20),(R Z7344 u28 28),(R u1 Z104 1)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R Z5220 u62 62) u126 126),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R (R Z5835 u62 62) u103 103) u126 126),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u106 Z2986 106),(R Z6570 u104 104),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨Z343,(R Z4338 u103 103),(R Z7546 u44 44),Z343⟩,⟨(R Z1462 u76 76),(R (R (R Z5350 u20 20) u62 62) u126 126),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2302 45),(R Z6076 u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3101,(R Z6741 u44 44),Z3101,Z3101⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4532,(R Z7691 u28 28),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1606,Z5507,Z1606,Z1606⟩,⟨(R u49 Z2498 49),(R Z6247 u88 88),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3452,(R Z6931 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R Z958 u20 20),Z5091,(R (R Z7817 u64 64) u104 104),(R Z958 u20 20)⟩,⟨Z1848,(R (R Z5661 u62 62) u126 126),Z1848,Z1848⟩,⟨(R u120 Z2659 120),(R Z6434 u83 83),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3680,(R (R Z7121 u28 28) u44 44),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3761,(R Z7181 u44 44),(R u65 Z21 65)⟩,⟨(R u93 Z1083 93),Z5129,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,(R (R Z5715 u62 62) u126 126),Z1924,Z1924⟩,⟨Z2731,(R Z6476 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z200 1),Z4198,(R Z7394 u64 64),(R u1 Z200 1)⟩,⟨Z1341,(R (R Z5256 u62 62) u126 126),Z1341,Z1341⟩,⟨(R u106 Z2188 106),(R Z5984 u88 88),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨Z3033,(R Z6612 u104 104),Z3033,Z3033⟩⟩,⟨⟨(R u12 Z471 12),(R Z4392 u103 103),(R (R Z7607 u83 83) u104 104),(R u12 Z471 12)⟩,⟨(R u93 Z1491 93),(R (R Z5394 u20 20) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z6130,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3263,(R (R Z6817 u64 64) u83 83),Z3263,Z3263⟩⟩,⟨⟨(R u80 Z755 80),Z4602,(R Z7734 u44 44),(R u80 Z755 80)⟩,⟨Z1712,(R (R Z5540 u62 62) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2523 49),(R Z6292 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3522,(R Z6988 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R (R Z7265 u44 44) u104 104),(R u1 Z38 1)⟩,⟨Z1140,Z5164,Z1140,Z1140⟩,⟨(R Z1973 u104 104),(R (R Z5750 u62 62) u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u120 Z2815 120),(R Z6512 u28 28),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z282,Z4250,(R (R Z7511 u64 64) u88 88),Z282⟩,⟨Z1375,(R Z5289 u103 103),Z1375,Z1375⟩,⟨Z2224,Z6016,Z2224,Z2224⟩,⟨Z3052,(R Z6646 u44 44),Z3052,Z3052⟩⟩,⟨⟨(R u12 Z518 12),Z4450,(R (R (R Z7642 u28 28) u64 64) u88 88),(R u12 Z518 12)⟩,⟨(R u93 Z1527 93),(R Z5423 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),Z6180,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3323,(R Z6849 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4688 u62 62) u126 126),(R Z7758 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1783,(R (R Z5579 u62 62) u126 126),Z1783,Z1783⟩,⟨(R u113 Z2555 113),(R Z6376 u44 44),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3589,Z7029,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R Z7319 u64 64),(R u65 Z70 65)⟩,⟨Z1172,(R Z5198 u20 20),Z1172,Z1172⟩,⟨Z2031,(R Z5793 u103 103),Z2031,Z2031⟩,⟨(R u49 Z2895 49),(R Z6544 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z320,(R (R (R Z4306 u20 20) u62 62) u126 126),Z7534,Z320⟩,⟨(R Z1412 u83 83),(R (R (R Z5325 u20 20) u62 62) u126 126),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨Z2274,(R Z6052 u83 83),Z2274,Z2274⟩,⟨Z3089,(R Z6688 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4505 u62 62) u126 126),(R (R Z7667 u44 44) u88 88),(R Z562 u76 76)⟩,⟨(R u29 Z1568 29),(R (R Z5471 u62 62) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6214,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3373,(R Z6877 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z925,(R Z5065 u103 103),(R Z7790 u64 64),Z925⟩,⟨Z1822,(R Z5617 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R Z6410 u83 83),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3639,Z7092,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4138,(R (R Z7352 u28 28) u64 64),(R u65 Z125 65)⟩,⟨Z1254,Z5229,Z1254,Z1254⟩,⟨(R u106 Z2164 106),(R (R Z5862 u62 62) u126 126),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2994 u126 126),Z6578,(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4350,Z7554,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1468 29),(R (R (R Z5361 u20 20) u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2313 109),Z6084,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3105,(R Z6766 u83 83),Z3105,Z3105⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4547 u62 62) u126 126),(R (R Z7697 u28 28) u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5513 u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6252 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3460,Z6949,Z3460,Z3460⟩⟩,⟨⟨Z1029,Z5096,(R (R Z7822 u44 44) u64 64),Z1029⟩,⟨Z1858,(R (R Z5670 u62 62) u126 126),Z1858,Z1858⟩,⟨(R u120 Z2665 120),(R Z6442 u83 83),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3691,(R Z7136 u64 64),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,Z7206,(R u65 Z25 65)⟩,⟨Z1096,Z5139,Z1096,Z1096⟩,⟨Z1943,Z5722,Z1943,Z1943⟩,⟨(R u120 Z2764 120),(R Z6484 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z232 65),Z4210,(R Z7492 u83 83),(R u65 Z232 65)⟩,⟨Z1347,Z5262,Z1347,Z1347⟩,⟨Z2205,Z5992,Z2205,Z2205⟩,⟨Z3038,(R Z6620 u104 104),Z3038,Z3038⟩⟩,⟨⟨(R u106 Z492 106),Z4410,(R (R Z7613 u44 44) u83 83),(R u106 Z492 106)⟩,⟨(R u93 Z1495 93),(R Z5405 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),(R Z6138 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u120 Z3298 120),(R Z6830 u28 28),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z767,(R (R Z4616 u62 62) u126 126),(R (R Z7741 u44 44) u104 104),Z767⟩,⟨(R Z1736 u42 42),Z5546,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2527 49),(R Z6356 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3545,(R Z7001 u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R Z7273 u44 44),(R u1 Z42 1)⟩,⟨(R Z1145 u88 88),Z5180,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1981,(R (R Z5759 u62 62) u126 126),Z1981,Z1981⟩,⟨(R u120 Z2822 120),(R Z6520 u28 28),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u72 Z287 72),(R Z4258 u20 20),(R (R Z7515 u28 28) u44 44),(R u72 Z287 72)⟩,⟨(R Z1384 u28 28),(R (R Z5301 u62 62) u126 126),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2233,Z6024,Z2233,Z2233⟩,⟨(R (R Z3076 u28 28) u44 44),Z6658,(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩,⟨⟨Z528,(R (R Z4463 u62 62) u126 126),(R Z7646 u88 88),Z528⟩,⟨(R u93 Z1532 93),Z5434,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),(R Z6190 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3328,(R Z6857 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4722 u62 62) u126 126),(R (R Z7769 u44 44) u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1791,Z5589,Z1791,Z1791⟩,⟨Z2575,Z6384,Z2575,Z2575⟩,⟨Z3595,(R Z7060 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3880,(R Z7330 u83 83),(R u1 Z90 1)⟩,⟨(R (R Z1195 u83 83) u88 88),(R Z5205 u20 20),(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R Z2052 u8 8),Z5806,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u113 Z2934 113),Z6552,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z324 u8 8),Z4316,(R Z7538 u64 64),(R Z324 u8 8)⟩,⟨Z1444,(R Z5331 u20 20),Z1444,Z1444⟩,⟨(R u106 Z2282 106),(R Z6060 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3093,(R Z6700 u64 64),Z3093,Z3093⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4510,(R (R (R Z7672 u44 44) u64 64) u88 88),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1582 93),Z5480,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2477 80),Z6228,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3385,(R Z6893 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z929,Z5072,(R (R Z7799 u44 44) u104 104),Z929⟩,⟨Z1830,(R (R (R Z5630 u62 62) u103 103) u126 126),Z1830,Z1830⟩,⟨(R Z2626 u83 83),(R (R Z6418 u83 83) u104 104),(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3645,(R (R Z7100 u44 44) u83 83),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z4156,(R Z7362 u104 104),Z141⟩,⟨(R u93 Z1281 93),Z5236,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2175 106),Z5935,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3006,Z6586,Z3006,Z3006⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4364 u62 62) u126 126),(R (R (R Z7571 u44 44) u83 83) u88 88),(R u1 Z408 1)⟩,⟨(R u29 Z1473 29),(R Z5373 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2317 109),Z6092,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6770,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z692 u16 16),Z4556,(R (R Z7704 u28 28) u64 64),(R Z692 u16 16)⟩,⟨(R u80 Z1644 80),Z5520,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2511 113),Z6260,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3465,Z6953,Z3465,Z3465⟩⟩,⟨⟨(R (R Z1036 u83 83) u88 88),Z5101,(R (R Z7832 u44 44) u64 64),(R (R Z1036 u83 83) u88 88)⟩,⟨(R Z1865 u104 104),Z5679,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2671 120),(R (R Z6452 u28 28) u88 88),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3718,(R (R Z7145 u44 44) u104 104),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R Z7152 u44 44),(R u1 Z5 1)⟩,⟨Z1042,(R Z5107 u103 103),(R Z7851 u64 64),Z1042⟩,⟨(R Z1870 u104 104),Z5695,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2682 49),(R (R Z6462 u88 88) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4184 u62 62) u126 126),(R Z7372 u104 104),(R u72 Z174 72)⟩,⟨(R u93 Z1299 93),Z5246,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2180 106),Z5966,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3018,(R Z6598 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z4378,(R (R Z7589 u83 83) u104 104),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),(R (R (R Z5380 u20 20) u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2322 109),Z6114,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3237,(R Z6798 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z722,Z4580,(R (R Z7712 u28 28) u44 44),Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5527,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),Z6274,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3495,(R Z6973 u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,(R (R Z7237 u64 64) u88 88),(R u65 Z30 65)⟩,⟨Z1109,Z5147,Z1109,Z1109⟩,⟨Z1957,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1957,Z1957⟩,⟨(R Z2785 u126 126),(R Z6494 u28 28),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z264,(R Z4224 u103 103),(R Z7499 u83 83),Z264⟩,⟨Z1354,(R (R Z5275 u62 62) u126 126),Z1354,Z1354⟩,⟨(R Z2213 u44 44),(R Z6002 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3045,(R Z6630 u44 44),Z3045,Z3045⟩⟩,⟨⟨(R u106 Z505 106),Z4422,(R (R Z7629 u64 64) u83 83),(R u106 Z505 106)⟩,⟨Z1500,(R Z5411 u20 20),Z1500,Z1500⟩,⟨Z2382,Z6148,Z2382,Z2382⟩,⟨(R u120 Z3310 120),Z6839,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R (R Z4641 u62 62) u103 103) u126 126),(R (R Z7747 u64 64) u104 104),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u106 Z1753 106),(R Z5560 u103 103),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2532 49),Z6365,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3560,(R Z7010 u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R Z7307 u83 83),(R u65 Z63 65)⟩,⟨Z1155,(R (R Z5190 u62 62) u126 126),Z1155,Z1155⟩,⟨Z1993,Z5778,Z1993,Z1993⟩,⟨(R u120 Z2868 120),(R (R Z6530 u28 28) u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z293,(R Z4276 u20 20),(R Z7523 u104 104),Z293⟩,⟨Z1393,(R Z5313 u20 20),Z1393,Z1393⟩,⟨Z2239,Z6034,Z2239,Z2239⟩,⟨Z3082,Z6668,Z3082,Z3082⟩⟩,⟨⟨Z555,Z4472,(R Z7655 u88 88),Z555⟩,⟨(R u29 Z1555 29),(R (R Z5452 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2433 u103 103),Z6198,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3341,(R Z6865 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4731 u62 62) u126 126),(R Z7776 u44 44),(R Z906 u20 20)⟩,⟨(R Z1813 u103 103),Z5602,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2587 49),(R Z6398 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3617,Z7085,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3886,(R Z7341 u88 88),(R u1 Z101 1)⟩,⟨(R Z1200 u83 83),Z5213,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨(R u45 Z2096 45),(R (R (R Z5826 u62 62) u103 103) u126 126),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u106 Z2975 106),Z6564,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u72 Z332 72),Z4330,(R Z7543 u104 104),(R u72 Z332 72)⟩,⟨Z1454,(R Z5342 u20 20),Z1454,Z1454⟩,⟨(R u45 Z2299 45),(R Z6070 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3098,(R Z6712 u64 64),Z3098,Z3098⟩⟩,⟨⟨Z618,(R Z4522 u103 103),(R Z7688 u28 28),Z618⟩,⟨(R u93 Z1593 93),Z5498,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2495 49),(R Z6244 u83 83),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3437,Z6918,Z3437,Z3437⟩⟩,⟨⟨Z934,(R Z5087 u20 20),(R Z7810 u104 104),Z934⟩,⟨Z1841,(R (R Z5652 u62 62) u126 126),Z1841,Z1841⟩,⟨(R Z2652 u20 20),(R Z6428 u83 83),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3671,(R (R Z7117 u64 64) u88 88),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R Z7162 u64 64),(R u1 Z18 1)⟩,⟨(R u93 Z1076 93),Z5114,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),(R (R Z5705 u62 62) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2714 113),(R Z6470 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4192 u20 20),(R Z7387 u64 64),(R u72 Z186 72)⟩,⟨(R Z1330 u28 28),Z5252,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2185 106),(R Z5978 u83 83),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3029,(R Z6606 u104 104),Z3029,Z3029⟩⟩,⟨⟨(R u12 Z462 12),Z4386,(R (R Z7598 u44 44) u83 83),(R u12 Z462 12)⟩,⟨(R u93 Z1488 93),(R (R (R Z5388 u20 20) u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2326 109),(R Z6122 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3259,(R Z6809 u83 83),Z3259,Z3259⟩⟩,⟨⟨(R Z747 u16 16),Z4588,(R Z7725 u28 28),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5534 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2520 113),Z6288,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3501,(R Z6982 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3811,(R (R Z7247 u28 28) u64 64),Z35⟩,⟨Z1128,Z5159,Z1128,Z1128⟩,⟨Z1969,Z5742,Z1969,Z1969⟩,⟨Z2805,(R (R Z6502 u28 28) u104 104),Z2805,Z2805⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4246 u62 62) u126 126),(R (R Z7504 u88 88) u104 104),(R Z270 u8 8)⟩,⟨Z1358,(R (R Z5283 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2220,Z6010,Z2220,Z2220⟩,⟨Z3049,(R Z6638 u44 44),Z3049,Z3049⟩⟩,⟨⟨(R u12 Z515 12),Z4436,(R (R Z7638 u28 28) u88 88),(R u12 Z515 12)⟩,⟨(R u29 Z1505 29),Z5418,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z6164,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3319,Z6843,Z3319,Z3319⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4648 u103 103),(R (R Z7753 u44 44) u64 64),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1765,Z5574,Z1765,Z1765⟩,⟨(R u113 Z2552 113),(R Z6370 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3574,(R Z7017 u44 44),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R Z7312 u104 104),(R u65 Z67 65)⟩,⟨Z1164,(R Z5194 u20 20),Z1164,Z1164⟩,⟨Z1999,Z5787,Z1999,Z1999⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z6538 u104 104),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨Z315,(R Z4292 u20 20),(R Z7531 u104 104),Z315⟩,⟨Z1409,(R Z5318 u20 20),Z1409,Z1409⟩,⟨(R u106 Z2270 106),Z6046,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3086,Z6680,Z3086,Z3086⟩⟩,⟨⟨(R Z559 u76 76),Z4491,(R (R Z7662 u88 88) u104 104),(R Z559 u76 76)⟩,⟨(R u29 Z1565 29),(R (R Z5462 u62 62) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6206 u44 44),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3357,Z6874,Z3357,Z3357⟩⟩,⟨⟨Z922,Z5059,Z7784,Z922⟩,⟨Z1818,Z5608,Z1818,Z1818⟩,⟨(R u49 Z2591 49),(R (R Z6404 u83 83) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3632,Z7089,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4130,(R (R Z7345 u28 28) u104 104),(R u65 Z115 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5221,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R (R Z5837 u62 62) u103 103) u126 126),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z2987,(R Z6572 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R Z352 u103 103),(R Z4340 u103 103),(R Z7547 u44 44),(R Z352 u103 103)⟩,⟨(R Z1463 u76 76),(R Z5353 u20 20),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u45 Z2304 45),Z6078,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3102,Z6743,Z3102,Z3102⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4534,(R Z7692 u28 28),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1627 u16 16) u28 28),(R (R Z5508 u62 62) u126 126),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2502 49),(R Z6248 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3454,(R Z6946 u83 83),Z3454,Z3454⟩⟩,⟨⟨(R Z959 u20 20),Z5092,(R Z7818 u44 44),(R Z959 u20 20)⟩,⟨Z1852,Z5662,Z1852,Z1852⟩,⟨(R u120 Z2660 120),(R Z6436 u83 83),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3684,(R Z7124 u28 28),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R Z7202 u83 83),(R u65 Z22 65)⟩,⟨(R u93 Z1088 93),Z5132,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1936,Z5716,Z1936,Z1936⟩,⟨Z2734,(R Z6478 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z218,Z4202,(R (R Z7489 u83 83) u88 88),Z218⟩,⟨Z1344,Z5257,Z1344,Z1344⟩,⟨Z2189,(R Z5986 u28 28),Z2189,Z2189⟩,⟨Z3034,(R Z6614 u104 104),Z3034,Z3034⟩⟩,⟨⟨(R u12 Z473 12),Z4398,(R (R Z7608 u83 83) u104 104),(R u12 Z473 12)⟩,⟨(R u93 Z1492 93),(R (R (R (R Z5395 u20 20) u62 62) u103 103) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2333 45),Z6132,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u120 Z3295 120),(R (R Z6818 u28 28) u88 88),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u80 Z756 80),Z4604,Z7735,(R u80 Z756 80)⟩,⟨(R Z1733 u42 42),Z5541,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2524 49),(R Z6350 u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3531,(R Z6993 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R Z7267 u104 104),(R u1 Z39 1)⟩,⟨(R Z1142 u88 88),(R Z5166 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1974 u104 104),Z5751,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u120 Z2817 120),(R Z6514 u28 28),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z283,Z4252,(R Z7512 u28 28),Z283⟩,⟨Z1380,(R (R (R Z5290 u62 62) u103 103) u126 126),Z1380,Z1380⟩,⟨Z2225,Z6018,Z2225,Z2225⟩,⟨Z3054,(R (R Z6652 u44 44) u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u12 Z519 12),Z4458,(R Z7643 u88 88),(R u12 Z519 12)⟩,⟨(R u93 Z1528 93),(R (R Z5429 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2396 45),(R Z6182 u83 83),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3325,Z6850,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4702 u62 62) u126 126),Z7761,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1787,(R (R Z5584 u62 62) u126 126),Z1787,Z1787⟩,⟨(R u113 Z2556 113),Z6378,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3591,Z7039,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R (R Z7321 u28 28) u83 83),(R u65 Z71 65)⟩,⟨Z1174,(R Z5199 u20 20),Z1174,Z1174⟩,⟨Z2032,(R (R (R Z5794 u62 62) u103 103) u126 126),Z2032,Z2032⟩,⟨(R u49 Z2907 49),Z6546,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4310 u20 20),Z7535,(R Z321 u8 8)⟩,⟨Z1440,(R Z5328 u20 20),Z1440,Z1440⟩,⟨Z2276,(R Z6054 u88 88),Z2276,Z2276⟩,⟨Z3090,Z6692,Z3090,Z3090⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4506 u62 62) u126 126),(R (R Z7668 u44 44) u88 88),(R Z563 u76 76)⟩,⟨(R u29 Z1569 29),Z5476,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2468 80),Z6216,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3375,(R Z6882 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z926,Z5067,(R Z7796 u64 64),Z926⟩,⟨Z1824,(R (R Z5623 u62 62) u126 126),Z1824,Z1824⟩,⟨(R u113 Z2612 113),(R Z6412 u83 83),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3641,Z7093,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4142,Z7353,(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),Z5232,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2166 106),(R (R Z5866 u62 62) u126 126),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2999,Z6580,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4358,Z7559,(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1469 29),(R (R Z5365 u20 20) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2314 109),Z6086,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6767 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z671,(R (R Z4548 u62 62) u126 126),(R (R Z7698 u28 28) u44 44),Z671⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5515,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),Z6254,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3462,Z6950,Z3462,Z3462⟩⟩,⟨⟨Z1030,Z5097,(R Z7823 u44 44),Z1030⟩,⟨Z1859,(R Z5672 u103 103),Z1859,Z1859⟩,⟨(R u120 Z2666 120),(R Z6444 u83 83),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3696,(R Z7137 u104 104),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,(R Z7207 u104 104),(R u65 Z26 65)⟩,⟨Z1101,(R Z5140 u103 103),Z1101,Z1101⟩,⟨Z1945,(R (R Z5723 u62 62) u126 126),Z1945,Z1945⟩,⟨Z2770,(R Z6486 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z233 65),Z4212,(R (R Z7493 u83 83) u104 104),(R u65 Z233 65)⟩,⟨Z1348,Z5263,Z1348,Z1348⟩,⟨Z2209,Z5994,Z2209,Z2209⟩,⟨Z3041,(R Z6622 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u106 Z495 106),(R (R Z4414 u62 62) u126 126),(R (R Z7614 u44 44) u83 83),(R u106 Z495 106)⟩,⟨(R u93 Z1496 93),(R (R (R Z5406 u20 20) u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),(R Z6140 u104 104),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u120 Z3299 120),(R (R Z6831 u28 28) u104 104),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z776,Z4620,(R Z7742 u104 104),Z776⟩,⟨(R Z1737 u42 42),(R (R Z5549 u62 62) u126 126),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2528 49),(R Z6358 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3546,(R Z7002 u44 44),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R (R Z7277 u44 44) u64 64),(R u1 Z43 1)⟩,⟨(R Z1147 u88 88),(R (R Z5181 u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1983,Z5760,Z1983,Z1983⟩,⟨Z2828,(R Z6522 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z288 72),(R Z4264 u20 20),(R Z7516 u28 28),(R u72 Z288 72)⟩,⟨(R Z1385 u28 28),Z5302,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2235,(R Z6026 u64 64),Z2235,Z2235⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z6660,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z531,(R (R Z4464 u62 62) u126 126),(R (R Z7651 u64 64) u88 88),Z531⟩,⟨(R u93 Z1534 93),(R Z5435 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2411 109),(R Z6191 u28 28),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3333,(R Z6858 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z883,(R (R Z4723 u62 62) u126 126),(R Z7770 u104 104),Z883⟩,⟨Z1799,Z5592,Z1799,Z1799⟩,⟨(R u49 Z2576 49),Z6386,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3613,(R Z7067 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3881,(R (R Z7331 u64 64) u83 83),(R u1 Z91 1)⟩,⟨(R (R Z1196 u83 83) u88 88),(R (R (R Z5206 u20 20) u62 62) u126 126),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),Z5808,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z2942,Z6554,Z2942,Z2942⟩⟩,⟨⟨(R Z325 u8 8),Z4318,(R (R Z7539 u44 44) u104 104),(R Z325 u8 8)⟩,⟨Z1446,(R (R Z5332 u20 20) u103 103),Z1446,Z1446⟩,⟨Z2285,Z6062,Z2285,Z2285⟩,⟨Z3094,Z6702,Z3094,Z3094⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4514,(R (R Z7677 u64 64) u88 88),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u93 Z1583 93),(R Z5482 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2480 80),(R Z6230 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3390,(R Z6900 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z930,(R Z5076 u20 20),(R (R Z7800 u44 44) u104 104),Z930⟩,⟨Z1831,(R Z5631 u103 103),Z1831,Z1831⟩,⟨Z2628,(R (R Z6420 u83 83) u104 104),Z2628,Z2628⟩,⟨Z3649,(R (R Z7106 u64 64) u83 83),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4160 u103 103),Z7364,(R u12 Z150 12)⟩,⟨(R u93 Z1286 93),Z5238,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2176 106),Z5954,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3009,Z6588,Z3009,Z3009⟩⟩,⟨⟨(R u1 Z414 1),Z4366,(R (R (R Z7577 u64 64) u83 83) u88 88),(R u1 Z414 1)⟩,⟨(R u29 Z1475 29),(R (R Z5374 u20 20) u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2318 109),Z6094,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3211,(R Z6771 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z693 u16 16),(R Z4558 u103 103),(R (R (R Z7705 u28 28) u44 44) u104 104),(R Z693 u16 16)⟩,⟨(R u80 Z1648 80),Z5521,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2512 113),(R Z6262 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3467,(R Z6958 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R (R Z1037 u83 83) u88 88),Z5103,Z7835,(R (R Z1037 u83 83) u88 88)⟩,⟨(R Z1866 u104 104),(R Z5681 u103 103),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2672 120),(R Z6454 u88 88),(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3719,(R Z7146 u104 104),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3735,(R Z7153 u44 44),(R u1 Z8 1)⟩,⟨(R u29 Z1044 29),Z5109,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1871,(R (R Z5696 u62 62) u126 126),Z1871,Z1871⟩,⟨(R u49 Z2694 49),(R (R Z6464 u88 88) u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u72 Z179 72),Z4186,(R (R Z7376 u64 64) u104 104),(R u72 Z179 72)⟩,⟨Z1307,Z5248,Z1307,Z1307⟩,⟨(R u106 Z2182 106),Z5968,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3023,(R Z6600 u64 64),Z3023,Z3023⟩⟩,⟨⟨Z455,Z4380,(R (R Z7590 u44 44) u83 83),Z455⟩,⟨(R u93 Z1485 93),(R Z5381 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2323 109),Z6116,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3242,Z6800,Z3242,Z3242⟩⟩,⟨⟨Z724,(R (R Z4583 u62 62) u126 126),(R (R Z7716 u28 28) u44 44),Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5530 u62 62) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),Z6278,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3496,(R (R Z6974 u88 88) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3795,(R Z7239 u28 28),(R u65 Z31 65)⟩,⟨Z1111,Z5148,Z1111,Z1111⟩,⟨Z1960,(R Z5731 u103 103),Z1960,Z1960⟩,⟨Z2787,(R Z6496 u28 28),Z2787,Z2787⟩⟩,⟨⟨Z265,Z4230,(R (R Z7501 u28 28) u88 88),Z265⟩,⟨Z1355,Z5276,Z1355,Z1355⟩,⟨(R Z2214 u44 44),(R Z6004 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3046,(R Z6632 u44 44),Z3046,Z3046⟩⟩,⟨⟨(R Z506 u76 76),Z4424,(R (R Z7634 u28 28) u88 88),(R Z506 u76 76)⟩,⟨(R u29 Z1501 29),(R (R (R Z5415 u20 20) u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),Z6150,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3313 u126 126),(R Z6840 u104 104),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R (R Z4642 u62 62) u103 103) u126 126),(R Z7748 u44 44),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u106 Z1755 106),(R Z5563 u103 103),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2549 113),Z6366,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3563,(R Z7011 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3857,(R Z7308 u88 88),(R u65 Z64 65)⟩,⟨Z1158,Z5191,Z1158,Z1158⟩,⟨Z1995,(R (R Z5781 u62 62) u126 126),Z1995,Z1995⟩,⟨(R u120 Z2871 120),(R (R Z6532 u28 28) u64 64),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z298,(R Z4280 u20 20),(R Z7524 u44 44),Z298⟩,⟨Z1396,(R Z5314 u20 20),Z1396,Z1396⟩,⟨Z2240,Z6036,Z2240,Z2240⟩,⟨Z3083,(R Z6672 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z556,Z4474,(R (R Z7659 u64 64) u88 88),Z556⟩,⟨(R u29 Z1556 29),Z5453,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,Z6200,Z2435,Z2435⟩,⟨Z3351,(R (R Z6868 u44 44) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4732 u62 62) u126 126),(R Z7777 u44 44),(R Z907 u20 20)⟩,⟨(R Z1814 u103 103),Z5605,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2588 49),(R Z6400 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3618,Z7086,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4122,(R (R Z7342 u64 64) u88 88),(R u1 Z102 1)⟩,⟨Z1203,(R Z5214 u103 103),Z1203,Z1203⟩,⟨(R Z2107 u42 42),(R Z5827 u103 103),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2976,(R Z6566 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u72 Z334 72),Z4334,(R Z7544 u104 104),(R u72 Z334 72)⟩,⟨Z1457,(R Z5343 u20 20),Z1457,Z1457⟩,⟨(R u45 Z2300 45),(R Z6072 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3099,(R Z6724 u44 44),Z3099,Z3099⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4524 u103 103),(R (R Z7689 u28 28) u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1594 93),Z5500,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2496 49),(R Z6245 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3439,(R Z6921 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z954,Z5089,(R (R Z7811 u64 64) u104 104),Z954⟩,⟨Z1846,Z5654,Z1846,Z1846⟩,⟨(R (R Z2653 u20 20) u56 56),(R Z6430 u83 83),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,⟨Z3672,(R Z7119 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,Z7165,(R u65 Z19 65)⟩,⟨(R u93 Z1077 93),(R (R Z5125 u62 62) u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),(R (R Z5707 u62 62) u126 126),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),(R Z6472 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z191 u76 76),Z4194,Z7390,(R Z191 u76 76)⟩,⟨Z1335,Z5253,Z1335,Z1335⟩,⟨(R u106 Z2186 106),(R Z5980 u83 83),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨Z3031,(R Z6608 u104 104),Z3031,Z3031⟩⟩,⟨⟨Z465,Z4388,(R (R (R Z7605 u44 44) u83 83) u104 104),Z465⟩,⟨(R u93 Z1489 93),(R Z5389 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2328 109),(R Z6124 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3260,(R (R Z6811 u44 44) u83 83),Z3260,Z3260⟩⟩,⟨⟨(R Z748 u16 16),(R Z4590 u103 103),(R (R Z7729 u28 28) u64 64),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5536,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6290 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3505,(R (R Z6984 u28 28) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3813,(R Z7249 u104 104),(R u1 Z36 1)⟩,⟨Z1131,Z5162,Z1131,Z1131⟩,⟨(R Z1971 u104 104),Z5744,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2807,(R (R Z6504 u28 28) u104 104),Z2807,Z2807⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4247 u62 62) u126 126),(R (R Z7505 u44 44) u88 88),(R u72 Z276 72)⟩,⟨Z1359,Z5284,Z1359,Z1359⟩,⟨Z2222,Z6012,Z2222,Z2222⟩,⟨Z3050,(R Z6640 u44 44),Z3050,Z3050⟩⟩,⟨⟨(R u12 Z516 12),(R Z4440 u103 103),(R (R Z7639 u28 28) u88 88),(R u12 Z516 12)⟩,⟨(R u29 Z1506 29),Z5421,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2393 45),(R Z6166 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3320,(R Z6847 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4686 u62 62) u126 126),Z7754,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,(R (R Z5575 u62 62) u126 126),Z1770,Z1770⟩,⟨(R u113 Z2553 113),(R Z6372 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3575,(R (R Z7021 u44 44) u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R Z7313 u44 44),(R u65 Z68 65)⟩,⟨Z1165,(R Z5195 u20 20),Z1165,Z1165⟩,⟨Z2001,(R (R Z5788 u62 62) u126 126),Z2001,Z2001⟩,⟨(R u120 (R (R Z2891 u88 88) u104 104) 120),(R Z6540 u104 104),(R u120 (R (R Z2891 u88 88) u104 104) 120),(R u120 (R (R Z2891 u88 88) u104 104) 120)⟩⟩,⟨⟨Z316,(R Z4302 u20 20),(R Z7532 u44 44),Z316⟩,⟨(R Z1410 u83 83),(R (R Z5319 u20 20) u103 103),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u106 Z2271 106),Z6048,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3087,Z6682,Z3087,Z3087⟩⟩,⟨⟨(R Z560 u76 76),Z4494,(R (R Z7663 u88 88) u104 104),(R Z560 u76 76)⟩,⟨(R u29 Z1566 29),Z5463,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6210,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3359,Z6875,Z3359,Z3359⟩⟩,⟨⟨Z923,Z5062,(R Z7786 u64 64),Z923⟩,⟨Z1819,Z5612,Z1819,Z1819⟩,⟨(R u113 Z2602 113),(R (R Z6406 u28 28) u83 83),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3633,Z7090,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4134,(R (R Z7346 u28 28) u44 44),(R u65 Z116 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),Z5223,(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2121 109),(R (R Z5855 u62 62) u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u106 Z2988 106),(R Z6574 u44 44),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u72 Z380 72),Z4346,(R Z7548 u44 44),(R u72 Z380 72)⟩,⟨(R Z1464 u76 76),(R Z5354 u20 20),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2306 45),Z6080,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3103,(R Z6757 u44 44),Z3103,Z3103⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4542,(R Z7693 u28 28),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5509,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6250 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3455,(R Z6947 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R Z960 u20 20),Z5093,(R Z7819 u44 44),(R Z960 u20 20)⟩,⟨Z1853,Z5666,Z1853,Z1853⟩,⟨(R u120 Z2661 120),(R Z6438 u83 83),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3689,(R Z7129 u104 104),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R Z7203 u88 88),(R u65 Z23 65)⟩,⟨Z1091,(R (R Z5136 u62 62) u126 126),Z1091,Z1091⟩,⟨Z1937,(R Z5717 u103 103),Z1937,Z1937⟩,⟨(R Z2757 u56 56),(R Z6480 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u65 Z221 65),Z4204,(R (R Z7490 u28 28) u83 83),(R u65 Z221 65)⟩,⟨Z1345,Z5259,Z1345,Z1345⟩,⟨Z2203,(R Z5988 u28 28),Z2203,Z2203⟩,⟨Z3035,(R Z6616 u104 104),Z3035,Z3035⟩⟩,⟨⟨Z476,Z4399,(R (R (R Z7611 u64 64) u83 83) u104 104),Z476⟩,⟨(R u93 Z1493 93),(R (R Z5396 u20 20) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z6134,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3296,(R (R Z6822 u44 44) u88 88),Z3296,Z3296⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4614 u62 62) u126 126),Z7738,(R u80 Z757 80)⟩,⟨(R Z1734 u42 42),Z5542,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2525 49),(R Z6352 u83 83),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3536,(R Z6994 u44 44),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R (R Z7271 u64 64) u104 104),(R u1 Z40 1)⟩,⟨(R Z1143 u88 88),(R (R (R Z5170 u62 62) u103 103) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1975,(R (R Z5752 u62 62) u126 126),Z1975,Z1975⟩,⟨(R u120 Z2818 120),(R Z6516 u28 28),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4254 u20 20),(R Z7513 u28 28),(R u72 Z285 72)⟩,⟨(R Z1381 u28 28),(R Z5291 u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2230,Z6020,Z2230,Z2230⟩,⟨(R (R Z3074 u28 28) u64 64),Z6654,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u12 Z522 12),Z4460,(R (R Z7644 u88 88) u104 104),(R u12 Z522 12)⟩,⟨(R u93 Z1529 93),Z5431,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2397 45),(R Z6184 u83 83),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3326,(R Z6855 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4703 u62 62) u126 126),(R Z7762 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1788,Z5585,Z1788,Z1788⟩,⟨(R u113 Z2557 113),Z6380,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3593,(R Z7052 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z88,Z3868,(R Z7323 u83 83),Z88⟩,⟨Z1190,(R (R Z5200 u20 20) u103 103),Z1190,Z1190⟩,⟨Z2035,(R Z5795 u103 103),Z2035,Z2035⟩,⟨(R u113 Z2921 113),Z6548,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4312 u20 20),Z7536,(R Z322 u8 8)⟩,⟨Z1441,(R Z5329 u20 20),Z1441,Z1441⟩,⟨(R u106 Z2279 106),(R Z6056 u88 88),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3091,Z6694,Z3091,Z3091⟩⟩,⟨⟨Z564,(R (R Z4507 u62 62) u126 126),(R (R Z7669 u44 44) u88 88),Z564⟩,⟨(R u93 Z1580 93),Z5478,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2471 80),Z6218,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3382,(R Z6883 u64 64),Z3382,Z3382⟩⟩,⟨⟨Z927,Z5070,(R (R Z7797 u44 44) u104 104),Z927⟩,⟨Z1825,Z5624,Z1825,Z1825⟩,⟨(R u113 Z2613 113),(R Z6414 u83 83),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3642,(R Z7094 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4146,(R Z7354 u104 104),(R u65 Z129 65)⟩,⟨(R u29 Z1261 29),(R (R Z5233 u62 62) u126 126),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u106 Z2170 106),(R (R Z5868 u62 62) u126 126),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3000,Z6582,Z3000,Z3000⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4362 u62 62) u126 126),(R (R (R Z7567 u28 28) u83 83) u88 88),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1471 29),(R (R (R Z5371 u20 20) u62 62) u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),Z6088,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6768 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z688,Z4550,(R Z7699 u28 28),Z688⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5518,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2509 113),Z6256,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3463,(R Z6951 u104 104),Z3463,Z3463⟩⟩,⟨⟨Z1031,Z5099,(R Z7825 u44 44),Z1031⟩,⟨Z1860,Z5674,Z1860,Z1860⟩,⟨(R u120 Z2667 120),(R (R Z6448 u64 64) u83 83),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3706,(R Z7138 u44 44),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R Z7214 u64 64),(R u65 Z27 65)⟩,⟨Z1106,Z5142,Z1106,Z1106⟩,⟨Z1946,Z5724,Z1946,Z1946⟩,⟨(R u120 Z2772 120),(R Z6488 u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z244,Z4214,(R (R Z7494 u44 44) u83 83),Z244⟩,⟨Z1349,Z5265,Z1349,Z1349⟩,⟨(R Z2210 u44 44),Z5996,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3042,(R Z6624 u104 104),Z3042,Z3042⟩⟩,⟨⟨Z502,(R (R Z4415 u62 62) u126 126),(R (R (R Z7617 u44 44) u64 64) u83 83),Z502⟩,⟨(R u93 Z1497 93),(R Z5407 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6142 u44 44),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3300,(R (R Z6832 u28 28) u44 44),Z3300,Z3300⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4628 u103 103),(R Z7743 u104 104),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u106 Z1749 106),(R Z5551 u103 103),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2529 49),(R Z6360 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3547,Z7004,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3843,Z7278,(R u1 Z44 1)⟩,⟨Z1148,Z5182,Z1148,Z1148⟩,⟨Z1984,(R (R (R Z5766 u62 62) u103 103) u126 126),Z1984,Z1984⟩,⟨Z2831,(R Z6524 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u72 Z289 72),(R Z4268 u20 20),(R Z7517 u28 28),(R u72 Z289 72)⟩,⟨Z1389,(R (R Z5305 u62 62) u126 126),Z1389,Z1389⟩,⟨Z2236,(R Z6028 u64 64),Z2236,Z2236⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z6662,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z550,Z4466,(R (R Z7652 u88 88) u104 104),Z550⟩,⟨(R Z1552 u126 126),(R (R Z5441 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2420 109),(R Z6192 u28 28),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3335,(R (R Z6862 u64 64) u104 104),Z3335,Z3335⟩⟩,⟨⟨Z900,(R (R Z4724 u62 62) u126 126),(R Z7771 u104 104),Z900⟩,⟨Z1800,(R (R Z5596 u62 62) u126 126),Z1800,Z1800⟩,⟨(R u49 Z2577 49),Z6388,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3614,(R Z7082 u83 83),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R (R Z7332 u28 28) u88 88),(R u1 Z92 1)⟩,⟨(R (R Z1197 u83 83) u88 88),(R Z5207 u20 20),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R (R Z2054 u8 8) u56 56),(R (R Z5809 u62 62) u126 126),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z2946,Z6556,Z2946,Z2946⟩⟩,⟨⟨(R u72 Z328 72),Z4320,(R Z7540 u104 104),(R u72 Z328 72)⟩,⟨Z1448,(R Z5334 u20 20),Z1448,Z1448⟩,⟨(R Z2293 u76 76),Z6064,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3095,Z6704,Z3095,Z3095⟩⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4516,(R Z7680 u88 88),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R u93 Z1590 93),(R Z5483 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2482 u104 104),(R Z6232 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3432,Z6907,Z3432,Z3432⟩⟩,⟨⟨Z931,(R Z5078 u20 20),(R (R (R Z7802 u44 44) u64 64) u104 104),Z931⟩,⟨Z1834,(R (R Z5641 u62 62) u126 126),Z1834,Z1834⟩,⟨(R Z2649 u56 56),(R (R Z6422 u44 44) u83 83),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3651,(R (R Z7107 u28 28) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4166,(R Z7369 u64 64),(R u12 Z156 12)⟩,⟨(R u93 Z1287 93),(R Z5239 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2177 106),Z5956,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3011,Z6592,Z3011,Z3011⟩⟩,⟨⟨(R u1 Z415 1),Z4370,(R (R Z7579 u28 28) u83 83),(R u1 Z415 1)⟩,⟨(R u29 Z1476 29),(R Z5376 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2319 109),Z6096,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3232 u64 64),Z6773,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4560 u103 103),(R (R Z7706 u28 28) u104 104),(R Z694 u16 16)⟩,⟨(R u80 Z1651 80),Z5523,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2513 113),(R Z6268 u44 44),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3488,(R (R Z6960 u28 28) u83 83),Z3488,Z3488⟩⟩,⟨⟨(R (R Z1038 u83 83) u88 88),Z5104,Z7844,(R (R Z1038 u83 83) u88 88)⟩,⟨(R Z1867 u104 104),(R Z5684 u103 103),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2673 120),(R Z6456 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3721,(R Z7147 u104 104),Z3721,Z3721⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36361 ok36361)
