import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s35595 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109961766527006) (lf 57349) (lf 57349)) (node (lf 57727112224777) (lf 1135030262003892254) (lf 57727112224777) (lf 57727112224777)) (node (lf 1459221259480481796) (lf 1107970729612066824) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 130307900154029) (lf 891813890684928012) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9195012228) (lf 131953610481718) (lf 9195012228) (lf 9195012228)) (node (lf 96218744414351) (lf 900819992575393836) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309199059) (lf 1130537656821645332) (lf 16309199059) (lf 16309199059)) (node (lf 1135041812513980596) (lf 7305649324896429572116) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1220629) (lf 1080950782456741916) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 1008906384169156660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 108864000450630) (lf 123709622509769) (lf 123709622509769)) (node (lf 3375385) (lf 8560262117887677497380) (lf 3375385) (lf 3375385))) (node (node (lf 1288063580369010710) (lf 774706000279437342) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4362575901) (lf 1135030264285593664) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 9002677715489687502856) (lf 7047258149) (lf 7047258149)) (node (lf 3391835) (lf 8707908156658962727000) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597587) (lf 105564055535656) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 131953072652328) (lf 1417261) (lf 1417261)) (node (lf 118210990497927) (lf 1130512367516958732) (lf 118210990497927) (lf 118210990497927)) (node (lf 9298240007367613317292) (lf 828743704826249230) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1946263557) (lf 13691846691) (lf 1946263557) (lf 1946263557)) (node (lf 4362477615) (lf 963882481986748460) (lf 4362477615) (lf 4362477615)) (node (lf 102762974726248130400518164) (lf 891802896575283236) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 135805928259766) (lf 828753600967917590) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 954862087049461892) (lf 7895981168451274506268) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015777091735) (lf 123158993993780) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728715) (lf 1130522266879852612) (lf 1728715) (lf 1728715)) (node (lf 3178789) (lf 8560262118987189125158) (lf 3178789) (lf 3178789))) (node (node (lf 15033958556) (lf 9297933719155262193694) (lf 15033958556) (lf 15033958556)) (node (lf 16980091053) (lf 131955624083540) (lf 16980091053) (lf 16980091053)) (node (lf 15369543845) (lf 7305703361494888349704) (lf 15369543845) (lf 15369543845)) (lf 3424633))) (node (node (node (lf 11074117765) (lf 963864884028997667) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 963875879145439272) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 747682759824424974) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194345) (lf 8560027918612425900046) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154239499) (lf 15034056771) (lf 3154239499) (lf 3154239499)) (node (lf 12148170899) (lf 7084369475098456277038) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254343) (lf 138001058676774) (lf 65426915254343) (lf 65426915254343)) (node (lf 2072701) (lf 8560181045397803286550) (lf 2072701) (lf 2072701))) (node (node (lf 963870386419851410) (lf 1080962877084827676) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9076653868811560468630) (lf 131954818596918) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832803997) (lf 1130531064315183192) (lf 14832803997) (lf 14832803997)) (node (lf 3424565) (lf 8560262124484747264048) (lf 3424565) (lf 3424565))) (node (node (lf 810742502000967812) (lf 9297969747952281223198) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575583) (lf 138554573062268) (lf 12953575583) (lf 12953575583)) (node (lf 16040911047) (lf 6051171644292049518604) (lf 16040911047) (lf 16040911047)) (lf 3473791))) (node (node (node (lf 4765048839) (lf 1135002774548742190) (lf 4765048839) (lf 4765048839)) (node (lf 61026184060967) (lf 1135023662652096552) (lf 61026184060967) (lf 61026184060967)) (node (lf 121509793800333) (lf 1130537656418992142) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056519836713138) (lf 1044936278150021134) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3288457225) (lf 123159665205334) (lf 3288457225) (lf 3288457225)) (node (lf 134702591025331) (lf 131954818531374) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804653068487) (lf 1130511270421233712) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980517057) (lf 9002803831672416895012) (lf 16980517057) (lf 16980517057))) (node (node (lf 1302683) (lf 123158725361692) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 123158725656640) (lf 1548443) (lf 1548443)) (node (lf 1876163) (lf 1130538762775740532) (lf 1876163) (lf 1876163)) (node (lf 3227973) (lf 1108004267937939544) (lf 3227973) (lf 3227973))) (node (node (lf 127005875364007) (lf 123158725378078) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581245) (lf 101165472743432) (lf 1581245) (lf 1581245)) (node (lf 7449960491) (lf 6125057699778824273932) (lf 7449960491) (lf 7449960491)) (lf 954848888547205148)))) (node (node (node (node (lf 1138821) (lf 954849988058832926) (lf 1138821) (lf 1138821)) (node (lf 10920940892388331929608) (lf 109962705862696) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 112713432342661) (lf 1130484879725854732) (lf 112713432342661) (lf 112713432342661)) (node (lf 139104396091597) (lf 1071957875780075532) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13422895238) (lf 112163071459363) (lf 13422895238) (lf 13422895238)) (node (lf 131404458745999) (lf 918839888643096620) (lf 131404458745999) (lf 131404458745999)) (node (lf 16309182611) (lf 1130512368188047382) (lf 16309182611) (lf 16309182611)) (node (lf 1135041811574325428) (lf 9002803822876323872788) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 5704687637) (lf 864776894657396764) (lf 5704687637) (lf 5704687637)) (node (lf 65425170161703) (lf 7896071253637961613364) (lf 65425170161703) (lf 65425170161703)) (node (lf 123159866671304) (lf 127555698122856) (lf 123159866671304) (lf 123159866671304)) (node (lf 3375389) (lf 828759099599880230) (lf 3375389) (lf 3375389))) (node (node (lf 14966579351) (lf 109961766305822) (lf 14966579351) (lf 14966579351)) (node (lf 8389107765) (lf 16107798728) (lf 8389107765) (lf 8389107765)) (node (lf 7852564549) (lf 6125057697579801018376) (lf 7852564549) (lf 7852564549)) (node (lf 3162467) (lf 9076870070726705397868) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2483101701) (lf 15033720872) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416805) (lf 112162266054696) (lf 59926672416805) (lf 59926672416805)) (node (lf 963880284776317062) (lf 1130531059214909452) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909415) (lf 6493929531958414721038) (lf 909415) (lf 909415))) (node (node (lf 112711552835723) (lf 117661166649411) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477609) (lf 1008922876306948140) (lf 4362477609) (lf 4362477609)) (node (lf 119311307415701) (lf 1044925283906158628) (lf 119311307415701) (lf 119311307415701)) (node (lf 1112522164304265398) (lf 8781442895090918227990) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5838725143) (lf 6715398554930970476572) (lf 5838725143) (lf 5838725143)) (node (lf 135802102669463) (lf 1008923976355463220) (lf 135802102669463) (lf 135802102669463)) (node (lf 1663131) (lf 1130534361507938372) (lf 1663131) (lf 1663131)) (node (lf 3162407) (lf 891813893100847152) (lf 3162407) (lf 3162407))) (node (node (lf 417827) (lf 918829992098775070) (lf 417827) (lf 417827)) (node (lf 4362592311) (lf 16107962572) (lf 4362592311) (lf 4362592311)) (node (lf 7986815079) (lf 9002803816279254106120) (lf 7986815079) (lf 7986815079)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 123156845584428) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511117) (lf 13691846696) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044945627757707400) (lf 101165472792590) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057856689) (lf 6494001589552452780046) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3154370575) (lf 138552156643452) (lf 3154370575) (lf 3154370575)) (node (lf 16308920467) (lf 9297978763947629002798) (lf 16308920467) (lf 16308920467)) (node (lf 12618104419557713788998) (lf 1044926383417786406) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1711436585126035516) (lf 9076861016248450646038) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 1543675913) (lf 1008906382558543900) (lf 1543675913) (lf 1543675913)) (node (lf 12416630964) (lf 131955087032374) (lf 12416630964) (lf 12416630964)) (node (lf 15101321431) (lf 1130538760896692312) (lf 15101321431) (lf 15101321431)) (node (lf 3391803) (lf 8781713125362212110384) (lf 3391803) (lf 3391803))) (node (node (lf 8412526040113556504708) (lf 7896026205547059920926) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 698136016694919176) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 7969633027961332547596) (lf 15503777959) (lf 15503777959)) (lf 711654507528044572))) (node (node (node (lf 13355786375) (lf 954862087988478004) (lf 13355786375) (lf 13355786375)) (node (lf 91276186993368266130636814) (lf 16107962408) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 990904631520952460) (lf 1130493676355878932) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389566549) (lf 7969885230639977381902) (lf 8389566549) (lf 8389566549))) (node (node (lf 106505) (lf 16107962531) (lf 106505) (lf 106505)) (node (lf 103916265447589) (lf 123158993944622) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 1130522265537675312) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16913400000) (lf 1044936279626416164) (lf 16913400000) (lf 16913400000))) (node (node (lf 10478020865789331144716) (lf 963882480913006620) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564827) (lf 963882483328925760) (lf 1564827) (lf 1564827)) (node (lf 1892547) (lf 6493884492663606050824) (lf 1892547) (lf 1892547)) (node (lf 3211591) (lf 1108015263054217324) (lf 3211591) (lf 3211591))) (node (node (lf 1035927981531652258) (lf 963882481047224350) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1581233) (lf 891797947497889800) (lf 1581233) (lf 1581233)) (node (lf 16040943819) (lf 7969732107153134878732) (lf 16040943819) (lf 16040943819)) (lf 123155771842588)))) (node (node (node (node (lf 1138823) (lf 123158389833758) (lf 1138823) (lf 1138823)) (node (lf 7181033515) (lf 123156845396008) (lf 7181033515) (lf 7181033515)) (node (lf 117111747289221) (lf 1130494775330652172) (lf 117111747289221) (lf 117111747289221)) (node (lf 139104127590573) (lf 8707754992490189996044) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624254603) (lf 963875879145463872) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 1080969475228434476) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 64327403610181) (lf 747687708499165220) (lf 64327403610181) (lf 64327403610181)) (node (lf 974935) (lf 1071957876316946452) (lf 974935) (lf 974935))) (node (node (lf 117110136283283) (lf 963856087935942684) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544503578646) (lf 112163609280564) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810643) (lf 138004682702958) (lf 1810643) (lf 1810643)) (node (lf 3490077) (lf 9002803832771928522790) (lf 3490077) (lf 3490077))) (node (node (lf 12953313437) (lf 123155905839134) (lf 12953313437) (lf 12953313437)) (node (lf 12953559221) (lf 1135023667752697940) (lf 12953559221) (lf 12953559221)) (node (lf 16443580645) (lf 8560027915313891016712) (lf 16443580645) (lf 16443580645)) (lf 3178857))) (node (node (node (lf 2483200005) (lf 138549404860456) (lf 2483200005) (lf 2483200005)) (node (lf 90671650296583557193433100) (lf 131953475354664) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119310502125765) (lf 1130534357749841932) (lf 119310502125765) (lf 119310502125765)) (node (lf 131957436268774) (lf 8559964868217642598414) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 112711552966797) (lf 16107765827) (lf 112711552966797) (lf 112711552966797)) (node (lf 132504104607917) (lf 9298122878036193493036) (lf 132504104607917) (lf 132504104607917)) (node (lf 134704470204565) (lf 1071946881670430756) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852597337) (lf 972878684648833046) (lf 7852597337) (lf 7852597337))) (node (node (lf 118208171532435) (lf 7895990175650529263644) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642742935) (lf 1135039059573309492) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820701) (lf 1044943975603830854) (lf 6241820701) (lf 6241820701)) (node (lf 3375401) (lf 1071957878195994672) (lf 3375401) (lf 3375401))) (node (node (lf 1466531) (lf 1080959578684112926) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 1080981572540874836) (lf 4228309039) (lf 4228309039)) (node (lf 7449927719) (lf 1044936277747367944) (lf 7449927719) (lf 7449927719)) (lf 3416479))) (node (node (node (lf 1543577607) (lf 1135001672419401772) (lf 1543577607) (lf 1543577607)) (node (lf 8707709976289488486564) (lf 138551887888424) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772262603) (lf 891797947900542990) (lf 15772262603) (lf 15772262603)) (node (lf 7986913395) (lf 7305703364793423233038) (lf 7986913395) (lf 7986913395))) (node (node (lf 86871016292486) (lf 123159530078275) (lf 86871016292486) (lf 86871016292486)) (node (lf 64324987297813) (lf 7896071250339426730030) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748119) (lf 1071947981182058534) (lf 119311441748119) (lf 119311441748119)) (node (lf 9335178535360133824700) (lf 7969741127546529169444) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 153933104447496) (lf 7822284264148849655836) (lf 153933104447496) (lf 153933104447496)) (node (lf 499755) (lf 1080981570527608886) (lf 499755) (lf 499755)) (node (lf 1843423) (lf 1130537662458789992) (lf 1843423) (lf 1843423)) (node (lf 3408193) (lf 972886383511928902) (lf 3408193) (lf 3408193))) (node (node (lf 56628003282983) (lf 918839887703572510) (lf 56628003282983) (lf 56628003282983)) (node (lf 1441187619047702576) (lf 698140414741495816) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 132506789404873) (lf 828743704692031500) (lf 132506789404873) (lf 132506789404873)) (lf 819740898585133084))) (node (node (node (lf 11208417415) (lf 123158390014004) (lf 11208417415) (lf 11208417415)) (node (lf 97318524510375) (lf 918829993038299180) (lf 97318524510375) (lf 97318524510375)) (node (lf 1062970472097415308) (lf 101165472841748) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104664576213) (lf 9002983963562884136974) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1543675923) (lf 138553498501187) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 1080980470479093806) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798001593970114710) (lf 1130533260654116912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 1107986674409717796) (lf 3162371) (lf 3162371))) (node (node (lf 10537312397) (lf 7896161312436369653788) (lf 10537312397) (lf 10537312397)) (node (lf 2056371) (lf 7896161332227578953792) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 6124958618387998687240) (lf 1925283) (lf 1925283)) (node (lf 3490133) (lf 9076689904751377694788) (lf 3490133) (lf 3490133))) (node (node (lf 26940786663461) (lf 7896161313535881281566) (lf 26940786663461) (lf 26940786663461)) (node (lf 680003) (lf 1044920334828765192) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 6494001588452941152268) (lf 1941613) (lf 1941613)) (lf 1134996726765027356)))) (node (node (node (node (lf 1204363) (lf 1134993975838007326) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 109962840096808) (lf 11745452171) (lf 11745452171)) (node (lf 8412670172895966150788) (lf 138001058463756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9298240007368016167084) (lf 8781713105571002810380) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7453250302387237781643) (lf 131954281570368) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941189365801) (lf 123158725492780) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762974726248130400632900) (lf 101166076878884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 6493992586751244533782) (lf 7986667575) (lf 7986667575))) (node (node (lf 117110136283269) (lf 6715389547731715719196) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 131954818580532) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827027) (lf 138005219573878) (lf 1827027) (lf 1827027)) (node (lf 3440927) (lf 1071957877524906022) (lf 3440927) (lf 3440927))) (node (node (lf 12886196380) (lf 900814494077648926) (lf 12886196380) (lf 12886196380)) (node (lf 12685058221) (lf 16107962568) (lf 12685058221) (lf 12685058221)) (node (lf 15906676933) (lf 7969741112153366380552) (lf 15906676933) (lf 15906676933)) (lf 3482023))) (node (node (node (lf 10000343173) (lf 864785690951942188) (lf 10000343173) (lf 10000343173)) (node (lf 90673421238059478307602444) (lf 131953609588776) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119310502125705) (lf 698140415144149006) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957436235950) (lf 828752500919402510) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 918828892453707914) (lf 138551888470140) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131954281685164) (lf 7084360467899201519662) (lf 131954281685164) (lf 131954281685164)) (node (lf 9002984002601856041108) (lf 1130538757407031332) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 206715971502168) (lf 1107986673470193686) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 118209782210711) (lf 7084360458003596869660) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 1080969475899523126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980386013) (lf 1071965573368102982) (lf 16980386013) (lf 16980386013)) (node (lf 3457325) (lf 9002893910262034235440) (lf 3457325) (lf 3457325))) (node (node (lf 88255274414891845003001860) (lf 7822230222052832739358) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516143) (lf 1135039061720793172) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 1107986672530669576) (lf 16577798375) (lf 16577798375)) (lf 3359103))) (node (node (node (lf 2617368583) (lf 123156980588590) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488437388) (lf 16107798568) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871749) (lf 1130531059349127182) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662515) (lf 9002803819577788989454) (lf 16443662515) (lf 16443662515))) (node (node (lf 783713206178758790) (lf 1135023665269669972) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11363716796102272647188) (lf 112163609231406) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311441649815) (lf 101166881308699) (lf 119311441649815) (lf 119311441649815)) (node (lf 25636552766) (lf 7305703376888051138596) (lf 25636552766) (lf 25636552766))) (node (node (lf 153937533632520) (lf 9298023790048298139676) (lf 153937533632520) (lf 153937533632520)) (node (lf 11584834534455200006170) (lf 1135039059707527222) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 106994141370981130044981282) (lf 1108015261108060268) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522881) (lf 1044953873154637912) (lf 3522881) (lf 3522881))) (node (node (lf 88859811084653856798556166) (lf 1080969474288910366) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953575609) (lf 747682759421771784) (lf 12953575609) (lf 12953575609)) (node (lf 128108541542600) (lf 828744804203675660) (lf 128108541542600) (lf 128108541542600)) (lf 109964250284060))) (node (node (node (lf 1122313) (lf 112162401181750) (lf 1122313) (lf 1122313)) (node (lf 131403519221927) (lf 900818893063749676) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449665551) (lf 1044920335634071572) (lf 7449665551) (lf 7449665551)) (node (lf 139104664461493) (lf 828744804740546580) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013723795) (lf 6346391615862070296604) (lf 12013723795) (lf 12013723795)) (node (lf 134702322458773) (lf 9298122879135705120814) (lf 134702322458773) (lf 134702322458773)) (node (lf 729175) (lf 1130537658700693552) (lf 729175) (lf 729175)) (node (lf 3514795) (lf 8560181053094384680996) (lf 3514795) (lf 3514795))) (node (node (lf 8117414155484147122316) (lf 1080981568782778396) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 1008923977160769600) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 8559928836122088685576) (lf 1876069) (lf 1876069)) (node (lf 3424599) (lf 8781623065464292442182) (lf 3424599) (lf 3424599))) (node (node (lf 57727649128487) (lf 1008923974879068190) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728707) (lf 1071941932593037320) (lf 1728707) (lf 1728707)) (node (lf 132507057873101) (lf 7305703363693911605260) (lf 132507057873101) (lf 132507057873101)) (lf 783715955963707422))))) (node (node (node (node (node (lf 548871) (lf 109964250300446) (lf 548871) (lf 548871)) (node (lf 57727649128457) (lf 1135039058096914462) (lf 57727649128457) (lf 57727649128457)) (node (lf 11953940565910645915652) (lf 1130538755527983112) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091621) (lf 972878683977744396) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 109960357789828) (lf 1135007172595253302) (lf 109960357789828) (lf 109960357789828)) (node (lf 131403384971431) (lf 7896026213243641315372) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916691) (lf 1130538756333289492) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513849524) (lf 828753600833699860) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1946329107) (lf 774704900767809564) (lf 1946329107) (lf 1946329107)) (node (lf 9002857884217955877012) (lf 900825490670485556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622493385) (lf 138001998348358) (lf 123709622493385) (lf 123709622493385)) (node (lf 3408153) (lf 8707836070477622345764) (lf 3408153) (lf 3408153))) (node (node (lf 1288063580369010702) (lf 783713199668396062) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 8389140541) (lf 1135039060378615872) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 6493929528659879837704) (lf 7852630117) (lf 7852630117)) (node (lf 3539291) (lf 9076843038133824847960) (lf 3539291) (lf 3539291)))) (node (node (node (lf 7158066364012550996100) (lf 13423370280) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 1135002771930857512) (lf 26941055131685) (lf 26941055131685)) (node (lf 127007083520135) (lf 972862741059141644) (lf 127007083520135) (lf 127007083520135)) (node (lf 1957999) (lf 9002677718788222386190) (lf 1957999) (lf 1957999))) (node (node (lf 3020136461) (lf 13691846819) (lf 3020136461) (lf 3020136461)) (node (lf 35737416605737) (lf 123158993928236) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704470319301) (lf 1130512369127571492) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805928128694) (lf 7969741119849947774998) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 954862087519248516) (lf 1008900885000323100) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 135802505339063) (lf 131955087015988) (lf 135802505339063) (lf 135802505339063)) (node (lf 2056403) (lf 1130531062973005892) (lf 2056403) (lf 2056403)) (node (lf 3195173) (lf 9076770953051996094502) (lf 3195173) (lf 3195173))) (node (node (lf 303139) (lf 6715398556030482104350) (lf 303139) (lf 303139)) (node (lf 16980091037) (lf 123159665279062) (lf 16980091037) (lf 16980091037)) (node (lf 9003074085041038983332) (lf 7969786148149640167432) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 963864889196724268) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 123158187737128) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107668906121) (lf 1130494775464869902) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507192074417) (lf 8781388847497343172622) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3154370575) (lf 15034056899) (lf 3154370575) (lf 3154370575)) (node (lf 16308936883) (lf 900819992709611566) (lf 16308936883) (lf 16308936883)) (node (lf 48934106488855) (lf 1130511269750145062) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436585663037532) (lf 8560262110191096102934) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 963870385950048390) (lf 7084369465202851627036) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115288719541) (lf 1135017069474971702) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980353229) (lf 1130533263338471512) (lf 16980353229) (lf 16980353229)) (node (lf 3359031) (lf 8707836077074692112432) (lf 3359031) (lf 3359031))) (node (node (lf 1026919682631049378) (lf 900819991635869726) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819292335) (lf 137997836312584) (lf 12819292335) (lf 12819292335)) (node (lf 16040911015) (lf 6493893502061884063756) (lf 16040911015) (lf 16040911015)) (lf 3506559))) (node (node (node (lf 9597689991) (lf 1135002771931029550) (lf 9597689991) (lf 9597689991)) (node (lf 61026184060943) (lf 123159664312360) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886822541) (lf 1107970730014720014) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 1071957875914293262) (lf 2007157) (lf 2007157))) (node (node (lf 122889) (lf 131955757334595) (lf 122889) (lf 122889)) (node (lf 99517816152213) (lf 1135017068938100782) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653068439) (lf 891809493645049904) (lf 135804653068439) (lf 135804653068439)) (node (lf 16980385985) (lf 9076590807967389319204) (lf 16980385985) (lf 16980385985))) (node (node (lf 1269907) (lf 131954818383900) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 131954818678848) (lf 2056381) (lf 2056381)) (node (lf 1876131) (lf 5239505895649074839560) (lf 1876131) (lf 1876131)) (node (lf 3293509) (lf 1071984267011932264) (lf 3293509) (lf 3293509))) (node (node (lf 127005338427527) (lf 131954818400286) (lf 127005338427527) (lf 127005338427527)) (node (lf 12953526449) (lf 138001058430984) (lf 12953526449) (lf 12953526449)) (node (lf 16040960235) (lf 6493992581253686394892) (lf 16040960235) (lf 16040960235)) (lf 963859940924637212)))) (node (node (node (node (lf 1204357) (lf 963857187447791646) (lf 1204357) (lf 1204357)) (node (lf 10920940892388331913224) (lf 112161729118248) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 125908377215173) (lf 1130485979237498892) (lf 125908377215173) (lf 125908377215173)) (node (lf 139104396091565) (lf 1098979473544347660) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 13422895236) (lf 112163072270400) (lf 13422895236) (lf 13422895236)) (node (lf 7010555477762724118670) (lf 7822284272944942678060) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8929188018558074372242) (lf 1044920335768289302) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 891813891221798932) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 109961632088092) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633159703) (lf 1008911881727377460) (lf 65424633159703) (lf 65424633159703)) (node (lf 761939) (lf 138004280049768) (lf 761939) (lf 761939)) (node (lf 3391773) (lf 7305703377987562766374) (lf 3391773) (lf 3391773))) (node (node (lf 14966579343) (lf 112160789561374) (lf 14966579343) (lf 14966579343)) (node (lf 4094009373) (lf 138552156946556) (lf 4094009373) (lf 4094009373)) (node (lf 7852564517) (lf 6493992579054663139336) (lf 7852564517) (lf 7852564517)) (node (lf 3195235) (lf 9076897092324469669996) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4630585349) (lf 15032934440) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416781) (lf 954862082686615592) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035937878814244998) (lf 1062934733606715404) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909359) (lf 828744804337893390) (lf 909359) (lf 909359))) (node (node (lf 95118293049477) (lf 117661167542358) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783085) (lf 1080980470344876076) (lf 106114751783085) (lf 106114751783085)) (node (lf 134704738771093) (lf 1130531060825522212) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913385) (lf 9076590800270807924758) (lf 7986913385) (lf 7986913385))) (node (node (lf 5838921751) (lf 7084333436405832597532) (lf 5838921751) (lf 5838921751)) (node (lf 100617327796375) (lf 1080981570393391156) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956932425629850) (lf 1130537660042870852) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3211559) (lf 972878686393663536) (lf 3211559) (lf 3211559))) (node (node (lf 1351843) (lf 7822203200455068467230) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 138553499156604) (lf 4362592303) (lf 4362592303)) (node (lf 7047274567) (lf 882806691161735176) (lf 7047274567) (lf 7047274567)) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 123158389948460) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130304007577741) (lf 116561655005224) (lf 130304007577741) (lf 130304007577741)) (node (lf 8560262138234951729288) (lf 138001058480142) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175177905) (lf 828753600431046670) (lf 16175177905) (lf 16175177905))) (node (node (lf 96217938911371) (lf 138552156323907) (lf 96217938911371) (lf 96217938911371)) (node (lf 8929043885775664726162) (lf 900825490267832366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12617969311018801217558) (lf 1130531060959739942) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16980549869) (lf 6494001601647080685604) (lf 16980549869) (lf 16980549869))) (node (node (lf 5972877333) (lf 1080963976596471836) (lf 5972877333) (lf 5972877333)) (node (lf 12886417590) (lf 1008922876978036790) (lf 12886417590) (lf 12886417590)) (node (lf 15101321375) (lf 1130533264412213352) (lf 15101321375) (lf 15101321375)) (node (lf 3506491) (lf 9076861030542101807152) (lf 3506491) (lf 3506491))) (node (node (lf 1368103) (lf 1008906382692761630) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702576) (lf 1130481580922486792) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9076870068535266164902) (lf 5534689831825006821388) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 89620666974236))) (node (node (node (lf 10134610055) (lf 963869287243235380) (lf 10134610055) (lf 10134610055)) (node (lf 91277957880799342247591950) (lf 138553498501160) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1062962225558880396) (lf 1130494775867523092) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389566517) (lf 8560181040999756775438) (lf 8389566517) (lf 8389566517))) (node (node (lf 401421) (lf 16107962435) (lf 401421) (lf 401421)) (node (lf 103916265447573) (lf 131955086966830) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 1044931880975925296) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16913268928) (lf 1062950678135930916) (lf 16913268928) (lf 16913268928))) (node (node (lf 10478164980977407000588) (lf 123158993797148) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056383) (lf 123158994092096) (lf 2056383) (lf 2056383)) (node (lf 1892515) (lf 828739306377019400) (lf 1892515) (lf 1892515)) (node (lf 3293511) (lf 1108016362565845102) (lf 3293511) (lf 3293511))) (node (node (lf 1035923583015338118) (lf 123158993813534) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 565315) (lf 1130512367248523272) (lf 565315) (lf 565315)) (node (lf 16040943787) (lf 8560027917512914272268) (lf 16040943787) (lf 16040943787)) (lf 123158389817372)))) (node (node (node (node (lf 1204359) (lf 131952335372318) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 131952938418216) (lf 11745468587) (lf 11745468587)) (node (lf 8412670172896167502018) (lf 792718755963994124) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497500845) (lf 8560262104693537964044) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476787339) (lf 123158188548160) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 9298023798844391161900) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972254741) (lf 1130494776941264932) (lf 48933972254741) (lf 48933972254741)) (node (lf 974903) (lf 1098979474081218580) (lf 974903) (lf 974903))) (node (node (lf 99516339626117) (lf 123155771621404) (lf 99516339626117) (lf 99516339626117)) (node (lf 11437512780695877238806) (lf 954873084245606452) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1810635) (lf 138005085356148) (lf 1810635) (lf 1810635)) (node (lf 3522845) (lf 891813892429758502) (lf 3522845) (lf 3522845))) (node (node (lf 15100797085) (lf 131951998861342) (lf 15100797085) (lf 15100797085)) (node (lf 12953559213) (lf 123159665246294) (lf 12953559213) (lf 12953559213)) (node (lf 15638241477) (lf 9002749773083725561864) (lf 15638241477) (lf 15638241477)) (lf 3211625))) (node (node (node (lf 4630683653) (lf 783720904101576748) (lf 4630683653) (lf 4630683653)) (node (lf 90673421238059478307651620) (lf 1135006070465789992) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128106595147973) (lf 1098963530625744908) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080995317913796782) (lf 9076473702282449567758) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 774704907278172292) (lf 16107765955) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105564995961004) (lf 131956429127724) (lf 105564995961004) (lf 105564995961004)) (node (lf 9003002018649834406084) (lf 1130534359360454692) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 206716105818216) (lf 1044936278686892054) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 118209782145171) (lf 1008901984511967260) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 900825490804703286) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369885) (lf 1130531063107223622) (lf 8389369885) (lf 8389369885)) (node (lf 3457321) (lf 1098979475960266800) (lf 3457321) (lf 3457321))) (node (node (lf 1351717) (lf 9297942726354516951070) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 9298122900026426048596) (lf 4228309023) (lf 4228309023)) (node (lf 7986798663) (lf 1062950676256882696) (lf 7986798663) (lf 7986798663)) (lf 3441021))) (node (node (node (lf 2617319431) (lf 864786796906020910) (lf 2617319431) (lf 2617319431)) (node (lf 8707655931444491223180) (lf 116561923440680) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 1130512367651176462) (lf 13758980235) (lf 13758980235)) (node (lf 7986896947) (lf 7969786151448175050766) (lf 7986896947) (lf 7986896947))) (node (node (lf 95667109314694) (lf 123159530987604) (lf 95667109314694) (lf 95667109314694)) (node (lf 11363464594523139899412) (lf 1008911881324724270) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 122610110881991) (lf 1130534359494672422) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986864191) (lf 9002758795676143108132) (lf 7986864191) (lf 7986864191))) (node (node (lf 1261056275651919880) (lf 7896071240443822080028) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 516147) (lf 9298122883533751631926) (lf 516147) (lf 516147)) (node (lf 15101305049) (lf 1130538761970434152) (lf 15101305049) (lf 15101305049)) (node (lf 3440961) (lf 1044943977549987910) (lf 3440961) (lf 3440961))) (node (node (lf 30239321546759) (lf 7822284265248361283614) (lf 30239321546759) (lf 30239321546759)) (node (lf 175926223028272) (lf 1130485978969063432) (lf 175926223028272) (lf 175926223028272)) (node (lf 132506789388489) (lf 7969660049559096819724) (lf 132506789388489) (lf 132506789388489)) (lf 864780749122306076))) (node (node (node (lf 13355901063) (lf 131953476263988) (lf 13355901063) (lf 13355901063)) (node (lf 97318524510351) (lf 7822203208151649861676) (lf 97318524510351) (lf 97318524510351)) (node (lf 909383) (lf 138001058529300) (lf 909383) (lf 909383)) (node (lf 139104664576181) (lf 9076770939857856561166) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10134659219) (lf 138553499082876) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025301) (lf 9298113871936450363438) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 1071953478740197424) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 7305793448880598712356) (lf 3187075) (lf 3187075))) (node (node (lf 12684861589) (lf 1008922875233206300) (lf 12684861589) (lf 12684861589)) (node (lf 1400987) (lf 1008922877649125440) (lf 1400987) (lf 1400987)) (node (lf 1990851) (lf 6493893499862860808200) (lf 1990851) (lf 1990851)) (node (lf 3539285) (lf 9076770969544670511172) (lf 3539285) (lf 3539285))) (node (node (lf 22542605918217) (lf 1008922875367424030) (lf 22542605918217) (lf 22542605918217)) (node (lf 1614019) (lf 1130531058946473992) (lf 1614019) (lf 1614019)) (node (lf 1639378441399517284) (lf 7305658327697637818380) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 1134992876326379548)))) (node (node (node (node (lf 1335435) (lf 94568939094056) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 112161863352360) (lf 15772016811) (lf 15772016811)) (node (lf 1630279) (lf 882790748511567884) (lf 1630279) (lf 1630279)) (node (lf 8855504637150434525356) (lf 9076861010750892507148) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1155085) (lf 131954280783936) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 131954818514988) (lf 3288719405) (lf 3288719405)) (node (lf 102762089264516544363790356) (lf 138001058660388) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805995245751) (lf 828752501456273430) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 810733704834072708) (lf 7084324429206577840156) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101717107957911) (lf 1135017069340753972) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827019) (lf 891820488761327684) (lf 1827019) (lf 1827019)) (node (lf 3473695) (lf 1098979475289178150) (lf 3473695) (lf 3473695))) (node (node (lf 15033680028) (lf 918828892587130910) (lf 15033680028) (lf 15033680028)) (node (lf 12685058205) (lf 138553499123836) (lf 12685058205) (lf 12685058205)) (node (lf 15906676901) (lf 8560036922513145774088) (lf 15906676901) (lf 15906676901)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 112161730093100) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 109964048203816) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147913) (lf 1130485979371716622) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407344877742) (lf 7231862345302922264590) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7527046286980775231620) (lf 116561924350036) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 900818893197967406) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 792724804284579878) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072827) (lf 7305793441184017317910) (lf 2072827) (lf 2072827))) (node (node (lf 118209782145159) (lf 900818891990007836) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925142) (lf 954873084379824182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 1130534361642156102) (lf 15101304989) (lf 15101304989)) (node (lf 3457327) (lf 7969885249331675054128) (lf 3457327) (lf 3457327))) (node (node (lf 88255274414894044026257412) (lf 7896017198347805163550) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516127) (lf 131956429471830) (lf 516127) (lf 516127)) (node (lf 15638257863) (lf 8560262102494514708488) (lf 15638257863) (lf 15638257863)) (lf 3383707))) (node (node (node (lf 4764852231) (lf 123156979802158) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 138552156323880) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1062934733740933134) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880275) (lf 882806691564388366) (lf 16577880275) (lf 16577880275))) (node (node (lf 1006739465) (lf 1135023662652096579) (lf 1006739465) (lf 1006739465)) (node (lf 11363716799950764670996) (lf 954873083842953262) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804250415255) (lf 101166882185264) (lf 135804250415255) (lf 135804250415255)) (node (lf 25636487230) (lf 7969786163542802956324) (lf 25636487230) (lf 25636487230))) (node (node (lf 237595) (lf 112163609083932) (lf 237595) (lf 237595)) (node (lf 1564861) (lf 112163609378880) (lf 1564861) (lf 1564861)) (node (lf 1892581) (lf 1130538762238869612) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 1062968271664152664) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120682653817520134) (lf 112163609100318) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12953575601) (lf 1130494775062216712) (lf 12953575601) (lf 12953575601)) (node (lf 131957033582792) (lf 7969669056758351577100) (lf 131957033582792) (lf 131957033582792)) (lf 112160655564828))) (node (node (node (lf 2751537159) (lf 123157517459510) (lf 2751537159) (lf 2751537159)) (node (lf 105015240155279) (lf 918833291573231660) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 1130531059751780372) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 6493992585651732906004) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161207443) (lf 6715326497336932417564) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 131956429144110) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 729173) (lf 1107982275759226928) (lf 729173) (lf 729173)) (node (lf 3547567) (lf 8707755005684329529380) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 9298122869240100470812) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 1080981571198697536) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 8781289765007005958152) (lf 7315726437) (lf 7315726437)) (node (lf 3490135) (lf 9076770970644182138950) (lf 3490135) (lf 3490135))) (node (node (lf 57727112241161) (lf 1080981568916996126) (lf 57727112241161) (lf 57727112241161)) (node (lf 1613893) (lf 1130534357481406472) (lf 1613893) (lf 1613893)) (node (lf 132507057873069) (lf 7969786150348663422988) (lf 132507057873069) (lf 132507057873069)) (lf 810734798842003486))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112161126072350) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920688686960707141640) (lf 783720896249823272) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 117111747322053) (lf 698136016963354636) (lf 117111747322053) (lf 117111747322053)) (node (lf 132507057823949) (lf 1044936278015803404) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 109960357789828) (lf 1135007169977540662) (lf 109960357789828) (lf 109960357789828)) (node (lf 131403384971407) (lf 1008906383632285740) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309215443) (lf 792718756635082774) (lf 16309215443) (lf 16309215443)) (node (lf 1103514964915290292) (lf 828759098391920660) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3557007381) (lf 783712100156768284) (lf 3557007381) (lf 3557007381)) (node (lf 9002857885867424645268) (lf 918839889179967540) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123159866687700) (lf 118759605100632) (lf 123159866687700) (lf 123159866687700)) (node (lf 3424537) (lf 8781713118765142343716) (lf 3424537) (lf 3424537))) (node (node (lf 10671546511) (lf 819741997224230942) (lf 10671546511) (lf 10671546511)) (node (lf 4094074925) (lf 116561924390996) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 828744803935240200) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 9076861052532334362712) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 13691805736) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 864790088797028392) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023044231) (lf 1130522263121756172) (lf 127008023044231) (lf 127008023044231)) (node (lf 909419) (lf 6051207674188580175886) (lf 909419) (lf 909419))) (node (node (lf 95118293049483) (lf 13691846851) (lf 95118293049483) (lf 95118293049483)) (node (lf 3288703017) (lf 131955086950444) (lf 3288703017) (lf 3288703017)) (node (lf 117112149942421) (lf 972867689868099620) (lf 117112149942421) (lf 117112149942421)) (node (lf 1112522164304265398) (lf 828759098526138390) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1237015) (lf 1080958479038251036) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 1008922876843819060) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728667) (lf 1062957274601717828) (lf 1728667) (lf 1728667)) (node (lf 3309861) (lf 9076861025044543668262) (lf 3309861) (lf 3309861))) (node (node (lf 319523) (lf 7084333437505344225310) (lf 319523) (lf 319523)) (node (lf 9298023808193998979228) (lf 131955758301270) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892455) (lf 8560081958509419560968) (lf 1892455) (lf 1892455)) (lf 3473785))) (node (node (node (lf 11074183301) (lf 123156845396003) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 131954280759336) (lf 97318390243469) (lf 97318390243469)) (node (lf 1044953874296258756) (lf 792718756098211854) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16175194289) (lf 9002749776382260445198) (lf 16175194289) (lf 16175194289))) (node (node (lf 253967) (lf 16107798595) (lf 253967) (lf 253967)) (node (lf 12282388627) (lf 7822239238048180518958) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 1130512369261789222) (lf 65426915254295) (lf 65426915254295)) (node (lf 1711436585663037500) (lf 9076770944255903072278) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 963870386419851398) (lf 900819991501651996) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105565532897460) (lf 963882482657837110) (lf 105565532897460) (lf 105565532897460)) (node (lf 14832738461) (lf 1130534362850115672) (lf 14832738461) (lf 14832738461)) (node (lf 3424567) (lf 9002983982254581809200) (lf 3424567) (lf 3424567))) (node (node (lf 1026915284114751620) (lf 918834390145351710) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819292319) (lf 698134917183275016) (lf 12819292319) (lf 12819292319)) (node (lf 16577781959) (lf 828740406157099020) (lf 16577781959) (lf 16577781959)) (lf 3539327))) (node (node (node (lf 10134560903) (lf 864790095440904244) (lf 10134560903) (lf 10134560903)) (node (lf 61026049810471) (lf 131955757334568) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629901) (lf 1130538755930636302) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389566579) (lf 1098979473678565390) (lf 8389566579) (lf 8389566579))) (node (node (lf 401423) (lf 1135024764781297750) (lf 401423) (lf 401423)) (node (lf 134702322573477) (lf 954875282866208814) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116066455) (lf 1130512369932877872) (lf 135804116066455) (lf 135804116066455)) (node (lf 16175079617) (lf 891813892295540772) (lf 16175079617) (lf 16175079617))) (node (node (lf 1269899) (lf 1135017067730141212) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 1135017070146060352) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 5460866824533992112136) (lf 1925351) (lf 1925351)) (node (lf 3342661) (lf 1099005864776204392) (lf 3342661) (lf 3342661))) (node (node (lf 127005875298439) (lf 1135017067864358942) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953526449) (lf 882790748243132424) (lf 12953526449) (lf 12953526449)) (node (lf 15906726091) (lf 828752500785184780) (lf 15906726091) (lf 15906726091)) (lf 963856087936163868)))) (node (node (node (node (lf 1335429) (lf 123156242350110) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 954857684640038952) (lf 1400875) (lf 1400875)) (node (lf 117111478853765) (lf 738675560435449868) (lf 117111478853765) (lf 117111478853765)) (node (lf 132507057627309) (lf 1107986672799105036) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9597722763) (lf 112163071483968) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 7896071249239915102252) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 1130531059885998102) (lf 1744981) (lf 1744981)) (node (lf 974963) (lf 972878684514615316) (lf 974963) (lf 974963))) (node (node (lf 99516339626131) (lf 112160655343644) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437260579116744491030) (lf 1080969475765305396) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1558296054108602394) (lf 129754721378412) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3440925) (lf 7969786164642314584102) (lf 3440925) (lf 3440925))) (node (node (lf 105014031999119) (lf 954849988058611742) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107757) (lf 123159531028564) (lf 8389107757) (lf 8389107757)) (node (lf 6778560549) (lf 828752500516749320) (lf 6778560549) (lf 6778560549)) (lf 3228003))) (node (node (node (lf 2483134469) (lf 15033983016) (lf 2483134469) (lf 2483134469)) (node (lf 33538124849165) (lf 963869282075574312) (lf 33538124849165) (lf 33538124849165)) (node (lf 8486466154191170060422) (lf 1130533258238197772) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507192090799) (lf 7305586271203111387150) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112710479093893) (lf 15034024003) (lf 112710479093893) (lf 112710479093893)) (node (lf 132503030849709) (lf 1008923975818592300) (lf 132503030849709) (lf 132503030849709)) (node (lf 134705007206597) (lf 1062939682415673380) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913369) (lf 882806692101259286) (lf 7986913369) (lf 7986913369))) (node (node (lf 47832447049751) (lf 900815593455075356) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418983) (lf 131956429193268) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 1130538759554515012) (lf 1810525) (lf 1810525)) (node (lf 3309863) (lf 1044936280431722544) (lf 3309863) (lf 3309863))) (node (node (lf 1368227) (lf 7895990176750040891422) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 138554572898428) (lf 4362592287) (lf 4362592287)) (node (lf 7047274535) (lf 891813890416492552) (lf 7047274535) (lf 7047274535)) (lf 3375485))) (node (node (node (lf 1105927) (lf 131952939393068) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 15034023976) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296258696) (lf 882790748645785614) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175145137) (lf 8781397854696597929998) (lf 16175145137) (lf 16175145137))) (node (node (lf 96217938911367) (lf 963886874261880899) (lf 96217938911367) (lf 96217938911367)) (node (lf 1482805) (lf 918839888777314350) (lf 1482805) (lf 1482805)) (node (lf 12618104419557713788950) (lf 1062940781927301158) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980484317) (lf 828753601907441700) (lf 16980484317) (lf 16980484317))) (node (node (lf 5972877321) (lf 900825489059872796) (lf 5972877321) (lf 5972877321)) (node (lf 12886417588) (lf 1080980471015964726) (lf 12886417588) (lf 12886417588)) (node (lf 14967038111) (lf 1071984265065775208) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 972885284000301124) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 1080963976730689566) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047702576) (lf 698139315229851656) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1908841) (lf 6051198665889813790732) (lf 1908841) (lf 1908841)) (lf 810737553593761820))) (node (node (node (lf 11208351879) (lf 123157383241780) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 138554572242984) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062970472097464460) (lf 792718756500865044) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7852433461) (lf 9076689875064563744782) (lf 7852433461) (lf 7852433461))) (node (node (lf 401417) (lf 16107962563) (lf 401417) (lf 401417)) (node (lf 134702859493557) (lf 1135019267961356334) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076770979996205891734) (lf 1130531061630828592) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16107962560) (lf 1071957877390688292) (lf 16107962560) (lf 16107962560))) (node (node (lf 10478164998020038606868) (lf 131955086819356) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 131955087114304) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 7969624018563054534664) (lf 1990891) (lf 1990891)) (node (lf 3342663) (lf 1108019661100728436) (lf 3342663) (lf 3342663))) (node (node (lf 1035927981061849222) (lf 131955086835742) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 581699) (lf 972862740790706184) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 8781388846397831544844) (lf 15772246187) (lf 15772246187)) (lf 131952335355932)))) (node (node (node (node (lf 1335431) (lf 131951999082526) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 1135001672419213352) (lf 11611234443) (lf 11611234443)) (node (lf 8412634141899923931268) (lf 1130500272888872972) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139104127393965) (lf 8707836057283482812428) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624270987) (lf 123158187761728) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 112163609215020) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610133) (lf 792723704772952100) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986667575) (lf 9002983966861419020308) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670533) (lf 131951864643612) (lf 117108525670533) (lf 117108525670533)) (node (lf 11437512784544503480342) (lf 963880283500363828) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2056413) (lf 135252279214107) (lf 2056413) (lf 2056413)) (node (lf 3359007) (lf 972878685722574886) (lf 3359007) (lf 3359007))) (node (node (lf 15101075615) (lf 6420241643651337650206) (lf 15101075615) (lf 15101075615)) (node (lf 12953559197) (lf 131955758268502) (lf 12953559197) (lf 12953559197)) (node (lf 15638241445) (lf 6494001586253917896712) (lf 15638241445) (lf 15638241445)) (lf 3178861))) (node (node (node (lf 4630814725) (lf 810742501865848876) (lf 4630814725) (lf 4630814725)) (node (lf 90673421184014633310388236) (lf 109963377033256) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 110514274869385) (lf 1130537656284774412) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080995317913796782) (lf 6125057700878335901710) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 918820095354028164) (lf 138551888207996) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 131953275027628) (lf 1135030262943416364) (lf 131953275027628) (lf 131953275027628)) (node (lf 8117540287063797563540) (lf 1098968479434702884) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 206716105818200) (lf 1071957876451164182) (lf 206716105818200) (lf 206716105818200))) (node (node (lf 100615985488007) (lf 1080959578549895196) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 7896071254737473241142) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305045) (lf 1062958374113345606) (lf 15101305045) (lf 15101305045)) (node (lf 3375405) (lf 1107986675215024176) (lf 3375405) (lf 3375405))) (node (node (lf 29140078370853) (lf 900818892124225566) (lf 29140078370853) (lf 29140078370853)) (node (lf 516151) (lf 131956429455444) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 1071957875511640072) (lf 6912794663) (lf 6912794663)) (lf 3506557))) (node (node (node (lf 4764803079) (lf 112161864310830) (lf 4764803079) (lf 4764803079)) (node (lf 8707709976289488486540) (lf 117661435084840) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772246155) (lf 1130522263255973902) (lf 15772246155) (lf 15772246155)) (node (lf 16577896691) (lf 8560081961807954444302) (lf 16577896691) (lf 16577896691))) (node (node (lf 95668115988618) (lf 131955623100451) (lf 95668115988618) (lf 95668115988618)) (node (lf 11363716799950764785700) (lf 1080969475362652206) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 122610110881943) (lf 1130537658029604902) (lf 122610110881943) (lf 122610110881943)) (node (lf 25636552814) (lf 828759099465662500) (lf 25636552814) (lf 25636552814))) (node (node (lf 153937533648916) (lf 1008911880116764700) (lf 153937533648916) (lf 153937533648916)) (node (lf 516139) (lf 131956429209654) (lf 516139) (lf 516139)) (node (lf 1843421) (lf 1130534364192292972) (lf 1843421) (lf 1843421)) (node (lf 3473729) (lf 1071965575314260038) (lf 3473729) (lf 3473729))) (node (node (lf 56628540203047) (lf 7896071241543333707806) (lf 56628540203047) (lf 56628540203047)) (node (lf 175926223011888) (lf 738675560167014408) (lf 175926223011888) (lf 175926223011888)) (node (lf 1080992019110461640) (lf 6124994649384040972300) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 864776894858919964))) (node (node (node (lf 13356032135) (lf 1135006073083625524) (lf 13356032135) (lf 13356032135)) (node (lf 105015240155303) (lf 7895990184446622285868) (lf 105015240155303) (lf 105015240155303)) (node (lf 581647) (lf 1130511268542185492) (lf 581647) (lf 581647)) (node (lf 134706483601589) (lf 9076861011850404134926) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013707411) (lf 138554572562556) (lf 12013707411) (lf 12013707411)) (node (lf 103915996881045) (lf 1008923975952810030) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401685) (lf 1130534360165761072) (lf 5973401685) (lf 5973401685)) (node (lf 3350935) (lf 7969876235535350530084) (lf 3350935) (lf 3350935))) (node (node (lf 14832345237) (lf 1080980469271134236) (lf 14832345237) (lf 14832345237)) (node (lf 2056363) (lf 1080980471687053376) (lf 2056363) (lf 2056363)) (node (lf 1990819) (lf 828740405888663560) (lf 1990819) (lf 1990819)) (node (lf 3359063) (lf 9076861041537218084932) (lf 3359063) (lf 3359063))) (node (node (lf 57727112241189) (lf 1080980469405351966) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630403) (lf 1062934733338279944) (lf 1630403) (lf 1630403)) (node (lf 1639370194860933164) (lf 7969741114352389636108) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 89620801191966)))) (node (node (node (node (lf 1597579) (lf 98966985670696) (lf 1597579) (lf 1597579)) (node (lf 15771984011) (lf 954858784151683112) (lf 15771984011) (lf 15771984011)) (node (lf 12027736550504384708614) (lf 1130511268005314572) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9298240007368015970476) (lf 6051198666989325418510) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1946263563) (lf 1135012670153392192) (lf 1946263563) (lf 1946263563)) (node (lf 35737416622121) (lf 1135017068803883052) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400632852) (lf 882795697320525860) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805189939383) (lf 7231862349700968775702) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 954848892909928580) (lf 918828892452913180) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669491) (lf 954875283268862004) (lf 135802102669491) (lf 135802102669491)) (node (lf 2056415) (lf 1130512371275055172) (lf 2056415) (lf 2056415)) (node (lf 3490079) (lf 1107986674543935526) (lf 3490079) (lf 3490079))) (node (node (lf 123158188507292) (lf 7895981169550786134046) (lf 123158188507292) (lf 123158188507292)) (node (lf 16980091061) (lf 138554572865660) (lf 16980091061) (lf 16980091061)) (node (lf 16443547845) (lf 9002758780282980319240) (lf 16443547845) (lf 16443547845)) (lf 3375481))) (node (node (node (lf 13221568645) (lf 112163273670700) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 112163071459368) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107668906181) (lf 738675560569667598) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507192107241) (lf 7305649321597894688782) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 918828892453707908) (lf 117661435084867) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3691421747) (lf 7822230230848925761582) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834291348) (lf 1130500274633703462) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056435) (lf 7969876227838769135638) (lf 2056435) (lf 2056435))) (node (node (lf 819742003734659206) (lf 918833290499489820) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 963880283634581558) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832804045) (lf 1130537660177088582) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 8560181059691454447664) (lf 3375413) (lf 3375413))) (node (node (lf 99517413499013) (lf 1008905283181117470) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 1135030265761988694) (lf 12953575607) (lf 12953575607)) (node (lf 15638257831) (lf 9076861008551869251592) (lf 15638257831) (lf 15638257831)) (lf 3408255))) (node (node (node (lf 2617434119) (lf 123158389964846) (lf 2617434119) (lf 2617434119)) (node (lf 26941189349415) (lf 123159530078248) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871693) (lf 1071941932995690510) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880243) (lf 891813890819145742) (lf 16577880243) (lf 16577880243))) (node (node (lf 3288457229) (lf 123159664943190) (lf 3288457229) (lf 3288457229)) (node (lf 101716973740197) (lf 963880283097710638) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116164807) (lf 138001058758704) (lf 135804116164807) (lf 135804116164807)) (node (lf 210014640652350) (lf 8560081973902582349860) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 253979) (lf 954873082634993692) (lf 253979) (lf 253979)) (node (lf 1548467) (lf 954873085050912832) (lf 1548467) (lf 1548467)) (node (lf 1925349) (lf 1130537662861443182) (lf 1925349) (lf 1925349)) (node (lf 3178821) (lf 1071975470918910040) (lf 3178821) (lf 3178821))) (node (node (lf 88859811120685952352403462) (lf 954873082769211422) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1581247) (lf 792718755695558664) (lf 1581247) (lf 1581247)) (node (lf 131957033566408) (lf 8559964867118130970636) (lf 131957033566408) (lf 131957033566408)) (lf 112163273539612))) (node (node (node (lf 73733) (lf 123157516673078) (lf 73733) (lf 73733)) (node (lf 131404458762415) (lf 7822230229749414133804) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 1130533258775068692) (lf 5839167571) (lf 5839167571)) (node (lf 134705544077493) (lf 828752501322055700) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14161436819) (lf 900806797361922076) (lf 14161436819) (lf 14161436819)) (node (lf 9002857885867424759972) (lf 1135030263077634094) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509781) (lf 1130538758212337712) (lf 123709622509781) (lf 123709622509781)) (node (lf 3408145) (lf 9002902910864219226148) (lf 3408145) (lf 3408145))) (node (node (lf 10551816850382935736334) (lf 131956428996636) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575925) (lf 9298122889031309770816) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 6493920521460625080328) (lf 7852597349) (lf 7852597349)) (node (lf 3539287) (lf 9076843028238220197958) (lf 3539287) (lf 3539287))) (node (node (lf 26940786647049) (lf 9298122870339612098590) (lf 26940786647049) (lf 26940786647049)) (node (lf 1459221260487139394) (lf 1098963530357309448) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 139104127639757) (lf 8781442889593360089100) (lf 139104127639757) (lf 139104127639757)) (lf 864780749256523806))))) (node (node (node (node (node (lf 1106053) (lf 112160789782558) (lf 1106053) (lf 1106053)) (node (lf 10920940888539839889416) (lf 864785690750451752) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 125907840344261) (lf 698139315498287116) (lf 125907840344261) (lf 125907840344261)) (node (lf 132507057823917) (lf 1062950676525318156) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 109960357789828) (lf 109964048228416) (lf 109960357789828) (lf 109960357789828)) (node (lf 131403384938639) (lf 900825490133614636) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 101165472858134) (lf 14430134419) (lf 14430134419)) (node (lf 9298262528114529304756) (lf 7969786154746709934100) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5704491029) (lf 810733698323644444) (lf 5704491029) (lf 5704491029)) (node (lf 1499191) (lf 7822284277342989189172) (lf 1499191) (lf 1499191)) (node (lf 123159866687688) (lf 138003206307928) (lf 123159866687688) (lf 123159866687688)) (node (lf 3522841) (lf 9076861023945032040484) (lf 3522841) (lf 3522841))) (node (node (lf 12819095703) (lf 864777994169024542) (lf 12819095703) (lf 12819095703)) (node (lf 4094074909) (lf 15034056904) (lf 4094074909) (lf 4094074909)) (node (lf 7315693605) (lf 9076473698983914684424) (lf 7315693605) (lf 7315693605)) (node (lf 3514795) (lf 9076861061328427384936) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 116561319460904) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 109963242799144) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575462789314) (lf 1044920335097200652) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449960495) (lf 6124994650483552600078) (lf 7449960495) (lf 7449960495))) (node (node (lf 112710479093899) (lf 116561655005251) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362477613) (lf 1135019267827138604) (lf 4362477613) (lf 4362477613)) (node (lf 134704738771141) (lf 1130522264732368932) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805122822326) (lf 7969786155846221561878) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 3691241495) (lf 9297933718055750565916) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669479) (lf 1080980470881746996) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056395) (lf 1130533261996294212) (lf 2056395) (lf 2056395)) (node (lf 3326245) (lf 882806693846089776) (lf 3326245) (lf 3326245))) (node (node (lf 352291) (lf 900815593589293086) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 1135024767532761174) (lf 1564735) (lf 1564735)) (node (lf 7449944167) (lf 8781442887394336833544) (lf 7449944167) (lf 7449944167)) (lf 3539321))) (node (node (node (lf 13221666949) (lf 123156846370860) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 1135012667535654952) (lf 130304007577765) (lf 130304007577765)) (node (lf 972888033719779464) (lf 1130500273023090702) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177961) (lf 9076536752677232869390) (lf 16175177961) (lf 16175177961))) (node (node (lf 385039) (lf 16107798723) (lf 385039) (lf 385039)) (node (lf 16308953267) (lf 1008906383766503470) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 1130522264866586662) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711436585662906428) (lf 9076843001849941131286) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 7896026205551422750854) (lf 7896026204447548293148) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565532897460) (lf 123158994010166) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980353181) (lf 1130537661385048152) (lf 16980353181) (lf 16980353181)) (node (lf 3359035) (lf 9076770958549554233392) (lf 3359035) (lf 3359035))) (node (node (lf 1026919682161262724) (lf 7822239229252087496734) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12819226783) (lf 1130480481410842632) (lf 12819226783) (lf 12819226783)) (node (lf 16577781927) (lf 7305550241306580729868) (lf 16577781927) (lf 16577781927)) (lf 734173611149213724))) (node (node (node (lf 11208302727) (lf 864790088998453300) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 1135024762163740712) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464516) (lf 738675560972320788) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8389566565) (lf 1107986672933322766) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288440841) (lf 1135024762163740739) (lf 3288440841) (lf 3288440841)) (node (lf 134702322573461) (lf 963882482120966190) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571270) (lf 972874286937866288) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16913400032) (lf 972878685588357156) (lf 16913400032) (lf 16913400032))) (node (node (lf 1286173) (lf 954875281658249244) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 954875284074168384) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 5534653800828964536328) (lf 1990887) (lf 1990887)) (node (lf 3162439) (lf 1108013064030961768) (lf 3162439) (lf 3162439))) (node (node (lf 819750800901554310) (lf 954875281792466974) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1581241) (lf 1130511267736879112) (lf 1581241) (lf 1581241)) (node (lf 15906726059) (lf 7305649320498383061004) (lf 15906726059) (lf 15906726059)) (lf 123156242333724)))) (node (node (node (node (lf 1597573) (lf 123155906060318) (lf 1597573) (lf 1597573)) (node (lf 3154485291) (lf 963864884028997672) (lf 3154485291) (lf 3154485291)) (node (lf 125908377247941) (lf 1130493675819008012) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104127590605) (lf 8560181039900245147660) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476770955) (lf 954868679756505152) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 1008911881190506540) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 51133264076821) (lf 1130534358420930582) (lf 51133264076821) (lf 51133264076821)) (node (lf 974951) (lf 1044936278552674324) (lf 974951) (lf 974951))) (node (node (lf 117108525670547) (lf 954848888546983964) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578662) (lf 9298023803242437673012) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1827037) (lf 138004548485228) (lf 1827037) (lf 1827037)) (node (lf 3473693) (lf 8560081975002093977638) (lf 3473693) (lf 3473693))) (node (node (lf 8191210140077751713934) (lf 963857187447570462) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107741) (lf 131955624050772) (lf 8389107741) (lf 8389107741)) (node (lf 15906709733) (lf 7969732104954111623176) (lf 15906709733) (lf 15906709733)) (lf 3309923))) (node (node (node (lf 4630618117) (lf 16106676264) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 123157382332456) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575395639430) (lf 1071941932861472780) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507192058031) (lf 7969669057857863204878) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552835717) (lf 15034024131) (lf 112711552835717) (lf 112711552835717)) (node (lf 132504104607919) (lf 1080981569856520236) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510330671253) (lf 1130533259848810532) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986815065) (lf 891813891356016662) (lf 7986815065) (lf 7986815065))) (node (node (lf 100615985488019) (lf 7822203199355556839452) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 1135030263480287284) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369941) (lf 1130522267014070342) (lf 8389369941) (lf 8389369941)) (node (lf 3326247) (lf 1062950678941237296) (lf 3326247) (lf 3326247))) (node (node (lf 1400995) (lf 1008901984646184990) (lf 1400995) (lf 1400995)) (node (lf 532543) (lf 1008923978502946900) (lf 532543) (lf 532543)) (node (lf 7986864231) (lf 972878683709308936) (lf 7986864231) (lf 7986864231)) (lf 3391869))) (node (node (node (lf 1006706695) (lf 1135001675037114412) (lf 1006706695) (lf 1006706695)) (node (lf 6936768500368374268044) (lf 16107765800) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1044953874296242312) (lf 1130511268139532302) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1085498367919587504) (lf 828759097989267470) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 783713206178758790) (lf 123159530725460) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987412517) (lf 7822284274044454305838) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 1130533259983028262) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980484285) (lf 7305658340891777351716) (lf 16980484285) (lf 16980484285))) (node (node (lf 5972860937) (lf 918839887569354780) (lf 5972860937) (lf 5972860937)) (node (lf 516157) (lf 1008923976489680950) (lf 516157) (lf 516157)) (node (lf 15101321433) (lf 1130534363923857512) (lf 15101321433) (lf 15101321433)) (node (lf 3375425) (lf 1107993272821661764) (lf 3375425) (lf 3375425))) (node (node (lf 25841275035655) (lf 900825489194090526) (lf 25841275035655) (lf 25841275035655)) (node (lf 175926223028284) (lf 1130484879457419272) (lf 175926223028284) (lf 175926223028284)) (node (lf 1621353597059760168) (lf 6493920523659648335884) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 819744752848519196))) (node (node (node (lf 13355835527) (lf 123157382455348) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 7084333445201925619756) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854107422429315212) (lf 1130500273425743892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727329169461) (lf 8781623034677966864398) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1225005487863463944) (lf 138553498820732) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 101716973625493) (lf 1008922876441165870) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061472918) (lf 1062946279485440048) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138554573062336) (lf 1098979475154960420) (lf 138554573062336) (lf 138554573062336))) (node (node (lf 10478164998020038606860) (lf 1135019266753396764) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 1135019269169315904) (lf 1466523) (lf 1466523)) (node (lf 1925315) (lf 6051171642093026263048) (lf 1925315) (lf 1925315)) (node (lf 3424597) (lf 7969885260326791331908) (lf 3424597) (lf 3424597))) (node (node (lf 8486322024707295297670) (lf 1135019266887614494) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614467) (lf 1130522262853320712) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 9076536751577721241612) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 131951864864796)))) (node (node (node (node (lf 1597575) (lf 1134996726899245086) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 864786790262095912) (lf 15772000427) (lf 15772000427)) (node (lf 8412670170696942895236) (lf 101165472776204) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9298240007368016167116) (lf 9002983962463372509196) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624500363) (lf 123158390112320) (lf 13624500363) (lf 13624500363)) (node (lf 1450033) (lf 954873083708735532) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 1130500274499485732) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896951) (lf 9076861015148939018260) (lf 7986896951) (lf 7986896951))) (node (node (lf 117110136348821) (lf 1134992876326158364) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104730988573316399126) (lf 123158725558324) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1810587) (lf 135252279517302) (lf 1810587) (lf 1810587)) (node (lf 3408159) (lf 1044936279760633894) (lf 3408159) (lf 3408159))) (node (node (lf 15101075613) (lf 7084324430306089467934) (lf 15101075613) (lf 15101075613)) (node (lf 16980123837) (lf 1135024767264325718) (lf 16980123837) (lf 16980123837)) (node (lf 16443613413) (lf 828753600028393480) (lf 16443613413) (lf 16443613413)) (lf 3244397))) (node (node (node (lf 9463472261) (lf 864785697394393132) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 123157516566568) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107668906183) (lf 1130538755796418572) (lf 128107668906183) (lf 128107668906183)) (node (lf 131957436268718) (lf 6493992582353198022670) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 918828891447050372) (lf 138551887888451) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131954281685166) (lf 1135039059036438572) (lf 131954281685166) (lf 131954281685166)) (node (lf 9003002018649834406036) (lf 1130537657895387172) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 206716105719896) (lf 1098979474215436310) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 118208171532423) (lf 9297942725255005323292) (lf 118208171532423) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 1008911881861595190) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305037) (lf 1130533262130511942) (lf 15101305037) (lf 15101305037)) (node (lf 3391789) (lf 7969876242132420296752) (lf 3391789) (lf 3391789))) (node (node (lf 88255274378863047984037892) (lf 918833290633707550) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 1135030265627770964) (lf 4228243487) (lf 4228243487)) (node (lf 16040927463) (lf 1098979473275912200) (lf 16040927463) (lf 16040927463)) (lf 3539325))) (node (node (node (lf 1543626759) (lf 963865983540641827) (lf 1543626759) (lf 1543626759)) (node (lf 8707709974640019669132) (lf 15034056744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1053954476615417994) (lf 1044920335231418382) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443662547) (lf 8781442890692871716878) (lf 16443662547) (lf 16443662547))) (node (node (lf 95668115988614) (lf 131955623100483) (lf 95668115988614) (lf 95668115988614)) (node (lf 11363716799950764785684) (lf 9298023799943902789678) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 135804250415303) (lf 1130538757541249062) (lf 135804250415303) (lf 135804250415303)) (node (lf 210014640652350) (lf 7231916400593078714404) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 153937533648904) (lf 1080969474154692636) (lf 153937533648904) (lf 153937533648904)) (node (lf 417835) (lf 1135030263614505014) (lf 417835) (lf 417835)) (node (lf 1843417) (lf 1130537662727225452) (lf 1843417) (lf 1843417)) (node (lf 3506497) (lf 1107994372333289542) (lf 3506497) (lf 3506497))) (node (node (lf 88859811120685952419553314) (lf 1008911880250982430) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12953575609) (lf 1130493675550572552) (lf 12953575609) (lf 12953575609)) (node (lf 131957033582820) (lf 6493929530858903093260) (lf 131957033582820) (lf 131957033582820)) (lf 109961632309276))) (node (node (node (lf 7305658333200028598407) (lf 1135006070465912884) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318524477583) (lf 1008901985585709100) (lf 97318524477583) (lf 97318524477583)) (node (lf 909327) (lf 1130512368053829652) (lf 909327) (lf 909327)) (node (lf 139104664461525) (lf 6493929535256949604372) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161191059) (lf 138554572243011) (lf 14161191059) (lf 14161191059)) (node (lf 134702859460757) (lf 1080981569990737966) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973401685) (lf 1098975076504469552) (lf 5973401685) (lf 5973401685)) (node (lf 3449251) (lf 7969885242734605287460) (lf 3449251) (lf 3449251))) (node (node (lf 12684861581) (lf 1008923974744850460) (lf 12684861581) (lf 12684861581)) (node (lf 2056347) (lf 9298113881832055013440) (lf 2056347) (lf 2056347)) (node (lf 8929278100447367282850) (lf 7969633025762309292040) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408215) (lf 8560262136579375169606) (lf 3408215) (lf 3408215))) (node (node (lf 26940786663433) (lf 9298113863140357341214) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663171) (lf 1130533257969762312) (lf 1663171) (lf 1663171)) (node (lf 139104396091627) (lf 828759097855049740) (lf 139104396091627) (lf 139104396091627)) (lf 774708756708950046)))) (node (node (node (node (lf 1335443) (lf 100066497314856) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 123156979630120) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127008023060679) (lf 891797947766325260) (lf 127008023060679) (lf 127008023060679)) (node (lf 9298226494919463764140) (lf 6493920524759159963662) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 24740957888523) (lf 1135012667535679552) (lf 24740957888523) (lf 24740957888523)) (node (lf 3288719401) (lf 954875282731991084) (lf 3288719401) (lf 3288719401)) (node (lf 102762974708232082422267924) (lf 1130511269615927332) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 135805928259798) (lf 7305649325995941199894) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 954862087519248530) (lf 7822194192156302082076) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015777091751) (lf 963882482523619380) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826971) (lf 972885282054144068) (lf 1826971) (lf 1826971)) (node (lf 3522847) (lf 7969885243834116915238) (lf 3522847) (lf 3522847))) (node (node (lf 15033958558) (lf 1008900885134540830) (lf 15033958558) (lf 15033958558)) (node (lf 12684992669) (lf 123159531061332) (lf 12684992669) (lf 12684992669)) (node (lf 16443547813) (lf 828759097586614280) (lf 16443547813) (lf 16443547813)) (lf 3408249))) (node (node (node (lf 10000375941) (lf 954857689941966892) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 954868679756480552) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 1130493675953225742) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194349) (lf 7969732108252646506510) (lf 16175194349) (lf 16175194349))) (node (node (lf 1171471) (lf 15034056867) (lf 1171471) (lf 1171471)) (node (lf 12282405043) (lf 1008905284254859310) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 101166211096614) (lf 1761367) (lf 1761367)) (node (lf 2056427) (lf 9076680872263355498518) (lf 2056427) (lf 2056427))) (node (node (lf 963857191810515078) (lf 1008905283046899740) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653869361651826838) (lf 123158725574710) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353237) (lf 1130538759688732742) (lf 16980353237) (lf 16980353237)) (node (lf 3391797) (lf 8707755012281399296048) (lf 3391797) (lf 3391797))) (node (node (lf 125906229502117) (lf 1080962877219045406) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 1135039061855010902) (lf 12953575599) (lf 12953575599)) (node (lf 16577847527) (lf 5534662810227242549260) (lf 16577847527) (lf 16577847527)) (lf 3441023))) (node (node (node (lf 4764917767) (lf 131953073610798) (lf 4764917767) (lf 4764917767)) (node (lf 26941189316623) (lf 131955623100456) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629957) (lf 1130534357884059662) (lf 130306960629957) (lf 130306960629957)) (node (lf 16309182643) (lf 972878684111962126) (lf 16309182643) (lf 16309182643))) (node (node (lf 122893) (lf 123159664312387) (lf 122893) (lf 122893)) (node (lf 101716973740181) (lf 123158725509166) (lf 101716973740181) (lf 101716973740181)) (node (lf 118211661586583) (lf 882802294390292528) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980517089) (lf 8781442902787499622436) (lf 16980517089) (lf 16980517089))) (node (node (lf 1286299) (lf 963880281889751068) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 963880284305670208) (lf 1548459) (lf 1548459)) (node (lf 1990885) (lf 1130538762373087342) (lf 1990885) (lf 1990885)) (node (lf 3195205) (lf 1098997068683182168) (lf 3195205) (lf 3195205))) (node (node (lf 100617059360903) (lf 963880282023968798) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559217) (lf 1130500272620437512) (lf 12953559217) (lf 12953559217)) (node (lf 7449976939) (lf 9076473701182937939980) (lf 7449976939) (lf 7449976939)) (lf 954852741669879836))) (node (node (node (lf 335881) (lf 123158390030390) (lf 335881) (lf 335881)) (node (lf 131403519221903) (lf 1008905284120641580) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150867) (lf 1130534358286712852) (lf 14430150867) (lf 14430150867)) (node (lf 1135041812513980628) (lf 7231862348601457147924) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7748434236364146507923) (lf 7895918118056491204636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 1135039059170656302) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441764553) (lf 138001864130628) (lf 119311441764553) (lf 119311441764553)) (node (lf 3457297) (lf 9076689887159191650340) (lf 3457297) (lf 3457297))) (node (node (lf 1288046537603203086) (lf 1135030261869674524) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 4362575917) (lf 131956429291584) (lf 4362575917) (lf 4362575917)) (node (lf 7047258181) (lf 828743704423596040) (lf 7047258181) (lf 7047258181)) (node (lf 3359067) (lf 9076861042636729712710) (lf 3359067) (lf 3359067))) (node (node (lf 57727649128485) (lf 131956429013022) (lf 57727649128485) (lf 57727649128485)) (node (lf 1459212463387459588) (lf 1130537656016338952) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 139104127639725) (lf 882806691430170636) (lf 139104127639725) (lf 139104127639725)) (lf 864777994370547742))))))
set_option maxRecDepth 524288 in
private def p35595 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34a11ec03f02e2023c11e80b2a2370c9c0f651198bc618d2885c3f32215445e2c785bd222b191c2eb51138caa1b2c33f511184360de2885c0472215443e0d285b503b544362de84aca21710f420b510984b60362883c3ed0b66130420e5105860e0d2a881c43f011144061f190ff86520d2a87ec5570dd543ee0b88007002612a408e4249849208f41bc50f9a0021da287bc2f302411e161f1834a8e5b1e1439650f58a36119a879c56d0c6513562b6863a89a31354268852aa1e309840ec50ef8c3243b62b6867ea1130fac2c48491080513be1fa8435211113b6276851909dd43ae03a9020a1d311fc27550e78caa16742bb50e58926100a394c3f30e51438e01f81712155438618590d6a1bf0f8c0cc433f8b66131c20e433d867a0d9419f50dd8b22176286bc1a521ad436e005800702794366003813ea1af16b402e81da884f0fd421350d588860222182c06f08550c06182835d06013ffe03a8ffe828b00dc0408011016d05060a280130281434e0d5804103811a2606280c713051a0e079811a8c431a242af86828c3b18842ae861ca1a314dc23847398f321ce2867c66b0cda2dda866c5a10391432e252852aa193023405950c78caa1a02862c6550b3a1a02861c323063a0de2860c3c3066d42fe2ba8022a17b03cc09f4e0b9c0638143588e0a9ccb397c73086b11cc93e8e7d1826c836f068c016822f036d42ee32a8fe0a17303cc09050b7822e0bfa85ac08d019d42ce04680b68d4f1aec37546a38d46159c35341ef8b8e07ba3bcc3bf0ef142c618890af8f7e1d163d18744a15b1a8434f833509d142ae04680b4a15305940af80b4a14f120433050a5811a0342851c1af042a008a850c0150aed3db67b686b11ec1427e13f82b6a13b0fb4030841ca1370afc1bc50998d5a3d6284bc047023942560d685c30aed424e2e781d9212318dc3c84b958d222e5282bc01320ad423e109828aa11b19a4640449989321ecc3b7c7a30edd422e1f9843f211300f420b50878aee1af432d852aa10b16dc2eb508386b21d3c3dd8746a1030eac1e6507f8f661e8635a86f78dee1e8283ec3830d8941ee1f584008ecf1ea43b350798a2e14a42345077834606da83ac065010541ce1c486c4a0e316dc2ea46578d7a195a837c3eb0afe100232bc6570a5541b61098093019d02f6079811c817302e400480bca0d714f42028468a0d305741d98127030103260ae83b70192060a825c3ab2095419e33b86710aed419634886d48ef3084c1558290824713343bc8718823f047c0058122811706ac01d859f05e2071a044c08b000e0222831c5e908ad10be039842e8e0b1e8c382442f87ea13942e2842ea0c316040db44ad835a0c940f644a3894612b4295505f835a16f40f5505d81260a04067505b8b22175a82cc185027e415e00c80d0a0ab067c29d8198a0a70b1c1bc50518a7a11b2827c2bf067141360238120a0970e0c1e850499cce397c3578e60a08f0fcc0d580490045411623f852aa087084c1274c5d98be317429550418e461e4a81fc5a1009210523b1c7850ec540f60c2903b827a006406747238f561c8a81cc18501a940de32a86a4a06b0b341a350338b7640ba812c0f506f11c9e0c290248deb1bd4393409982ca0262818c09501a110a61fa8428a05f0fd4215502d8b821724146502187ea4082815cff5188940a62998ab4a04f188c148502581a2006409e50238bc618c2810c5c90855407e2e381eca03b03e409e501b81e604f280cc1670341405e08a810f004540561098290a02714f425a50118b8a403e1fa842ea01b0fd42e4842ea01706b42e481ee8f37064c4f647978f361e5a804c19513d9401e32a867ea00b40145e0860d1569401630486151565400e29b8468a0031eac3af4fff8b9207b23bac7bb0ee91cde3d887368ef71e1c3bd47798dee1de27fec7630f0a1c927fdc3931fa53fe63a087a30e193fde3af87ab0f253fd60b0816501a11e561d783b915951c462ac87110f293fce33583890d8d3fc603f8d8a9fdf1d043d187b29fdb16fc3184feb84260a322eec55b0d41176e2ed855b0bb93fa62b3856d0c613f9e2ad855d0c613f961ea87b49fc7026c2f88fd29fc316fc3504fdf8776270a7eec119082212f27edc7b90f593f161c38fc49fb30d047ebc36d05293f560d781b106f13f467e883ce9fa7084c12a4fd18df21b6a7e7c2a715353f36229852a9f971aec1d086150da13f2600480d09f8f01ac0684fc58a6619ac363478987521e227e1cfa5079d3f063a8870b8f621c2a7dfcfa507993ef61cc824e9f770e0c1bf8a9c9f730b5c7dbc7510e7f1ec439f44f587ee0fe4295449d89ea11f424e4fb5815e06f412b4fb385ba3eaa7d8c1010cc612da7d7c2bf1f553eb61c1838112c93eae109839906f13ea60ad853302d93e9e33583cd0d8a3e963d787508f130af418847598a661b1a394c59d082d18e639086378f521ca206bc6370aca18e206ac0d50022035a37dc6fb0eb11bce37987890ab13e8e7cf86da9f4309b47cfc7c10e771e6439d4f9d81e6008a7cdc47f096d1ebe3d887ae9f33018c0684f978e9e1c563dd87149f2b1f0c38ec7870e391ee63dd87b89f270e6412847118f521e2237ec3d10df31ee43dd874e87ab1be438843d38e161ec437e434f87aa0d3c1e94f9188a2119a7c7c3a907a53e362f783730a55) (ReplayFast.packedGroup 6 0x37361f1834b060e16b402c8069086a450404080391cfe37343ae863703ba037c12d826723da37b26f7c6af00ca46ac8cb800b02863bcc19480df1bdd3bce8dd86b11dca47847774e459c8a10e47794e459dee10d477a43df805e42241ff90f71c890ad62da80652356465c00580250072050c70e830709260ffc3ae863703ba096c72185b70c8618d488c82b7056a17ac1ef8256a3e33ebc1a551ef87d20ae28f6c3e50c8a0ada8f5c599083137868a080df1bc147a62e0900ea3cf0c6c0a150e58f2640048eb91411b8137368728dcc9d3b0bcc2594deb81be37aa73fce9d029639fa6e6d1d71b99479627986b1088a391488f814b1c393bce21f8ef29dfb3bf488f91e382963a028f0c5c522a5477e1f381a0a12342448d151dd82e2047a8edc53708cd476608880fea3af00bc837433f867e391a2c4c589080547568ea89df024e2cf28eac12b0252270a8e9c12b0839474612f81d8a39f0d6c1a051cd807a164c20a51cb80d2020a8e4c0670109471e2dc9152a38b0b1407f51c39dd23b340fc8ed4a1f300bc2d5906f21f210728e0c53d237f12d42908468a37b019c84c472989621ca28ddcef10d5e3ba28dcc453013146de6508ca30a553f661e18fd8a36b039476c51b381ca037c6f151b181be379a8d7cff7224942468489124a35b44942bf80330f26400420151a380b2097c2d681d8a24b15fc2e750f38b8210b2396c72d221d439e32a9092a197166420a50ad8c82176a7f4cfe92125390e23a84731c85426613c90758b8607aa830c5c9085940f627a90f29fbb171c8564f8d807e468a3ddc5ad20e91ec62df90ca8f5301ac81e472780d61c9a3d1c6bf1f191e6603680848f1f018c040478d8b1e44923c3c3f321cd0c2e030830a867f0fb419f47838d5642623c0c1a320c11d6e29e8fdc82db056c0b6417d82ba05f20c1c15d030506ee0d181ba8373068c0dc416f82b605ba0b4c15b02d105ae0ad816a87fb0fac1fe43ff87d60ffa0c0c15d030105fe0ae817e83bb06940ee441d87da10720ecc1a503b1075e0d281d68e3f1d6c38f47138eb61c4a383c75b0e0d1dc63c387708e671e6439946ff8f321bfa3a0c7a30e811d263d887488de31ec4378474b8f761d2a3a1c7bb0e8500163d480048ab31e3c2ac477f8f1a1562286c7830a191d2e3bf850c8e931e0428643598e960d62378c74906b100163788004a1df1b2c2cb90eea35701948a0510f80c2443a182c3f5060943360d590cca14f1af485341b78b0e06da831c3f720c512b603884aca0bb01b482e40ff82c603fa330c6bd0cc1087e0d7821e83d706b40f541e9835a07a222bc3f708ad05e60af8178839306ac0e441c78356071a0e1c1ab038507160d581c483cf06b40f3441987e610622f7c6bf0bdd10b61fa842c859706c4165448b87f2122a0e0c1ab0381063e0b0818e8da31aec3684759871e1d6220ac3f30829104e1f98412866b01c419a51658b8a4592886c071221944d60369134a01701d4805503f87e640fa7e5c5431f95016e02d80611c6946a61b683670671469e011856903d5469623f84e6a06f13942e28329206d43de24690f684b3019c0d6827703d5094e129835f04b1439601990e4a34705c408d8019016541d60fc9074a3431704817519f8bc6185a8cec0670101466e040803d088944c62cc9130a3330adc7d582b8a32f0194040519585723ebe1e18faea32700f40405191830a033a3a6c06722351cbe3a6872ea31f0f1c0cf518d88a611b28c5c31906f146261f3819ea30f018c04151858102460e00480d2a12716fc34f5075834a098484947aba122173a3afc03d087e41d2395c14300160202200c03307da1cac3d5875f0801407e1248144866b06b419a901ea0b3019482c4fc99f9202028c0c44f205d45fe193834aa2fb06b419385c703d1446e0d6911aa1cb0fac2bf90e4a2eb0fb48ba50f38cae14ac07d848aa19743cc34f44af895e432a201c3eb0805076e0d281daa2f70e741bc5179864a0d2a0f7c071035a0cd40f751138b2e444a8bbc6550d413ffe0d68ffea2eb130c20e50f1834a43c28b9c2f322e30f9c1a64fff864a3ffa8b7c06f201d45b62bf916b8b4e173a87fc3e721fd447e32a859d223d446e2e3911aa2d317942955167880a1412896c07520191386270912ca2cb0fd403984e50859458e29e84b6a2c3059c8afc3c9033140ee0d2910f03b20c1c12d903aa217164c885515d830a04fa8adc03d0105442e254910a8e8f1eec3a38358a2b30c1c1f3834aa2af15942eb515587320c0a89cc1a5060e44e41a181dd04b60aca8a9c6550d3d454601c808288570fd42dd843b0855453e0d68ffe897b12ac28444b98972144425e514d8726093a20bc3f3082d452e01c8080a29316448a3c5b90bad4516290851b09cd450e1b6828aa28300dc040513f86be0a2a89ec037010544862209120a2630fcc0219130847b0f8c11e817103320d341a583c505bf0bac16f8378a277177c2fa5139863a0c8c124513782e2066289ac27720bd1dae2b4856b00450c2e1f6830b067e443c396c72d0ed544ce0c290a4a263118c20a512f88c2116c295512d89ba14aa895c25b01a544a60b8803f0169449e36586e886670cb41998378a24b19242eb478b8f561e2c2ac51158b1e44520f6c1ad03d9448e2dd84332243164c2ec511f89620bcc342511d811a)) (q (ReplayFast.packedGroup 6 0x45c48da82ef05e23b2474b8f8b23c215f4907903b009e47fc90584011eea01240e280d5214a09fc89a520f8b6a46ec2d08f75241b125c8d6520ba3fe01ac7648f69236a45c273fc06d1cfd48263a38735046d481e3588f84a40b01040e252038e9e0f4281ad035037111c62d08470a40301148fb51fd8cb20b2a8f6c5a100923bd2899c1eb1f5e07b288ec0450b3e0be40e350638b0245627c4c5a10092106273ac09120c5134e2b6855d0d09133e17881c688e3012420b404f80ae36f402791ec847b134c267852a80a309dc88e404f847a015c6de804d00a2013c76491331ce908f611e8f8724023c1c2c0920323fa3dfc7c485a72376015c6de80e30b9e39d43c9879100de1c8c31b8781037208841668f8d1d2e05248f08ec91ed242d47ff8470a403015c6de920101c639d2900d2011d2e47f47bf806f214a478602b8dbd02924782900c0412401480e02b8dbd004a00a40138f071d2e480602b8dbd01c603b473a8f4b02e20914864447184b611c479251ff9cea015c0718dbca3fb11cc7c4423d80ae36f411e80ed1e9547ee02491008e53011c39450f18b6243c28fcc171219147de2ca91f585de071a8f9c58d20f508f602b8dbd047a47b60748e1aa3cb11442f751e3857e0cea8c8c06b232108f611e8f68a3c3061476451b1830a0c6e03590a4847b0f8c02b8dbd2362356c6ac80e31cea023411e8ec9030a01ac1a5834d019e0c8418d8faaa3a7052476451bb80ae01fc6de51b580ae36f40a48f6905de3a5a8d9c5c903d508f602b8dbd1ab635640a4823d1d2d46c632682b8a35f052474b5199a0f63fdc2e7519580c6023474f5159805a089c83b51398b3e071a89ac3991fa544ae2ca81c4a20b1d9437a81b880af441473a805701ca3d2a882d105201a386a88cc03b0105441602b80eb1e9544062de85951deb07b40f581c71f5e071212cc5a1038d015e12c8e751dea015c792806722813be62d081c480af096473a80571f0e022421d8ef8a1ef09140e2503380d210aa02bd0331f0a015c74b90f703ea3c1c01d919702963b2287bcf6904b239d402b8e97206643dc7838f8501161ac47c550f78b5a0164018858121ee1e047b482210b9e1e4431b81d904b643e61f182b2a1ef16b4872c723213f1e4c2e7503384b239d404484391df311d47bf4ef7807607020eec0692065015e0ee8f7f00d2015c7c2843922a1077612c84751ce9015e01c8057232e3b2202bc25900ae3dfc0348ef680af00e48ce8f250b6a3da4723876d0e5e0f8c12c8e7500ae44140ee825b04ce0adc3228f8884b3018c0408ef91e4a022412c8063001200ec78381f51f0e10ec7bf847301a609fc7c44ef980c609dc8c2425980c6096477c8f75007a10fc0424ef984b21e3c044843908863dfc7c385ab1df109660318f85213e3a5c12c8f87226a3c948728f750066124c3c7800900763c1c2c6808900c610ec20190911efd439601e8441010909667c2806304b2464c7ba4259a13e3a5c12c84932359427e031914a84b316942d682591e49424674f875ca0eb0064090500d806e1e3a77fcf4b04fe447277ec3e9213d3be601b8e3d1c353bde73a8081006e3bd606f8e1a9de716b48484ecf80760202238c5ad03f60762235c46b0a2611c274fc5b500c218dc89581d89d0318343274e7f850e41d2721c023025e033a71ed1af23ad37ae3c98dc1a00241ba02dc05b00ce37ac6e0900d1c7937066f5805b00ce020401b8dc101d638dc84c8e429c8f017c8ba4deb80b6019c0448deb0876450406f84751bcd39162618e9a9bd711d46f54e418bce030271fc2bf05f538ee222803d233938962e381ea9bd7016c03380891bd610e48a091b09bd7016c03380891bd6020270ec2c7214d37be10d85769bd700f480684449bc312c420c4dcd8aca185a060c08f043d016e04480c11b9a38d471b8de11c7a016c2da80eb1b8246ac7128deb1c7e110c21f8e411c7607e489287910c6e1d9c8e990d69bd737340608e3701d637048d58e251c6a02246f08e3d0b6a016c261841d0eda1cbc71c8deb053e45640ee4deb83b60c1c093834b131e06545314de19c6e10ec03484351c8238ec2d681f921ca44926e6c475018246d40349141236532867f3908487bf16dc19fc58f0c7a175a15ac58f0bad030604480c1187a30fc71a8de11c7a016c2da82b51c7e110c21f8e411c7638e41f1834d06960f7c7128e43194208f470e803320de1d7431b876722720cfa650ce25187e30f46e090f9098e373472343df87c60d2c1a682bf187e30f419091990c8a390a15ac0891bc238f42da8c3f187a38e465084411c760ad471284c3083a1da4800814b1c3a00e411e80811b82004c1ef4ca19c7239043578ca11c8e47947124de1887210ec0348e3f1c821abc8088e469b9b0f9432291ed0d4646541a64ca19c721abc8808e4681830224060843b0886328423a8ef6994311d4044843b1dca328c65080df1bce46ac11e91e31d3d030623a80c081e30f140cf40c181823b3c0348de0818302246e68deb01823be421c8f00818339146f784391942328c74f8ee507c644140608e81047a46c2060c5ad07d601640d280f1006641bc3ae8637000a03040ee4def9dee01a48a080df1bd137ae8d580df1bd210e46f34dcd9b9a3be403491411bd537360448def0d621abc2798ef31b9a3a7c2228efd1dfd) (q (ReplayFast.packedGroup 6 0xd841b9825502ca05849518a0494e3145c29487dd007a11bc1b0837304aa35346178cad14e130be65685290a2e32c46178bf9007a11bc50581ff03e23342617c0e7185d35363ee836106e6095429481630a2e0594823803b08de4a946178bf90456282c0fb820319a3334482f8d4ca54b145c294816502c6411c237836106e60954952822b14e318ac53852a582ca058406c847718094a8e13180d9180932b665692a5185532b6113822b195947461308c5c983f05940b080d8907b036462247dd86c20dcc12a85290a2e307c6778c130fba11b464a822f254d1f76609836106e60954294816302be145c0b281ab208e008c237883d01461f72666c16302ca4aaa60fcccd02c605948e88229045630340d5802307ea307c23a92a2a55707140d58561004547461b0837304aa474428b852908de4a9a954c3ad079d4a9e0b18165107a20ec01151d186c20dcc12a852902c6145c0b283f3004611b441d4d259a4a1104884d10903e207f45ec5109992207dc5ea4d259a4a07fc0fc8c909a4b32a40f88cc8999b0d841b98255254e058c0b28c2b199a349401181ab195a089c69ac1f1103534961b0837304aa4a9c6668c2b02ca05841f983f51a4a34d401785b500c2474465682270b1a07c483b91090e4147462b081c4a21318dc8e881d92212316a953c52902c6145c0b281ad00460fcc2b0846f254e30ac95481c519594aa6113883ca54f145c29483f308de4aa495350e583fe43943c052a98a2e14a41f9846f045220f2953c561254e08ac41e52a7838a3032952c22918194a8e7fa8c0482ff04a40bf52a18b9201d48f6529f8bf218142bb529d87f20fd4274529b8b32165c25952998e8a1d4a94bc6bf0bd214aa94ac1af035a0a2a949c409089d4a46098813700454a3e304854308fe13fc202927709663e44833528d89da13c423f8508a51711fc27f84b485270be4149528984320a42943c3f307ee119a942c6030bee15da941c6730cf215da93ec20f018e49f2940c5670ab61a1293fc44f088e16ec807527d85360ee43158fa2a4f71824237527982f21ca423552778ba2107c22252758b3a1ca420b9273815a05e211cc5210a3613aa11ac23906a208d2938c38b014605ba937c3c10dd949b62f28456a4d701bc27842938b3e0722147c29306ce0a3a90cd1a90519457636c915d243109b6315826ca4d31be436c52678cd619b45c852659e663e7476a4fa18c563e8436e41e98b8e07a2931c48701fd498603681e6a4bf0eec36d525d870a06d416d525b8b36071290bc101242d49660ef8348a4af196c245422384460b4a92ac32500e2406a929c69120ff41fc3ac52518d6a457436c5027817e409a927c59b038549361ab82d4a4970af416a52498386491e2cf859b0da149161a982d6a4871a2c1a052418be21b4291fc1df218148f630385fb0aed48ee1d79222a4730ebc36c52378f6e46d291ac3890cde1b1a919c77b099948c62de85d4a45f146c236522d8b32105a7dfcfbf0d8d424629786b521221b1a915c52108d942be85786d89fdf0e247f786c6a453170c0f45227858a120c07f4f0f83e63c3a912c6fb0f4d488e34886d8a443093c2cd81c6a43f0e3c29985f10d91487623f84e8a43742bc18752198cda1ad290bc66305fd48560808300a42701b401152118cd219ac589520f80e6406a905c3bb0db2481e7ca8182a3ff18ac36d51f7820a05b27f7cfef05ad47861b68250a3a70d9c12851bb8a5e19a436351b58cd21d628d7c101096946867ed86c6a2f71ad48aec6f70f7d45661df8290a21f1a6436c50f9876a1a4c36c50d78b7a07a2848c6f70f6540ee7c381508ef71dec3e14f9d8b3e070a7c5c4570a553e1e38587028bd701142f54f858b2e1a042b686169eff01140e04f75824a3da6345833a9e9716540e14f258dfe1c6a783c58d22b13bfe2ca8ec98076071274bc5910801386e0358f9c9b7b16d40ec4d5b8d0a19fc15f917a9ab301ac8ae45eb81ee046a0c6c5ad00af16042e7404f831a47fc037804f00ae36f407480ed1dfe386a0c6c0571b7a06347838029009e47fc8dd85eb1ab21c8483b822101da3d2c13f90f91ed135667bf804f23fe39fc79287670b6a015c6de8053237618dc0ec825b221e107481c812b1d9117ae0c68f070b023e1c0278579080316dc32085d6851301bc8d0418da416013c8ff8e7f1e4a46ec0c68f7f0b82468480782891d2e44747c5903b1f0e15f4200843109b23dd476485eb0eba18dc86b83071ed246d41a445eb80ae36f4015907a88030a2474b911d1f1640ec9038f868513482c0c68f7f009e170480780571b7a053c7c284d923a50636905804f23fe39fc79280571b7a356c6ac84011f0e16548fb8e97004e3da414485eb1d9246bc16e82f105d23e2c84881c523c216247ba83f321460de40c683210279478602b8dbd0b6a014c8dd91ff0eba18dc3b3910f083a0c1c25f91e1028d424602b8dbd004e46ec8ff8009009242447ba51af88023e1c2ca81c7008246ba848d0910b1146be70d805701d236f22f5c0571b7a47dc8d742899ed2015c6de91f71d2e10047c38595009e16dc8ff920b0356356c6ac800b038e0b7417882e923a6008400c80fb0cc215dc2f583790512063406c4589892e16228fbc4011f0e40ee02291f71ed110067b4804f23fe39fc79285b52416015c6de80532376) (ReplayFast.packedGroup 6 0x58c0af82f90235133e2cf84ce8c7318e483b4d0d86e60d840af8165016a02e402082509857058c0b281ad00ea008a5facbf51e0e30ac1b9836119de057c0b090df1a1933be1288c5b8a52057c28b8165017202cc021846697eb3c1c615852902c6145c0b2804120423c1c6158bf518b6418c0728ceea0c701040af816520c52fd67838c2b0082057c0b28bf519de418e12280b297eb018c0768bf4a043411c23390a89e0f3c1c0748bf499cf09dc6734f0781be334462d4e9d8b6207d471e4d4d899e071c17784b6983f01bc60f4ccd808a333267bc57b03f6173a673c16502c2036603680d899a3018c7fa4cb18a660e3c3644c0580ea46ca5e2cc0501be038c5e24c05979203a46024cad82be05840cc4c8b991632ec1018cc8991707dc0fd8cea98671c4c3db86c8985f43e47ca906894fb30bc53e8c3301da2f12619c0eb14f930be53e804b00c603940758c049827057c0b08c2e94fb012c6098a7d01be311253ec06314f9309e01a858d184e3c1a617c3e70331309e7fe907a8097012c7fa8c2701ca3012538c37306d229c2613c0eb0095306e2c7863d20e130362de85d6980f0524645419d82be05840ce4a7b849e18722eac09f0ba929c61468c1e923b057c0b0819a8527011414947dd8c7e16fc811476b83fe418a02ac055083901ee0b1815f008a047202fc5e32129012e66d805f009633ac0b1816100f604f419486af19f501ee02f8c8500f61f74279876b02c6057c28b8525023a3a7408d47dd990a012c675805f0d5e33ec0a58c6d223e1ac467b407b80be321403d80390ed7052c636407b990a05345ee405f809633ac609816100f61dac3ee8ce30b5624745ee803d0076337c64a81f519b632ec3a691d7185e33ec3ae8c850ece017c263841c923b08040fd8c9519b632ec0228c6d02c230bc53d47dd8ed601ec0258ceb123a2f7410087dd192a0114636491d8ed601ec673804b19d600ec21c8c9503ea408465d47dd83f6336c65d8fff14f51dae0258ceb00f61dac0128c130a52057c28b8a71007a00ec01c8cdf192a31b423491d70eca1bd40dc810512191dae2bf858119be012464a442b8402336c8fa8c9480f701ec673414782c605942b990be80f7012c6758c1302c6059403d8023035606b42b18c95197600b42c085ad03ea051c2e787930e4606e4215908b14f910ae25484a718da0b4467b4147982638f466f407b809614a428b83f307ea11a445280810891012e609807b0a52058c28b81650096051c01183f308d222942158ce7088629f2215c3f319be15bc2c785170a4a13cc32386170d9633dc25984911175051e0a38ce706c20dcc0d5824f0ae2012c03d858f182614a428b842b08d2191c30d442b835632541b0815f06de442c21e8c6d082e129c67b830305a21f340518834828f1dac5ee81470856338a0a3c76b17ba304c0d58c95005a012c0a3875d0fba47cc66f47dd813e44820a3c1ad197601842da816302c21d9c7239107083a321467d84bf028e0ca466d476b982606ac64a81ad19760d841b9824f02be07cc40d80a30f95027e0b181650ed5012e538807b013e012c3ee8ce70886337c01d8c950b1a00e4636836106e6093c0af9079123a06d44ad81070b1e145c2928b85162212ec33d90dd107b159430f47dd99be00ec64a858d007231b41b08373049e304c0af85170a4a13cc24984b520f2247405189668097304c53e809f19be012c673803918da124c2928517096a41e4529404b813e304c1b98369009616dc2de828d0fba2f7422190791491012e609804b007229f2025cc13009600ec53e404b813e01ec2c7804b08861754323807a813f01ec2c7809f087a20f432385d494e32f740748c12907b0dcc1b4816502c216dc2de85bb19e60a34671847910791f760b2816101b620f203dc7dd14e2304c03d8cdf007a29f60748bdc94f70524642409f807a2f74023809f18d901ee5388c1319de1f741b0837304aa14a428b83fb0b0a11bc53d822f192a00ec0228bdd18da01ec04fc14f19cd01ee0228c6d07f6057c28b852500f6070c2cf8cf70976125c58e810512cd01ee0228c6d00762f741f5802502be41ec3ae8a7d114229244ad807b013e4a8a53ec04518da00ec5ee816302be05840a48c8519b6436c09f83430a02067253dc5170a520fec2378a710fba0d841b9825514fa011466d8c0718da0bc46688a7a980f31b41fd85170a4a33dc25d8cb094fb145c29483fb08de29c46098cef0b0a1f74012836106e6095464a891d17ba012c66d8a7d02320bcc54f86d11a9a33da53ec161133616140af811f091a100c3b286f5036e07cc54a8cbb24aa3214094814d154213fc673491d992a057c48e8025007231b4082815f03761c943b18a7d080529c65388c2b01ba3fd462d4a7d820e2472538c36106e609543ee8a71254a03ac01285290a2e2f1401e803b007211bc60d8cad181a4a9c61385b714fa301c22190dc980f301c60d85170a4a308c25a8493153d29f66038c0d18360d8428b836f0a4a30cc18184bb14f94a9e0ff87810e4a1d8c83752a581ce3fd40708c04a547040c0024d4d8cd22a9a668c15f020a2472658c497153d29f624b82d114f929c61b9836914e23fd41484c2f864a436a538cc2f14e205940b080dd1962033c5e44cb181ce30be538836106e609543ee8d4d185e32b46068bc503fa)))) (q (q (ReplayFast.packedGroup 6 0xf2a3b6c041049a072222fc45908be14aa18ac59700bd0c4e18a835306251cbe07a91fc8c6b011c6f045d59ae207c46b745899c6e39240f98d72867f058c0b28ca883b3135c35141c397ea009c123859b06c20dbc64882ff038501363d581d8804f009c19f8bdd009a03945e443698afe1eea026c027067e32d40378be906d22fb40358bd100da2f642da804d0c362fd4239917506162fe43b68c010e5e16fc60b8dbc867f17540258161214a17540258cbb17ea32148548463067e05940af80b30442186c85085891879175665d836917ea147c292806900c601942748a7d21523214231805b02ca057c05982210c3631342c4c58d19290da62c4836900d210e462b458986d20fd4013861b17ea29f42ea843708622fc45f2857f0c6a30ac012803f00822f345ea858917fa165c6e0879322da173c5fc85a90bc6425432a8c008c6b10c45f2843717e22f745ec85ad1de644945e4879100de18dc31a85c1183e403c12d84d903b201745e8463580de29c22eac02714fa0da45fa85d517e232745e48c1b08ee2fe22eac02717ea29f48988be506d2186c61c857f000e31043c9916d0b9e2fe42d490f309ae30021b4c369004e18d42ea8bf514fa44c45f2857f17d216ac30d85cf0f2630e4620c723200215fc012803f0082100c5e68ce717a930e653e861b17ea33ec52743698c6a315c0318ca506d2039462843698c360da4033837300c60a2c28f852900ca2fd428b852519be310461c84730616318c62e4cdf81ca32960318ce308ea31122eac5d51a62009c5f8863519be315e89e804a8c6b17546798ca5087e32ec31a8ceb1a62337c7fa80e518ad337e031847518ad32ee0038037009518d631a8bf502be05946848a7c8c6b29f430d8bf506e6057c28f83690a4a059405980b50442180419f8cbb009a019c03180651a720a2c31a84f100b6160464a8c4d9a3611d46264cbb82be05940598221197615fc64a8ff5187932ee7fa90a0992b00d465d433f992a337c01a833e994b17545fa8a7d194a11222c4c58905a24412679ccf30baa29f45fa8449008633ea679ca7d17ea00dc67d45d597ea191c01385d508862fd42c790851bd517565fa858f1e0e48c45fa8c1b14fa1754003815f02ca33cc11080b299e72fd42ea8007004e163c7838cf3009a41c489880631a73186c69c8bf502be0594059824d205534e6294851f0a2e149469c847518b940ae61e90a120561c8431b90f101ca3102850c0e5189930f60728c3ca0e3009c6f5502b806a163483b45d5804e012c2ea80371bd517565fa8f070b1e1752679cbdd19e6012c01b85d499e7338c679806308f23112783c64717e937ae5f4847317f133ee0af8165016632fe30680b4993b01bc64e4c8582be05946844c7980da4292013c0ed004d319e00b90a0867f186c5fa815f02ca02cc110824d192a163465d402798f232fc67180270c360cfc2dc8c85013d0cfe013837306d2058463380e3188a01b419f8dea997741ec7fe9076990b33ec0718c4500da01ac65d830b190937ae14680d4997f319c03780e3188932d664e804a867f0cfc5fa4ca9835601040114027804e03b46754ca58086118c8544c9d82c24292013c02718f3001c0768c6781c640aa013c02714fa319c5fa815f02ca03b40598ca91ffa32fa633d0a914f9009e63c8a7d17ea057c0b28025005600a40138c9d0b32118c8988419017610c41268ca518ce12c43588cb4993b312464e4c7994fa03b463c4d09849a02ca673c109037131e663c8ce2997f118c8378cde9953186c5fa8221049a1e0464a4c7997ea057c0b28c790c362fd40af8165195202d405984630442093466f906f192a1d9437a87809953010c66f85ab0c36322e6f5912498f30094015802919be3254231824d017531b60038ff498c7318c603c5bf180d305e12d8c078bc618fc319461b97ea186c215ccbf182e31b42cd8c490096001c66481c705de322c038842b0406301c63c442b997e305c6458c6d1892012c038842a98db31b46758201192931b610181fd1951305e65f8c1714fa2f745f88c4903fe2f52215ccbf190a33ac1008c950b3631240258007085605246364cc99a12080c66d4cbf997e29f4624c041189132fe60b9117221232ec64a81f317b9326636583e50dd132460229062978b0124831461b8c362fd2324ccc917c1186e60b85290a2e41c4648859b20c6091c020804908d2186c6438ce71789186e32491570c35321e6438be0978b32448318041182e2f12648d071182e2f8460b907119221e346644c9199322f82638cc9118e22fc264cccbf03e63262664cd0904023262648cc91199207cc6544c9183f608046484c879a1207ec65f4c7197b207d45ea4c498b3609340e24c17982e01940af8161235631240254c179826305c01c90bf182e321c86f90d50112057c0b18039023a304c28b8525088210ec2598f0707be147c1b98369051a1494274816101aa31c402d4c8782be0584624c3e90331305e60b90d5189131c666d81f1197d31266098c8718e2052c682478d8b7a1e3260bcc13223e00dc60b8cd101be312288fcc13217f342460990bf21be336c0fc8cbea1bf019c86f50bf982642fc64c81f5233a32fa86fd141009542fe01d9062a0f3110c273461b8c92163c30d507182be058486f46358b7e18d2831c24724b5408601c811c9e0f) (ReplayFast.packedGroup 6 0x4d244aa86d918021ef29a4c16107324cf4851802306f20294293818501314cf61cc81bd02260bea99cd32b15a6290c03f8b3722ae4ce48c2c06323094ce65218b3725ff07340638e4aa2af07346cb4c458e8a0c4a06cd32b17020f9c97f8a6b11e623bc9958b8107324ce415f83bd267a4d2406c81df03c209a435e86bf0aee33dc37342699f5e4b840b2802714fa008c2f880af1a1903661de8a0115fa030c14f80d9076e072c8ab871b0e7609a41068cdd06f103660b280d91889336e66d8e4f20ba0de29a4d32b17024ce41de933d057e4bfc500833926964d2457e534b8d16084c14580bf24154d2699c82bf26562e041de83390d164bfc50080c324154d0666d8e4f06f201ac836532d84260a2c7f580bf0c464cb40c15339a5fe4ce2395c0650e554bfe9958b810782058447988ef07324bfc15f8217267a4d041098faf0d7a1b9c67b93350aee4d1e0f0828ca68329ac5c083c100fe23cc57e829f26770afc6cf8cdd26760cdc19d80671c494cee15f8161026a04bc99d533da6564cf297fd32b17020f04535933d00fe4d0497f534585220a2c2e1934380ce07b29a0cb57076a084c0b088f311de1b9c34986d90f7e1d1499a924d051a171c0e58d19061e4cfe15d8faaa66b33dc316862f266a33aa97fca6b15fa0a7c97f8d9ea67b0fa45c0533ba2964b9299cca01266f30bc5ab53358d7a4a92999c0c524154cc66fd8da301b6394a997c01101694cb67ca925ea6570f2437552ffa5fe43c47845329a1b6465a993c3c71f5533de3038cf6a64b02ac127531d8c564c72991c13906753dd67ba8156a0c315048305321a35613a298fc1e92016079c03884eca63b031c137531b87520f3a93ac10124e94c6601c82faa62f0b0407982faa5ff4bfc5ab531587061b1a67dc15f19f60de2989d27115454c4693e8922a483078486041c38a2e49040e1435786ae1b5a987cbed176d4c362df86a8a617026c0bc854517554c263068252a60f2acc5f68bb4a60b1b2c180530386ce095a980c71521514bfe53581cd15f94bf687c8a36a5f70eb485452f9884213b297bcf9503014bd660b8f7503014b9e38582a725cd4bce0d98300a5e306c49535027a4be409c0c152ef8d923f945e452ed8f5e1c2c2998bc90d92026c2f89134a45f143c91752eb8c1a438a10bc6bf042e0de2974c6230c9d4afe95f8afaa4f702c493d52e78ea20f42972c39906f20bec0de90a2a5c729dc6de8932a0a3026c828435786ae099418752e182c60b047d552df8a660e3c96a816ca567033495952dd8c9a0a3a848c66909f6424296dc11324e54b6672792611e114b5e8d5818ea5ab3f943ac52d38e721c3a968c1bd21554b3e202928aa5834b042bb867f0a8213d267dc399047e33ea966c2570c96093a965c67f05fd4b2608681130045433629e90cca58f101423550b7873642da962c5f10d894b0e1cc836d05c6093a960c39905fa0bfc0df817509ea15da95fc0c313fd01ee17f82fd00f60de295ecb4715d24adc52b52bb8256055295cc20d06f14ade0e68f08a56b0db41af83731bdd4ace0658022a5632d3c09489caa55f0b0c33052ad85fa0bfc02281c491d323a44768576a55714cc4b552a78582008a952c3991f563f541618576a54714f42028de109652fa60338be898670e342998c331b7949ee2a28178a4f3312418152758cc60c0a92dd0f3000e00f4807844ca4ab0aa41538a10a49b0a348d98290a46b1144229821ea463086414a4c5b8a2e14a462d846ca42f010c2274def9faa37bc1bc5213818a272a8fbc2a1054e29da8f9c041219145d61d59174a3cf0ea47e18bcca39b072c10451b380da07b28d1cfc1069d45d61d48ac6a2db0b0c1bc51578186060a890c55f0ab61a92850c3992141447e06380c5135d445e27a90a2a21f3e5c1e5510980861062882c019028543de15482a1143d196e32d8576a1e7113c2228069201d43c603381e69f67084c1cc80271f66093a86fc0b1034143362028466a17f024c10f50a9818a060a850c25120e30b741bc5061822e05e2825c3990a8a02c40bc82ef04a540ae150904a9fbf13e40ab4481890212ca7d3c21723c93db63ac81010cc612e2783c39f0162095277cc3c506f138be02090f69bd71edc37d834e9bc314842334dc185520d3a6dec53324e134e61098f929a6305c42364d1b84a6095c10982b6846b06cc11a4d09839a3c5267dc17105f533de1cc82ad037e33ce109825099d718b4317857699cf151493c4c998c963262671c5ad19ed06360ff818c99bf16ac2e74bf18b3a2fc265dc54324f532d61c391f6995303e48f34ca5876a443a5e4c38f179101460368050993b00d48f94c958a5e48d2648c595038d32160fc91a298c70e0c7d34c579eda1aac3578f5e8edb166c3b6472f85ce1cba31ac59d0c6930ae1fa8c2a98a3012477c4c4d88824732620c07520c130f602490cc98731aec0af83a30da2183c2fe852b090a15da611c3bb0e2a1ee460b81810d1604942754c1fa49a08c260dc11502f1305e1dd86d898030e3c299870b0f5e05b490b875897fb14bc083838f02d92fe61d7869124d20d3a5fac37f054e0f2a5f8c4130a8a49d25f6c53124e12fa6031828e97cb3094611852a8247048c0c04bdd825206025ecc3b51fbd2f561468291011a484a5e6c38323752f26299816e94e3130471747ab8752)) (q (ReplayFast.packedGroup 6 0x2b1c349807f1e6a367c351895526b2153409b818e8f53036435d839907ba1b840cd934102be1ea415f83792556417495f8e4ea5570afc9a9931926c91ea69a08b5525564d2c78490f10f514b962de92e4a67316e499c86a0a6830a7c57d533b840607dc78b53358d22482a97bc38f1f5148a60e6922881b3036437552ab985e26ba06cc3dd01b21baa186c6990256361a091c47d024509a61dd92f724bd03661f380d882fb21fc617881081b303640be82ab268206b40cd926102be0c340ef81e11f5e1b9c67b92ab04d10c360be80d90336057c155934124c20e640e5914f26764cd42ad85c70b86078c2de8779017e1c9c06890a500123f4c83086e70c1a4c7420c84490a1213b4905830d267f1a445a7533582be06b410981ed249a005c99a86e6a677066c0af82ab24c206b410988111322272c03f89ff266a493434985c71b710c361d981830e321d141dd812700fe0c345f1933e84d309a435e86bf0aed2f866648be0a5b305c412740d982fa05841cc82ab268206b493086e719ee036415f81e11f5e085c35e8577255720b403f8be281b305f415593410dce49840c8816104260364955933b05214aae9ab914f24c206b403691b30ad2171c2de81850316032c109839900fe2f8c97092b3037a094412792d90be2183404d804326c64aac2248663251a1b0c3d687b50f720f545e48949194a25da9a0c3e702fa0aac9a0935aa6bb001c0088399037e0944127861301694d6e109828b1fd64cb4373880d10222644320933519a2321a996c3bb26594d660318954a6830f9c9a05357a5fa244c3de92ed871e4bb29a0c17d04260aac145818526824d4e15f8336a68305f41558213051603344aa81611fd64cee10983990dce18fc12881ab266a15cc43f882d1fc21a4c03f8db8a63b26446178a36a5df11fc25a417d8dd60f9c0be4d7b813635ea975c38f0a664bba96cc25125d6093a6e1d2d5179132fe12083788f0b32fc12746dd8f5a1ee4652417d82fa1baa12ec3b90db907a66b980e91b8505f61cc81e90f0a09740cd815f24c21ea415f817d143e01fc5f18cfb06f241746cf8d7501ba35aa0bed2610f520afc0be806d00e20cec98e83b7853e4b620bec19b073249843d482bf02be07ac2e3833b02fa0a7c66e837920ba4b620bec1250d1226441db817d0e3a1f0c8ff47a98396079c03887a9143e2b1c4d7807f024e36123d4d36126ca1ea2972c5d707324d4a96cd11f1c9d1ea634492d883d3097460283990f0a03640c881e9057e49843d4885d143e24cc03f8c010f7a2f8c6d692e506761a2c2e381eb00da35d423c86d4a5cb0afc0b0812500e204bc81d810125c94b066b980df1ad11ea63c2825d073203640f482bf03224b0419d85c703d6005c036818f0a9a1ea414f931780fe4cea960c78504ba03641cc81e9057e06440b08071025e04e40f585670ad2156c3d4829f19ba4b941bc90a3037a046495bc67f05f94986033895483d3072c0f490f103ce4984038818f0a9a4adc50f8ac715ea01fc34c8db8a56f4d5c7efc0c725b1138e032813c84bb0e643c280d904ba0afc19c833726324adc50f8fdf033601fc6cf8be319f6138c6b5806b01ba35d27efc125057e0e640c8813912662bd403f8c010e063f7a95bc25d057e0cdc98c833907321e1406c92b703364c7414f8cdd19f6367c9a080db1bed138e1cc82bf02be085c99e8fd519f60de483093170d361a7409984e3214615849605317873204fc85e931705fe06fc803531d8d161a249058990a56f0afc19b81610322061409c9319256e0a7c15f83991b3e33747848e4f03e6036c1bc8ed5047e37da95bc399057e1ea64898a6318021ef49a4425d8f0a03649ad825d0f524d8456389af0d26039490547a9a6b24d9c12e935d256e26440938e4f0f523a9212ec39902c2064498e825d143e2b1c03f8d9717c607e40f88db11b1a1a4c6dc80eb0b7235ac350823f22d94c7698e9359a6ca287a12ec29f146e244c1d8869304ba365c0738bc90e121ee497e425d871e056c12e82610dae1ef460082bb0de14c769ac8191030a4c749b3ca3726cb01fc6cf531da56e244c6cf8ea50292053409592371e56293498e8a62a6c70e6418082ff037a4a9a9adc78501b24d6c4aa806500c64d8c56389af024e38ac0728ea4a6c74d8c14f8a370d1226440938e2aa6c74d747275361853e28dc344899126bf1a4c905535d8d12030c95b89caa6b706444aa806500c6063c2a6935b158e2bd4499812b194a38ac75287bd01ba1c2c5e4535ba6ae4d660638e4ea6af0a7c51b8a6302561a6406386a31c6525561cc914b228202040de82fb06da093a3c2c78512aa0d0c37547858f0a25529aac3b124514d4e0df859105f94d461bc852701314d3e2dc86a0a46f0e3c7d48713246d4d36245852a87a72f241e980eea69707345aa412d8776329409692f6a6930ee491153398abe175a81dc38f20763ea2995c2e306f14c7627f8a5c92ab0fa44aa819ea6330e64032931901011b76315931d1f3e1b72914d31d1f3e47fa6bdc3d5179125560b0932b14862b4c4498897073201fc4aa9229057e085c99c93490676171c0f5806d0c7618ac0638d7aa6930afc09a812f2692068299cc399233a4c660de9318a4532b4c91490f10c5636d24aad32b15a6224c44b80d907320ee499c82bf06720cdc3458135025e) (q (ReplayFast.packedGroup 6 0x1c745ee53258f72305a991c6e103ab0754971c0d925c6248a979c13926a54b8e93e8932a4530f240d04735875e0f420eac1d503410ec6035813c83ab4b8c1c8815b046e03640ea8ab520960e2c14d820f0e720aec118934b156a083c1d8874684630e2c384873502d24bcc118473987160bf417f81b3020248a20ead2e30722056c11b838f03aa028c14d820f1b7a1c243878739046206cc17e8fa985760ee43a341d5a5c60e4411b81d5057e3ea417f530f80fe05627d4c38f02023ea4388c70906af1ee4187c3b923fd075606c92e3072208dc54283b101b221144248533071e056c349930f1f52040417f82bb06ae1eb43ac86c90cce19948ff87bd0f7e1bc43a28211061e17d40ea871086af0ec43dc874306ae1d1a987c3b1265e1c22914d22902d14bce08092f2a5c70e4411b80d915fa29dc971838d01461c2438787b90e72066c1e090f9158e0afc17e81b31ab608c41aa930e9ab703646ad530fa4461b6457a868b26454c1e02190c8a3e315340c74237846e06827d2cdbd261d1c967d2875884db0ee4063826c846f47c411b86e112f908de8f8867b0cc60364166935d018e4c94370930701460e2c107829b0e1e1c3437f87390ede03bc11b8231005201fc2c381b90e4a1d8c64e8bb50a62041c27d84a0a6bb47c43708afaa6b714f4233534b857e2d5a0a9c70d0e0a054a988c107246d47c68f8934b26214d5e9ab8948a623036498853598a9a04e40c7534ba3e249f49a553578d263cd49aac5c50d414d2e06c8ab50772198c3ac87ad265f1ee48ff53258dc22aca98cc3d50f854b5614d8ab2a5a74b546de5229a5a608c28f8c66301b247c21e9c0a307a547c657e893325aa4b8a825cab5014625fa7efc5230a2a12d27c3c0e91ae9356e6ad829b053e28426adca1f054a29da3d4c4fb02b114267e083ce85c33e1c0ac42498a62356a078d141006e4cba06cc0f10f52036435d891d23e203643d481a10a8e067c48e80f10d760e6428482b70c161b441a582f305c20f1412481788a1303643d485091e1f182c3764d959b2a3b747878da48a131ea487b80d9245206842a3819f123a03c435d83990da2412c7ef86630cf619e417882e101560d2c1289117069e1d3c3dc8509143e0eac8ff4509869e1d4c37b87550e660f1420c93250b9a4d2c602917d26324d542248508a6ab13b42258bf917254d2e2e683410d161ad427993411b2b36540fd82011d954d060449141267b01a422253258d661a2c1a081cb00fe082288bc189026a04bc88b5319a32e45040338340a5571744327522981e21ea406c86bb245224748f8522981e21ea406c86bb073248a415b860b069624740d0819f057e151c1e2824925561b42914c7a901b248a43058b7ea5b313ec3828158a45303c43d481a120962daa8bac5310702356e083816c92ab4c6456340f181e21ea44aa82ad0dd933ee2a688e092ab036435d8399123a33ec7ea87a90342151c0cf80f1056e182c368867b0ce619e48ba82bf1ab6255410b933d042a04340f280170ad213d40f5818926a50796941802303ca04d49a9517581b20e643d481a10a8e03c415b860b0da219ec14b932522ea0d3c3a787b926820d3c3a986f70cc64b641a787530dee198c9149318a64b290c59b8ad3039a4d5267dc7a9033e03c414b83a7078a0f1c67d834f0e9e1ee49929340a5b34b6452e5341a3fe2b1a992c0d90f5206842a3839901e2067c1e382b70c160f1414b83a719f60d3c3a986f70e9e1ee4368867b0cc647fc98ccaef25b313ec95e4cfb94862cdc9148ad2840b018c033828a81e31ea406c86bb040a03c43d4918e81e303c43d480d90d76081648e81a10a8e081436583991fbe33ec95fc36d05ca09427efc39904a60be40bc42058a8e1aec1cc86d1040a0db47ef92d906013f7e1cc82e3257d08161cc837904820bf2078c7a901e20d9c3d4819f040a49ba668c0db1b3d08163d480d90342151c87b83990c163f7c12882551e0e1b440d981bf02e2198c33d834f1d0a33443a98f270dee081451b8a5d09264af634986b4840b0d3c3aa8733257a072c03f8204a62f07ec79650f7a1ee290c14f8ad29fbf290c59b8fdf15a54afe12681788f530f9c3d452ab85e605e265fc39905ba32fa6cacd8b03ea365224ec1070939334620c8f890086093a3d4c0d90d761ea4370891d1f5e29a406c83990f520efc15586e104261aec66881b105864aac95f8191262e0a1c2e181ed002e01c49ae818f00be143c98c8250a62f0e641df82ab0d764b841098779249a15a498b52bf8f520efc15580d907321b8495586bb19a20b0c109819b0a8e4afc2e181ed002e4c64128861100bd4c661618399037e0b9402f86d0a5cb0e640de9324a557036435d8cd103624b8410983991fd60a2c95592e5262f4acc0de824f04a202bc8719304a5cb15a42b78630a57f27fc3bc80bf24161a4c5aa52aba65a27fa668c21307320de40138a7d0be2343412880af037e334495592e517c14aae7f59085190d33466688067013e07b2668c21319a20a2a930c00f004204723d4c0d90f521b8453447a987d21ea24aac39906f208ec17d47b1a29600e4009811c8f5303643d483c10dc24d043d8926126c918ce2e186328f634d044aa92ab057e0ce49a981850272393c3d88f0904ce3cc2955c85d262d25569a0895516aa3f7e0e68fde92ab) (ReplayFast.packedGroup 6 0x4c7492682a50b7a171c94a535d83220e6c17f811305fa03649c092ad263a44ac2af855b054a1a8494acf3324373cd466dc6ab1e5905f636b8191073605f406c9381071a024c1df8cdb0c4618bc31692132436418433e867519d6319c8529294a427272c9099207a4be0eec903521b985e4d7266dc6d703220e6c06c938101260efc66d836d05ce0b9490d938498f30a4463c828ca70b0a44146806d263a493415285bd1bee3b54796914126d308046cf4cdb99b61b5a792c59d08dd336e06c819107364e0404983bf263a0a9466e8f2525b64ae40b882931bee3b541178f2f0c8e3cb406f81f519b63c2295cc2fb2696071290dc09b02f21514792511180c64292825c59b0c31370e6cf93291d491b5e0d08dc301b21b5c8254fa58d7e4442141c2830671370e373819b02c23e9415f8dc301260efc1c886d701b2486c9b4862f0c5a18fc9c282fd18a24ae49608d9f12d6462423552b98146337495c5385857e024c06c866325a601fc3f38cdd1b3e25ac1bc918908d60a0c3c38338a6d33e9404983bf0722066c0b082bf0dae3374798837908ee393c0c29313850243028fbc623235f0eec92f8f952151412e8258df7246a46246cf4fa5833605846e186d701b246bc5ab904b12fe0e2c34983b519ba37dc79a80b90d46153436c87bd0e163e940b4847f0a7a0404295845b25162e6a8d7c39101260efc0cd8dc30dae4c4c049816101b24da49c391f7235e4e0c79a53698cc642ec9c28f34a627370c1c68093077e066c36b80d926264e1c8d792c1270642446cf8f351bee25cc04486a326c64d5e23f84ff263314f420284b2a6270e34331938525a64da403f90911b3e3cd44b980890d461954350847f09fe15349ab85c709d2061414751af814637da83fc135025e008a6e1c093077e0e4406c8dc3057e41fa814d37900e20a2a6e1c0d9150a2ad4491838f2052211c4258093077e0e4436b8693263205846e190911e6a198c55486a323ee11fc9c4870902da4c4c080853d06020bfc25d836d058201248d7531981b24e0236bc1a10dae4c641528a6b24370e4404983bf057e066c9c582ff05fa01140d59369271a188c15f882d1226486c60081110f7a4acc832935914c54e36416921b02224acc147928903be008a9c5c66326d14c6615f8093077e0e4406c907f83364c6406c82bf156a248c6008703071e211c42580931c8242445548dc30cc60bfc17e8101008a04440ac92b309f24d645564dc3924640a455a8dc320fe4d8a98cc68b0d220cec09c8aaca5fb315c7b251afa5660a4283fc38f21222aa429e875920fe1ed427984f907aa2ab454c816d08fe10148d751f78d463f842a68573058645b417f82fd043201142ba828523ed1b5e36b82a514d60a9448992fd263236f290dc66914b91b5e06c8ab5150a248c814838f076a1a4c90d86230dae1ef438580eb02dd486e06c839101260efc55a8a850d260ed4491838f20524e2c9c4870902da040417f82bb06da0a340e5921b21f14e269c48a84a717198c9c582a526d14e2e06c8ab5150a248c3ac87ad27131ee487c5387a70e4dea8b6c6bd22d94e064cf80c527014e1e01f804106014e169c192d30d262d5a9c1c6931291370e55a8dc312454da69b48a6aa7034d7c542537d94d20a945595379a6f20a429bdd0c90166004410c928926f30a2c2e181eca08b14f482253778cd22aa29b1d30b15454b0603f8912a3bf01fc5215189a28200dc00880b29c8301fc50841d580fe28da049d377033e46248ef854702be036411b839d0d764de415f83c505660de40ea86d11c82179c0bc821f0022024c8a581e9a582038c0f441d583aa4de49bb80d92312477c1ce819f26f6151c11b82f302f2026c9b1834f0eaa1bfc93e937ca6ff13ec5d7537d878a28445fc807f155a03bc05f9358a6f7036453b937715a60dfc0cf918923be151c0af8237073a1aec1d783cb0eaa1bfc9bc82bf078a287c1bc807f17f22bd49ac80bf012603bc10f809b0bda179c2368ae8a6f307541a5937787ce0752985c0a312d51ea61cd809b2616418408087a9176d4d9e33286f2a5b715141cd92daa313477c9b39188a6d7452c8a08178a31346240ea51dfa3be07529b4d2d31225177632a85dd0cfd3da627c8b789ab71dec2644955890e14aa0eac0d926d608dc0ea927d01b247fc54741d583aa356c9b586ed01b208dc9b48a7715a60ebc9ba8bf90ea62bd437b93770cc619ec577895509f60afc1e281391ed21ad29bbc39b04622ba29b5d36b1ab54dd61bf83d0a6e71c140aa53718cae19fa9b7c8bf1186008a919c699194a13dc23e812b24654db60af84f50a8a230a9b5c19103a948169a5920505f54da66ad81d526cf06443754d5b9ab6067a9b1d27d151d356e6ad911f01aa0fa472752f587764bd29b0c7ad23754d76349909113e54bd638a87b925e94d2e17d859f05fd47fe1d7834f0df247fa81ec18920793be615f8ef8a3ef4a440c74237a3ee08dc569412389ee048a1acc71d06b14c8e17e859b25594b8e1c691baa5ab1c643828150a46b01fc5354fa9a46a0de2792cb47185e27aa39ccf2501dd07560ea92e28463150c118423785420a6c54741d583aa0682118c6090da107560ad81d5073a08dc06c932326964b549ae838b0146083c1188fa90e714d7606c932315654d2e9918afaa5734ae439c532f8f86))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea604d846a8f4b3fe416b47a18016004c04046d5857a14cc7f7467984aa0944173c04122710b960ff81fd1b6107961fc83f309650756020803f05f505d6349933e81b34c943a740bd9bee3344727407b817a01ec37640938b8618c203dc0d9017a0a1466d815f00f60e7435d8093033e0f1c7ea854702ea0afc0ea86d10c9618fc0f2817902260434172828f03d2077c8a541e582e249e20eac093017a067c1e38cdb02be01ec1ce86bb02ea0afc1bc82191f4a03641428fd50a8e07540bc82f3022604340f282e51b86225a0eac07b0cc6024c05e819f078e336c0af839d0d7605d415f8379013607541399359017a036414282e7069e0ebc3a787550f721bfc9118a63061b01fc9c086da85cf477c5bc8f690d221ad43ce87a50f721bfc9c086d483ab336c0ea80d900f60e740ba82bf1c820bc433c8673017a0a1435d8093033e151c0af82e7112e13d45fc8cfa85cf0afc0af83c71faa37bc67581e1051e0614066830d068245048e38d9514862fe453141d580f619e4339867b0cc6024c05e819f078e336c0af839d0d7605d415f837904323e9406c82851faa151c05b8457028a4e9c007800b008637bc67581e103aa4d6414785050c9a49fc9c8842916c2172c1a7868b0f421d4a0eac18b030a14ac1a0869d091505d603d80d9017a0a14049819f078e336c2a3839d069621fc0ea86d10766192c31f921306da49340ba817883ab02f406c828500f621fc66d815f073a1aec049819f078e3f542a386730cf21b2c67581d502f20b9c089810d1bde1ea4172817503c619345b9846d19ce146c211818f0b9604dc3514b7380f602f406c82850cc619ec5b98f759f1e2d1a0eac0d900f602f404d82850cc619ec5b983af069e1d5437f874f0f723e3c36d81d527012dce5b98b3709f643e4349917a90ff225c7c7887e9b874d645fc88e099b7068405ec3e701790a4e852806f00c61122116c007023902f611682bf00f60364049939b017a06441ce937d1c820fa403d80d9057e151c1d98093077e0a4a1d9c39d26461b42149c07b073a151c0bc80d90cc61b2c149931d1ee902f61f482bf03360e741df891d1f4a1aec7ea83b3017a0e74007928305fe011417e43b3857e07849a98339030a16fc14740bd873a0afc95c80bd26461b441acc543175102f615f839d0d7619ec339867924c202f49208dee85cb062c27a92b2845b0fa403d8093077e0e749cd80d926fa336417285470322370c9028f330da217c499182bb06da0b0c90981791bee0b8c76a822d044a0d6430783b31fc2336a1d9c28d249a30342e3921a86b327ac5a383b306b241a2909c17118920c02902c0d900f64e6c1f482e50322370c2a3937d01260efc1ce86cb240a39041b68c790c4642ec90986931e6948160bc8293263939060b8920485cb03649cd937d07d2024c1df82e5270e4e946fb42e587d203649cd937d00f6024c1df839d0cf61b2c72082e515664c748c493511b3d39069c98d9f1c824b040518df726f600fc90253a78022001c05b53a59566028c4be53938f624e4a9d1c3bb03014e861ce867b0a7e1b429cfc03723914e761dd8182a7371b8403d53998822046480953978a7a11bc29084baa72b00f42355393a57200ec17d539189f62e329c6c5670bad4e2e1e78f9720d14e262b485bf2462008a9c2c50b099901ee03d86eaa70311dc0775377883e11329b6c4770db54d8610c80a723714d7605b8178a42b198c90a407b87d201ea9a8c07f14d101ee03d86ea9f1f0ea47c7869324d149561d783cf0df243e2186c3c70a9a063c06680cb25b60c34011810d24c50a1692a8285151d01ee1f3807aa5eb04ac09389f8a52b188c05f828e8d4b15b42b286a4a47f1c1438c523589fe11fc85bc40520251ea601192b304324d4236bc5970c310c36160837103624b6c9b692b2850b0a94521428380e20a3a03dc07b0dd505f603f830c82eb4e3c089810d25664a2414781e3004501ee03d86d701260efc0be81911402036455a82bf23ee4e0497a870114d648d415287a91b3e45046fb407b8dae05f4141839b057e0bfc0b88175021a044c85b8093077e06440af80d926ba4a5403d838d26c20a94142914b232e48fa142c1e919ba0a141bc407b857e0bf40d5938100464c8c6288219251202549c4807aa52b03649bb8f7485071b9c04986d702be0e6c1df817d27160a0c15f819101b2190494a86631eea0afc1cd934b0b3e19f40898171071a0afc0499361054a4e140ef8287010207a29c2d353232e3652141c2bf0caa0a0c8b6536194ba4e149b0538b81260efc9c7817d0dae03649c6938aa71f06bc0d6828ca71b0afc2b98561252b4a5433f538b8dae05f415f80d9252a1b5c0c88093077e0e6c0be86631eea0afc9c080d92716002408992db01a20bec52b804100760a940f4538b8736057c95c810d02ea05c40118219251202548b683790cfe165c2ce938988de295c1528cdca70b4bd44c84f75857e03644cf92f50e021e747209295155213ec7ba86b4a703077c91f806b051d4d7615f8561255905f60be86d716ae06446178a0082fb05f43734cdb9e663cbc79a83df19b54c767978ed5045e37da94ac39b20c2045c9024dc3933e2a14093937d1c82370a0bec6d7032203649c0817d270a19049ae82c31fc24c741529294a70b064406c938101260efc9ae836d051a) (ReplayFast.packedGroup 6 0x51fe29d81789f3714d427e8f9aa2d34a6c30b86bf22d151f615e90b0a5334a641a7547ba87a4ebaa3cc5fd23c951de30786770da151d61dd9222a8e70df41e75471870e05b282fc06d20bd3bce0fc8ef2a89b0e04a2653bf85924efaa37c373004e17c41b082549873151c61c4bd5a71e2f5260fc385183d390e0358e42a2bb0ebc8ae546d87364b249788302a8d710348ec8022a8c30e04a3054699b1e50daa21c3f5035a510aa33c019023951961c5816ea8c70d6c19d544d871651328d3c1ad234d5186284816ea8bf12a49ad545d8b3a10625eec3ad17b94cc607281e89ac703b40758d62a213004400380b29aef17242bb40dda66203746bb80e71b9142be2319108843b08742f74dbb81ca03b46bb4d99a15e36ec0fc8d9881bb03740708d6ca8b7148428984b6a8b30e74368545786ca0d6c17e54558032002c05b545381ee0472a24c1ab28914b461cc825125a20952a28c5470da14dc62ce9370a0e336548388ced17be07ec65e533ba6763372a27c36d057e4932a26c38f152541861cd9060a3c302d40de91e103a9476624191d88ceb0b0c33a4ef982c23be299dcbe30406342a98bd33b262d512e1c0816ea89306bc1285411a822260615489808e6b0e0c39a54478b36187aa22c5f1004d510e2e4929ea1db165c876861ea88316442ca82fca87f03ac6b650af83ee080c79049a187060dfc4d04317a15e0c5aa1ec6f924711dc63b88756928f1a4c4a3543b9ad603ac6cf52bf87324afaa1cc81b054e2082941c39d25061b42a1bcedb1e1a07cc6d1533ba67650dc0fc8d96a86f4cec6d854358a86119a6c7d4351b3207c46c7543583fa07dc76851d985824762a19c59b1d9120f62ad883c8ceb19d4853543182320202a17d29b0c3d0a7614e8d94a2131664884542d80720c0aa15c38106fe0e0c493542980d24462838c2e920e1509e0c280fea84b5094a1381f50402365aa13cd8d03f63b32a12cee91e2e07cc6d85423a84650940fa82011b3150966c781fb1da1508e7808dbb03e63c82a0ec59d0cfd26564ca941ca8430db41af8302a62f3c2498b8d9ea6a701ac036935293030a9c4c0540986fe0e0c4274a6fa81229baa0fc39b02be4a9e7ea92a706f150764cb829b134929be537829f0536281a537ca6f054a285aa0dc5670ab619fa95bc1ab03624ada7dfc3831f7d505ea0b941985420aa44c15417934a0a7c4c352b78aea158c95b5415979a0e0c7e14995854e0a844ca54139bf608bc76d5411930e0a944cb540f9e2a3d640fa81fb1dce00ec6d7540d9cbe03846d752cba6964b2aa05cea71b4605247435409854e0a841548a04a80f173432754059e56367c0a78e8481b7397c6d780db1c05441600891048dfb0ebc37e9222a70b4e147f9524f98a2493c869846a8f4b19b43d2540388fe308a9ebc66327ad4f7e15e93dea5eb0de418c828aa5634bd495853f38b3e1a025dbd3f3176e2cba9f9c66b27e54e4e2618e50a6bb0064005935c81f30cbc07c4ff987523fe27e4c0631f913a3e00493929d07002400380d08cb713d432d852a9cfb3a0c74781f51cf950067258e3903ea398207cc0f927ff19741654f9f836a290a135cf9f04d549ee1cf927aa7fb08140404c1b8a820e7c0558c1aa7f701c480e4973820a25ca9fcc69d09d94fde2a690e8a7eb29a40da8ab2a72f3e7492790d3187a3dfc9cb53f38cd22c929f8c71517b94fbe8a580390026048296ad2d503014fb61be82d6a7d70f240cf53e9808a093a9f3c37d06fe29fa9f2c04321654f8e242852aa10f171484353e18eea132a9efc20f070a1bc29eec38927b719ac36253d98c1a3c1a26ac56709a94f5e08082d6a65f0eec9979222a0eb002483a42cf815605e2119c7af0d8a1cdc37882cf04654f568d18cb4a7a70e841bc53d18b3a1a129e7c59b0c2d1e961c387a51fc5033e00d8015019d4f3604a8456a797006400980d2976f19b45db52bb89f24aea9e4c6590d014f1e1bc81b305762dce1c3810516e632d29e2c1491b3d197e32f848705954f0e1d086150cf23f2a1aac2ab077e0e4c1aa538b87764e2a9e0c3c31fd53f461d78fd0a77f122433053bd8ad615c431853bb8032002c05a53b9803202d27b4c7150f723da27f7c66f0a5e04247f753b786fa4eba4b9c10912e53f967f18fe519294ed62848cb48f4b042c3d253b38c562bea974c5cd25d142c609590b0a7630b1419d5299a5321d3a9d7c3af079d4eb63a787b924454ea638a87b9273a497c05f93a8a6fb1c549be53ab9f8205a20bfc0c502fd4ea63118294a74b0f9c6fb539b8b7615da9c9c00701a54d661e29358a70f195494086a0a6fb1d3c5fa5373a6e61c329bdc2a7069d4d4690991dea1630ed434c90b11949486e0da921aa67f077c145532586560a2a991c2131fa64b0612892b9808232428d4c27123514a6638a939ca077080479643558426339c3de87171ed109be082903a84d709bc1aa826aa4c316442eb85670d01490685b852120d5486e6cf8ef71da9484e38987b71f8948166fb8f8d1d093fe67fc8788a3bf14cc65a50278b7a46ca7fcd29907953f8e1c38531021605b2673c38f0a661c2c3d78ce69ed30eec8134311857a1ef43df873f0e8a1bdc16b831102961ad2720c0390235370e2ad868099cf2f247f186c899b71a2c91c4cd1809209625b9c70d0e820b4a43fc5910d01)) (q (ReplayFast.packedGroup 6 0x1544118645189633b40728c591cfe332c0fb882517e5312e02a8645104630dc23a8827188e080c5e58c4b0e9a022c63286ab18c130de4118e7f186e32f4101882517b530de41181fb03f220945ef463b82e21ec213cc2790b8618ea413cc59188e07e46214055a9c611cc02a8d551892187c61880eb19e9015661b8473104e208c2c28c0917f600ac83d875d0ece01543268cf503ee34446699201221a31fc0a48c8e80ab2fec6a785ab03f601546888cd30d2253bc6af4c0988e611d46044c3788e6106c41194e30d7e1af428e8523035630dc6a7859518ba33d44638b890aee16e42de8d5f19a607dc3488bfb20f22e9262ec5951c5e30c462e80e917f531762ca8e2f1862149c28e85150a46209406f8c5c986f11cca71841b0b9a2e2423a84491813209462f4bcf8d7e1aec9e74a29985203ac6764827a9c61afc35d8a291a4616544138c091a4d209e4138bcf0be228a4691859529c61afc1ba86bd06c606ac2db8577001e071461b82550c86231a61bca291a46165435e86bf0b6e39fc6618c67104638bc67081f71d9e2f9a5e7c475189d292e2db86410c6128a64118a2919c234ac6968cff149653bc5f381fb1985187e35f86bb0b36091c30f4a4b811653141f294b09453080c0fc8cff17ce330c033911b1495209601d878e9047538c411882518ea28a460e847521c6313a514c82329c628a46708a590c8a209a514c09b1046209463a8045052e537c1778cfe904b538c52488231452348c2d5841b089220942ad859f179e34b461b94b9198530de080874d24192f3e4118a2929d5209651488231a462094525cd2b1a59209641186bf0d7a06ac41285770b7e209a412d4e3104928a641194e30d7e1af40d58595145234b42dc88250aed28a641185951452303434986910e5a330a514c641104f11cc6944823a9c61afc35e81ab1046165452488250aee174452c4823945200cc08094e30a2a148c411859f0976209c8378ff729d9209ea7a8d509047208ca718a589047208c2c28a290066209c2d59198904f208c2c285f1145200cca71841b0d7e0dd435e83631492209483d84490eba1d8401d8797038a088489d8d4f0c8a425412a94bf232a332a411cbcf29ca28a40808bcf1fbe106c41185cd088a292c24984971a8d208e5148101179e3f7ca71841b29f24d2c24b8a4b104e111c22294fb10452f3e51494e3186e53cca7b94f92696125c525882729f6352c616882300822f3aa7dc6bf0d7a1aec0d58c490b3630a42bb85d10c2d53e608083630a2a026c0bc8a53020e2432a7bc5ab1c7a28a4a718c3729e64d2ca7ac49714a553ce35e86bb0b3e19fa61bca290202538c28a8523097653cc61b84ff149130de61b869114a930de2cf86bf0d7653d4624861f048e53dc61b80eb19f953de35e91c70d3e16fc2398d4ea9eb352c8e3804ea9e712342d591ac94b70fa43744a29a9c614542918a29223a296c2598a490a06295aa76c5ab22494d2e6ab8c49186942362ca86bf0d763022640c2450289302632386169047165435f86bd0356355c41185770b6e11cc6aa48239046209c22184911a852f3e2ca8bcf189238bc5fb80ed19e12f3e5e38c2d20c603b460a4a5b9452538c20d8a4914a6296c90094ed0891296ea7186bb14b619a4514911d1a2528a6a718bcf1452294c35d8a5b298642325e7c5150a4612eca618c729453538c51486bd0d7619fc1b1837105fe071c01d8041179e03a46044a2986c6145435d83710a46167c9a58c810976294c52d866f1451335e2608cd6a9e3019c76754e58b3e5392a77c6bd0b8e0c9c35054ed80760bbc3d081208d2f1a5c3c554eb9a56348a319c6bf04f218ca8fac04523e953a66ab8d430d5a013aa72c6bd0d764474a7254e784c22862a72cfdf0cfd538e293851508d2312423354e1a9b240faa6fc37506c607040e3859b04a953761308a20a9b75354a5e54d98a4e14545e2949108d9531e35e8d211a56531c6964d2b8d5633fca618d2aa9af1aac5ff54d5835616549cd54ab8d7a1714a5554d39a261ac4683520d9a1633fc689920d18e55346015906e9aef1afc35e83f51aed533e2e3869ea997532c66394c319aa53343558cd6a99b1af4a6354cb87ea1afc29383770a3a14540d586af19ae421c2cf86b119a94d5635e9354a993530c5ff54c78b8a135c34f54c59a561ac469054c38d7a1aec17893f2a9830f9c35354bf8d7e0dd41b5828b18b218ec23a85c11a6552f60768ceca977039c67654b98d7a1a7c35084bf060e1cb2a5bd0571ab152d60ca81408e5b1cb484e539b8d7e1af41fa939aa967010412290b2a963155c35354af998e053c63554ad81d23062825cd0f0c961afc35d8247209552ae26b86a8a9531aec2ab86e6a69f1af49a754a789d21a8aa52c4ab0cfd528e35f85c10c7552863578d06a93f156c34f549d8d7e1af40d583f30b4215da68cccc119fe16b48924c858d5e346262accc719d2321462a549b83f201840265499845241daa4bc05903f2097c0265325845237a288cc067223101362d6804c8b170db499241bb8062162c0dd549585e20b9aa49c45108d952461228c50a13b16d484e548f806a06ea934c3af24d21cd28a8c06722a14fd69fa8b2ca91b12446db548b8a6a12caa44c1b51da9521e2908513096552162a4921ca90714f4259548180ce07aa116c0130459) (q (ReplayFast.packedGroup 6 0x18bc78394bd010e242c50c8a510a660e3c388816e84f3015403c85f10056527426d85b129b6187c22682788c3f16dc2dc85bd0c3e03b4379c47319c9187e28e852309ce33d469d8d5f1a8a334c0fb84c114c916c635d8a5a89b7015403c85f10056527466885a10d7606ac2e68279089a35dc52d85c10b9a0dd41b58087051a2884212c62b01da33d213cc02b0b42149c28a8523207e11c4a708a4f08da4ceca4a91f522c5079e01585a1009214542918d4c810f01e41ba837706d64cec101907080ab155c015808700aa459c0158cd106c60dc47c484a70952530417f40878aae141c02ac5f100565274628804907e6149c28e85150356015423680a90162021c238945f094e3e6c0f384250b7e09e2212c02b00aa314429385150be211b4054808708e2079ca6c84da84f309e494641e780565274668842509b2476482340878056314402a85270a2a17c423680a929b2527402483f30a3a148c0d58431010e079c26dc0ed09af3394177c47319e9079e2df84f125220c6a043c02b00aa1404218843d18a2149c28a85f108da02c405494d9293a01241f9851d0a4606ac04381e70b7e13c413cd2910335079e28e836b0b96136c0c7819a810f00aca4e85a107e61afc1ba86bd0a3a0dac29190950b8e0a442788071208e04cc0f34055a07e13fc7c4402b8356021c03c805529aa00ac60285c900ea35dc2cf8279213209dc875900f089e135c3b082ef1aba11dc63042ef85de11dc69642ef8d56319213cc0550056453c03a85c929aa021c03c836b06e209e4875900f089e136426b84ff191a0cec0a48c7b008a0bbc8ee94de84f306ac02a802b1aee167c8a794d5010e01e4a7180ed19f209e499d83270d5633f213cca490d56113ca668cfc805709e402a94d5010e00aca5e857b0b62338466180531a561eec12d94a31a5116c613c808700aa535401594bd29a240043c98ce3197a080ca658d18805709e402a94d5010e01e40d5861f1a46332c0158585034a41ec3ae8d0b298635444118d4f0ec216c4379482387ea1afc35e85c1104615da3b0cc5908ee353a379cd230b0a0fac03787611a9e177c37986511aa61714a6691808ec309fca51461f810e187c66181fb00aa5354043807929c6292422784f3298d187e13c8055010e5344800879319c6532c660427980aa538c1ba836b03561d846938ae50b36187c3118d7719c209e41468cc304c2286a3b0c76100aa53541fa808729c6231c6a5861f297653ea463c087005601e402a94d50ec2113c2bf906f0eba400431b87931496231c8b58d46918f292c02a8087118e333c2d6805303b60c1c34994ab009d231e02a81ab1aee167c4634a4b80aa538c13c861f1a1e530c463d4cd186d2286355804e8ec30154a6a808729c6292413c861f1a9607ec8758cce84f309e402a94d5010e06ac6768cf103f6166c6bb8cbc84f30154a6a83f5010e538c35e81ab040607dc6a58ccb179e292c2e4923c80ab021c03c94e300aa1d84699844904f234dc30f8ce50406292213cc0551a3a1d84699857f010e01e422483eb29c61afc35d94d117162284524875d040607ec6728d03198a530c13c8d3d1a76177c2d393668ec3021c02a8d1d0056538c0d5859515ce34dc2c2907b0ec21e5c64082212276231c69d4c8180aa34745738d37010e00ac2c2907b0eba16541f586bf0d7a06ac7a5912b001e15dc77e8d3d05e2340a043d4e300aa06ac043859529aa2fac4638c219a7620942f948c78d7e1af42db85770c82231a573d4e32119021e02a808717d600ec5738c210102015403180df18a52b9e64080551a3a34cc01d8ce529e233147798ad98f1e314a2f9c47718a5021ea7181ab0be62b640438bf717ce31242cd861f1a8e2f1c6bb8bdf0b4e2b9c5ed4c81a9c632026a3c3f529c61afc35e81ab1892166c30f8d770aee16942e08c3119ea334c573c1f91c792b961fa86bf0d7a06ac6938d290b3617042bb4087810e0fd4a7186bd0356539457286b10d5e355c6b08bcf1496171491e4ae587ea1afc29383770a3a14540d58d431a8e166c35590871a91021e034803b010d2b662f983f529c61afc1ba86bd06d6145429181ab1a962fcc2cd861f1aee15dc6768ccb0b82353c146826115b210e420f8d4115ce342c27b94c309662b922f9cfdf0be5021e21c80868be717cc1fa86bf0d7a06ac5f98bfb0b8215dc2cf8bff18eb1aac3588c03299a2fba2f9c5df1fbe2fcc5f3857b0b4e31d45ef8ff7178e475c3ae87610f2e17cc06f8bcb20f22f6c13b8c04a0f32f9c1f581a50de62f8c33294c89fef538ca598477179531d67ef8bf30c4617c4a71837506d60a5c63a864f15d629647fb828d267601bc88d94c329ae300a7fbca59052e188c1ba836b052230145758263104d3f7e0348ece9dfb16942db85b90b7a34ec69f8cc50bbe19440d286f29913465c6444d2d8d56357a695c1fb00a60132647c6b11a25021601d862306ea14741b59119230e02146628c53052a0194133818f018a269a63ac25b04c230145ed4c5d8d5a350a525c6bf0d76511a411c6451fcd015635f80551496208a61bc04f0d56355a411c05529c6106c4118c3718ba312c5c488250891317677e847518b130de20d882329c62e24224803b00aa30dc35d80d71fce071415586e8986f208c02a8c3718971afc1ba836b0c62035c2e1828a9047) (ReplayFast.packedGroup 6 0x234c25d807b0ac215cc340856f0ad215842b988e98dc223a25ffc8af1149238644b819f0a9a2384457c3af17fd21c646981091149126e3f5849b020a22bc4384c09874605e2457cc09115d22e61c888b898130fcc1fc867b0a7e12ea5ffc37d179f4eb49d74ae7839a3c72572cee11da607dc6c94ad98a7e12d227ac6bb02be151c27a4a5b9f8205b245cc2bf06860bfa459c2bf06860ef419b449b820e234a1fac49b07e922ae27c8ec4900711cc23a8e4c8fb30aac7fd43f591660fd43ec81e50dbe22e21fac3f507f2064c40180c524161a2c4558a4b8a92139a455c691115528a60ff81f11e411c463888f3a918f152427448c39e7e3b641178df891770efc84748af83ca23ca450c5872931209e1138e1490470c1c35047bb834e06a4378475f855a44d2359c0c52739126e1fa8017001e0fcc040844687ab0afc1a18c0083cb22841ea931103c90f5698883d4892b1c343b7849a83cb0794281849487ab234c461853d0f7507960f283f507e611144578823092a15cc36085610cfe0e3c1f9866923761ed41ea8bc901d61acc3af864d1e891ace3268f38892b209c45d41e587e60fd422284950f3e1c0c2e6844700f24c4446986b302024bdc0a881590e26049427c87b711c21d6494e86630a1e0792359c3f507e60fe425c84b50cc6143c35986b90d1613e427388e0915f0fcc1fa84450ad215842eb48a580f621c224ac3f30e161ebc45792f717921d64658809b0be211ac45d88c3114a12546908d1f0aa2155427a48af8e161ebc7b692f69143228445748a58e161ebc97b84970eb1208e1f983f90a6a208c41284b491432294413c5370f752096331810125bd208e1f983f929151eee1fb83f3250e11a42f8876181364baa3afc49109264b7a3aec037242d1c467a384c71d4d0c7e18f918a89df0424082890e86ef28ac083890685e316040ff8cde810f00d420140858b8a1e1a02ac049005630ac950402b8056021c88180550056527404285c70b8a021c024837683cf52846428d4881170e3c7e18cb0810b0bc402a8c851a0e01560f3851d0056168404384ef2116148ca4e80550b8e139c62882f10b9a3e24a6c86bf07e61af484a8e8100921c445d880851a8a344404591f51aba125463f4085810e11cc04247118e2211cc6978d3f098a3222388cd3b1abe13046a245c399ca33f42608ce880ab00ac7c494d90b42021c84584ef05e21734a4e8c5106ea0dac02a828d0b963a0438885c309ad1c4635d8a210c56351480386b11ab9170e01582f100aa168404384ef03f23314247c47319a501560158f8929b21684043908b09de0bc402a949d18a2147429185bf09ce123c6a18ce9198e352430681f90d222992247c51d0056168404384ef2116148ca4e85bf09ce3e24a6c82f100aa31442e1848f0e2244748fa8c8e8b87147401585a1010e13bc8458523293a16fc2738f8929b20bc402a8c510d7a1aec33f85c2891f147401585a1010e13bc845852309ce3e24a6c82f100aa31441b58371091e12543ae808b067233743af860d1a1d1d7e35d875f14ca28e45368ca51fb61b0a3afc1f919811c4663b8c6f18fa320c3888c6a8ebb34f46ab8cf91ac23354388c60d098207e453245c38d62355c67c860d14be2ec40fc8cd719890bc6043805500560bc42208d4b18922f1451442f18112021e178802b010e01543888d37178a170a388c71100561d74a7094d90862079c7c4475d8b860bc60158cd10e220bc40438beb17fe535463a8bf28e232f8c38880551a1e312460c80e719b91c4602a904a810f01540158087178a343c02a802b178a53647c494e1293a012426781e71aae10f46a584731aaa16fc45042798aae5302043c02b293a021c2e18bf30b6e09e2043c0870b8609e2043c0870b8701540768cf1189210960748c14810f00aca4e85bf19a2300c5f182f129ad0156015949d0b4206ac2f88055010e1c442e1875d084a2faa3aecbdf17e60dd41b58d770b822f6c3278bfb051a07e4a6e4425805631442f8837506c6021c12a83f30b42527402a87110b862fcc2bd875d011a2f7c20d875f17b610940fc949b0b7e096c601830b23222f4a3afc0550b8600ac2d083f30d7e1af484a82788ebb2f7c5f986bf0d7a2f2ca4b8bdb0b92425426d8bea8b871c440158087293a3f7c3ae85c3104a1d7c6298d3319ca33142bd94968ebf1d740158087104a52742df85c30e22169423a8c4318ca316441380610af6173c1858791187618dc3b3875f220e31523aecc091fbe3082042c02b010a10d4024847715b10216a1480848e2300ac02a949d29aa16dc212861f8882022226dc47508e6317a043c05500565274a708087088253542db842597d609e62398bfa810f16c40158cd1292253647c4906129c2314415880870a060682043c02b010e5384024844d233a00aca708087089a53647c481e7009209e41bbc51d06d60dc42919197066e529a13cc02b010e527432285ca810f00aca6c8f8929c201542d083f30d7e149c1bb851d0a2a06ac8438431086a2fbc0f38c8517e501562f8802b00aa09e4043949129b23e240f394ac810f00aca4e808729aa170432740878056527404385b70b7a17441ba836b051a109426d847319ca07dc66244db99ea07dc6694425884a2862043c02b18a20dd41b18255013601e4a4e8cd10d761134327903f0b86)))) (q (q (ReplayFast.packedGroup 6 0x348c0278035012703b45f9403586ea0a5c1b1802b049e0884655858d006a4e7c66581f120ee1c840498c831a65024e23a919518b1013e0d18083009e09e40158cab03fa2fcc0f88ccb22a231ec0338d230a2a148c6a084b509262a5c113913d1851013e0d180831a4600ac655858d006a013c35e85150d76148c13c8d41012632743b286f503720b343408d510966124416686bd0d761a1c5c8866b1aa1024e0d18d41005632ac2c680350a2a1aec29185972536354484487650dea499c0dc4083809e0a5c01583750a4e0d8c28a86bb07fa024c041863f0ab211a453d4559a27a018c6254083805615bc65981ff0ab200dc8e4808319a6018c7798c5e8adf00ac2b7857903f2324c3a68cb90d5e09e465345798b4e00ac2bc8cb704f21ac4653457980561af435d85970cfe1a0424682f3235a31a22acc02b1966309c6184093809e0ff435f855901da15e45fd863f012515e60158bd70adf169c2b745598ab203b45ed4559852e0dd41b581f9149e18fc1468a1904c203b45fd43fd8056327c1fe8227183a15646448cc30056327c2c08037292e461c62745598056327c1fe8227183a03b49cf8be687fb32241ba829706c600ac1fe824f006e15646948473239634722acc375052e0d8c015824f006e18fc06b91c9198600ac64f8581052e0dd41b5825b05160a24a4d8d1c87fb00ac0ee8c9e809f0a5c0d1802b06ea0d8c128804f193e348c693822903bb07fc504404f8a2a149c23381a30056013c0ee85a30ab2003c1fe829700561afc35e8b89010e228c3278cb70aee16fc3558cb887fb00ac1ba829706c609441fe4559801e145429384670d7e1af42d288a30aed07760d1804f0a2a149c233802b06ea0a5c1b182510ab207742d485ad152a08a465c94ef192515660158375052e0d8c12881a307fb156465541dd8a2a149c233802b06ea0a5c1b182510b0a021c54a82a500561aec2e791990f2600cc8008c6907fa0bcc2468620810f161401a822921c9013e01586bb195e352c01a858d03fe077402791250f2640043918087037212341668620809f16a42d6804f29de333a0eec00f1a9600ac35f86bd0b46355c0ee85a50b5a15dc0d68cce83bb00ac657858d006a44943c990010e46021c33681b88347003c01586bf06ea149c35e83630a2a07740d685bd29de15dc2ed911521ba15e42c986410c9a094423381a30b5e355c027827918b916be0158559196e32e413c86ad194d15661148a94865308ac60741a38056325c67a8cf119c233e467e81a30bbe0fac2d786510ab21d8c64e41dd865242b42dd85270a2a148c13c91230bb6445486e84b308ce19340ee8ce919c233e42488b8483bb448c0ee88a586ea0dac146802b06c6094456e8c19114a08a450294e7199d22962918515096600ac64988a504c22b6a60cc5230a2a12cc5048a97140a229256ec02b06ea0d8c1288cb318322b745044c8981da2f9a194c279065128160f881fd17b5123e0158cbd192e07cc5ef432986520a6450242ef8c562bda14cc5230a3a139c015837506c60dac2ed86410c8e1934146825105de123c644829929ce2b760158cb30452355214cc02b03e20a646538cb909822b72644c02b141207c46538cb3197213041308a74940b00ac1ba836306d6328c66285db0c82191c326828d1a76094469b8ce504c208a40f88a04990b0f9c37443298a3a148c9a78c85065209e42744c858d7a16e434f4c8380d244f2408c02b0d7a0d8c35d83710b22204443f4c8188fe13f42594c7f82f212d425b80430b3a116c20a416b820e05aa63ed02b1f2e032230ec00f0786084c15f8faf25c20594a3781d500464d4c99f425986da0d7c17d40498092314489a825889df18742cc846886ef13bc1bb4c77a15e4f4436842a385462a9263ac00f0b36017a637c00f067e012a635c00b21b131965b58b21115e2e8a62ac30f1f2a032261bc381263530861c093ae983333d40fe8bfa91db0ef44764bff8686413a479c3bf05563faa476c34323c523a61f483e71e5923868e1882d905a07fc0f88f1691a70a0418f48a58056329c64f8491196d13d61ba84f48be717cc69d489783fa07c40ff8d9a90bb00ac127484b9d9a3b540fb8d8c905b3c240fa8f2c87eb0ebca30400f801e155c1fa4811a94a0bea3f5c2a51b9d15ce15281b51bc515be2bf803503fe466227ac02b04a1126e1c5822b02dd0fe6015837506c60aac12843f7855622ea1f9c37d26350b867cb92a883cb092408382e0804304140aa401d80563bd200bc64b0da1003e0108017001e00741fc83f309ea07949b743f3914a23b41fc86e111c107963f581e5112e0e041fc88ed09360fdc1f98cbb013605a43858751275d15860ac87050ea60f3a1fcc6eb0ac2003c45282cd07f2212c0e48017001e20b404081b500fe0a946c683e31b150fe645282cd11da158400781c705620b340f287eb032220441ca8021002e003c00e882d010201fc2b9854107f205c4127821320da21748d3829f018616221fcc3f307f215bc25d4573859a23cc24d85610042003c2b988d30d0e04843378d8090e30f24376456f8ac215cc37086808ad3182c67941e58ade15a42b0857303ca23a4479449b8202126c5ff854110e12ffe08085610ae60fcc1fc88a500f6042446984bb1832225c34084f5033e2ffc67d4c1982020fe41f988a50212) (q (ReplayFast.packedGroup 6 0x1c2c3d792f71f621b1a091c3810a120922029c129024500a601481f300a618e40ed45e1811a00fc00745cf98a250cc23545c3854e468c93845b1820a468c0b445af80de10a22d3c5e30b8206da2c2c409015a11a22bec38323cd15e62a491a48aef010c85784190b3a1b422b7c5e50122115a007c00f1c351566007946a8a3b003ca3644ef801e4a0a26dc00f25e1135e00792a68927003ca0f4491801e4b22216c00f20fd0f9600792b286d3003c952433f801e37ba194c00f25690c560078bd48617003c19f405f801e017a184c00f06290a66007923c8513003c61c4279801e33aa133c00f25210996007928484bf003c947425b801e4a7a100c00f202d07ee00790a283bb003c84a41d7801e419a0dbc00f0aed008e0078022831b063473784751ef1063623984771cd1024e0229100810f00ec0e34035807e47e2000c001006a021c04985cd01124cec2ab8a4c8127155c1f486a6810f021c01a800101261af428e85231fba079a049d0eb010f024c01a80010056022435d836306e2079ca6980870e520bec862408783ce00ac64d8cdd17c6330467f85811a5616b40298369010e096c6888c071a1d024e01a80010056022404985b10c96343c6838c9b17c633046478ce30e521e4c67f90011939024e01a80010056024c1b1837105f6289c0c68082812700ac0498c9a831b1af428a86bb0a461a04310859d0969024e0fa8cc0806b00d4049864d0b61024e01a80010a4e1af428a86bb0112063443f80932952191c66e81a3144e020c88584671491068e5f1802b03fa326a049c0010d761af40c6887f0126164c2c785db0c8233740d190eb1149068e015837506c6094435e851d0a46068c7ee84d70a461454259802b29d2326c35d822914f2499c68941a3914a135a049c00f0d7e1af4049418d801e00ac35f86bd06c60dc417e94411022024e049939b0aee16f42dc82991a05024e2b585d8810700ac64d8d1305a231ca02ec58f0099015e0158329192e30541178cf0809f16f49a1404d8c8e186201ac0011a15000e01581ff03f2324a000c02b006a063400085810af6020c64b8c99195d00060008035009e068c049818d005a000c02683070056015c02e87930f221c8c3b383e703ae06dc65c41d780564d5435184bf213a328c0dbc029206901762d685ce80af013c0c68001005a1a4c001404d805a0174669402d805607ec1008c92800700040c681a3006a013c049802b005a32cc66985ad00a6000a016c001031a00d401586bb0b4e013402981db005a18dc64b879107ca338c374864b195d01360c685a70002013c01a802b0d7e149c28a86bb192632f42c0802900ae1e4c39181b90f020b34110804d182206dc0ee8cce809b013c026800080bb00ac64980290b4e015c3c987230f0208842c081b9059a03a4608804d84f23e34a57402d8b4e000e0ed86370f22015a000c00f011206340d18035009e024c0158bdf17b62fec5eb8bc307ca06942d6858103ea015c23987930f222fac80087230c6e01645e5806f005a026c046804d0006000402e81b90f022f4c1c291651806097c0eb826504ce096c85a8139085a15ac64e8e4300862f9a133cb330da6189c1e6878b0e9e194c3a3425f870a000c0d28309057a1a5c2f085df241101360158bd703ea16b402b87930e4600b403787910c6e160402681db04b60c1c9aa90b5180643840c28bd2805b00ac5eb86bf0a4e145435d8bc7005a06dc3c08bf70442077632584ef0c3101661338059009906360d1818d01122fca0c6c1a3006a33b4027802b1956332c0f980e307ca1a9c35d8a3b14a21cd494c80e90ea2262438581931792242a049c09319da00ac64b8cbd03ea1af40c68ce503ba1cb425f909304f2170a0eec09319da1af41838fe119fa1abc13c8ce8831b00ac64b8cbd03ea16b435e82890b82311c02c827900ae33a43c886af0c6e33f441181da81271aec1f286450dd1020e01585810afa32da028c0692325013e01a81a3009e0144322863280a333b413c8ce90d5e53bc67e404f834643ac0278d4f08e634ca027c035009e43ac0418093031a014426d418d88e62fec0748c30812700ac293851d0a2a148c5f591b71a7608043158477143209dc62940838106136c2f9408380ce1e6413b9182809f33d43798075188214742918fff2236124201ac0930d7e0a5c01a804f0d76166430c863f2262020c01e81a306ea1af428e836b23920a340c6825f00d201940318c670b96063c0ee868b134e11dc90542638a6651820eec26303ba310a0c6c02b1a9e32cc6188cd30ed641040c64093806a020c8ad81a3006a020c0498297009e0dd428e836b00ce01a40328063031e0a2c1fe849301ca314c61d83e70616482c4ca449381ca310a1fec1ff03e2332a12fc03522b6020a0eec5270a3a1454291825f23a1024e01e8297009e148c293802b0a3a14546558093239646da049c02b012607e48e48c92812700ac657857b19be1e4423a8c3f00c6024c194808d23923a7c649409380c6149c28a913d08da2a52041c297006a013c0d1802b0106024c65583fd17ad024e0ee8092810700ac24991310105124e076802b17ae08a45fb449184f213aa1fec20314110ca601583fd065232ba1fec229044e30b2041c08317ae039c6074083844e03b45e3404f80560dd41b1824f226213d201ac1a30106) (ReplayFast.packedGroup 6 0x12ac0f34003835a06ac0018ced192e07d465e4003835a06ac00183fd19551e161f0878491d306b40d58df11ad207cc6f14785835e06c43c28378914b228c43a866d11b1228e335866910d121ce0fc8d908c6f2b9431b8f1103e636a2426ced103f23c02411c66b0fe1206e7758f2f044e381a408c84b0f33367c0f98f088f0b003400a801b02be02cc0254781835e06c41c99449288a0de237cc8730cd623d236bc86d0cd623ba366c615074251221e0c3c1072e3f5231bc1fd03e2367230ec393001a06bc0d5801b05621e14a2445e3820a1f7a2b4c30f0df242022b2c2a71099145e006801f032e046a200c0c310bd0dbe85b817120d50c261d7830919290da608381090f990c5e9be90a886170e1c9da43098f6e1beca3942ff855a15a217cc15f0d760e8c7ea42e3906a19ac42741e982be07a2149c0c3253109361ad833683d30ef41ca8fd483ab0f0c14a41c38786084c148815f073e0de416282c70c6e02940558022837f16ec8b7417d83d24cc46b140bb807e02ec08e84670962314417e411382fa51bc08983bf25c2084c1c8836f03aa0c540e182ff05f63a5c18582050356187485d8d1717c205848fb86931309017e148805f051505f618481c302fa06fc1269304837f0efc1c8817d0612044c7d78fab04263e4c95f86d100823f2c2a3829282fb145c10983691f2606fc171836902fa01ec18482131f2601041df81131f5e0e440cb8557052602a426b820505f21132149d0ab03bb1dac9bc417d84260da47c9830902260efc9708041062a188c1c8851703ba40fc23880b10152135c102807b032a05f48d78a0282fb044c7d783bf04260e448b6830925c23e4c02083151fc23eac95f81c31f36188c15d819502fa46bc18b417d82820d544e689fb02fa264a0eec3bf0722084c8b681131f5e0c241b48f93037e4b84020831500f6084c1df8197032a1554149828b26f207747c8876a85270224143829286d30c241df8213072245b40898fd503864b8412683010b2e100405880a9015e118c30084d7062a0da410282f900be16dc22488bb11c20f943c0440183860c2412683010b2e145c1df81131f56185c2b285e3289d0c5e47f90b111f50c260898213072244d4127830908020c5c2ab807a880306f42cd83bf220223cc2f185b706d10c5e1c88213049e0c247678113077e0e447ea8213049e06f49708faf06124de41f28fab057610040e591b3229e171c18b85178dca01ea18bc44d017e1c9c276851717b2270c34991d5062d145e5ca920a8803044c1df83911faa084c12781bd25c23ebc184937907ca44d42cd916d11e64c5c2d3844d0dad0c261c88213049e06f41df8113226a166c8b68fd525c2081417c84010c6e178c31f8c7507ca0da42db93170a2e113418445178722070c89a8213049e166c2ab85170c2e1b340bc819a8a2f155c93d819a88031de403688f285c7303484288f285274c5c36b41c38426044c1c883bf03864b0ca3783788387044c1df92e1042600fc18a82931f2606fc20083bf04260a4c7c9839102260b8c1bc830b03860be603780750515070e10982931f260e441df811305c60de418585170f3214a423390fb040a0be40e194490c3a06fc01f8171089a105c1df8213040a147c0b08781262e33240388bd1243a47523ccc3bf04260a4c7c9839102260b8c1bc816502e247823c0c78113110a4e01f8113077e4b841098315072217c42f1802722da0a4c231859921c61e62149c293077e084c01f811325c20c5431f8fe685cb0b9447493691da90b961728ee9040636323c0ca5106aa242a149c3bf022617c40138213072245b47ea803f25c20c5412685e306d207742db88bb11c20f9414986d7877e0c26996898882270e441b886bb0d7a00ac17e811309ea165c33f839106e200ac17d83bf06ea044c127817103aa0bf427a85970202198c00086bf0d7a1aec25584b102220c543c881dd0dce065418486d725be4cb440b46d7a65a1f1a184c1b70b4e16dc222411387220dc401582fb02020bf433186bf06ea149c35e86bb077e044c0cb86e50dae0c2433f8119096204449ad881100ae249496f8aa686130dc41c8802b05fa044c372819705f61674a20867d0f01044e1c8837100560bec17e86bf06ea149c35e8515077e044c0b8803501720a4414581dd0612167423341138d761b9c1c8837100560bec08082fd0d7a1aec40d81130072046433f94410b2e4cec451481b87220dc401582fb02020bf435e86bb1036004c08681110cfe51042cb80570d76020499d882290370efc1c8837100560bf41ba86bd0d76229433f90610336240c31f80571035240e148938f07c922961df839106e200ac17e83750a4e14542ce94410b2e015c23793fd2676282a451c0571047285450692371205206e01586bf0d7a077413c864111c2206a408c035062a1e660ee828a8f2300ac1ba84f5049e18fc18a4781800252a43d8844e8ed7004400380b48ecf4dcc97b47658a6a101480185030a4212d23b1c52f0e9103261d682a1221e0322396c21b28f11bd65aa86f38de62ce40c989cd075a1a1c3798b391b8228e2379c19716a91b4e243813109d51a9e1d78697a4461be46104687a6021d3a329c38101464b9ca3246398746151c08a92728c6f084c1458fd318ea093a319c38114b63082313c3af0be70df429993b483b7))) (q (ReplayFast.packedGroup 6 0x7e1c98297035e06ac12782f901620bdc42a801f03d2158c2ba81970322033c340880d0dae030c630401f802a007c0c8813d019e215443c8805024e06b4061826904c2389a17bc2f9052e06bc0d58393049e02c400d912907ce0bda17cc2f90c3a23d217cc297035e06ac1c9824f013651242f892eb0c3a1fb2176c0830d2e06bc0d5829705f251241298f9307420e7c04d82ed0bc6227417f87d28bc70bb404d82a10bc6218417fc53317921c4c3db8ff285f3020c34b82f905fe0a8442f45718d764f4a17fc60d0542215217cc08310a60a7c410408385fe1a5c0d781ab052e15c40b3808305f2227430b87130f6e32c42f88f9326a2219230bc533035e06ac5e48cb501363ef443242f9835a23cc30e93bc81071aec17c80828ae3067434b85710ad606b40d7801503560a5c30b88f3072622ec1278631214a064430e461785fe1a5c2b88563035a06bc00a81ab00360a5c3e9839f2892093c05886170c7e0a3c14683c701a10bfe17f8696810706ac04142ff879206ac3c281670f9e020e1d082ff01051f3e3c281670792079c0d047858ae2158c0d681af03560a5c0ce85e3073e512412780b10c2e1e1431f828c8f0b0a5c0ce85e3073e06bc0d5824f01620f0c1e388050f0a0e0c61788828f0b06b43c04697852e013434b47818f0a4aa237cc56b0ac6175a379c1ad03561b3642581f103fa365a2b2c7810099145e15e93ec88030e8417f43a7818e03143fc42f9877e0aac3c0419d88021aec17c83a1074e3f540ce83e90f010e9e1ee86f3078e0e9c200807b10da224c1be885905421b341e543db908e49f442c42f9801a006c28b80b305f20f6c34b84010aca204c1a786cd8e9e1ee418788588acb003400d851701660be41ed8401231d0f6e1ed804c8a2f15943e7840124de145c20086f88acb1f3c28b86cd080206b40d886090fce4e844098565108e21b4153927d275e22bc7c788590e9e237443d83c70f7204e492192389027100444947e78d9a150c30484010a2e01ec20085630aea1a1436883a3112621b446787e7021714c408586328f9f1bcc28bc4010782145c1ed82f903351bce200819e802f0e8c2a380168d9b10040068015003e006c9b74697a8720aa4152883688031b7c3e782f908020f0c1e386f3185e204a200c7cf03261a5c409885f08020a8494c46978dc61b7c44c40b5873a3be2041c00d00360a5c34b80830d9a02d23f8c3c306811f3e37186df0d7600340d781b1003606640b087cf016602d41d086cd06f20a5c1d383c70fda22641c083d10e9e1ee43f847cf8dbe1b8c44c86df0d2e1b8c3f68381075e0f443a787b9277a06640d681af03621fc436c83c7052a1a2c3498185068222022d8c3810b6107560d681af03a91a5e0d781ab052e145c04183a1049d145e0d781ab072e093c02643c182c21aec1e042fb83ce23ba176c2ed10c90bde0d881ab07320bea176c86d03cf155c2f181e705da0bdc0d587ce87fb0f1497942f785da1a5c2f18563001a007c2ba882285db079c34b85e3036206ac1d782f705da0bec08083fd070206bc0d583cf0ea21c2c46481690136095c30688f487fb0ebc1c0884f0a2e0f3a17bc563001a007c2ba8681023621d47cd8105114a3a4a176c36306c21a5c1d785490bc6048c46488d90a6e11fc29582f71169079e34b85e30ac6003400f857503ce457c2f1869710760ebc61081230ea21c2c176868b07fa23643f1c13927ed0bb63f18dbd07320bac1768f9b107d1866331861890471a0408d8f9b104521a61e486e8907750f441d41e78d02046c7cd882303ce2364421c5310c6520ee61085e2906b14c432948239146079c96f481f836206ac8aa481d814623a23f8c30f10bd1f3e1d783810a661f3a3f1c3af070206c40d585330e4a49d431947cf8e4a485431946978bc60ebc3e7869711c91f3e1d78381036206ac29986a70e4a18cc331866b020221ac18183990b86210a3e3c5330b85178e3f88383075e178c5e787e28bc70ebc3f387f1070615242f184fd08fe0f3c3a787b918461f1c3e7813927ee1a2c36c47cf8fe20e0c1d783cf0e9e1ee487c87ce8bc70ebc2f142f7801a007c20290b7290e0bdc08d47858e9e1c543dc87848fbf07d45ed47cda8061d3a392c725079d1a5627c86950d691e169ce929524bd1be617c81a08c3304047cd45e38fbe50543f8456586fa0dfc41a451781464eaa28ac0a302d1119e35a9225069d0da627d883e85c70e6ca3f41e786d2178c43440bb8a8e3022041c565113101361ee82e30f0a013405d85630aea1aec340800d0036020c05980570be230cc3e6882319f203ac61a40838f0a079c02686bb0dae02ec02685630aea1e1435d8681035a06ac65b8cd519f2089c0f883e7186a05c4041881c85c71e140f386bb11dd079e05d804d0ac61e1435d85710dca000430c81e70ac615d435d86810a2a148c6ab88a50a06145c25b41e78ac615d435d868103561be465b822919f102ee0d5804d0ac615d43c286bb0d020b8c65b8cf9035a34d466a404d83ce1e1429383630a2a1aec2b88563003e06c40d5801b07ce0bf417d92b7009a12c408b80bb08ce015c41d43fd8d26220a0f3c78506c61aec00183fd0686079a1fec831036206ac17e82fb256e198c080811725be1f2a0f3c3630d7615ac2ba81b103561a8440f869307ce354c17e82fb256e) (q (ReplayFast.packedGroup 6 0x5741f883ef0f6a0eec3e987490fb71c5c35947d38faa14ec2ab852f111a223c3e992cf0f5a4fc444847578eae1c7485447578eae1dda3e9c7d5111e1d944468405216e02c425c85211072198c866838d25891f2e37c86e5032e1fba3dac3830f0f4aa43a7877b8e2a1aca3b2c88f0eca22323bbc38325511be62ab815d07e20fbc299838f0e961d24384874f0f5a1c5c97b82490d8e040433186f9274604a4954888f1f36224237cd3a3029605241f383eb07da3d447a684351b5d132e0ae83f107de13e43a4877709951bce3ed93190fc114360ae83f107de143438f87130306037c0b7456387d60fc4334852f09322f32285c5630ef651d2265c3f107da04a426544a18a9a487224fc49f0a16128232dc0c7018a26c230bc17127d204822feca29109917862de80148bb307540c745a7a74219ec93c457584260d74162825110ea0104006456b864a0c9c11c456584260e64156824f00564b940af8cf725c23eac8b692c3035e51fc481819e8ac7142c34884c88ab30df408285098a1205a228ec53d25be1d6408087b51af646fa277c5fd0029124e29c86d0892313142608eae885b01ec58b43e5808a32421ecc21305290e9e1b28fd686d33abc75c84c11d610a6633090a70a2214842368f888513165c2f28014837307fc0dc40038006178213cc0030b4d070e00181c2810b000c042400f8006003a133c0030ab10996001851c84bf000c277425b8006196a100c0030921079e001842c83af000c30b41d580060f920dbc003053106c60018288835f000c13c41ad8006099a0d5c00304c90676001825e809b000c12d40238006080200fc0030f0d006e00181d6802b000c0db400d8046000e0ce81ab003e06b40ea800d002a02046ca86f90fee1b7c3fb86f3033a000c0d5801f035a07540068015010236541a6856b0ac6176488a857503621f4c0d7839b003605c4181804d0cfd06be2b5819d0de606ac00f81ad03aa003400a80811b2a44540d78003069a3e4c0f385648037003400a819d01021f4c1ec87f70ad61bcc0d5801f035a07546ca9115035e000c1a68f93091e1f2c00d8193092641841e183a706d11fde379819d0006007c0d681d5001a0054040834d091e1f2c0d7819f03420e6c77c47d38de6000c87e47cb8de6000c1a546f3801a00540ce81d501021bca2b2c00d003602cc0ce81d5106e1f4c152881c87b306740d681ab1b1e1f2a026c1ab03aa06bc7c9800d003641843fa80b6800706740ea856b009a0e4c1ec9449222a000a1ecc1d507b215923fad0cd0a4242da3e5c19d03aa06b40d594368bab17540fb81fd1c690f6e0a58ea487a7052c0a78d828783152480742fb87723e8a0cec2fb10420f4c0ce883310510bee0d581d5009a0e4c0d782510be20f4c1e0883105f6026c97581910f950f4e0ce88310fea0f4c41083ad0706007c34383d087a720c40ea81af0356013417d8393013609442f883d325d61f2a1e9c19710510bee0ea81af0356453402641d587a60754006801507b6207c040819d10660f1c17d82af052e06b40d781b10e6a0ebc3a787b924721b6c3458623105201ec14a81850fee0d041a241d587a6005400d80d105f60e0c14b83af07a21d3c3dc871507b6207c157800d002a42a436d87f50c460754040834b0fed0f4e1ed881f055e0ab441b882105f60a5c0d681af10a61f4c6de87090e2a1acc3fe83c700fe213c1e9485387b6207c1578893104206b400680150356006c0c980d10ffa0204062807f1ade35c40fa864d1af1213e05f88178c8a0a5217dc3db103e0abc0ce889d075e0ab4a04884f052e06b40d793750e9e0bec40b93a927160f0c441481f87d206743744805818a4a621edc3e9033a0f6c37447f9873e06821edc3db05622014429881f0ff2222a40fc2b1033a22743e98533061e1ef438587af25ee1d640808663103e3fcc4324805833a0a5c402886111de20cc1498816900b06741ed88a51066079c3fc880518fa2152452c3db056206841ed88bf0ff302c430688a48fef06b40d5864d28490f6e1f483db033a1fe441b87f7109d1fe61ed8297074f49f442987f9074e4a621edc3db07d220dc93e885287b706741ed88338326079a17dc2fb032623ba3fbc83318fa1fda45ad1a128e922960d781ab073e095a425c47f09fa13aa3ccc3c70ae11bce0d681ab10961bcc3cc48a398a2011425c48998a861b42440c1bd09b50cc6198832b06f121ee162926290f316848fa4875855a3f4a436c3a328a1050e005800702850c66192831901fd21ae1298cd108d5217e62a8a1a90b33a340a48dae908f0f0c1b682c700bd1bce14b86f28b0b15142c2416b8a6205aa049c02b012520fe0b093268b170d942c5483b805647ea411c039232d15e627e85788da715343694813877a2ffa406c53519011fb62a194768b1b1634a4742d18b22431a0ddc2d103750bb61b382ec8deb1bd44a5456f88ba15ba043c595010d13d61b184f48fcf06b46bb47cf8c023e9a3c2c02b19251b5e0158bd68d2f00ac65546818056325a175c2eb02e6047a30ec3c325e9185e2e393888bc70dcc88b432986fa3fe217fc02b197d0be61dc8fa085ef52748f642ed86ea0ca2130c2c70cc107a61d18fcb0c2a02c493d911d1a35033e24184b48107084c9ec401f8d2e06bc0d8829701060bb41c994490be2009c00f83dd0ae1) (ReplayFast.packedGroup 6 0x67a3f4c2a9240513261a184c88f97066c3e58bbb05621fa457a808317451fa662a89f88f972eec3e582af00f62ca45568a63054a01fc1f3921a8f9727e462a8af48efb1a4c4e44773a26212e23a5c1b70ae91b261a6833c8c6719640d7829089930e4415f8c0107dd07060e08f9d1145126e1c1925487eb14cc38487ad093632c21f8c17b03350fbe38b87bd182e4e8c345812511d90fb6204927e87d70fd41f5863311a10fae1fa83ed112a0fac0ad83f107de1b2447885330c4e21bc3a584c88d930fd446083ed112a0fac1d786c910de156404d88eb0c124b1c45646c987ea23049d0860911d50fb61fa83eb07da14cc3b988f087db0fbc1f883eb02b61d2c38483eb07ea0fb2319c3eb02b60fc41f7853100f621bc3e58fe28997121495744c987d60e3c29983f50e121d3c3d6944b079e0d3c364809b07560a5c11585f110b644d442443ed996a18ca1f5c3f507d623c41f684cb11be1324456819d0efa1bb2265c3f50fd2132c40743ed87ea1fcc1f647e987ea0fb43f487f389f623423f4c3f50fd20fac47883ed09f2237c0c8850d112a21bc1d793b70e9e1ee436c83f507da13cc345869327ee04e443e43eb87ea0fb436086eb115a13e446f84fb11a21fa41f583e907ce1fcc0b884c9080a37fc0758f268fe70fd423f83ed09e642dc46047ef98fe14aa18bc3ad062d1f962628f708fc315340d6818e8a2f3edc28b47db8b721f5e3e985d68a170e8c2858bf10fb602ea3eac0a7015a00323e9c5910b1e21b23b8d48708d1158e2a08137035a008c2b1474988421282394c54108fe1f4a285c0470e5248b443643ed8ee20fb41fa850b11bd143623f85410faa19ec9d0811720c244c425d450b87ea1434468850b021218ca286c7d707ea0404286880f07760fd485487190e0a1d223bec3f50ee71b84475450b87ea0fac3b9807b0a1621ba3b9c3f50ee61c1c3a4c15900fe20aa286c3f50e921f84080815f07ea0fac1d787e50a8e1434437877d093e23423bec6bb0a9a0fd423f852b0efa0ebca39874f0ea61ee43828155024a336c11c47e587920fd437547e187ea1f5c0c88895075e143443783f511a204241f5849e8fb742bc43647d78a820fd426492cf1159127e1be866d093e0f3a3eac54708fe19ec08b87d389fe12da3bec4ff11591dc61fa87e88e3f5034a0244c987ea230224cc6910d690fb61fa87e907ea0fc41f686910932132444a877d03221c7c0bf880e8aef0e8c2a385770176011c31a84190b3221b23a4c191112918ce437850d87ea01ea285c1090c650fd6285850d07ea221a286c6e50dc623dc0ca8197102a1fbc1dd8533071e143224fc771093d18ce336849e8c331ebc38592f70c321d62285c55707ea22c41fa83af0a1622a42a486df116e0e0ca0a83cf114e1d3c23f863318461d223e4c54910951ea633d8fca8ec7000429546338a6618ca3b0c5c506091d2640081930fad142e27c8498865304ac19445099bd63f121fac50b07ea14243b087490a160fd4284876103261b7c3f747619032064c3f9450987ea142c28488190a161d222b1c40d2515142628487630ac614e436f8761118a0e0427c8c2111c61d443858765880a4b3c9ab81010d961ea40b4476189f6235a2b1c5090ac60fd43b18761110a3084349943c8ec31d8c61086a709f61d3c47388db0f7204e466d93f689330ebc24c47498dbe2052284c763075e0fd424c850911ce1b7c47145098ec60ebc1fa85630e9214d41c08167079206643b088cb259e040428480e90ac11d860b0847f0a9214d435d86df0a5623141f583ed080a4d5c2288f6f083e006a3a4c7630e92236c36f88d68ac71d8c27985010a06158c1d78499119a1d261f583f10a62041c24a91748ac71d8c1d7850109e6142c24c880b03261f9224cc3f107da1a446ad922287eb0fd4279850309321d8c2b1850b0ec91266281850109e61d8c3a4849911991476202851d0cc64a8ca4385f10ec241aa3a4c533075e056c1f883ef0e921ef491143f587ea1d8c379c3af07062f3a1fac763075e142c379880b03261f94a0a808b0a660fd445e88cd0be2026c96346f38ec60ebc37987c90fa6056c1f883ef18421d2c3a747d38ec6142ca0a87648f93142c299852f0ecb1f840c988088de715243b183af07061bcc29983cf0e9e1d443dc87af21f248e434590e90f92064c3b247c988fe1d8c1c1850b0f92201c3fb90b68de71d8c1d783830a1618cc1e787510f5e1b1c3318f9b1fe61bcc3e481170ff51bce23f848d03261bca319c3af070618cc30c87248fa345d438987b717991d8e3b181950fa1126629983eb07e246d433484988fa3142c37288148f971d2c384476582721f423b1c7cb0a16227c3ff87630a660fc41f7815b0e961c241c78533179205b404d8101020e1d923e5c6e30dbe226a3b1c1930fa91be60b381988a17142c36f86e30776226c85487150e9e3704417450b8a161be426588e68df3142c37c889f0dca23da37cc5490a160eec2ab817b07921acc38a871d0e9e1f0ca39925f10ee188c62a88f710c630bc1a786f92552221414b87f306fe0f0c4288565042631e237cc3bb024630843e688da8a171f2c37c44cb87da13e428584ca8df31f4c3da86f90faa05741f883ef0fb61ebc3b1888f022e223443383890fee4cbc44847f7880a203433181710d8a17c486847d38df2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac99545d9878e1762259ccd1227212ca431d2970f9d103e207948290c307ec8dc485ba09a11aa42bc03901752156162833690a700642438f8a90a31bec6e0484f810607a2415c0a510552136305887490970b142b848499e1e21b2420c213055a093a41cc06f001909ae315826b061d20be173808b0dc21b8c5dd47f787d24e923f8c1af051d0bbe04582ef0dc20b9a3c5ce1f1c5205246b9477f8026001c09042ef85ce065c5dd42e781160b9c36f82ee8e4b07843f842ef96f60bbc4fd83ad0e4a1c543a7877f12f20e044fd83ad0f160f423bfc08b174a2dec17789fb075a1c9438a874f17ea07a455742ef96f62e94173808b075e0bbc3bf8aaf105e25e405193750e9e1d543dc86ff0db61fdc9c042ef82c21aec1d08fcb0326198c4bc8381107219ec59593b71fa21d44177873f078e084c1bc82bb020a4fb241ccbb10f1620de8d191749067101428184469063077c7ec4773a74219ec83081170aae1dca417c19305cf2de4376808b00f62ca45d182e713f220661d690a90e2a1d3c9db42e780f62ca44178af505ce2ab41d7881912ee028c2ac4819905e2bd41738aad054e182403d8b2906fa0d3c3a887551fa21cfc37f881910da198c04d80bb02024974531482f80f62ca41be8808893f13ec084849e85cf3f2c20083a10c1221d4020875f2271043608682e685270a84149482b81560032414c07f02ad17fe30885ff00292086336810927d9036606c8c36903b1a4c59a477f8efe2aba3fac69316a11e2e3c58b7a8f9729941528aae8f2f18a41f5c62507d51dfe1538b7a84bb31143df41cd839a0972343c75d2155189e204846a87d70fac89d42e19fb63252160c693150508d611d824306f1022e3e5808b058208d43bf8b7c8583022c31387f505822df45df82e113fa0ebc34383d126ea0e04558808312f50b860458b9701160b045be87cb0fea2efc1d7862705c20f447c78b53032625ec0918bb30e9e1ee436d87550dfe152c2818405103a033493f80792702026c051879708d5207620283c7031e04d493f914122964902170c38105c11fd63fa808b23fe2be23fac08b05822df23cbc60d15611dfe1548a668c4f022c5d342e1832625ea160c08b0f9608d63728bbe81170b8416083d50f96022c1d78627054e4dd43a787150d660e0c15393750ea21ebc8dd874f0e2a1c2c6de87970e6e27c47c789c9046a17c44ef92c70a0605c43fa4235870646ec4f8907d18c6198c4dd839b022e418415f809b046a0c0a313c81d0e9e1c5431346518a064a8a045c7cb05c214dc160808b07aa0e0c2a58651054e064c9bd874f0ea21d543a987b90e161ebc37f87051b7a0ebc36d91bb12e21dfc281895e8eff0e0c8dd89710efe03344af840524fe01e49c0809b258e11a42f894870cc641f23bfc3c7031e0494488807f12be4e040a88405013604048df465190820ebc0c9892118421d3c3a887b90f5e32c43ac85830db648e43128629227619441f542e185820f543e582e1103a1d3c38a877e903b1cd415382a9141d1dfe35989e88c4f1acc4ce42e1875e064c4b485330ca62a82160c7cb07aa022c170877f079220740cc82c10c46207a160c16107861dfc10983c910420b04156875f1d020a440df834d10520aa43138a2c90533cc42398f2885831e2c1d7853327aa0e0c1e88fbf0ea2198c38592f702022cac1cc8faf057e0b02410c911055201fc6e089790eaa0ab474087331fd617348e6481d903a188c1ea881f87063f4240ec3d50f96022c170877f0792066404582e1078e084c40e82ad1d023fac8138290903b21a41ea48158d7a414a3bfc193075e020c3bf4797a15223fa170c3d505c2022c3cb881505521ed44c74815855a0ebc109838307a21d3c4f4938b1ed20f0c5a2480f80fe082a3cbc3af0eff1dfc3c5c2a914c91dfe1c183d10e9e1c54392d0a913f50b8604583d50f962e940c982e105522952170c2ad12d214cc9ea83af07060f4458f92ed0ea1022e1ea87cb0116202c53a82e103261f1c498408b87aa1f2c045880b05c1022e11083830326202c42b8931075e3f44392808b0c4a18a433386650beb17d41f5c7970efd00161f580048eff0fac3bf43ab87d61e2a170c3ab070626b417090a88fef01fc53243ab875a0eac4d643d58f96203c40a86e50f9620740ca89fb0fee0e446178b5107aa0fba40ec7cb0dca25e240ac80f0f96254c5b4931116e220545af475f878e0584306839904260ab467b875f22da13d405781af25c2240a40ac5030a39203e3e58197101e1f2c5bd8b69102a2d7c4ea83bb21521c743e1871b0dfe1c5c3d7873f01062a341c6925f23762dc42818a41054a101403f9381013641ac9209061290e0404584866324b9205640789d518aa2b42407c1930f971f2c5de8b7900f62ca440788150c4e25da40acb79177a1bbc03d8b2907060c245d78815155a0a9c1a78ba30eaa1bfc1d78fd11726318c2f892c7013620669c0807f14c520560418ba2901f2ef43e58b7915ea202e1c1880987560a841e583570e9d201e30680b1258d020e156808290030b140ea42c180560c0a086c2ad04260e7c1e3816119ee45b497281af0522240c08692e10582148ca1347ff81624c223e5cbbd0f9606444bb807b26a22ca23fed21319691fee15294888fef4d4459547f3880a141ca2d43d592f20f545a847cb8f96) (ReplayFast.packedGroup 6 0x5843cc47658a7e1d9230bc617023d085e191821690a7058c429479186c61e42413c827282608ac99248279e06209c7a147ab836a0a9460f4385870a06d492545178a2e1eaa527cdc1149d307629e84b70972120c20885d8983341ac23586cb290d30562e2916e98230bb42f7425d84ba32922fac5290be9303e8a781ed0b7a1132141c06b050529260b28a488c87190c14a4c0985da4792603c3c303be21a2601c1e110d115768a793430b8e13b22a1c55b0aba150a600cf910c612ffe15f8a2d00560bf24bdcdbb12f51446288922a97f740349ca4a13854e284a5fbc03b285929ee53d937897e3086c14841e38c5e078a5f5c16120792f9e7b984c71d79044627f923517ae04425edc3e9262d0446088800c91c7238c2744bd788fe4e625eac6e101152f4e97b8a1497a341741984bcf811a00325e5c101216d2f0e120823f08d52efe2b38dc29777238477b9316914b17c445244bb88da148425d47f3823238fa25dc53d0fe612ea40ec691103917d62938fa88b07160c2fa4bb3a3b2044407d9162975f04bc8ec4ba7806e43225d1c66b0d6a1e743cf87750f5e4e125cbc73f249508ce1c48232972b17c48284b8986ba473a5bec073027d2de66db8e9302923ada572c99f15ca26f25b8ce9d1d592da67ae8e91029e36d21e9d40b07a639dc0a68d7c96a7001c08d4b3989f24dfa59ac6110cee21b2558c53f1561014e1dd869100a51bc600d8230849b0d741264223870a1cfc11186f0963f30f42354813945e0af451b434386860afca2085d7181a16e44094b1d8fa6421258bc3110db11d1e27c87468a0f11242834b098cf64d5a57cc21b1fd911be251846e95cb06d44c84add88d611b420884530019132e33984ca8a87183c2a14adb9f7229e22b7c56f1bed254e8a1834083930e8c2a3924703911d1e348917b269106a64a985da834f069c0d48746879b0aa41e641db871e076a2d7ce83230d109e2d7842695b3084c1cb884b126207840ef882b0bfe1f62568c2bf0605036634980d895630e8436893a10cf12abe95f8678955b0e8430885910da12a561a68a2d069516be2d78a949097084c1e1884a952b1704875828e951b113c2dd84469507306c0119227001929f609287c8938b04ac09489c4927b29f449e810912cd29f608281071639021e043825294f708640064a7986fa0f2a53ac20102f1299e33182d68aeb0ab41e2839f02c2084c2ba4a6383ce176252dc2a9143929561cc8ef894a30d0c71f45a7857e045c2d39060847708ec12c4a49843228b242ec3990426217441f45758aea205430381b7035e4d1a3a5c897024115d61568213078a0e7c0af887504a213d4052874b06f20a2c066857494830f9c75c4a3b861e2be2514c8831452115a516c3c32135078e0f1828e9453086c1464a2180561d2a50cc343022527f6447800c935b0ee49ef45ed8bda115a0f7c1ef09cd17b62f683788bab0dfc1c18aa68b4f0e742d342e587ce0b92289c5210a2516262ea858890cb26b498f42d7870e0b5a17ac2f510c90f5636083d4837316040dc49f986564fea456c37d115921361d0884c82270aac089479186d61e42172c3e905c9144e2898c7e8bc70dd42f149df89ea42824eac3a10c161b424e4c9d118aa2b3222ac107160d087622a821c8393072402280410175215e01b8856937751340b7474b84261d2a4d8c4ff21d126b6602917d064a13b24cec03d0831237646d88dd0101265685c84f0931f20ac0b89262930b084c0f088c9063d25ee72980e31b45039e6e280e71ae925c6204844892d343149454955836e13d210bc69b0d3a085a471c8e309d9254e47b85d6929738dc72a81f51c9124c61de88148e97077c3a58c6f06f1070e15583f703be070a472c1e111c924463bc8c791d062302448c2ab04260e4c4484903804e29f42f88d0c8e970b1c0f0874a91ff077c1fb431d8cda27da10bc31d042d23ee23f8ad891ef107c2dc84ec91eb143c87a48f19c9e037c6fb48ef889a111c2c9908491d70dd412748e9890a117a473c705261d239634e833c91c7121435048df8b8a45da46ec03d007212d246dc06500d2487246cc69b00290986242826083df07bc27448d7905623460b8887b826621ea130c69b04c1232e86d876b1195233e27684851fc122463ec889104a117f62fe8edb1e1a07d47a048cd8032002c9e587e084ab4b0412a465f86f2197c9ff84ea91974ee409e4497892e3d12464c6bd0c0213d2462c445089a00f4a2e48c18556084c1c992210fb122fe2ad8dcc917b149432f48bb830a066a44bc163204921ce03f8d95112e21cc6c448b7840a4502458c2550b36093a32fc5230cbe0de210bc217002922b61c4838712b10b5e15e810505ad22a606280c71349229e222803d089922961cc8fb4914714446f0489f827604cc430467d8b8a16e4226440f8cfa103a44ec47f09ce01cc874489b85420aa45104895854224d22a1c54304bd20969ab88252469224e20880af08d5125e74384971e6d1e66109879891230104855486b815e21aa447c16312a9218643080a90019223622684470b261062445c3ad28e5221e035901a910b0b2493148838bd24f3243ec13b0266003243bc0c5136521be8678b0f0cd22c1a165c2cb0ace07b2434c2bf06811806309860100292186430800c90cf1a7434d8c6688973244668844a90cb)) (q (ReplayFast.packedGroup 6 0x4fd46f24aa987d20f0c6508f4b051a0784606905b0b1e226436880b90a7e2ffc3f18a7f0f4a2aa2657c28719573fa419e4ca7855a40525a2d0df056527161878f8f158d23ce60688f285831a44160476f8ede27145a24af98abe527a3c2cbbf22a50b864c98a5f05c229b2340c28b15f20a3a19fc6bf067d07de3c2868103ee1b5a5ffc81b26390bf60ef82bf05fa33345ff4c9f94d64b7c48949538786254a637c575034131b68a09364989f380c6ec814d1ad5312e625814f0296359a625cdcb029a3592614c69312850f6e79583db1d09305e6fd8dcf0296375a22ac455185224e2600c80d008e3e6a5eecee71d3605346c64bad9c0211cc70440f989fa15e407c921c974b0ebc1dc8ad2859f0e7c1674b9785420df4a398ac7172e1d425d1c08f00192e863498b3e96db18846274b49957e0a845854b3196d60a84574460f820e2c92277c60f09dd2bae03d8b0a95a345a412b4aa58bae2a342ed46138c26101c8684a599ec607d478c4a53930e315450b49ed90d21b224f4c39915a125b618182bf0695249e78f8f23098e3a8a248c4911ead249626084c31d8d1fce78d81f51ec91f361ad93028f3714e45564781947a243441b8a5288833e241818599088106f61cc81bd0fe51dbe4e2812713d11586891807324fd124e2ce84928037006c00a449f85462db45d49009093e30bc5a4449f97520a8c5b6819513da15845d6849f09921dba2b0cba905461b8c5b6449f85462db428a8ba90dc62eb40cb935112d90a8e5d487b312da1e6c1518ba517ba1c5424f42a38f6625b45d4879b054611fc5d484fd0a92308c24fc74f1b822962151cba109f61f345a483af282a2eb403e82a30a2901f61d784fb02120df49db866d22ba127c2b087530d1e01fc03e86f719161ae2151c7b312da2ea40c989ed05262bac35d815f07923ebc52c82b9154a01fc151837f0aae1e045918da28f9b2ea43d9896d185e1e6a3d9cba90f9a15241d78c2102461d3c5d087b909fa1ecc4f6923917521a2c34987c902722d223e6c6a717491ece3538c210f9a2e923b7c19712d912768dd86690f661dbc24e49238d2251ea490d1750e161d44610491f88fe121c090491b83ce4ec4006491983261f8a473c10511ce4bda47cc69109f22e8a3f1cb3111f2248c600891b075e2494493942b0aae126c48c83cf282a1d3c48f87b9247648e4490868b0fc5249649186df1249304e3458c0389fa1f8a600cb3111f206544914b31924a05ec0cc86e512452cb6489819113212cae9a8807b157d126627c8498964f1afc2954a779b0a3ac40a78e78939b408c600451f948e289451f8fe51211012e1df837307d205940b18c6d001a01b4146806f00d6057c0b0819b1826012a1b0c12902562732025c6e30a3e14942ab86e509d2022c7f48a76804f012c637837306c2009c2f88cee94ef340468284c11a2d287e50f8a770ff62afa591c85723392c360638a1e94fb19ac3a341838e2a060a518c129132111060238418882f110401e8416937f0f0c34e8c028a2b2cb428a89bf14fa25065968515137e064c4a0838114622cc41d78c210d4e048c3a88b2b164e1c2c5918765163129f60ca8b0c94631b0428a89bf165a065437445159462305c4a0851514fa1b8c5964515965613e4625438b8716145260bcb2d032e28c253ecb31165a06049888b2683030eec30c87bd0e2e305c0c0868b14f928c65868c9f055228c264fc8051619326e4a486df0de9326664c8c9b193e07d475984c31ea5329628184b8994743cc2108444993f3c4c2618ea099373d640fa8f1499333b9c7228ee4992f13dc0f24c938dd2065c3734263875e098a647c5f10c0e009c62e4c8d8a6a4bba644c1af05db0bb414846bf8d7a1afc00a4c57921a028c50549c181aa35ca4dcc2a9053e0a945598b7f0ef22bea40dc297103608a41158de4863b0c744dc866913810c76335831c8f074bf4331878318ae3d9a0d8c86d08ba06c2641c4a3012202da640cd9f01d237da63fc0e31c9d31f65478f9f161531ee53782b31e65298607280ed1ae928ce5198a610cd628aa519c6690cda28ca170c2e1182d095631e8254839b43dc5698b37039a290a63acf2d0d623caa28bc37d0a2d1b7634883bb24a11b1e36e86c698d3151c4ea85750e5e1e62633c62b15a9318e24c879d0f3e1ee439f92450db12206109839910ba220412748ff87f223fa00dc01b1c39318635d8615033623fe0b083c304260e4c3ec8379015e02a416281d511fe0032400c3c703ce07847ec88010681158e2a6856313611bc61d186f098bf48d49eb9356916306d46c6484f8162213c30a87d8803b30c45108c7903be078400488411162007262ec213078620540d78a21855a084c1e188151862078451081b704a117d615d85f498b30b145314c5398d6465a488c21305562442627c3e71d2521de0638876989704a4518817f247e20a2623c04d08d93116051857298874f843804c418d6627924a3c691128d30fe8698f7f02f1239e473870c9877031c4d54c39825238a261bc065027d30d640a81aa98630ab47f54883910614aa616c35d28c5115622a8c29820a04244a84c278d7217c4a0346998c162ac212ec69904b92b7629e8adc983f0f0c90c434387220d0a56cc15f15b12abe1b68aae8f230ab43c8449d8a62127211ac02b0469212e0b1884a8f33) (q (ReplayFast.packedGroup 6 0xc443358058865301ec49f838900b10be61c88a5085b30d649ac423d80de47a2111c913053e24ca0e6cb6b06fa2c82086c6931695036e5b09255167d01f64cf829b135d01663fd872d0446068c02c810d047a151c03e89d50cc6067c0e6834f0eaa1d4c37f86f708f2036c08080bb013603bc03f814f257a28da107ce4f030a3a920e6c54713aa182c1d181cd055a084c03d8678839b2cdc34981cc80fb01f457582cd0392275c54783a30a8e0d1c1078ad318fa290c71c807f019a4dac6c6420f966e1a4c10782f880fb11e40cf807b27ce068c1d78a790ea21cfc1a3807d057a0b641948821173e0af45c3854702be1aec2a6847f09fe14ac1ab809b0176040456d866310da005c2fb93cd1c9d0d5e53c87550dfe03bc1ab8adb0cc621b400b856e86af01e4080814f029202ec72f91b114ed0b661d78a790eaa1bfc3a78743074608c43318517020202ec04d80ef02921a4c3c4407d80f64f9c0d186fd169e2cfc5a3807d033a2d2a11ec72d034104363fd872d03460684142854713aa067c11e82d90802043442642d980f62d2211ec2cd0a8e275411e82cf05b244e420042d9847a49ec598423d8a8e2754331860b052e04046348171174a094c0d98b97166e2b4c15e82d906ae1cf202cc7fb0e5a088c0d180bf00b2182c0d0886d047a01ec289819f052e182c43680bf09562e944dc947305421d3c56387b90d2648e2289c297169226f4255c40104260f1c3cc859f0c6508f611e847980f62c2c7c78b00847b06840cf823d020249ec7ba847886530b9c0ba832888f302ec0528547059e067c05f8b3728fa0b9c4dc83c70fc108f616683470c1621b433180db13720ab46348e8481b70ebc53c837d0e9e2b6c3dc82bb0f32271202cc7fb0e5a0684488819f0346191403d81c90c9a0d1c06d81750d463bc47b3858101c636e442b919d1e3a07d402c8f6a81b7068c00b807b068e198c14b80bf01b611e4279823d16c22e84233423d8176153403d80170c9a0e8c2a3815f047a010c255423d80f613fc26984f301760e8c2a3815f0d76144c0048857015a112422b823c8a27057c14b8513014e1f841e38b448a2701ec9c383470cc602dca2a808f23fa0de41e38b470d26119c35a8d15151e2c2c56989ad0f3d11e605d854d0346005c32683a30a8e057c23c875d095649dc285c44f19464502255c6bb0956517463b8485225d12ae35d819d190511e61d1815f0d7611e42858513094511e647d938727222e847b040db80f60d1c00b864d0746151c35d8f8d0e5e036c2798479272219c42558fe122ee171406f8bac88f31cbc2a683a30a8e1aec23c8857123e214c93b9177095642e42754853923e12c402890b909d111e69bb844f22ee12c4369904c81b7005c397807b1f1a15341a3864d0746151c05f86bb08f21a2c25584d301b612f44ca8853008e27fc8f884d9089127fe1e382b290a71aec48f90b9024213c442984310c1211aa4cac8570872247c4ca40db81b61b4c42b8120895715340af847f0956227429584eb0046061c04bc09706f111e64ff867109563d847f091770b8a3d7423c8f5093ff4e1c06f8e0c9373031c569497d89f23d82488c19f1222039403d81750d460d1c79a4911817e06842a383a312220f1c8f8813720524dac106807b03920a1403d834519b23b546cf8c7d00fe0ebc9f383cb1026420a488c1a100f607241a280c7143d1fee3968b57170201ec597837d24aa2e02396c22303461b845008b57032225fc34983b500f62cbc1c382bd28fa2ef436c87bd06221cfc5d58b2f176e317c5cd4707933e06443f14397937a064449f422382f6067c0d186e1266d068e0d18b55044630bc4ff42238e0e068c5aa83b50dda06444be8387020a088c34586d90f7a1c2c39f91df02d20b5c5e0849f0146198c1cb90051131088e376870703462d541f483b5032225f41c3810502b60af434986e70db20f9c3de83111e6a088c3318ab31f96127a383c07b0a29068e45d819f0dce22ec4ff807b0a2a1cb435d932f105e1c1c29f81a307d2315457d8a6900fe2444345920b017e070c55981c90ff524461f483970d76244419e88e515b22c8c3eb81c905c924460af8125027609a49b586231b3e307c5e889b88e0f2ed43838a689177068c42ac1910dd9068e0d18a688f4f0384710468383ce215400641a392fa01ec28a810500fe066c396807b0a2a25f49148b7f07d20f840d180070f4e452c8a08ecf1d0a311414f86828f4f367c6bf829f054a011401f868395f6410c55941a3878a058439687a70d06046c00c8013058a1e8448d83371b3e068c7128333054a084c55947a7878a1cb46bf8e85233a1e3c8cb829f067a1a0457d472d87ce1bb2383c07b0a2a042403d85150cda1bb427d930f0e061c1c38587a71fc64af44be8b5503220ef44ff807b0a2a1acc0628c550e2e481c57d873f0c4649744888ab286b30e5c370804b07d20f0c45d83e7165a20541ac8c61112217fc47281e1195e0a321acc3c30d760e5c02588bb07ce2cb41bc82bb145a1b8455486e111760f9c1cb804b0d762cb4516835907d21cb41438bbb14d12cb61b693128e5b0e5c35d83e9078628b440a8379051a0aec0f0872c86b30e5c1ac92488e5b1b841f38ab3033605ec1cb83e919661cb4277801517fe1fb48c482e50f4b2cb451787a514b932ce05c8ab32616) (ReplayFast.packedGroup 6 0x314905868b0af208e444e887d205e30045eb8bbe861703245b08b630dbe2d9497187ad0e2a064c151c0c90d66273a149cfaf1605045e0648b5b032e2e1a06dc3ef02d9036652490748193036414980c91f7651ea06cc0db054604b418583cd07a216bc4ed898900fe2624064899901b20f243488117136a0d3492788b087a30f2406c8989011201fc6ba834d0d22045a1e6c3af01b60c2c064899917ea1d3c3dc936c86170c5c06486b30e2a1d3c6e08a088547036c06c80c9075e14cc32987b51331036e06c829301923eec1d780db05461ad40968a09079a1d440918a970c3215ba151c0db01b20ebc5fa87510e1636f430740d9852603247dd83af01b60f2454e82a707a21d3c3a887150f721c2c91182e725f63e3c91c89e502da1a2c09c87c903262e445f6812c81930c2c14982a3163611c44f284f7025a3eb40648ae301b217d227bc2a3052611c44f2830b163600040af84f715c63ebc33c44f785260a8c2388c5513c911c614982a317160c2c14982a316362e7406d81930ebe3eb44048ae2854711c406d82a3025a13dc0c9838306162c644da808301922aea27bc30b162211c606d82a3025a064c379811685470a8c24d816c85470ebc06d83c909ee0e6415f8c210e9e1d443dc870b0f5e488c5e492f719621d64173809b020217c4331861906060a8c238846a89ef0e0c18583af144e0aa41e883af01b60f243a787510f721ebc911875905ce1864908430b86160a4c1d794730e9e1c54620830b103213dc40589a689ef0c2c27b812d1032278c04189da89ef0f2437c830b81b617cc30783af28e61d3c1498b9d01b60df41e4816706161564091852d09ee026c5c8947b0c1a1a2c8c6889312460b9c0d687c88be7036c1d781930be604b21bfc92305cd0a4e39a8381025a036c149872f0326278a149c735070204b406d815f06fa0dfc35d8c2f052605b436f8a9b12823ebc57047358e6a1cbc4f192fb0e2a1d3c527473581b6064c39a80db025a1b7c3d94735825a0ebc06d87350dbe1cf40918b8e8e7b036c1e486df0f522c64457925528f60b9c609816c8e6b036c39a86df0e791d0e35382e68e7b0ebc06d83c915363f3c7c78bf502da1d3c3dc92230db2304c1734735825a0ebc3978a9b106a2e3a397c6df01b51cb62a58161208a11fc27e87c908a6404c20881ac8d6b064c06dc3af079210b41be94730e9e1ee49f588af0d6a2e4c2a680db061e04e49ac8adf0db22394182868b25191ad61e4807b0699045e166842d075e0e0c1e7874f282a14ec1cd815f00020f2417385490ef6277408b84fd08fe1fba33ccc2f02d918ce1dd87150f724e8c36c9475024a1a2c3e482e68c1f064c09645f582da00047d7815f025a084c52a916085472e1c1518c210ea21bec3e28b8b0bea2ff45c245f597162e1c1d783c90c3217a691182e689ef2e1c3dc812d079214c45c292390d161a4434982e702da152423f84fd0f92308c09c89da85471b7c151415389ee041c0a982488adf0f2417383af244621443e2451792ce028c54f45139896374a25dcdc71b7e130c6e4435592e6183c49f412d92c6258409686df12c904b64b18961025a1b944a6412d825a1b047d6947a825b04b4349816c825b1b047d6890b1b8251ec3a8868b0f5e25841aa88fd025a04e43e48bcd12b90d561aa82a912150d5639a874f0e2a4bea096c6c11f5a257c1d7835512c612ec47e80c9025a24b40b683c304260ab47b487e9121512ee4ad896306aa257c405892d0ebe22bc49d435592be1f8c153869124d105b60b68b33167e0d543718b4286ab05b45998b3f06aa065c4a243558976270c299816d16662f648548c550e2e2b0c385835524e22a0225dc16d1666065459f416d875e144c5a1816d0eae270a0b6c51316860e0c25d894502da4c441e784f916761d4428b8b3c82db144c5a1838307920f3c3a987050ea21c2c59f853302da040451a8089069620a42ab88588a2f144c5a18b3f0c32064c4a24513967e1b7c5a044bb83262cfa255cb33185e273a12ec32500e209740f6431388ae17a45f8425d89560974886832500e2072c9bb85c90b8e0c4c2a684e708fe0f9c25d81930a262d744a68b630dbe4c445b245138a2625144b186df1f5a4952289c3af0702048c92a8b3a89772d845c6842d06120162189c125027a03ec273854913c22cfc83487190e8a2e8418944ab81123ffc8868e3a88f300fc0be425da25a443419281cb024a11e422684ab1726097459f44ab864a52d48bc4479864a1caa200c081267a02221acc53d0d7e005402684a31f210ca623c83590652100223cc389165624cc1948ad3174a22bca0a8af515de153492a947b158e1a2c09c89b115bd0ca60c889af185e2b1c36086e7018a0ca2200c9af10322b4a194c9af00f62afc1dd939d0e2e1c5439f87af0e9e51cc56983bd0dc20ca457e8395265e0e243358c9515ea1b1457785f115d22b7c62f88070bea43321acd35112650d5e155839326460f7c2c788f286532afc49986e126a22bf2188c311129201ec1948b0086230c441ab83588723153427f89b126ae237c250435980f601649888b2506b22c84412842c86b301ec9888b25071e14cc1da8b29244604ac27c86c70f7a1d9c331870b0f5e04045e48cb11642026c2f8853d09750d5e1888329a6a20162188c07b127e4e0c1da83290db2)))) (q (q (ReplayFast.packedGroup 6 0x23e1d186c100b20f140b08185011e0a040f08c348123068405d807b03920e8c360805902c21aec048935902720334065808f0046234c5ff828527de4d945084091834201ec0e482ef012229fc4578a8e811f006c06580cd0d8201641e2816100f61aec2a3801f039202ec514818b004614ac07b800d10ae023c32b92810d0a06ac3e98873142202461a68bfe811f21b431f82d70519006e3608059078a01ec0c791f10342143c1d1801b12a60a3c3ee90e710d9006e0ef936b050a0d3405e4017803e1b0402c857701fa05fc0488017014a2a0a00bc01f01fa05fc04880430aee1b0402c83c50746151c0b0807b0d7642cc05b9455031e47c404781710a320bbc1bc801b10da005c25b86032196211c21f82370f160d346368b0c80370e8c3608059102a15dc2ce84a703ae0cc414981e1035e06ac10e801a83af1b0402c83a30d76454c86181d7046e13e45fc89b91cbd0cc636086c900b10a4e11b84f90d222fe44dc8e72831313e43884091808615dc3608059078a0e8c0b0807b0d7604bc09c81e71056024404781c906f20cc465482930312128a149c86d002e191c4708a5682ff03f400f85770d8201641e280bb004612c408784a5008e005c0bf81391ab2465c0be417f8a8e01ec35d817f046305842958095031d05fe2a68c6481fb007c2bb854702c201ec35d801101fa02ec25884a50952212443680170bee191c31f84570a56062c0be8067051e43dc1a68c7518f503f63608059026a001c2bb93a70aea212459a84a7082a1d244248663174a05b4177401f8d8201641e283a30a8e058403d823102fe4a0426980fd0efe04d405d927b05260d6463b801f0cb2205419d834124b203021acc60928690a4e09a80070026134c1e283a302c2146c22d85d9031e42fc0378063102a1a143e9819d8892030a07ec07b074608c40bf92810d8201641e286bb01fa148428d845306b2454c14980bb033a225c07982c5031e0d0414080d2852702b43ea81e705250d660bf80fd08a61b0402c83c500f64d6409c80d306b223443ea435987461b0402c86bb0176067444b82d7869a2cb20cec0bb0c12216a07ec609074608c42a3816100f61aec07e854d111e195c3ea8f250d0903f603d83a30462134c94086c100b2454c1d18231078a151c0b086bb17d606740c7852b0cae122c07b80fd017649ec1bc8341050203020cec519033a1f54149c17123890676304922e82ff182436080590a8e18e40bf8135025e079c3ea918c82ff05fc31c83a3046219c430486c100b2067434f91c70b8a0b5c1ac8063052605fc30483e102e20fbe96380c287c314842a380bb08b6141c25a435983160a4c290809501a6008c0068c5901fd0b5e30486c100b20f1416b419d8c121b0402c83c500f6067416bc18f0a360a4a0edc34d1b5d06761d182310cee18e433886090a8e058435d819d0316076c16b8095011a11ba16bc0d3035e2002149d0cd0185076e33b8671003611441ac419d80da1b220bfc3a304621b0402c81610d764d6409c854d08fe41140ce83cd08a212f437880bb10f61a7493587d482df025441c416d8d2213e4928412d873629d208bc3dd07c20de206dc1b514d5032629e8533071e1c2c3d781db02de32c42908b948187036c0648b630192036c5ad83ef0192036c5b08001022e1b7c5b2817f0526198c29a80c3025a05b404d8bc90e121ee43ba8633139e05842a582d7208a14ac9ad84af16be11ec34884f9244613343ca812518390b5e22d948682db032406d82d7160605fc1498663022e1d6c5d983ef16c2030c09686df16ca14cc29a922f231a14440ed87bd21f20664187816d14c62b2a1f7c0db01922d8436f8b65018604b42f88c33150e18345ad42d781b6032416b866b05250f461da8b16879b04e49ac84a10ec24fda185c4f90d22318a149c0db01920a4c16bc2d716c90a4e1e6830b0192036c5b081170a6a030c09680010eb21eb41498b5f0a9211fc96992df0c662a1c08089cf0e5a3e6c25a81610822128c4318453010a06b490e4293818604b406d87590f5a1ee40008533071e032436388b5269205b44e78acb02c24b4c9a88293150d0f3608b80db01922d84061812d09e613f49298b5e8617032406d8b5a822f045c06d80c905af2d8436f8b6282ff032406d855716c1045e06d80c916ca036c0648b5d01864c4409640db822e065408b86e301b6030c096817f23be0c2c08b417f82fe045c3728b1882ff05fc16b80c3025a132408b86e306171b945ce42d78cf205fe0bf811681b7045c371811706160f341e880db02ff1b944f140db85ae1c2438a870b022e030c096817f0302036c58a43d186160b5c38580c3025a0f3498889dd01b62c4a1e6c30b05ae1c2c58d80db13c90c2e0ca811685af0b5c38987b7022e030c09686e31f8a2e7216bc6e5022d0a8e33582d6822f2e64061812d0dc22e6c9a8842c81b730bc06d40c38546065c0d182a3022e01ec21683950a8a293406182af01062a6461f81b5054a02247f840c386160a8c5268adf053e06444f080c3011201fc1f189c086172934044807f054606444f08adf018603546ba42a381922d840c980c905461c743e189cf07760c2c91182ee861703245b0811706162a1c0c989cf16c6020c62a8aca861703245b08549022e057c5b186df00020c2c5ae819309fa41144e784530956) (ReplayFast.packedGroup 6 0x8bc6fe44f79bf6375c2618df889a72f9c7b744d187e22912252cacf053e28fa250c4a509410bd60af82f4856340b415844cd878a1a0a264c3c512350ece1568c8e85770aec1d940f98a9203e21aec35d155d0fb629f83ec897b1dcc03d425f8576097a20bc593082d12de15d9458896b0254514425b8d7e096a258c01316a512be02285eb096512ae72993931c51104e047819d0a0213f420944a984422c7c5ff44a5924a3b0c2638f8289433b047bb84c51ef9058e0b185370a56152c82b4493912a255a240c5ed0a5511c609991d888df098434d86570472114c43e4465803e0662230c511245e11b4275845111b10bd61cd82f502f10f062e48075078111765308c7f1b3d11362268c80889f5014226c0ed287508de11b8f871b890fc615483f08893112450582a71479112615282a915111046710814b1c550fe652c8eec87e30a7c56a43ef94ee21640a5814d1afd0fb63388480876b2a9419443918b9216f40ce4329889e030a029c98700a628fa160d0cb0926105215dc53900f50ac6896916f05150abe52b818b070e04140b3936302d21c4c3db870d0e8249747e286e1156909be15d818a842b0a9455a402182ce0854010819a847b0ca457e421582ce066c370818b020a01ec0b38215023e2edc5b64215847a062c30682b1077a0e1c082807b02ce030c20292c710d6228c47a809b015205a40f3870d042a063c3828159279613cc08d9012842b062c082807f0dc2059c15d8c9e804305841c9818b020a0e44a38870d0e0a09bc3058021042a24c40db80c3055e4c3c52b42af89e613e4045841f27f10086137860b031604141c894710e1a1c140928139011613e4010421585820854137860b031604141c894710e1a1c1411e815909e613e427d83b5011509be0c58105072251c43868705047a05841588393077a0b041378125055e08540ac84f309f213ec5ea83b58a9a4d64069806f243a2e7a1c8c533072109be0c5826f07231b845d542c180fe295a15dc66b0dc229aa157c4f5278e094211ec16105620e4c1de818b020a01ec0b382130dc224c41a4805f07f2094411e8379036601fc15d8b730a6629aa02fc2130c0e323c065805e847b084c1c987d907f2094444880f12776010430e811b1afd062e03d9019031608f415781a305822afc1dd89bd061a0d2630688fe861b01ec59042c18772062a157c18b00f60ed4580423d80f628bc80c807b07d229fc0518167054a1fdc1f3910918d9062e03d901903162cbc107c6e10345062e0d1807b041e29fc0c581671642183411e87bd0e162f2497b809b07de0d5211ec30f157d083e03d820e8317068c11e901900f6062c4de821307260fa40b0816719ce1ef436d862322b2032c5108310847b01ec53f820f9b7a1c3c37f87090f72028c51782a50619062e0b383f082871f8c5088a7f11ce2ad2098c72b0f1e063a01ac62106ee28cc749401f8316007c2a58292803f00d400f84630c1a030c1e3813105ae064c884814324fe2e9c0c741318316007c30490fc806b062c00f846308ba119430480c302c2153401a92770a021baa01ac6050822013200fc0c3003e00d4896820f03220abc098806f07ee4422107c01f006a44b406183c70526152c10782c1031e033411e8c312192155c5d383ec85830f1c0a180730e4e47a4653420f83260a4a01ac0c3003e10848a08035041e0b0416bc0fd05250b0620f854d02c214dc28086d30eba113c2ec840708b6137c593420f806a030c00f914f0a9a10dc21988a309d61934393817e806b030c00f84212282453c20f854d078e05ec0b0935509ba07642729177225e47c41c8844f0c9a083c0ca81930dbe0d2c3208feb051a00d48f99421058228cc43782a910210b0679980ed1b6d083e02c807b0d822edc95c86eb0c6e204c3d24131a3d24aac807401f841e0abc09884490582064c00f42c18d460d2c17383c72312050c0d0854b031e00d413f82c105ae36b475781491d150b5e26384731d690b067ab84731ed5083e0988449078e0d242a5819503260d2c8c48143031e02fc01a820f0d460b5c40e82a70581083e10793c51d090d26098844900f60d2402c86c10d461bac0ba81911e6a462416b444981060c441568213085a030c1e3854b031e033480682ad0aae023c60786411fd510b61e38727205104c622480c3085a04c420480ad007e111c91a850100b201ec36083490c422edc1aa8e928263030c2e883c7089a1c9c09b8131035a07b453d82190c851136061842d0a9a176424384e90a0213fc02c807b0d820d248ee8621176e2de2224c0c3085a15340b0808f033a25c428084ff08b6118402c86c100f60d243108bb71a26134444785d8885b15341e38037232e40340c744118d7e4f8a0a1d105028602ca1f0c8c307c2379c1148e1087c3089c1158efa86b323a4026434180f60d1a198c0eb1c190b5e0768db88527016436086ea80930124129423781c6037c6b541d78326064400fc01f0dd5072631f8290835703940758dc48317065407e417f8c820a3a07ec19106210246323846a811f1134061401b80e647a200bc1a10d8201640b0807b0d76151c1d1801f002e02ec00d886d012219341a68c6526b204e406680cb04ee4dac011833d033a134c22b84e08037192c30183a30d8201641e281610d76023c00d884706f208640be885703cd)) (q (ReplayFast.packedGroup 6 0x394018c031019e13142638e68819f29c4716406382c6018c01280cf05cd00960b180c30a0215241a58025230a06ac1499140804b07e42a480c30a02058c14b81e30102452c01e8c8d0049078e031806503c601a447141f98a92030c2808163052e16cc268821303f20a4c04091411d9e229c127804f19420d6c146429391b600920fcc213229e108420f91411d9e093c129835b20463faa0b1c34b0005033e351869101ca399a019c34b05ce1a8c3488330804b0d2c0128002806339b473984c31c65000e14986030066023401880c30a06000c067816300de03440c282f082c7140c0468447081a42ac0c990a500d60bc2067c503080a111c037808d0c6a034a001c603018600c428185350066023414b85b303f210140578447151a0ca403788c9001a033c24180032906058c93f9149047107e606180310a06180c0fc803285e344a41f741b982e20fba018c03100670a5c2264031806206e41788032880720fc0cc403381da00c40618daf087a00cc6d58329151a100c3018637083a416ca46443d89f61292019c45b018603b40198daf17c6180c0468403001a058c24480fb090e361417384c51b7219f4354440381da36bc30180c300d601bc6c2808f1b5a130c173854911ee238a178c0310aae06e686f8284806702bc0568a6f08ca16ca012c0eb01860a5c0dc8443087e10e40198e051bfe38040d585ab08e61e3c0318ecf1c1200946f29185050e20b464541b981ca0bc480681b91cbd0bc607581b91c0500c614b803109e606e4301844d03f3438c32141b981ca03ac0dc81ab0f1e00e46e8814b1bb2061499441b9a01a45040328491082100c607280eb018600c40dc8e5f201a380a0dcc0eb088610fc21c8033035637fc7008e050f1e018c767857f004a00e46f28dd105e21e4c8008723080604240dc4033887210fc22180e5201a00dc8a08e5b1cba39848ce84910b5615fc7258e2103f200cc8cc403181da030c14b8603089a36bc8718d7f0a9e10f42188f89215e36c46d68d8d1b6600c40ff82f1208222822a7c0ed0c060a5c22690e31afe36ac019854f1b6206748a78d97262e16b4645454f81da0a5c22686031206030c813854f21ee0a1403d819f03420f1c10992b902ee3fac128863d1751153e21b8dad011a14042a7855305ce1c9c6c284c71b7216e489086a508ae096a321c72707dd18ee05881988c73113444083448c6f023431ac01f01a1189e51f8669148d18762ab808e8c1f0f1c2a592d68c070a5c301460b852e0f1c216818f268a152c03d834508b9077605c821303b9180e1a5845c853701ec360823d05361f8c53f8a850cd61b522fbc7e3054a244a2fac909053e24aa2f9c6df0839175610c8213016516d632e869e894b12941508a5a82df14d423f921d02de14aa268c89b09a108f611e8abe8b6716cc15482a5152116ce5098a4489372c1c1548a2a883b2dd41548a5e87ff05346eb402f805e362c24d8edb029e39ec76a83ff1dc61ab48b98ee087ff126c76d802f1b16053474c90ff1da900be061802f086a3b6401e84750f1e38da030c19300f500be24d8edb018600bc21d8edd0d623b843578ee31daa40dc74c814b22e639ea017ced9005e16cc2da8ee31d961d3476a402f89363b6476b8edb0be6378c01780611d320ffc72340619dae378c017849b1db601841ffc769200213ec1ff40618baa107423a847300c238dc76f8ecb050e40e22f9c0370be6465c74c45f389363b6c0a58e7b02e2450431d900d0962016c03d854911b517b603491408bd7152482245d5893613e476d4509832a035224dc55700f645c476a449182e208b2190c32105bd0c36248830d09362d1a186c49102460e0c186880915d10c361e486c10dde295c154830d0aea20144f5430d92d614241864491824621c403d8b2100b20ebc248896b28e61d3c38a87b90d660c3c4f5857515d112460b392288247048c248849e82472a7c1d78aa302461f8c2ea874f0e2a064c854899a8bab3704505449195461b7c2ea8aa715460ebc1e48923079e2a843a787510c66186448c899a86d30da42488f51098e3d82248c4c3092117367e49344808f0ca402383ee8803100419445af87de18d4194456fa6221f8a2a3c4f9105108c611880d28a7f0414383441783160e5a181c9e713ea263429f89d3055215bc6e0874f0f720c0c04484170c9619147c7830f138e48e44d5868b0a8e02b431345478102465c3c78830882f27cc4fa853f13a615bc4c682a917f227c42ab83030112105c6e087510f5e1d3c3dc83af0a8e27dc2d785f120fa0c7496d92390db611dc3c786ab1ca916be4f989f50a7e274c4c682a917f227c42ab83030112105c2a389f70706193c3118fd0882f15243238417087643444519320860727d44f9853f13a615bc4c682a917f227c42a4807f0aae37043aa873302be14dc2a380c30b5e367c1a5834d07364b6c15f846f0bd6173432385d30ba2082c33f80150366114469883028bd7368c1948da5080e1ac433f8da88b5f263429f89d3055227d44f9856f17f227c42ab80c30a9237043a787b902be14dc32586450c9a0ca49499377080e3e3c18789c7135611bc60480148adf14fc0cc454793ea1b7c4f9453f93e61b944fa452d84c213ba253c08f094e067228dc38f071a1f8a28cc3a10bfe346a287cddd1c1e130c70945079e92) (q (ReplayFast.packedGroup 6 0x160a10ac21307863ebc3a541fb8d96228a0fcc35b227d079623984751cc5078e29e8770837b0a6c02c41ab861a2daa0c0c05912fe29ac010821482c7058c188818102a5058e0b18311030300844b54169a23e03541f38e4e82c701ec05c9363033605ec52b841700fe35a43d08e411dee373c2b9853e82a7295c1528aa2803b0f0c1cf8213003905463458562826730bc4de411993220a9438340f9945e0a9453f40c989465072046c0fb09c5021e1e18213040900ce02f8033004a50442d98297010e0a940468a8b0a5e13ec33480c50d66481c38b87190c461ebc37b8c270d8502360129411050a021c22483bb0d661c743e185e9018a0eec03f84fd08fe482c34587c9024a4b545e580c2810f0094a08805f00660a140018a07071a4cbc1738549010e28fc319818109fa1eb44848449018a482c34587c9113a04cc3ea906115ba28942f893da810f0094a08805f00660eec503838d23764c043d6405f80660094a088285054e0aa41d68777282a1d3c3198a0c806716cc1428033054e0aa40fd40338b660a1404685b3050a0a940a84025804a00cc02f82a9054a021c2d98151032615ba043c05f00fe0aa40198025091a018c00183c502c20a5c0c9808712ae1b7c06489591f5e047c49c84550cde03e4306894e81f31b7c2468621042636041028081007622dc129408780be01fc1548033004a018c0b08003052e021c07c84f51f5e04645c185390f320e840b141198dbe2c3c1c3815281f3021c019805f0552046436f80f88233021c02f82a91706185424f4087a622009202fc033004a12340318003052e017c0438193121204645238bfd0e261edc0b481ab0732147a0d5c213078a05841bc921f09e905a615f8fe51449058e1ae86d08233084c0b086bb1f5e4f0c51e408780be00cc2d98087011b1b7c5234087804a017c04393111211021e0c9803280bf00cc01282a700be248448c405f8066018c0b08003052e064c02f82bf1f5e21743cc80c9013629b4131891480bf00cc0c98025091a0ddc02f88431229017e0c986df1242245c184890680670a1403181ab00050096031800303c600cc15480630006058414b808d02c6064c012841d12a203242998faf0ffa126a012c0c3006601fc29a8063032602343608003052e140c012935902721f2408c80cd03ca0d348a584af03f22f7440681ff05a236c2012c2970006018c04681630a0600cc10982a9078a0ac402f80250a3a127a02fc5030326084c1e2805f02d206f4118840d1126229c22380f1010d08c69fe8833089a42ac22e41bd8c8e18fc04788a7233a30c2064c3c506c61af4064416982c22ebc7d781bd0f21017e10983c502c20d344ef839922da017a0b1c08d00660a941548a8b03261f8c06185030a3a1122046c033054a0aa404685b302a31b7c549408d80660aa40318003078a058414b8213011a2ddc5c1816300fe064c4ac8b0f115a041407c815102d22dbc04d81d5809211aa0a8c19312b22c3c07c81050a960f14386870502b205442798125031e03340658b6f11260d3426484cd018639fc95182d11d0103e63068b6e811b018c1098003078a058414b86bb0be61b7c3cc83a115623ebc1638a950c2217fc42381e1205a06147f580f9195500ce04681d50066291c36f8a4483f71b7c50a4033811a07540c981fb0dbe245c1c0803306fd07ee0ea808d00c60a5c2d9841d14da084c0c98ab1122a18543d941d5811a018c0018297050a297453582130d3222ea046c6c100c6000c04682e703aa078c019c2a700c6000c9ac80cd0272153414b819300660d34472803509fa48743e483050d3607948a581f9101a21fc19441f9881a1014855844c83cb14d44b48f9a806b047c01a403380c6000c9ac80cb02c2046420e80331419046609c89bf26b2032c066854d0a6a13f490e847102320c120ead3590196033409c854d148628fc0c9853509fa48743e489090d3a4d441828a2508e2046613381d502324a2a046c6f3148a290c04681931211023614b800300c6079450386910d8213e40518c330a6626ec1fa85f10e1a1ee437b808d20c9079652183c502c2084c0c9890926a2058c51241e3850a06ae63788ba82c73ebc1cc916d0193017c27a4063a1ee064c03182a1055224141c0837f00c60aa487b8a6f09a21b7c1508a230006064c482829702c61f442524063a1ee000c53781930bea134436f8063148e0a5c06482e702c64c4451f416382724d642a583c50a6a13f490e87c908fe01bc2e2869b036e13d411840c980c628f487b81930bea134436f8063148e0e3c50b8557093a12949a480c90f79018e14f80631599023697486b680c743dc00181930bea134436f829f15ae0e3c03f806305ce0234252815389f60792046c4fd0a3a0f32031ca6f09a2183487b81930bea1b7c14f8ad700fe0234252889300c502361c78c9680c743dc2a58003078a29bc0c985f500fe134436f829f15ae0e3c031818f0f1e0a5c30684f5279613e44738ab914aa07ec03788330185018e53784d10c1a000c0928135025e054c252889315ba079c046886080670e6467b8c5c804b064c4ab4003804a43dc14282130006182c0cf4003804a0d04019900d000500ce012828521ee0a5c019878f06821132019c2130012001c74186391d9e1fe4127402582c6009403191410065018e1a58062819f) (ReplayFast.packedGroup 6 0x112c12b88bf056a023a099c01d01f20e7c0a98d1b19a24fcc0994153803a3e148cf8599026720348494119986206bc303887481fb030c00e90b901e6208c07c8193226e0f0c1098503021a356407e8294821b00741cf853b02be152448f84b315a103f600e819316fa23ba07cc197003902f6366881080fb0ca46288d9480f733441f2832880b311cc23a8f311cfe393a010d0d7201643c4047401d855e007403d819f07d20464062807d055e067c05e80590042007403d83e90d66482c38b871b240e1a2c347868d0f5e1ccc31180f914fe2114508866b20e60fac2c3857b07ce081c0e58c1e81f30314157807d03364cbc04586b30e2e1ebc39f83bb033e057405e807b071a03f407c81cd044a08bc06186c50466198c5db9357164103e600e807b01f208a49ee40fd80fa0e3403d819b003a043407c82a502a619ac0c182db020203f2086c2af00f6066c00e819f07d2087203ec19b003a01ec0cf83e9156a2cbc53582a5036a2eac927802e80b301f4168831100b2067c1e4807d02ea0f5403d8133077642a438b87af018a00741f4866b0536482c5428b4720e632542f8810d07ce12a40b880fda46a030a03ec0fd033d008600e807b033e0fa40d1807d037a05a40108191044614cc0c58105196a1c343a081c307ce075a0e1c2a3150905a603e819f07d205a20dec059060e066c142407d834600740cf807d0042064416a81bc834701ec0cd8c550479066e107819e803b0a4c01081a3033e0fa448e819b05b2007488f820f00f608f405e82d7053e35cc0e1808924f6201c9f742d798aa26420e1c1a3033e0a4c010819b041e0fa448e82d9003a0f9c16b8a56803b0ef41c9801d0426070c317881512a90b660cf82930042066c1de891d072601ec0d183e901aa3a0c00e8213118218bc40a878f214a06dc0d7806f264609442d0819c85af01ec0cf83e9047a03541db42bda01a093a0bac19f097e4ac40a081750d462902149c29305790b4e6c380e501d638cc8888dde8527068c02c807b05ae04cc0cd86c1010608f41498c5513950af65a3807b05ae0a6c0994285850a2802157c19b00420c42142c02116ad03f601080fc8307297464a8a6a817b065c05e807b00fe083c0458191146228bc47c8a6a817b060c0cb820f00f602f45db862107d203b40718e58830702f40cb8191041e02fc03d807f132228bc5358a5d1fde32541a981830f5902f605e80e189fe030a05ec19700fe01ec06180bd00f20e540c88e8320ae295c2a28285024203848d88178850b11fc202836f088e039e037903081c301e41f383ee81bb03a407683ff1bf502f61f4807907ce02f406e81710e3d02f61f383e9017a05c414240bd80f202f407080e6850b01e40a787a7280909bea2a813c843b0e5401783e7187e49942a08bb68233083c0c88167072e280457281190cd60bc2107c6e3041d07be2cc899c839b1ce49ce41c188fe01340db929b285e1afc2f284e08343174c3238641043a096a0c0ce13079a3e020b1c82702450526877852c810b11b4288846b0472114404288c6828705246ed40db819648c2010c1a3039a06440b1802100f6050c0e683e90322058c0bd841705aa0e1c37080db005e06048ef870d0e8219ac16d4143839a0fa40c881630342434c7bf81c1272e1b8427982af26c6050c16a87eb04dd036e20b935101b62ad20ebc0a3044248120d0c1d703421bb20ebc19102c605ec03d8417070e0d540f781d7061620ba0ebc1a10322047c1aa81d7050907be0d0807b176e064408f835503ae2ce428283e71d19075e0c882d92766035c1f38e908343068400b822300f60d543608bb725bd06860cf86e1033e0fa403d8191023e0d543108bb703023a220cfc1a1002e067a0e6c017034106ae3f98eee82a330140f74097812e120200bc1930346075c00b412b884a2f7a030c34d0899005e030819314ae01fc0d58191039a2dac590812b26b202fc01283af0796068c3a787550f721bfc077809b0186005c1878ae8802f06445b59359019615d400b8bab061251ec0a88b9e83570af40c881ab05dd0af60c9819116d506ae0128bf88257064c52b819303220d14012807f02562d1c06182bd05a6367c159822115d206ac98f915685a7461487892ff15d10af60c8819316d600940958b4716420d3c3a8873f057a073402c83f5154606d41c282d30cc619bc0808729173d0fd61e3812b0a9a01fc1fa8191068a00940af8221073e0ab410981ab19ba367c21687a10cbd04ae0c982ef032200945b5834f0ea61c145a3812b0a8d0fd60c9885485ab0b5411141ab8a0206aa1e8c53723190f361178122875b0d6c8e9412382462a221c4c34d069611c4006821d002a1a6c33a435d86520d74235437f92da0d321aed0030bca01721a4c55706510d061c18568866310bc8968338812f025c295430d8d221fd2182c6fd14750b56082818a84470684188819b02c7083c1f482d5044617dc0d1834902c50b564bf86e712d6244c1f4807b127e19ac16a897726b20c141a4918507ce4d92182c7e3036a0bc61f3926485ab01ec49f866b0712244c53e849902da24cc3cf835306921cdc39f87af05aa1f8c3d5822f0d8904ce0998b0085a3272c03d89bd05370164149c6930cd60e241e8428587ce18841aa811f176e3a4a0fbc1f7140a123a131c45100b908c63ac8cb11b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x1dac9ac93788623083c0cc430b832a063a127c47d020e05ac2988494824f0d845a8812713f5044e0628c3a809703541278393077e012c155821318f2044c1ef93228227084c15583bf02260f7c4ef424f8726035415582131d06093c64883930556084c127802b0fb217c41df8fb302250c2664e8ffd0b190c1e08f868906ee28cc71142f185720f6415b42e394aa0662170ca0f0d4e281a16dc40708d50b661e1868085af0d34434834a85ab11fca29429d94ca2dec14e8af685a31d840e642cf91663342165c4d3059613042618ebe85971f9475d42c19c061abc70642af802a06bc608416384a6058a152ca910146255a0c0c1811e010a8e01d876d187a08f20b2c0fd02ca3f3214dc597200d0a4e537807c850b23dc9bb42578b8a506c3c1401d98060072042c08500390956328801c84a30f4400e424b8f36007211ec35d003908ce307801c845f521400e4225918e00720b7c16f0039088e284801c843b0f0400e42158c660072103d1db003907b6309801c83c3329400e41d78c3200720e6c7c90039072e171801c838f51fc00e41c3a00600720dec549003906e6281801c8347140400e419f8a6a00720cbc6df003906562a5801c83271b9400e4169832a00720a9c5550039053e2a8801c825314ec00e41218a72007207ec537003903d68b7912d051d03ce00e85370b6e2732038ca4b003901160798321007e2e8a007c01d0a764daa005c01d0a76057c0c98213073e03e4007800b008a4dac038947f24f60b3c41580f507860b141bc8523063200746398be3029e155c68340f5803a07b41a281410ab606e41c884150a061062038c01d0016003c07c8193069a0464038914f014901c600e839f042601c4022815f001e0ccc08c80f9069a064c00590bd05ce44b41b44071803a03e40c9839f02be0dc41b5913701e9011600e80450efe03e400781df068a01d4005819302520292022c01d001e019c03880f903be0d141cf819328fe155c035400b803a003c07c839f032614ec005947f24f60b3c8ce804503be01c41a2806b0a02030a022c01d008a235c0f6855b0b7a104a022d14f00ea235a005c01d001e002c003807500e21dfc48f84fd118d002e00e800b001e03e41cf819302be20ac0a982ad04ea007407e80f505960b1c4fc81e10f92048402285190dd1054e1cf821302a6045430b40f5842615c407a837881fb084c2e381ed07860ccc196857101eb00ac0b4400b801e03e41cf815f0016004c24380f5021e03cc07e81ed042a212c015898f02d3210437440fd803a15242e385c909e101ee00e8549203605a2035d13707dd003e00e800f01f20d1c08c80fd073e084c0c9806b055a01ec86d8153032e000ca024197803a064c007814121b60ab404180fd110e406c079920f123e1e440cb407b873e0fbc03d9137259901ae07c806b0dd1066e00e85490a76057c46380e70a55065e00e81930a76057c03b828f028239d42a4852a82d3247c27540fd8232007407c80fd001e0e7c0c9853b068a4dac03480a481fb007400780fd073e14ec2a481690072247c274819180d24daa0c5d031051d05a600e8549001e03f403580f9073e084c0c9947f222205a41568245228201a446d88c709da22f413e933909da1a2c1a2851505c250040bac47707f105a600e839f28fe064c29d911124f6152400780fd0426057c147828b1cea0d941b5898f0a5601a446740fd803a064c99440a585ce0504351836880d7007442786df093d00a61a4801c801f0074007884b0786057c1098571109e1b7c1cf853b005203f4a3f82cf1056465c039806b0b160a541258b1d10da129c05240fd803a0f0c0af8213001e15c4014832f1096213c36f853b104603f43eb8aad163a16ec14a8d590aae15e42bb83b481fb00740148823001e213c07c884b02be084c1e1839f102a064c0528c1b166a071c00e88230dbe44dc28c80fd0253140c06140fd803a0ca404782c126ee2df2052c01d0aee0d22014c01d01f20d3400786df067a1f6c01488570aae011a014c01d001e1b7c07c834d067a1f6c1cf86bb02be084c1e18815060e064c11080a5042a2cd40e380fd0a3216942df88e5052a0b9c3c79425132604a47508eb31b0a3a6c2c0802881fb007407e80a5803a003c36f80f9069a0cf43ed884f1096057c10983c3073e2054a3f882b014a02243c7808700d20a54125886d0aa2155c84988db1189029600e839f28fe155c0dc400f803a0f0c1cf82130326003ca3f80a5192630c415683b304aa0a2c128900d01a23344037819c8233155c00e40fd81f2064c89b40ab8dae1f7c5f9400f82be084c1e1839f102a03e400780ab02321ba2007c0f9069a0f0c1cf815f001e085485c8371066d003e00e80f9069a03f40af839f010602c4007815304fe05a40c9810f02ea0cf44118b7d0266176c0c1c61d003905d60af821307860e7c40a909282d30074041853b02be152448f9297113e23943184153842648847e9400f803a0d341e18213052a1e3c0a980f32172003c6ac84530bd641ac0004153803a0f0c19e833706e20b1410a810d182a04cc2ed861c826720cc00e410d803a152427e816e81fb007407c834d02be084c1e1839f102a064c89b811901fa0cf419b8371042a04cc14a815309fa04320a9c78f226e0d341098c1502a600742ab8c4f01d236ba0a9c4f30186) (ReplayFast.packedGroup 6 0x7ce19483e708d61ba436786cb22960dfa06fc0c3008a070c235802901ee00ac27786010512037c8f78c8511c1037e896914f0386068c2b5832908a61ba40b48f991c16037c73240f78b7610cc15a4029808a030c0148433012100a602280c30052101c07d841f0b9203da07dc0fd002a114462340f78186064c0148051005650941a6834b18e210142038045032e19fc20480fd01ee48bc8c682d50b8a108c1328199078a079c16b40f78186064c0148051005650941a5834d057e00b46388405080e01140cb867f0812116402685c5084603dc00c848b08be06545be82d70e4a0d9c06a809881ef50941a6802d18e2003413280ab06ee117a055c34b01f603dc5c4837e8053030c0c98045005611ac3028279009a510c0148423083e171423586090c1a070c22980fd0872192c470834b069a0afc096914b080206648e083c528360b5c5fb905903f229bc4a5847701be37f2022c5ed01860aec10381f3015600ac14982b302320ca4202840708b6118c0d7836f18b617142e48423032e5094016867f06960d341e182d7008a0dfca10839b260e0a52149c1190576081c0f980ab01860ca420384630c9e06bc60282928577030c01580ab03e6081c15d82b905ba068c896887285bb030c0f9802b0156081c15d832908b6101c3ae82b9036a03f4162821d225a01d42e48c050fce12b407f888f0bb242949b08198858b0ae40198d94857710d421c9340840f17b4103425587c621ca103c1f300560b920f9c0c3206616ec21981f30406163c103816907ce0fa4073845c840703f410141f3818610cc2dd80ab005603f40f98203802a3e442fc85d683e710dc21990330b22163c2e98255040e07cc15c80bd040649fc120d10902e205dc1bf4203886e16442c785d304aa10cc10381f320660ae405e84530842080c1a5800d10f61ba40b88543023d080e01f80ad0b660ae405e83d3033204e41a541f388a640cc8968075229e15ac0f9803f0b660ae418341f3801a21ec16286e902e20aec08f40ab8056030c07e8203015616ec30082071f2214a429380150ba6092c0f98075180a44cc1ab86e883e740cc0f9823f87ce0fa405e41f38496174c37440ab8bda080c014402d815600b434b81f31995080e07e80c3015e02a40288431080e10cc22d80ff005644b4a1184f9105d03fe0de937708421afc4fe402b818603f401583d10812314407f845b0152080c0de842113f9080e1e88c5101fe08fc06183ab0406334417488790812101c02a802b05ba07348b782e324f60902171c19307ee035a16ec0a924f6108c04f84d707ae0906171834a81ff0f4462880c3080e08d420f842301fd08d607e80150c02524a07fc3d101860eac101840908620144807809f10f2314493d8cd105ba102407e82410a22463400683e701fe06640c38185046a05f2120cc5110f2334416e8409080a00ac5e2845905fe090430683d50032122c1ecc14f02c90f5693d800d07aa0ef417143d581fa0f5407d8141032a14aa1ead27b07ae066441f83f107a50f4606183ab07a2108c08c8ecf06510f4606183ab04d200542cd846b0232142a134c0fd04d10eae07e85bb0866165400a826988a23e4462481c284073f7c08c82030056030c07e832900aa101c2048cd118a2321c98b8e2f20c614448c6922f10c60054211812d09b609a420182b684d30ab40698236848f1a446dc42038232080a10ac247048a11aa101cfdf065201545ed41cd802a1f3c0e240018d7e101c00041b5836a363401782031dd106d60da8db103fe367a0dac1fd2075042610a8017075e51cc3a987050eaa1ccc3a787b90326065c166877b13de04241e882ef24721a2c0e68125101626a400581232822262c0da882900fe1abc1054215802e064c0cb82cd11122dbc4e8866b02120f4410a82ef0e021cc43ce87ad20e609a462a80c5159a482c00586af024628f401981b5101d09a61dd92510d721a2c34685a90af60734092882904d2177c1d5909e87a313e44578b6f13a219ac36e41098212064c5b3801706fa1e1c1814109832e0b3424681090cda13ec31081191d2a005c0b890750efe385c06880df1ce10f2e26c81408783111c061435d818a0d721dbc3d301d6050a183c3d304ba501216ac0fd0d7e403c00a801308a24d32111c48b02c904f62af938c822f13447d785b2811b3d442398f5c804f06f40d180270876139c27681690119009e0d181bd004e139c276848702d20ec422e40278446068c0de802709d603e41f7847905a9009e0b484210866009c0cf901b2515009e0b48421004e064c80585bb0866083c1db80f92036436c09e901d00320ad405988c9022e2f0c12c80bd24c20c1a15ac2b508d50ede0b480f9119605f21d9caa7014625ba1cbc485055d0e56653829125120d7c05b81c68727094c5ff8122872311dc72e438d82261a2427d85fc870f068c8964385926e24a4495857d125d0b7e16f811e86d7037c735836b1c610de628781f51bea37cc2618dd481cb05f41bc843501d6039425d437982fa10d427b80df09550dde0ca819886df013415741439896050a1b5c4c303190d867ac814b1d65050e28981431ad90d7606389a886ab0ebca0a4353837a117422690a52362108447143498d7e05921a3c59d032e401a197d3cd0cad0c8635185bf0d3e197419b4319878e084c156913525a2)) (q (ReplayFast.packedGroup 6 0x3ac1e08593228e01141f380c8808b0f042c98c0d02820d0c225823e804f03cc018811900520f0420480eb0b2601140b483e707d2451c4778c0d017a31440258779113e009a079c0eb0326176a075c0310052060a04fc04f06960d3465682b70572084c1e182bf0ae21ba2046c00b033101760ce82f70369013e0188029009e0464477404f806200a4027807f1b59013e018807f08e636d2018c119009e00c48c2819500ba063c1e290f106b60d940b487a10112005c014808d032e037c1a58445080a425c9658cd111c250043228174811b00c40ca8089009e461402e818f078a0d6c3d08169002e00a415b83f1011a1114202909706960f6a046c08d0b22163c44c86e8811b01148a3809e80bb0224018804f230a465c20491ab08d6208c0328ecf030e05a40148119088a02ac0c483f10dd2449c367837f11e100c608c805d011a03cc3d08c37009e461401480eb212600c2079cbd505cd00c601884750d2213e47bd40eb811a01740c98029009e461417384f90319037e30f80aa81af0e3c5c1408d80ba1e8461b804f0cb6023404480290232229c8ce9185088a10141fd80df01ae0adc1f1820f011600c464c82cf0d45037e1f8829f15ee2bc407584f901f2093c49a40d79ca638a4728894b024e130c66888b305cd0236044804f00ba02342218c53228e00a406b83e7013f0adc04f882e81af0174046844318a6451c01480c986d220ba046c443009e01742ad858f0b2a0b6ca40900d2282016c032882f0d3e00a427c892706d207c41f380f70e210176014805d0c3e023404480ab0192163c16d88a323560892064c045228e46ac8a281c2815717442e98202811b435402ec05d0346022202ec04f0052022422288a700ba10141f3819301f2035c3d89185232e023432d841080bb013c01488a70156017415b82b3232e1834288822480bb02ac01488a70332465c112851100ba18340f486e880bb00a4453919d009e4614222840518a20172055c029088a1014453804f201a44dc0cc919d24f63144159805d94de0e344a5404f805203f40278089015601740de81a307d2037c0cc815f1f9200dc8ce8081232e236c27682250a42148c0798445035211b4a48913701620ae40cb80c903560c0418e80c5280106a65e2864b0fba444c15c82f128ae002a079c61f01ee070a01bc039081200dc453858510ae49ec131846a81bf02241f481a3037a037c3c7818517f6229c325858f0089037e1e38233031e465c2048189114d017602780890052037c0ca83c701e605a4119818f232e102402e818988d602441ef878d05e103ce0278089201a1e3c2048bfb01e6024413240f381121e3c204802900b9037e08c804f01be187c07980f70122081c23540f78c9a18ec15c40f387d2013a06fc04f0f4230dc055808900521114453919d01be0aac6288c99105d037e014804f01561e8461b8089088a229c8ce80df080e03f417382b91932084c6688e2f03320bd413e84f90119037e15683e918a2326417340ab809e1e84044802902320f8c05582b90c9a065c3228445114e0d2c1a68405080e31448ce878f0102465c1e18fd90cfe0a5410d942110ce4084173805b002e44dc01480cf86f20dac0fa84f910063c7a055c04f02320f8c0448029055a02ac0ca83c701be03cc0c78233232e097406740f381121e3c8068185114e07b40d440df878e0ab41f187a10112037c3c7900d1ab209dc45381ed228e0b5a06fc3c7032a0ab41f18089031e08cc3959197064a033e0f688a7081203dc17840ab809e0f8c7e480ab01120664005927b0162208c0f68235137e0d2a055c04f0f4230dc08c83e3005202ac13e91bd21260b5a055c3e305ce0ab411087cf0156187c10a834b069a016c1e182cd06120bc43a682ca81570f8c0448445114e101c8ce801505e2172c1e186a2809f013c055803d005202248ce80810f1e10fc203828f00ca06bc07982e7019e037c0c440f3851e101c0d7802909da1a041e18fe0819f0a3c17380cf01bf0b64986404f815600f4014804f077e037c044919d01021e3c21f840703260fdc03281c50d0213b402d81ff09421f2a06fc3bf015600f40148089233a02043c7843f0326019434084ed031220ba055c0890052013c02ec1190889013e30f80ab01e603dc02e828f009e16f41e182ec80bb403423581c30a42114400a85b90112110c2e8807100ba20bc82c820f01bd03ce2c7846b201a4504033828f0112174c07940df8b660622055c0ab0426037c2c78d3910d60eb49fe40df815603dc3e785e101bd03de0d780f281bf084c7f5828f06b60af2055c03b0b2a09a400a85b70b7a1e3c147409f87e20622022d14709d900ae14783c3051a0db410c8fc70e4900a606180df080e011401480f7005603f404f8015046a114423685e700a2101421882e5057206d407e846d0be2186c20386bf0156453c18f84ad05d60eda055c0510589027e06180df00a2011401480f700561724a1282550186037c022802901ee014401585c9284a00b42118409013e107c2e285c103e609e40a7840508be1b2c055848a84f303f48c68279001a0b14a12802d04a61f3415b819910024b841a24279858a0e7c68d41f380521ba206fc0c3008a00a407b802b08d6037c2e48423023207cc470826587d2081e8f786150dd1052e1b0814b07f23a8474d8b711bb1) (q (ReplayFast.packedGroup 6 0x18e00b81291f92192c08c864d011e039c03790a508d900ae7738e03079a3d6a010cda108e6369a00ec34b078a0b5a002c02b02d2030c0028021005604640cb8063003a285c5118837143a147450d401d861e031c31587bd0f8a0bec38586fb06a209246108a47147e147451e4005818601fc010802b00c6025441b8dc10ea21d5438587af0e6603dc27c82e7003a4d445e492f71b7a1d640eb809d0142040408186630d62082410581a5036606ec390800503a6073c5628a7313d22af200ec0f709f20b9c04a80211b821d3c3dc802b00c620dc08c819724721a4c1878af3003a2b2207bc095004237043a987050e9e1ee41c0802b00c620dc0cb930f020203dc182830f15e648d457640f7804202546e087510e161ebc3a7838102b636f43ac8cb101a7199c33287b9075e1b6c0d38796812b008404a84fb01ed025603f8021005604640cb806301a61ef43e086ff0e76025406380ef0136028c135826d034a0744108811316ee04345b741138f5e1c2c3ac86650461043628e92c70c1a2a4a069c0210232065c187809595ae2b3c28e8acc803b00ac0ca819f078a058423f80d502724d6400e82250d3a0b4403788cd1d1e034c0b780950d7e06842058328804300ac01083c5021a018c1a7874f0f7204645fc82e7027248e434584ed0226301416b4113867a30142764021821a00ac031834f0e9e1ee400b819700420c3c1c240218056005c08c810d0696044c0108063032a035408a814700fe4d940618daf0c9a19f46d891770d6236da0a3c02b00c6005c0cb89170682241208ac02b032a035400b93f70da622740c280c308ba08dc159864d048a1d7443094251219044e17386a3128e25f2086c02b0232005c0ca8909125601fc0898951021a0d2c0108c291286455c57380d50d450436015801702262544484810d09f20b9c00e869b004e253a086c02b002e044c4a8890900fe046408687a1175e076a086c02b002e044c4a8892b0772242403f8119021a0b9c0b692230cc61efc0618705261e04040f08405129d0436015819502c2035409c935917de3a3c08641138056005c49583b9121201fc08c819712b2018c24684fb0cd21d1c1738113078a04e408a834d10ca21a43459250822b005c7958d071b5e3d7c15987a12042188411d8a54822700ac00b892b12120d2c0108d09128503de0839311261e1c043dc8197061e2b5a06ac19f08fe2372058c641224601f2015c1130326066407b8197018632b482a80d50056294c01384d5016226949978c2f05ce2b040de81a3090a05442378409015a4b6c2358091069a183415194008163009c35e8c550c5649f414f82fb1cc6395c4cb820d06960d34325839f016249ec96690c3058e0bcc14c846a80570ebc015811506a2051c31582a105f5051e51189b305524a6208acfd1079e18ac3a7877b136500ae1d7838310160f3c3a7877b282e260c1aa8f8f17f2009c18189a305ce046401541138326065c23b8877103e22a2015d235022a00aa07bc0f710be262a088c98b062e048a07bc19306ba27246e082a90e9e4a643dc830f135103ce5fc898680c3418403040eb838e072c1a6824c81af010c5e740c9817244240d181bd007e3e3423f81330222103c20f8348817b03f48c6846d10fa118434e823881670f0c807901105620db439240a59dfe31441e0409f86c623aa046d12d043a13aa03ec1e507223d52036c38101ad017617087e2807f00fca3380b280b3138480840558b7a1afc1e1829125124d64644836d090a1a6c19d887d05220dcc1af836d0c8e064c0a9809708d602b40cc404f836a19040278ee51b5a07f4794404f817a01642398eed03fa36d2022c027009e046404792930089013e6ca803103321ffc019404581fa0874896914f185611ba018c027027a157c018804f008a01f402a840918a23344075802705860e642b3808d17c20174036845c811b0d2c267917f130a1494330407d833a0e1c1da4045809e00c4013813d036a0d341a58327008a01f437481df0cea1af42b685670ce6097c0a4839d277e44b45248971001901f60228027027a06d435e856d0ace07ac00886e9043e097c1ce842b063d01160228026809f00c4013813d056e0ae413a8271009e02341cc916d0c3622940a3864903be0d2a027c55f01fa08547178bc504863344236852922d900c6013813d0d7a15b42b38031056e0ae40278215178a334412f86e8809f084c638942503320e7c54a40318232009c09e93170696157c04783b5009e01f462880311b321a6c19184f9182a1a0414e404f804e04f498b834d008b15b42b386e90c2a097a018c0270abe0ed4204813d011e4c5c1a5856700fa31446cc8d2509f200ac8b7900f053a01cc4a9402b81fa00a60de846e804f00a40188119004e011406481330782023c2c9840911de175c606804f013e19f405281f7069603cc628946901ee00ac06a858909f6044a07bc34b032a0f1416b81e7025e04e411140f3869603f49e080eb078a29542f182d681d7035431d817c819300c408c8029011e01142ed40a5869a324405e4045818600c408c8029011e17441e0859301f6116c1b784090266009c0cb86410c9a50740e68045069a02f482f845c80970d2c0524045802a013407e8641029e17bc0e687a3284205c4a29402782d2064c01380f30062046401483c10812) (ReplayFast.packedGroup 6 0xcfc2ce8782808b000c002815f0252005c00c8013003606f4210864509be13948d4804304ee19340d1817316d211dc824404387860ce414a8371008340c4295401b800a0f0c8968041296e006c1d38330808344b400283c313da43042e285b48033004c00380170032068c0ec83cb05ce1a443b78eb88033004c8a780050006001c00b815f0082010c00c8e8320ae09cc03790a507620fbc62780450096107c028864d22da16bc350878280a306f432f935500f5012e17386a301d2091a022c17307dd010e00b8129000a3f24034936b06be205a020c003002604a4002835b04f6064400cc0170032050403582368033004c0028003055a001c00b8421046e09bc03540038026005c09480190082010c00181a3083e01141ad804a808b04a402180030026107c0d1914f0082006400b804500974dac1a94045802e00141af81f902e617343214043800a04a400980410032001c00b815f0786010c0de805109be01141b181770a56039c1898009010205f2022c04500a20cac00280130032010402184df009604a420f81a3037a0f0c0cb800702be4dac04b86bd0d7e174c194840b283a1e0a028c04b000a004c00c80410086068c0948017185a4dac035844c80970114009800500320104021841f0252068c0de83c3000e057c21784dd065a012c028809700b205cc18983ef00124672028c01702520d8c9b5806b02f9012e0d181bd002e04a40af80051d060344818819b050e068435f864f0b321002022c00500260064020804303460f0c00b8045085e1374860836d06e2066c1454045800a004c00c8041008606f41e180070252057c19c89ed183e0dc426f88830b15010e896901123d2307a020c01900260014039842300ea108407a800307860c844f640198026001c0af800506960d341e1839b057e3e9400c8011802201cc2118421180e115c029401986960d341cd8005078604a49b58019025a15945248033025500660028017000e004c1a5834d073600640d183c3214a010410c8a490516148c19283270119010600b90a500260014003834b069a0e6c00c841f02520f0c0af82bf1f4a080422b8119029e235c05b80410eba010c1bf40198786006405940438ba6195c6444019825252dc635813f217a0c94145801902f2084c05b4023a17a4d72001c2e706961a8c00186911e69004e02282e7000e005c00280130232012c1e0808f0786193432080550086223401181df00ee4f049f2806080873a0c02180e48047001400b8007008a046402583c30026023c326864100aa0f044468023072a0fbc82b80d700a1008e0028023021e086418a806080ab52dc6358283217a0e52009c119002e3f240228129000a012c1e180130c9a19041488be906be4daa009c017008a012c3d08c371f92001c00288a7088a46740408011002618b4317864508ae254c029c14f0252057c57c825a8027005c3d08c371f92001c0028be900263f641d382ad07862be419b8145133a0146830834c808b068c028808f008a1112028c1a3037a005c094815f000a19342e885d30c8e190435f807d0a5613a40388283066a062a022c017034606f4003815f000a01e47e48c4d01aa00f44ce8f8903de467404091970ab6089427688e30a461a2c1e180450c9e0e9c14b901f01d604040288805069e0c0c96c875280a34ccc4e84045800a005c7e480070c8a021c0198053006f044451e4007802e0014003804500aa02247e4805b0346037c0268037088a467420387f0809b02240288069083e4504026846a80ab00140038045037a005c094815f0186068c02a9377011e0ca4000840706b201f4295912f01ce05f202ac045002e030c0d181bd000a001c094815f0ba2174c32386410d7e01f4295805507821024031407d8a420e5a031c045037a005c0af8165225e13a47e380bd002501560d181bd000a039c219828f229e15ac02a405b808a001c00b8129000a1e847e4805b00a201a43ea936b08d60d6c1af81c880b702240d186bd037a12140b2801709d200dc43e9328808b00140418007002e0b9c03180270ace011432080f500b61e8430f8be90faa024202dc063006601fc0104045800a020c00b800705ce018c013855f00fa016c0228119084e023a03ed24f25b60712031c033265e03ca02dc2e7000a020c00380170f423f2461b805b006603cc0628c3880b700140418007004e157c2b38ec90066005c7e48089023243cc92d8435233a014e017894b08ea3c2c0fa8f3c800f053c08c800680270d2c03e4007800a018c9b081290c961914009846b000e04b41a6807d00a208da003c64b002611ac0038053080a030a029c64b08d6193402982e70842030a029c00500ea01440418c51052e065c0028083002e014c27c9422800f0014041864b002611ac62885110c8a1934031808f00ca13a4173805b00c60014003808f233a11ac044840500ca0a5c0cb8083002e033c029c053100a268437e40138c8a19340948063032e0014041815f015a1004628845b012a004c0478089080a4dc4120807c8027030c04a864d015a1004009845b000a020c628812902be10142108407084600041b7912f0cae495c1208782812b005c32680ad0802116c002808318a204a40bb913700c64d840cb800d2282023c04a8405080e03fc807901128360dfc3c140958252057c3b184870851)))) (q (q (ReplayFast.packedGroup 6 0x5405c801b06960044098803b24b620f427c802a8037005400082e702a6046400283c7018600640928185026a04bc00e841b085e44b48f4900f01b6006c2b3880108f6122c2068a8d00f213e46218156803300141e38020802b000408c8005078e065c00a801900430c2c066801d225a40444f640198232001c0618005030a04d400e912d0031007600380c32336023a00cc135078e10bc8f4900f051e036c400864b0eba4e549494015800a0d2c00f8015030a1cac11b4015800a030c00f86a306960b9c1e3800706160da48b785a50ace009c3488f671c1a38f47a7840504ad000608c8005078e06540cb80070186000c00087a1231203548108015069600642e7801d061617642ae88a717f6107c31f864b249a238412c8034803b046400380c3000a06148cb88a7007a453c235863f0c960a3a00cc0c3002a0d2c00180012312054c08c8007000a00640c28137232e3b3c453914f09be006c31f86450725006e1e3819502c20a541d3835f06ea025a00cc34b00061e840ca80d52042462400283c7000e0c2c2ec855d007a00ec00d81230726206c13f87811cfa052ca0740158002000c3d0819502320354810918902a605840cb8007018600149ac8139019a1e3c76788a7007a107c00c8015165a006c00e862107fa09dc143864e803b001c001800504c2168c18086bf055e0e9411c8035066624f473e401b8c9600941ed40198f1e00f42348bfb009a08e414d8260802b00040029359019a3b3c3c7813900061e840ca811901aa40848c48197002a00640128517182d006601e80030f4240848c484fb02c643b40128496802b00049ac8005019a3b3c05f81390006065408c80d5231201e40cb8007052e09dc325801d0d16008400a84fb030237a46fa81f50f01005607786ff0eaa0d3c5b3400182a6046400283c702c2065c00380c300064ddc04783290842000405c801126b204e40658013069a099c00a801d0d16137400c8273003600861d9851b2122145a00dc14305be2f1c605814d184900660038329068e004415f80030172023c00283c7032a058425a805906c600b42208c5700ae2f9427d8a0c802b030c003808f08420ca409c800526b2032c1a68267000609dc19386d3212e00cc1e94013a6b2032c09c8329011e05842d7804704c213242668277050e193c0e091ea8023000c05c800706523144047834b229e509462b8e05189e10bc1604001800e04641948c510186023c210937702a606540b08197000600142038001081210141ac807d02ca44bc0d6800d017a021407d82c9110a0d2c8a78101023e5094956837b089a0a5c0088751069e24243138a4725a6281a008c70b0f5e004448b91bb121d00461c58bd2800f030c00285d10ba61afc0098437086610ec003806f037e3fd40de81970c9a1904323807d00220f1c00a914f249a3fac1b6835f02a6025c00f823c802b00141e18013000e06fc06185d30ba2191c03e864d037a01bc7fa843b086610dc35f813902a613ac295869b015612d42b583ef0046024c1c940078186004c21d8437000a00441e3830b0ac24d648a780068027000c0cc80c30ba6174435f8003000a0584009864d0c82191c00a834b069a3ebc08c80a50032006c3c78bfb024600841f0401b818619343208015069a00140b085d30ba21afc1a58faf0232000c0098019003500862398021005e38641148dec805f08ac1138f048043141c017401b804a00840c280dc8033403498383c0802b0464323864d000a004c0668003002a00dc00d8ecf0031006e0018013000a033400a80370036191c3268161078220ec00cc253003100de80693bb01ae0f02011d00d21c60fba00ac0050026006c14090270c8e190432683c7032a058406185d30ba203f48f28185002a2054616825b00460754806845b0781008e06185d30ba2191c32080050026006c14091e5002a409c0c28161078e2054616869b05ce1954951864d032e000c05283a506021ec401f804f00ba209c1f08025098611cc754401b8c8219340098005078e065406185d1051a061459688e30d460da41734019800602e4323864d0725004e08c8005078e0c2c00991ab0c3e01940488ecf0c9a00141e3830b0c82191c147910d0725004e00283c706160f04009910d0161004e32092dd000900460cc80038006030a003c64d02fd000e0038017025200140098003055a00641a5834d07360afc008801b0346008a008c01300320d341cd800506960f0c0af82bf1f4a001c008401b80320d2c1a682bf0736001400182ad0026001c00b81290036008e80790110e4a008c5be401b802600641a6839b0036001400182ad000e005c20f864d0c9619141948c51006e44dc3ae837f28ba16741c44037800a000c156801300320d341cd801b002e001c1a58129038e418409680d90432149c04c8277005a00da00dc129032100660028003055a004c00380170252006400d842100864dac1cd8109024626dc18b8b048087000c00b80130032006c32281a3000a0f0c021804513da430426e837103360e9a022c0170026006400d80070346010c1f78173000a000c156864d065231445ee85af008e01ac32581bd02be09c417e891f189e13ac1e68d0f0665010e00b80130032006c0d180030c9a0ca4322841f084206f400283c30252057c26f84e52352010c1958045102a) (q (ReplayFast.packedGroup 6 0x124003801900220052003c00f01860034024801f020206e40048017080a001c17384f9004605640aa92bb00f2049464d8133151a45bc019400f801a030c20281b900360122004c00100b2030c000800d0092003c02b837d000e013c1d1892305de0024023400f8002001c027800d097a14342d381b905ce05043518081010a22aa006c049008e00340038051018600740078485004e00340038012801f32b400686bb0242001c02a800f003a04640068199000e1d3c3dc83af0db21a2c34982390272326a00ec2e7003a00843a7401d85ce0464656800d0332001c1a7805f003a48cc64d40238e0200863dc923a803b0f1403f82a7007a1f8a006c0010d7600840118017060600a427d834f0ea61c145fc82ef0232030c006810102e205540ac812500f2009400e819b090a13bc288400d802e00a405d887b014e02b4006803b0d161a74233866300f5008e0108017004600a60008981109e5062011c00700e23e3c010c0170002016200fc1b9080a007c0fd84b8803b038c0748dc88033068c0434015808a00c2008c3a100120c440d186151f961aec0088409003201d4a298014803300b412881ac802b101c20481a3015201d40d68487090a00941f7803f042e1a82008c311034618547e586bb08d600741e08a8d065202a40578421011e097c125800d023e22143424009834600aa003c019000e0044004801500c21f1c03240158a6245d438987b7179a170c0294011800e00640349311009500261108009000e01b400c815b002201840118533069e1d3c3a887af1962034c98a4011a2ea13ec0838713261e1edc5e680148013001c03680190e061c1438587530492308403440078032008400480690a62001c381870b196a011c02b8fcb0ce60042003c009003201a408384fb000d002601080190012015c085800100ae048418181610d4e30841d7805d0e9e15643dc8047013648e40618fcb0c2a07b434981a308d61a1403184090051002601080191242011c7e586730011008600c80350702008402b89210d4e51ec023805d0d16132c004c02700110086010810b00c900d600c816700d2020c27d810702d61c34382800680330064024402181460a9c2d840198032015c0618021008e00c404d83af0ab100c620281b91831006600c81670332030c0248035008e19ec25b85e7037210143d4875b03c617540604019808e030c0108381080a006498d87510ea61c2c38286f7006220bc3b2804880634aec34a81010cc6078200cc0c3006e0064010806b16121d0a00cc0c30372008402b9351008e1014018806b07da009c00c403187520fcc2ac875101361cfc53381e28043030c0dc8047006e1014025801b87da00460138010800f4c3c008400182f600040b3819901860004062815d07761acc90386290c4a1c5c003838f0f76044a003c0c5266a20bc1f483e724161a2c9af8007041e05ec035803b00171134852845c800f030c0008079041e03141dd86b3266a482c38b882f0d161c2c0038057020a4d447f192d500c2049403b4007818a4cd441781a3041e002c04380068017000435987170e1603149af8c55041e4c445f6806b009a2864029400780021acc38b80c5240e1894314807302260182000c00b000203140bd935f241601c4345801b00a2004c0618047034600ec07e80270d7a001c24283e70082412200dc0010d661c543a7800f9b82004a005d32f0035000607c80c500164d7c00080708017011c06180c502f64d7c90593350ef601c434582ef0e9e00ec02483a3001600440078030801700841a74001818a481c000807d011a002a000c6b30e2a1d3c0af834f0eee222c02b800105520052000c6bb000100ae20287ed010e00aa047c4df07b206b2046c6bb0091021e0a780d48003000408b406d800201b2018c00100610216000812681070004152408180020c3203fc001092501f60008c6680f7053c0d84077829e26c203ac14f225d01ce00088d480e3000437a406b80022d62034c00116e901960008aaa80c700045a6406180022ee202fc00112e901760008bb08037000400d405b8002280a02cc00113b1015e000851480ab053c295405380022ada028c00112ad013e0008900809b000457f404b80022e0a024c0010dd101060a78ff50081002e0af8faf0015011e000849e808b48d40b880c88087156c2c890f2807f02bc054800d035a4be201ec6bb1f960e847d78213102a4a049e88685049643ca01dc1a302764be201bc1b90a3900d635d80b480670f14185402fa87e368a016c0fd010900ae00083b4804b068c142402380021072010c3c900bd007e0dc90b6803b03f47c8401b85de25e200cc001147100560008a6c8027000448a401180022912004c00114bd001e000813c800b038411740038006064c093400387d21a8c0a08eab01da0b4a000c193000606640ca8161000e030c002811900020ab40048e810c1a07543af886b0c5e13d400f80a90802079c203912f00fa0062004c0050002084c156815302320f1c0cb80070186000c004808f06520ac4816842100220c64024834d0d0e004c0ee4011800a084c15683c7032a058431f81b70bf60a44926832f04c100260028213055a0f1c0ca8161000603c4102801d1d9e0204158902d04a6027c004926d27c606da000c119000a0f1c0ca8197000e030c001800105ce) (ReplayFast.packedGroup 3 0x1034078878f07d20392007c003001e22cc0339430801f22e4001400d8112001c00981a30f42021c006803901f20472006c0130112068c043800d0022001c00790070b3e0be42ee4011802602240d18007010e0042009c00d0026003c3c24013800e003435186550012533c62988b2801b00240068c530026001c004800d000623b40084013800e00240068003002623b404481b9077a0f9c107833b2792102c02140138012314a006c0890346021c000c007041e00040048303000e03e40064011841e1882007c20f000d000e00180010d221df2006c0010012013c988805a801305a4003c0470012058400680c3002e))) (q (ReplayFast.packedGroup 2 0x1084002400f800e0f741f483e702320044004800112f64d4c852800f005d0046004800701f20f9c1f484b100170004005400f800225ec85280e901da37ea006c0f9000d0006003800d011200243d080010372021c629800f002200e407c811a8023002404480010372021c629800d105e001c07c81e1080a) (q (ReplayFast.packedGroup 1 0x2a001c00707d20f9c0048001001e000c005845d110e01bc002400b800e0fa41f380090015003e00383e907ce002410780c3001e13e4045800b0276) (ReplayFast.packedGroup 0 0x1c1f380030002001c1f4811907de113c22e81690635000e0068003045a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35595 : (runProg 6 (evenMask 217) (s35595,get4 s35595 0) p35595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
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
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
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
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h39 h40 h60 h63 h64 h72 h76 h80 h84 h103 h124 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u38 := (R u40 (R u39 (R u8 Z2034 8) 39) 40)
  have u36 := (R u40 (R u39 (R u8 Z2037 8) 39) 40)
  have u48 := (R u40 (R u39 (R u8 Z2039 8) 39) 40)
  have u56 := (R u40 (R u39 (R u8 Z2040 8) 39) 40)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s35595 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4215 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1005,(R Z5305 u48 48),Z1005,Z1005⟩,⟨(R (R Z1735 u36 36) u38 38),Z6022,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2770,(R Z6983 u28 28),Z2770,Z2770⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4498 u56 56),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1186,(R Z5444 u36 36),Z1186,Z1186⟩,⟨(R u109 Z2115 109),Z6224,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2994 u124 124),Z7206,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z459,(R Z5069 u56 56),Z459,Z459⟩,⟨Z1357,(R Z5593 u48 48),Z1357,Z1357⟩,⟨Z2273,(R Z6498 u28 28),Z2273,Z2273⟩,⟨Z3432,Z7546,Z3432,Z3432⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z5193 u84 84),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u29 Z1503 29),(R Z5745 u48 48),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2526 49),Z6761,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3735,Z7818,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4270 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,(R (R Z5336 u56 56) u84 84),Z1095,Z1095⟩,⟨Z1800,Z6068,Z1800,Z1800⟩,⟨Z2786,(R Z7042 u28 28),Z2786,Z2786⟩⟩,⟨⟨(R u8 Z258 8),(R (R Z4553 u36 36) u38 38),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u8 Z1209 8),(R Z5475 u38 38),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2162,Z6366,Z2162,Z2162⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7321 u28 28),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z509 u76 76),Z5096,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1392,(R (R Z5620 u38 38) u48 48),Z1392,Z1392⟩,⟨(R u109 Z2322 109),Z6544,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3488,Z7612,Z3488,Z3488⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z5220,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1535 93),(R (R Z5798 u38 38) u56 56),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2558 113),Z6820,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4345,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,(R Z5367 u84 84),Z1128,Z1128⟩,⟨Z1860,Z6118,Z1860,Z1860⟩,⟨(R u128 Z2871 128),Z7089,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u8 Z303 8),(R (R Z4603 u38 38) u48 48),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u93 Z1286 93),Z5521,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2197,(R Z6408 u28 28),Z2197,Z2197⟩,⟨Z3158,Z7364,Z3158,Z3158⟩⟩,⟨⟨(R Z561 u76 76),(R Z5123 u56 56),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1412,(R (R Z5668 u36 36) u56 56),Z1412,Z1412⟩,⟨(R u109 Z2362 109),Z6632,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3566,Z7667,Z3566,Z3566⟩⟩,⟨⟨(R Z930 u84 84),Z5245,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1582 93),(R (R Z5864 u48 48) u56 56),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2613 113),Z6887,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4414,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1155,(R Z5401 u84 84),Z1155,Z1155⟩,⟨Z1968,Z6160,Z1968,Z1968⟩,⟨Z2942,(R Z7122 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R u8 Z359 8),(R Z4676 u48 48),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1337,(R (R Z5547 u36 36) u56 56),Z1337,Z1337⟩,⟨Z2232,Z6456,Z2232,Z2232⟩,⟨(R u128 Z3305 128),Z7509,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5152 u36 36) u48 48),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z5712 u36 36) u48 48),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2509 113),Z6704,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3635,(R Z7716 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z980,(R (R Z5272 u36 36) u48 48),Z980,Z980⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5986 u28 28),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2694 49),Z6946,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z4163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4227,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1014 u28 28),(R (R Z5317 u36 36) u84 84),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1751,Z6036,Z1751,Z1751⟩,⟨Z2774,(R Z6988 u28 28),Z2774,Z2774⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4517 u38 38),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1194,(R Z5455 u38 38),Z1194,Z1194⟩,⟨(R u109 Z2128 109),Z6260,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2998 u124 124),Z7235,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u12 Z475 12),(R Z5077 u84 84),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1378,Z5602,Z1378,Z1378⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6510 u28 28),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3451,(R Z7567 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5198 u36 36) u84 84),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1507 29),(R (R (R Z5757 u36 36) u38 38) u56 56),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2530 49),Z6793,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3765,Z7844,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4294 u48 48) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R (R Z5343 u38 38) u84 84),Z1108,Z1108⟩,⟨(R Z1813 u103 103),Z6080,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u63 (R u39 Z2804 39) 63),Z7056,(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨Z283,(R Z4567 u36 36),Z283,Z283⟩,⟨(R u8 Z1218 8),(R Z5489 u48 48),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2177,Z6378,Z2177,Z2177⟩,⟨(R Z3051 u127 127),Z7339,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u12 Z519 12),Z5103,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1396,(R Z5638 u48 48),Z1396,Z1396⟩,⟨(R u109 Z2326 109),Z6556,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3498,(R Z7634 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5226 u38 38),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1554 29),(R (R (R Z5807 u38 38) u48 48) u56 56),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2577 49),Z6826,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4351 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1135,(R (R (R Z5373 u36 36) u38 38) u84 84),Z1135,Z1135⟩,⟨(R Z1867 u104 104),(R Z6126 u28 28),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2879,Z7095,Z2879,Z2879⟩⟩,⟨⟨(R u39 Z320 39),(R Z4614 u38 38),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u93 Z1299 93),Z5530,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2210 u47 47),Z6426,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7390,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z567 12),(R Z5133 u48 48),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z5676 u38 38) u56 56),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2409 109),Z6648,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3591,Z7678,Z3591,Z3591⟩⟩,⟨⟨Z934,Z5252,Z934,Z934⟩,⟨Z1606,Z5958,Z1606,Z1606⟩,⟨(R u113 Z2617 113),Z6894,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4123⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4442,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1169,(R (R (R Z5408 u48 48) u56 56) u84 84),Z1169,Z1169⟩,⟨(R Z1972 u104 104),Z6180,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u60 Z2958 60),Z7138,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u40 (R u8 Z366 8) 40),(R (R Z4694 u48 48) u56 56),(R u40 (R u8 Z366 8) 40),(R u40 (R u8 Z366 8) 40)⟩,⟨Z1344,(R (R Z5554 u38 38) u48 48),Z1344,Z1344⟩,⟨Z2237,Z6468,Z2237,Z2237⟩,⟨(R u128 (R (R Z3312 u124 124) u127 127) 128),(R Z7516 u28 28),(R u128 (R (R Z3312 u124 124) u127 127) 128),(R u128 (R (R Z3312 u124 124) u127 127) 128)⟩⟩,⟨⟨(R Z692 u16 16),(R Z5159 u38 38),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5719 u38 38),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2513 113),Z6719,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3644,(R Z7725 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z984 u84 84),(R Z5279 u38 38),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5994,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2719 113),Z6952,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z4171 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4236 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1057 29),(R (R Z5322 u48 48) u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1756,Z6052,Z1756,Z1756⟩,⟨Z2778,Z7004,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z227 65),Z4531,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1198,(R Z5460 u56 56),Z1198,Z1198⟩,⟨Z2150,Z6350,Z2150,Z2150⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7244 u28 28),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z495,(R Z5082 u84 84),Z495,Z495⟩,⟨(R Z1383 u28 28),(R (R Z5608 u36 36) u38 38),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2314 109),(R Z6520 u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3456,Z7575,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z5203 u48 48) u84 84),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1527 93),(R Z5772 u36 36),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2550 113),Z6800,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4306 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1116,(R (R Z5348 u56 56) u84 84),Z1116,Z1116⟩,⟨Z1846,Z6088,Z1846,Z1846⟩,⟨(R (R Z2834 u103 103) u127 127),Z7062,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z293,(R (R Z4575 u36 36) u56 56),Z293,Z293⟩,⟨Z1242,Z5497,Z1242,Z1242⟩,⟨Z2182,Z6386,Z2182,Z2182⟩,⟨(R u60 Z3066 60),(R Z7346 u28 28),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z551,Z5109,Z551,Z551⟩,⟨Z1403,(R Z5648 u56 56),Z1403,Z1403⟩,⟨(R u45 Z2336 45),Z6578,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3508,(R Z7639 u28 28),Z3508,Z3508⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5231 u56 56),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5839 u56 56),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2588 49),(R Z6833 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4363,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1143,(R (R Z5380 u36 36) u84 84),Z1143,Z1143⟩,⟨(R u109 Z1905 109),Z6134,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2895 49),Z7109,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4655 u48 48),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1327,Z5536,Z1327,Z1327⟩,⟨Z2219,Z6434,Z2219,Z2219⟩,⟨Z3209,Z7494,Z3209,Z3209⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z5141,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1470 29),(R Z5694 u56 56),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6664,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3615,(R Z7698 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z943,(R Z5259 u38 38),Z943,Z943⟩,⟨(R (R Z1630 u16 16) u64 64),Z5966,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2660,(R Z6906 u28 28),Z2660,Z2660⟩,Z4143⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4452 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1175,(R Z5422 u38 38),Z1175,Z1175⟩,⟨(R Z1976 u104 104),(R Z6190 u28 28),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2978,Z7155,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z408 1),(R Z4703 u48 48),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1348,(R Z5568 u56 56),Z1348,Z1348⟩,⟨Z2241,Z6476,Z2241,Z2241⟩,⟨Z3317,(R Z7520 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u80 Z708 80),Z5172,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1495 93),Z5732,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),Z6735,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3713,Z7739,Z3713,Z3713⟩⟩,⟨⟨Z990,Z5292,Z990,Z990⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6006,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2734,Z6959,Z2734,Z2734⟩,Z4182⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4247,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),(R (R Z5330 u36 36) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1763,(R Z6060 u28 28),Z1763,Z1763⟩,⟨Z2782,Z7027,Z2782,Z2782⟩⟩,⟨⟨Z244,(R Z4538 u56 56),Z244,Z244⟩,⟨Z1202,(R (R Z5468 u36 36) u48 48),Z1202,Z1202⟩,⟨Z2157,(R Z6358 u28 28),Z2157,Z2157⟩,⟨(R u63 Z3018 63),Z7308,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z505,Z5090,Z505,Z505⟩,⟨Z1388,(R (R Z5613 u36 36) u56 56),Z1388,Z1388⟩,⟨(R u109 Z2318 109),(R Z6528 u28 28),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3463,(R Z7584 u28 28),Z3463,Z3463⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z5212 u36 36),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1531 93),(R (R (R Z5779 u36 36) u48 48) u56 56),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2554 113),Z6811,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4327,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1121,(R (R Z5359 u56 56) u84 84),Z1121,Z1121⟩,⟨Z1853,Z6106,Z1853,Z1853⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7084 u28 28),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4584 u36 36),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5510,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2186,Z6396,Z2186,Z2186⟩,⟨(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z7351 u28 28),(R (R u60 (R Z3078 u28 28) 60) u64 64),(R (R u60 (R Z3078 u28 28) 60) u64 64)⟩⟩,⟨⟨Z557,Z5116,Z557,Z557⟩,⟨Z1408,(R Z5659 u56 56),Z1408,Z1408⟩,⟨(R u109 Z2358 109),Z6586,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3531,Z7649,Z3531,Z3531⟩⟩,⟨⟨Z907,Z5240,Z907,Z907⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5848 u56 56),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2603 113),(R Z6837 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4402 u48 48),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1147,(R (R (R Z5386 u38 38) u56 56) u84 84),Z1147,Z1147⟩,⟨Z1956,Z6148,Z1956,Z1956⟩,⟨(R u113 Z2928 113),Z7115,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4666,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1331 u28 28),(R (R Z5542 u36 36) u38 38),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨Z2224,(R Z6449 u28 28),Z2224,Z2224⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7503,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z5146,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5703 u56 56),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2505 49),Z6682,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3619,(R Z7712 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z959,(R Z5264 u56 56),Z959,Z959⟩,⟨(R u128 Z1639 128),Z5978,(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6921 u28 28),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,(R Z4152 u36 36)⟩⟩,⟨⟨⟨Z141,(R Z4478 u38 38),Z141,Z141⟩,⟨Z1181,(R Z5433 u36 36),Z1181,Z1181⟩,⟨(R u39 Z1996 39),Z6210,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2990,(R Z7177 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z446 65),Z5058,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1353,Z5575,Z1353,Z1353⟩,⟨(R u60 (R u12 Z2252 12) 60),Z6484,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3337,Z7533,Z3337,Z3337⟩⟩,⟨⟨Z722,(R Z5179 u56 56),Z722,Z722⟩,⟨(R u93 Z1499 93),(R Z5738 u48 48),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,Z6742,Z2522,Z2522⟩,⟨Z3719,Z7778,Z3719,Z3719⟩⟩,⟨⟨Z996,(R Z5298 u48 48),Z996,Z996⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6014,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2763,Z6973,Z2763,Z2763⟩,Z4198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4216 u36 36),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1008,(R Z5308 u56 56),Z1008,Z1008⟩,⟨(R Z1736 u36 36),Z6024,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2771,(R Z6985 u28 28),Z2771,Z2771⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4506,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1187,Z5448,Z1187,Z1187⟩,⟨(R u109 Z2116 109),Z6228,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2995 u124 124),(R Z7216 u28 28),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u12 Z460 12),(R Z5073 u84 84),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1358,(R Z5598 u36 36),Z1358,Z1358⟩,⟨Z2279,(R Z6500 u28 28),Z2279,Z2279⟩,⟨Z3433,Z7547,Z3433,Z3433⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5194 u84 84),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u29 Z1504 29),(R Z5748 u56 56),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2527 49),Z6767,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3741,Z7821,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4276 u36 36) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1096,(R Z5338 u84 84),Z1096,Z1096⟩,⟨Z1801,Z6074,Z1801,Z1801⟩,⟨Z2787,Z7050,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4554 u36 36) u38 38),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1212,(R (R Z5476 u38 38) u48 48),Z1212,Z1212⟩,⟨Z2170,Z6368,Z2170,Z2170⟩,⟨(R (R Z3048 u124 124) u127 127),Z7325,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z511 u76 76),(R Z5097 u48 48),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1393,(R (R Z5621 u38 38) u56 56),Z1393,Z1393⟩,⟨(R u109 Z2323 109),Z6548,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3489,Z7616,Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5223,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1536 93),(R (R Z5802 u38 38) u48 48),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2574,Z6822,Z2574,Z2574⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4346,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1132,(R (R Z5368 u48 48) u84 84),Z1132,Z1132⟩,⟨Z1864,Z6120,Z1864,Z1864⟩,⟨Z2873,Z7091,Z2873,Z2873⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4604 u38 38) u48 48),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u93 Z1287 93),(R Z5522 u36 36),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2198,Z6412,Z2198,Z2198⟩,⟨(R (R Z3179 u61 61) u64 64),Z7377,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z562 u76 76),Z5127,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1440,(R Z5670 u36 36),Z1440,Z1440⟩,⟨(R u109 Z2363 109),Z6636,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3572,Z7668,Z3572,Z3572⟩⟩,⟨⟨(R Z931 u84 84),(R Z5248 u36 36),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1590 93),Z5874,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2614 113),Z6889,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4415,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1158,(R (R Z5403 u48 48) u84 84),Z1158,Z1158⟩,⟨Z1969,Z6162,Z1969,Z1969⟩,⟨Z2946,(R Z7124 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R u40 (R u8 Z360 8) 40),(R Z4679 u56 56),(R u40 (R u8 Z360 8) 40),(R u40 (R u8 Z360 8) 40)⟩,⟨Z1341,(R Z5549 u36 36),Z1341,Z1341⟩,⟨Z2234,Z6458,Z2234,Z2234⟩,⟨(R u128 Z3306 128),Z7510,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5153 u36 36) u56 56),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z5713 u36 36) u56 56),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2510 113),Z6713,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3639,(R Z7719 u28 28),Z3639,Z3639⟩⟩,⟨⟨Z981,(R (R Z5273 u36 36) u56 56),Z981,Z981⟩,⟨(R u80 Z1649 80),(R Z5988 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2708 113),Z6947,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4231,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1015 u28 28),(R (R Z5318 u38 38) u84 84),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1752,Z6040,Z1752,Z1752⟩,⟨Z2775,(R Z6989 u28 28),Z2775,Z2775⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4518 u38 38),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1195,Z5457,Z1195,Z1195⟩,⟨Z2133,Z6270,Z2133,Z2133⟩,⟨Z2999,(R Z7239 u28 28),Z2999,Z2999⟩⟩,⟨⟨Z478,(R (R Z5078 u36 36) u84 84),Z478,Z478⟩,⟨Z1380,(R Z5603 u48 48),Z1380,Z1380⟩,⟨(R u45 Z2298 45),(R Z6512 u28 28),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3452,Z7569,Z3452,Z3452⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z5199 u38 38) u84 84),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1508 29),(R (R Z5759 u36 36) u38 38),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2531 49),Z6794,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3767,Z7846,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4295 u48 48) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1111,(R Z5345 u84 84),Z1111,Z1111⟩,⟨(R Z1814 u103 103),Z6082,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z7057 u28 28),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨Z290,(R Z4568 u36 36),Z290,Z290⟩,⟨Z1229,(R Z5490 u56 56),Z1229,Z1229⟩,⟨Z2178,Z6380,Z2178,Z2178⟩,⟨(R u60 Z3054 60),Z7341,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u12 Z522 12),Z5104,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1400,(R Z5639 u56 56),Z1400,Z1400⟩,⟨(R u109 Z2328 109),Z6560,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3500,(R Z7636 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5228,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5809 u38 38) u48 48),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2578 49),(R Z6829 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3868⟩⟩,⟨⟨⟨Z87,(R Z4352 u48 48),Z87,Z87⟩,⟨Z1137,(R (R Z5375 u36 36) u84 84),Z1137,Z1137⟩,⟨Z1868,(R Z6128 u28 28),Z1868,Z1868⟩,⟨(R u128 Z2881 128),(R Z7096 u28 28),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨Z340,(R Z4615 u38 38),Z340,Z340⟩,⟨Z1304,(R Z5532 u36 36),Z1304,Z1304⟩,⟨(R Z2211 u47 47),Z6428,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u128 Z3195 128),Z7489,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u12 Z569 12),(R Z5134 u56 56),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5688 u48 48),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2412 109),Z6656,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3595,Z7680,Z3595,Z3595⟩⟩,⟨⟨Z936,(R Z5253 u48 48),Z936,Z936⟩,⟨(R (R Z1627 u16 16) u28 28),Z5960,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2626,Z6901,Z2626,Z2626⟩,(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4446,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1171,(R (R Z5410 u48 48) u84 84),Z1171,Z1171⟩,⟨(R Z1973 u104 104),Z6184,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u60 Z2959 60),Z7139,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u40 (R u8 Z369 8) 40),(R (R Z4695 u48 48) u56 56),(R u40 (R u8 Z369 8) 40),(R u40 (R u8 Z369 8) 40)⟩,⟨Z1345,(R (R Z5555 u38 38) u56 56),Z1345,Z1345⟩,⟨Z2238,Z6470,Z2238,Z2238⟩,⟨(R u128 (R (R Z3313 u124 124) u127 127) 128),(R Z7517 u28 28),(R u128 (R (R Z3313 u124 124) u127 127) 128),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5160 u38 38) u48 48),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5720 u38 38) u48 48),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2514 113),(R Z6720 u28 28),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3649,(R Z7728 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5280 u38 38) u48 48),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5996,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2720 113),Z6953,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z4172 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4238 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),(R (R Z5323 u56 56) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1759,Z6054,Z1759,Z1759⟩,⟨Z2779,Z7016,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z232 65),(R Z4534 u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1199,Z5462,Z1199,Z1199⟩,⟨Z2151,Z6352,Z2151,Z2151⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7245 u28 28),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z502,(R (R Z5083 u48 48) u84 84),Z502,Z502⟩,⟨(R Z1384 u28 28),(R Z5610 u36 36),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2315 109),(R Z6524 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3458,(R Z7579 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z5204 u56 56) u84 84),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1528 93),(R (R Z5774 u36 36) u48 48),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2551 113),Z6803,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4314,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1117,(R Z5350 u84 84),Z1117,Z1117⟩,⟨Z1847,Z6090,Z1847,Z1847⟩,⟨(R Z2835 u127 127),Z7066,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4576 u36 36) u56 56),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5499 u48 48) u56 56),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2183,Z6388,Z2183,Z2183⟩,⟨(R (R u60 (R Z3074 u28 28) 60) u64 64),(R Z7347 u28 28),(R (R u60 (R Z3074 u28 28) 60) u64 64),(R (R u60 (R Z3074 u28 28) 60) u64 64)⟩⟩,⟨⟨Z554,(R Z5110 u48 48),Z554,Z554⟩,⟨Z1404,(R Z5653 u36 36),Z1404,Z1404⟩,⟨(R u45 Z2339 45),Z6580,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3512,(R Z7640 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z883,Z5233,Z883,Z883⟩,⟨(R u29 Z1565 29),Z5841,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2589 49),(R Z6834 u28 28),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4378,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1144,(R (R Z5383 u38 38) u84 84),Z1144,Z1144⟩,⟨(R u109 Z1906 109),Z6136,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2908 49),Z7111,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4656 u48 48),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1328 u28 28),(R Z5537 u48 48),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2220,Z6436,Z2220,Z2220⟩,⟨(R u63 Z3229 63),Z7498,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z5142,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u29 Z1473 29),Z5696,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u80 Z2474 80),Z6668,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3616,(R Z7699 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z944,Z5261,Z944,Z944⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5968,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2666,Z6910,Z2666,Z2666⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4454 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1177,Z5424,Z1177,Z1177⟩,⟨(R u40 (R u39 Z1983 39) 40),(R Z6192 u28 28),(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,⟨Z2979,Z7156,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z434 65),(R Z4704 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,Z5570,Z1349,Z1349⟩,⟨Z2242,Z6478,Z2242,Z2242⟩,⟨Z3318,Z7522,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z709 80),(R Z5173 u48 48),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1496 93),(R Z5733 u48 48),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2518 113),Z6736,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3715,Z7752,Z3715,Z3715⟩⟩,⟨⟨Z992,(R Z5293 u48 48),Z992,Z992⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6008,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2755 u38 38) u56 56),Z6962,(R (R Z2755 u38 38) u56 56),(R (R Z2755 u38 38) u56 56)⟩,Z4183⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4254 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),(R (R Z5331 u38 38) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1765,Z6062,Z1765,Z1765⟩,⟨Z2783,Z7029,Z2783,Z2783⟩⟩,⟨⟨Z247,(R Z4539 u56 56),Z247,Z247⟩,⟨(R u8 Z1204 8),(R (R Z5469 u36 36) u56 56),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2158,(R Z6360 u28 28),Z2158,Z2158⟩,⟨Z3041,(R Z7309 u28 28),Z3041,Z3041⟩⟩,⟨⟨(R Z506 u76 76),Z5091,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1389,(R Z5615 u36 36),Z1389,Z1389⟩,⟨(R u109 Z2319 109),Z6534,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3464,(R Z7585 u28 28),Z3464,Z3464⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z5213 u38 38),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1532 93),(R (R Z5781 u36 36) u48 48),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2555 113),Z6812,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4334 u38 38),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1122,(R (R Z5363 u36 36) u84 84),Z1122,Z1122⟩,⟨Z1854,Z6108,Z1854,Z1854⟩,⟨(R (R Z2839 u103 103) u127 127),Z7085,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z298,(R Z4596 u38 38),Z298,Z298⟩,⟨Z1254,(R Z5511 u36 36),Z1254,Z1254⟩,⟨Z2187,Z6402,Z2187,Z2187⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7353,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z558,(R Z5117 u36 36),Z558,Z558⟩,⟨Z1409,(R Z5665 u36 36),Z1409,Z1409⟩,⟨(R u109 Z2359 109),Z6588,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3540,Z7653,Z3540,Z3540⟩⟩,⟨⟨Z908,Z5241,Z908,Z908⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5853 u48 48) u56 56),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2604 113),Z6863,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4403 u48 48),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,(R (R Z5388 u38 38) u84 84),Z1148,Z1148⟩,⟨Z1957,Z6150,Z1957,Z1957⟩,⟨(R u113 Z2933 113),(R Z7118 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4667,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1333 u28 28),(R Z5544 u36 36),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2225,(R Z6450 u28 28),Z2225,Z2225⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7505,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5148 u36 36) u38 38),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1484 93),(R (R Z5708 u36 36) u38 38),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2506 113),Z6684,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3620,(R Z7713 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z960,(R (R Z5268 u36 36) u38 38),Z960,Z960⟩,⟨(R u80 Z1640 80),Z5980,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2679 u84 84) u124 124),Z6925,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,(R Z4155 u38 38)⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4494 u48 48),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1182,(R Z5434 u38 38),Z1182,Z1182⟩,⟨Z2083,Z6212,Z2083,Z2083⟩,⟨Z2991,Z7203,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z447 65),Z5061,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,(R (R Z5577 u48 48) u56 56),Z1354,Z1354⟩,⟨(R u60 (R u12 Z2258 12) 60),Z6486,(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3339,Z7534,Z3339,Z3339⟩⟩,⟨⟨Z724,Z5181,Z724,Z724⟩,⟨Z1500,(R Z5739 u56 56),Z1500,Z1500⟩,⟨(R u49 Z2523 49),Z6744,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3722,Z7780,Z3722,Z3722⟩⟩,⟨⟨Z999,(R Z5299 u56 56),Z999,Z999⟩,⟨Z1712,Z6016,Z1712,Z1712⟩,⟨Z2764,Z6975,Z2764,Z2764⟩,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4218 u38 38),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1010 u28 28),(R Z5313 u84 84),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1749,Z6030,Z1749,Z1749⟩,⟨Z2772,(R Z6986 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4507,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1190,(R Z5449 u48 48),Z1190,Z1190⟩,⟨(R u109 Z2121 109),Z6246,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2996 u124 124),(R Z7227 u28 28),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u12 Z471 12),(R Z5074 u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1359,(R Z5599 u38 38),Z1359,Z1359⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6506 u28 28),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3434,Z7557,Z3434,Z3434⟩⟩,⟨⟨(R u80 Z755 80),(R Z5196 u84 84),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1505 29),(R (R Z5754 u36 36) u38 38),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),(R Z6768 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3756,Z7825,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4280 u38 38) u84 84),Z35,Z35⟩,⟨Z1101,(R Z5341 u84 84),Z1101,Z1101⟩,⟨Z1811,Z6076,Z1811,Z1811⟩,⟨(R u63 (R u39 Z2801 39) 63),Z7054,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z281,(R (R Z4556 u36 36) u38 38),Z281,Z281⟩,⟨(R u8 Z1213 8),(R (R Z5477 u38 38) u56 56),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2171,Z6374,Z2171,Z2171⟩,⟨(R Z3049 u124 124),(R Z7332 u28 28),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z512,(R Z5098 u56 56),Z512,Z512⟩,⟨Z1394,(R Z5633 u48 48),Z1394,Z1394⟩,⟨(R u109 Z2324 109),Z6550,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3495,Z7625,Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5224,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1552,(R (R Z5803 u38 38) u56 56),Z1552,Z1552⟩,⟨Z2575,Z6823,Z2575,Z2575⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4349 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1133,(R (R Z5369 u56 56) u84 84),Z1133,Z1133⟩,⟨(R Z1865 u104 104),Z6122,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u128 Z2875 128),Z7092,(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),(R (R Z4607 u38 38) u56 56),(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨(R u93 Z1292 93),Z5525,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,Z6416,Z2199,Z2199⟩,⟨(R (R Z3180 u61 61) u64 64),Z7381,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R Z563 u76 76),(R Z5128 u36 36),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5674 u38 38),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2364 109),Z6640,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3575,Z7670,Z3575,Z3575⟩⟩,⟨⟨(R Z932 u84 84),(R Z5249 u38 38),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1591 93),Z5954,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2615 113),(R Z6890 u28 28),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4426,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1161,(R (R Z5404 u56 56) u84 84),Z1161,Z1161⟩,⟨Z1970,Z6164,Z1970,Z1970⟩,⟨(R u60 Z2947 60),(R Z7125 u28 28),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u40 (R u8 Z363 8) 40),Z4686,(R u40 (R u8 Z363 8) 40),(R u40 (R u8 Z363 8) 40)⟩,⟨Z1342,(R Z5552 u38 38),Z1342,Z1342⟩,⟨Z2235,Z6460,Z2235,Z2235⟩,⟨(R u128 Z3310 128),(R Z7513 u28 28),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5155 u36 36),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5715 u36 36),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),Z6714,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3641,(R Z7720 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z982,(R Z5275 u36 36),Z982,Z982⟩,⟨(R u128 Z1650 128),Z5990,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2713 113),(R Z6948 u28 28),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4234 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,(R Z5320 u84 84),Z1042,Z1042⟩,⟨Z1753,Z6046,Z1753,Z1753⟩,⟨Z2776,(R Z6990 u28 28),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z221 65),(R Z4519 u38 38),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1196,Z5458,Z1196,Z1196⟩,⟨Z2136,Z6272,Z2136,Z2136⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7241 u28 28),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z491,(R (R Z5079 u38 38) u84 84),Z491,Z491⟩,⟨(R Z1381 u28 28),(R Z5604 u56 56),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R Z6514 u28 28),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3454,Z7571,Z3454,Z3454⟩⟩,⟨⟨Z767,(R Z5201 u84 84),Z767,Z767⟩,⟨(R u29 Z1509 29),(R (R Z5769 u36 36) u48 48),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2532 49),(R Z6795 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4296 u48 48) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1112,(R Z5346 u84 84),Z1112,Z1112⟩,⟨Z1815,Z6084,Z1815,Z1815⟩,⟨Z2817,Z7059,Z2817,Z2817⟩⟩,⟨⟨Z291,(R (R Z4571 u36 36) u48 48),Z291,Z291⟩,⟨Z1231,(R Z5494 u48 48),Z1231,Z1231⟩,⟨Z2179,Z6382,Z2179,Z2179⟩,⟨(R u60 Z3055 60),(R Z7343 u28 28),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z531,(R Z5105 u36 36),Z531,Z531⟩,⟨Z1401,(R (R Z5643 u48 48) u56 56),Z1401,Z1401⟩,⟨Z2329,Z6564,Z2329,Z2329⟩,⟨Z3505,(R Z7637 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5229,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),(R (R Z5812 u38 38) u56 56),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2579 49),(R Z6830 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3873⟩⟩,⟨⟨⟨Z88,(R Z4354 u56 56),Z88,Z88⟩,⟨Z1140,(R (R (R Z5377 u36 36) u48 48) u84 84),Z1140,Z1140⟩,⟨(R Z1869 u104 104),Z6130,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u128 Z2884 128),Z7103,(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨Z343,Z4651,Z343,Z343⟩,⟨Z1307,(R Z5533 u38 38),Z1307,Z1307⟩,⟨(R Z2212 u47 47),Z6430,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u128 Z3198 128),(R Z7490 u28 28),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u12 Z574 12),(R Z5138 u36 36),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5689 u56 56),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2421 109),Z6658,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3613,(R Z7690 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z941,(R Z5254 u56 56),Z941,Z941⟩,⟨(R (R Z1628 u28 28) u64 64),Z5962,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2628,Z6903,Z2628,Z2628⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4450 u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1172,(R (R Z5413 u56 56) u84 84),Z1172,Z1172⟩,⟨(R Z1974 u104 104),Z6186,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u60 Z2962 60),Z7143,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u40 (R u8 Z372 8) 40),(R (R Z4696 u48 48) u56 56),(R u40 (R u8 Z372 8) 40),(R u40 (R u8 Z372 8) 40)⟩,⟨Z1346,(R Z5557 u38 38),Z1346,Z1346⟩,⟨Z2239,Z6472,Z2239,Z2239⟩,⟨(R u128 (R (R Z3315 u124 124) u127 127) 128),(R Z7518 u28 28),(R u128 (R (R Z3315 u124 124) u127 127) 128),(R u128 (R (R Z3315 u124 124) u127 127) 128)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z5161 u38 38) u56 56),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5721 u38 38) u56 56),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),Z6724,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3651,(R Z7730 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5281 u38 38) u56 56),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6002,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2726 113),Z6955,(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4174 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4239 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),(R Z5325 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1761,Z6056,Z1761,Z1761⟩,⟨Z2780,Z7017,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z233 65),(R Z4535 u48 48),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1200,(R (R Z5464 u36 36) u38 38),Z1200,Z1200⟩,⟨Z2152,Z6354,Z2152,Z2152⟩,⟨(R u60 Z3009 60),Z7275,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z503,(R (R Z5084 u56 56) u84 84),Z503,Z503⟩,⟨(R Z1385 u28 28),(R Z5611 u36 36),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2316 109),(R Z6525 u28 28),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3460,(R Z7581 u28 28),Z3460,Z3460⟩⟩,⟨⟨(R u80 Z813 80),Z5208,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1529 93),(R (R Z5775 u36 36) u56 56),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2552 113),Z6806,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4318,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1118,(R (R Z5353 u36 36) u84 84),Z1118,Z1118⟩,⟨Z1848,Z6092,Z1848,Z1848⟩,⟨(R Z2836 u103 103),Z7082,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4582 u36 36),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5501 u48 48),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2184,Z6390,Z2184,Z2184⟩,⟨(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z7349 u28 28),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R (R u60 (R Z3075 u28 28) 60) u64 64)⟩⟩,⟨⟨Z555,(R Z5111 u56 56),Z555,Z555⟩,⟨Z1406,Z5657,Z1406,Z1406⟩,⟨(R u109 Z2356 109),Z6582,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3527,(R Z7641 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z894,(R Z5237 u36 36),Z894,Z894⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5843 u48 48) u56 56),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2591 49),(R Z6835 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4386 u38 38),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1145,(R (R Z5384 u38 38) u84 84),Z1145,Z1145⟩,⟨(R u109 Z1917 109),Z6144,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2921 113),Z7112,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4657 u56 56),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1329 u28 28),(R Z5538 u56 56),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2222,Z6440,Z2222,Z2222⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7501 u28 28),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z5143 u48 48),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1474 29),(R (R Z5698 u48 48) u56 56),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6676,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3617,(R Z7701 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z954,Z5262,Z954,Z954⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5974,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R Z2675 u124 124),Z6919,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z4147⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4462,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1179,Z5425,Z1179,Z1179⟩,⟨(R u40 (R u39 Z1984 39) 40),Z6196,(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,⟨Z2982,Z7165,Z2982,Z2982⟩⟩,⟨⟨(R u65 Z440 65),(R Z4714 u56 56),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1350,(R Z5572 u48 48),Z1350,Z1350⟩,⟨(R u60 Z2245 60),Z6480,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3328,Z7524,Z3328,Z3328⟩⟩,⟨⟨(R u80 Z710 80),(R Z5174 u56 56),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1497 93),(R Z5734 u56 56),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2519 113),(R Z6737 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3716,Z7761,Z3716,Z3716⟩⟩,⟨⟨Z993,(R Z5294 u56 56),Z993,Z993⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6010,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2757 u38 38) u56 56),Z6964,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩,(R Z4190 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4262 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1088 93),(R Z5333 u84 84),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1789 u36 36),Z6064,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2784,Z7039,Z2784,Z2784⟩⟩,⟨⟨(R u8 Z249 8),Z4546,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1206,(R Z5471 u36 36),Z1206,Z1206⟩,⟨Z2159,Z6362,Z2159,Z2159⟩,⟨Z3045,Z7310,Z3045,Z3045⟩⟩,⟨⟨(R Z507 u76 76),(R Z5093 u38 38),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1390,(R Z5618 u38 38),Z1390,Z1390⟩,⟨(R u109 Z2320 109),Z6536,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3465,(R Z7586 u28 28),Z3465,Z3465⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5216,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5784 u36 36) u56 56),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2556 113),Z6815,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4336 u38 38),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1124,(R (R Z5364 u38 38) u84 84),Z1124,Z1124⟩,⟨Z1858,Z6114,Z1858,Z1858⟩,⟨Z2867,Z7086,Z2867,Z2867⟩⟩,⟨⟨(R Z299 u72 72),(R Z4599 u38 38),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1255 29),Z5514,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2188,Z6404,Z2188,Z2188⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7355,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z559 u76 76),(R Z5118 u38 38),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1410,(R Z5666 u36 36),Z1410,Z1410⟩,⟨(R u109 Z2360 109),Z6592,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3563,Z7654,Z3563,Z3563⟩⟩,⟨⟨Z926,(R Z5242 u48 48),Z926,Z926⟩,⟨(R u93 Z1580 93),(R Z5855 u48 48),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2605 113),Z6876,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4404 u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1149,(R (R Z5398 u48 48) u84 84),Z1149,Z1149⟩,⟨Z1960,Z6154,Z1960,Z1960⟩,⟨(R u113 Z2934 113),(R Z7119 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z356 8),(R Z4674 u48 48),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1335,(R Z5545 u36 36),Z1335,Z1335⟩,⟨Z2229,(R Z6452 u28 28),Z2229,Z2229⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7506,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5150 u36 36),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1485 93),(R Z5710 u36 36),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2507 113),Z6692,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3632,(R Z7714 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z962,(R Z5270 u36 36),Z962,Z962⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5982,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R (R Z2680 u84 84) u124 124),Z6926,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,(R Z4156 u38 38)⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),(R Z4495 u48 48),(R u12 (R u8 Z152 8) 12),(R u12 (R u8 Z152 8) 12)⟩,⟨Z1183,Z5436,Z1183,Z1183⟩,⟨(R u45 Z2084 45),Z6216,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2992,(R Z7204 u28 28),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),(R Z5063 u36 36),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,(R Z5579 u48 48),Z1355,Z1355⟩,⟨Z2269,Z6488,Z2269,Z2269⟩,⟨Z3393,Z7536,Z3393,Z3393⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z5183 u48 48) u56 56),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1501 29),Z5741,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2524 49),Z6752,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3724,Z7785,Z3724,Z3724⟩⟩,⟨⟨Z1001,Z5301,Z1001,Z1001⟩,⟨(R (R Z1733 u36 36) u38 38),Z6018,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2768,Z6978,Z2768,Z2768⟩,Z4210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4219 u38 38),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1013 u28 28),(R Z5316 u84 84),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1750,Z6034,Z1750,Z1750⟩,⟨Z2773,(R Z6987 u28 28),Z2773,Z2773⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4515 u36 36),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1193,(R Z5454 u36 36),Z1193,Z1193⟩,⟨(R u109 Z2122 109),(R Z6250 u28 28),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2997,Z7231,Z2997,Z2997⟩⟩,⟨⟨(R u12 Z472 12),(R Z5075 u84 84),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1360,Z5601,Z1360,Z1360⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6508 u28 28),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3439,Z7559,Z3439,Z3439⟩⟩,⟨⟨(R u80 Z756 80),(R Z5197 u84 84),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1506 29),(R (R (R Z5756 u36 36) u38 38) u48 48),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2529 49),Z6777,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3763,Z7835,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4288 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1107,(R (R Z5342 u36 36) u84 84),Z1107,Z1107⟩,⟨(R Z1812 u103 103),Z6078,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u63 Z2802 63),Z7055,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z282,(R Z4563 u36 36),Z282,Z282⟩,⟨(R u8 Z1215 8),(R Z5479 u38 38),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2176,Z6376,Z2176,Z2176⟩,⟨(R (R Z3050 u124 124) u127 127),Z7336,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z518 12),Z5100,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1395,(R Z5634 u56 56),Z1395,Z1395⟩,⟨(R u109 Z2325 109),Z6552,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3496,(R Z7633 u28 28),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5225 u36 36),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1553,(R Z5805 u38 38),Z1553,Z1553⟩,⟨(R u49 Z2576 49),Z6825,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4350 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1134,(R Z5371 u84 84),Z1134,Z1134⟩,⟨(R Z1866 u104 104),Z6124,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u128 Z2877 128),Z7093,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R (R Z4608 u38 38) u56 56),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u93 Z1293 93),(R Z5527 u48 48),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,Z6424,Z2209,Z2209⟩,⟨(R (R Z3181 u61 61) u64 64),Z7386,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z564,Z5132,Z564,Z564⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5675 u38 38) u48 48),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2365 109),Z6644,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3589,Z7671,Z3589,Z3589⟩⟩,⟨⟨(R Z933 u84 84),Z5251,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1593 93),Z5956,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2616 113),Z6892,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4427,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,(R Z5406 u84 84),Z1167,Z1167⟩,⟨(R Z1971 u104 104),Z6178,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u60 Z2957 60),(R Z7126 u28 28),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u8 Z365 8),Z4687,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1343,(R Z5553 u38 38),Z1343,Z1343⟩,⟨Z2236,Z6466,Z2236,Z2236⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),(R Z7515 u28 28),(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩,⟨⟨Z671,(R Z5158 u38 38),Z671,Z671⟩,⟨(R u93 Z1490 93),(R Z5718 u38 38),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),Z6715,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3642,(R Z7721 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R Z983 u84 84),(R Z5278 u38 38),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5992,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2714 113),Z6950,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z4170 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4235 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1044 29),(R Z5321 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1755,Z6048,Z1755,Z1755⟩,⟨Z2777,Z7003,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z226 65),Z4527,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1197,(R Z5459 u48 48),Z1197,Z1197⟩,⟨Z2149,Z6280,Z2149,Z2149⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7242 u28 28),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z492,(R Z5081 u84 84),Z492,Z492⟩,⟨(R Z1382 u28 28),Z5606,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2313 109),(R Z6516 u28 28),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3455,Z7572,Z3455,Z3455⟩⟩,⟨⟨Z776,(R Z5202 u84 84),Z776,Z776⟩,⟨(R u29 Z1510 29),(R (R Z5770 u36 36) u56 56),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2549 113),Z6799,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4299 u56 56) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R (R Z5347 u48 48) u84 84),Z1114,Z1114⟩,⟨(R Z1817 u103 103),Z6086,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2820,Z7061,Z2820,Z2820⟩⟩,⟨⟨Z292,(R (R Z4572 u36 36) u48 48),Z292,Z292⟩,⟨Z1236,(R Z5495 u56 56),Z1236,Z1236⟩,⟨Z2180,Z6384,Z2180,Z2180⟩,⟨(R u60 Z3060 60),(R Z7344 u28 28),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z550,Z5108,Z550,Z550⟩,⟨Z1402,(R Z5645 u48 48),Z1402,Z1402⟩,⟨(R u45 Z2335 45),Z6576,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3506,(R Z7638 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5230 u48 48),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5838 u48 48),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2586 49),(R Z6832 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4362,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1142,(R (R (R Z5378 u36 36) u56 56) u84 84),Z1142,Z1142⟩,⟨(R Z1870 u104 104),Z6132,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2889 u104 104),(R Z7107 u28 28),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4654 u48 48),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1316,Z5535,Z1316,Z1316⟩,⟨Z2217,Z6432,Z2217,Z2217⟩,⟨(R u128 Z3199 128),Z7492,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨(R u12 Z580 12),(R Z5139 u38 38),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1468 29),(R Z5693 u48 48),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u80 Z2468 80),Z6660,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3614,(R Z7695 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z942,(R Z5258 u36 36),Z942,Z942⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5964,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2651 u36 36) u56 56),Z6905,(R (R Z2651 u36 36) u56 56),(R (R Z2651 u36 36) u56 56)⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4451 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1173,Z5420,Z1173,Z1173⟩,⟨Z1975,Z6188,Z1975,Z1975⟩,⟨Z2965,Z7154,Z2965,Z2965⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4702 u48 48),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1347,(R Z5567 u48 48),Z1347,Z1347⟩,⟨Z2240,Z6474,Z2240,Z2240⟩,⟨(R u128 (R Z3316 u124 124) 128),(R Z7519 u28 28),(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨(R Z695 u16 16),(R Z5163 u38 38),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5723 u38 38),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2516 113),Z6734,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3710,Z7734,Z3710,Z3710⟩⟩,⟨⟨Z988,(R Z5283 u38 38),Z988,Z988⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6004,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2731,Z6957,Z2731,Z2731⟩,(R Z4175 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4246,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),(R Z5329 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1762,(R Z6058 u28 28),Z1762,Z1762⟩,⟨Z2781,Z7019,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z239 65),(R Z4536 u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1201,(R Z5466 u36 36),Z1201,Z1201⟩,⟨Z2156,Z6356,Z2156,Z2156⟩,⟨(R u63 Z3012 63),Z7285,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z504,(R Z5086 u84 84),Z504,Z504⟩,⟨Z1386,(R (R Z5612 u36 36) u48 48),Z1386,Z1386⟩,⟨(R u109 Z2317 109),(R Z6526 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3462,(R Z7582 u28 28),Z3462,Z3462⟩⟩,⟨⟨(R u80 Z819 80),Z5211,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1530 93),(R Z5777 u36 36),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2553 113),(R Z6807 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4326,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1119,(R (R Z5358 u48 48) u84 84),Z1119,Z1119⟩,⟨Z1852,Z6096,Z1852,Z1852⟩,⟨(R (R Z2837 u103 103) u127 127),Z7083,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4583 u36 36),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1252 u72 72) u84 84),(R Z5504 u56 56),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2185,Z6392,Z2185,Z2185⟩,⟨(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z7350 u28 28),(R (R u60 (R Z3077 u28 28) 60) u64 64),(R (R u60 (R Z3077 u28 28) 60) u64 64)⟩⟩,⟨⟨Z556,Z5113,Z556,Z556⟩,⟨Z1407,(R Z5658 u48 48),Z1407,Z1407⟩,⟨(R u109 Z2357 109),Z6584,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3528,Z7645,Z3528,Z3528⟩⟩,⟨⟨Z906,(R Z5238 u38 38),Z906,Z906⟩,⟨(R u29 Z1567 29),(R Z5845 u48 48),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2602 113),(R Z6836 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4397,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1146,(R (R (R Z5385 u38 38) u48 48) u84 84),Z1146,Z1146⟩,⟨(R Z1920 u103 103),Z6146,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2927 113),Z7114,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4659 u56 56),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R Z1330 u28 28),Z5540,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2223,Z6444,Z2223,Z2223⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7502,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z5144 u56 56),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1477 29),(R Z5700 u48 48),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6680,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3618,(R Z7703 u28 28),Z3618,Z3618⟩⟩,⟨⟨Z958,(R Z5263 u48 48),Z958,Z958⟩,⟨(R u80 Z1638 80),Z5976,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6920,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,(R Z4151 u36 36)⟩⟩,⟨⟨⟨Z139,Z4463,Z139,Z139⟩,⟨Z1180,(R Z5426 u48 48),Z1180,Z1180⟩,⟨(R u40 (R u39 Z1987 39) 40),Z6200,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,⟨Z2989,Z7176,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z441 65),(R Z4715 u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1352,(R Z5573 u56 56),Z1352,Z1352⟩,⟨(R u12 Z2246 12),Z6482,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3333,Z7532,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z711 80),(R Z5178 u48 48),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1498 93),Z5736,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2521 113),Z6741,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3718,Z7776,Z3718,Z3718⟩⟩,⟨⟨Z995,Z5296,Z995,Z995⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6012,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2762,(R Z6971 u28 28),Z2762,Z2762⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4266 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,(R (R Z5335 u48 48) u84 84),Z1091,Z1091⟩,⟨Z1799,Z6066,Z1799,Z1799⟩,⟨Z2785,Z7041,Z2785,Z2785⟩⟩,⟨⟨Z255,Z4547,Z255,Z255⟩,⟨(R u8 Z1207 8),(R Z5474 u38 38),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2160,Z6364,Z2160,Z2160⟩,⟨(R (R Z3046 u124 124) u127 127),Z7311,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z508 u76 76),Z5095,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1391,(R Z5619 u38 38),Z1391,Z1391⟩,⟨(R u109 Z2321 109),Z6542,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3467,Z7598,Z3467,Z3467⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z5217 u48 48),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1534 93),(R (R Z5797 u38 38) u48 48),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2557 113),(R Z6818 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4342,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,(R Z5366 u84 84),Z1127,Z1127⟩,⟨Z1859,Z6116,Z1859,Z1859⟩,⟨(R u128 Z2868 128),Z7088,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z300,(R (R Z4602 u38 38) u48 48),Z300,Z300⟩,⟨(R u93 Z1281 93),(R Z5516 u48 48),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,(R Z6406 u28 28),Z2189,Z2189⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7360,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z560 u76 76),(R Z5122 u48 48),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1411,(R (R Z5667 u36 36) u48 48),Z1411,Z1411⟩,⟨(R u109 Z2361 109),Z6596,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3564,Z7655,Z3564,Z3564⟩⟩,⟨⟨Z927,(R Z5243 u56 56),Z927,Z927⟩,⟨(R u93 Z1581 93),(R Z5858 u56 56),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2612 113),Z6885,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4406 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1154,(R (R Z5399 u56 56) u84 84),Z1154,Z1154⟩,⟨Z1967,Z6156,Z1967,Z1967⟩,⟨(R u113 Z2939 113),(R Z7121 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u40 (R u8 Z357 8) 40),(R Z4675 u48 48),(R u40 (R u8 Z357 8) 40),(R u40 (R u8 Z357 8) 40)⟩,⟨Z1336,(R (R Z5546 u36 36) u48 48),Z1336,Z1336⟩,⟨Z2230,Z6454,Z2230,Z2230⟩,⟨(R u128 Z3304 128),Z7508,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5151 u36 36),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),(R Z5711 u36 36),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2508 113),Z6696,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3633,(R Z7715 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z979,(R Z5271 u36 36),Z979,Z979⟩,⟨(R u80 Z1646 80),Z5984,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2682 49),Z6930,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4162⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z4496 u48 48),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1184,(R Z5438 u48 48),Z1184,Z1184⟩,⟨(R u109 Z2110 109),Z6220,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2993 u124 124),Z7205,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z455,Z5067,Z455,Z455⟩,⟨Z1356,(R Z5582 u56 56),Z1356,Z1356⟩,⟨Z2270,(R Z6496 u28 28),Z2270,Z2270⟩,⟨Z3395,Z7537,Z3395,Z3395⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z5185 u48 48),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u29 Z1502 29),(R (R Z5743 u48 48) u56 56),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2525 49),(R Z6753 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3733,Z7789,Z3733,Z3733⟩⟩,⟨⟨Z1002,(R (R Z5303 u48 48) u56 56),Z1002,Z1002⟩,⟨(R (R Z1734 u36 36) u38 38),Z6020,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2769,(R Z6982 u28 28),Z2769,Z2769⟩,Z4211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35595 ok35595)
