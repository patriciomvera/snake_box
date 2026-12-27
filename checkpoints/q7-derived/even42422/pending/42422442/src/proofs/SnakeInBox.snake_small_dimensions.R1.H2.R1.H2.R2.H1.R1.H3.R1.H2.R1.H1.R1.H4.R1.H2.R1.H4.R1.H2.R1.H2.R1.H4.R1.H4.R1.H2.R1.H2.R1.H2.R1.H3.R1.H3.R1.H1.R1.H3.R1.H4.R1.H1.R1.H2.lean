import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s39674 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3424565) (lf 286727) (lf 286727)) (node (lf 1368227) (lf 1080987068958376032) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 8265006135112823734324) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 1107982274484158472) (lf 16443580645) (lf 16443580645))) (node (node (lf 1140924423) (lf 3260771) (lf 1140924423) (lf 1140924423)) (node (lf 11068316684945203691532) (lf 1080981565829988368) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 48933166964805) (lf 1130531059214909452) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960495) (lf 127553281785876) (lf 7449960495) (lf 7449960495))) (node (node (lf 3422740499) (lf 107215269134352) (lf 3422740499) (lf 3422740499)) (node (lf 16308936883) (lf 8264852999531353325596) (lf 16308936883) (lf 16308936883)) (node (lf 16309182611) (lf 2097307) (lf 16309182611) (lf 16309182611)) (node (lf 7986798647) (lf 108864805060676) (lf 7986798647) (lf 7986798647))) (node (node (lf 13745439023113) (lf 1008893184392585246) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558581) (lf 864777994706092062) (lf 35737953558581) (lf 35737953558581)) (node (lf 1826971) (lf 1130534361642156102) (lf 1826971) (lf 1826971)) (node (lf 3350935) (lf 1153030367398641702) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3408193) (lf 1335435) (lf 1335435)) (node (lf 1026919682161262724) (lf 819740897712504848) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12819226783) (lf 8855401025763917086774) (lf 12819226783) (lf 12819226783)) (node (lf 7986798663) (lf 1153035862943596552) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 3244399) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 7084261376612771282968) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933703852041) (lf 1130522263658627092) (lf 48933703852041) (lf 48933703852041)) (node (lf 1657386792662171752) (lf 135249997512726) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10537312403) (lf 810731499300347928) (lf 10537312403) (lf 10537312403)) (node (lf 93089501971846011145191444) (lf 8855220867485170778140) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254343) (lf 1130522264866586662) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577798329) (lf 135253889826896) (lf 16577798329) (lf 16577798329))) (node (node (lf 101715094462613) (lf 963865983540641827) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416639129) (lf 8855220876281263800364) (lf 12416639129) (lf 12416639129)) (node (lf 15101321375) (lf 1130537662458789992) (lf 15101321375) (lf 15101321375)) (node (lf 3522833) (lf 140750777352262) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3408201) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 810742494416699408) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1153027620231151800) (lf 1130484879457419272) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584161865) (lf 1153011673955860492) (lf 7584161865) (lf 7584161865))) (node (node (lf 10537246853) (lf 3252619) (lf 10537246853) (lf 10537246853)) (node (lf 105015240155303) (lf 783709902878392344) (lf 105015240155303) (lf 105015240155303)) (node (lf 15839297676) (lf 140754333909014) (lf 15839297676) (lf 15839297676)) (node (lf 141303419347121) (lf 114360215797796) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 30238650343447) (lf 774704900767768604) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 963856087936204828) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 135251742343195) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153056760108089528) (lf 792724804888477732) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 221195) (lf 963870386754863158) (lf 221195) (lf 221195)) (node (lf 1548459) (lf 1008900880974020652) (lf 1548459) (lf 1548459)) (node (lf 140752589668568) (lf 792716006916276232) (lf 140752589668568) (lf 140752589668568)) (node (lf 3359007) (lf 1153035866164822072) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3293529) (lf 4764852231) (lf 4764852231)) (node (lf 1400875) (lf 98960878764048) (lf 1400875) (lf 1400875)) (node (lf 1459221259480481796) (lf 972862740790706184) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584194661) (lf 127552879132686) (lf 7584194661) (lf 7584194661))) (node (node (lf 11745222795) (lf 3408255) (lf 11745222795) (lf 11745222795)) (node (lf 132503030849709) (lf 7896071238244798824472) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750363153) (lf 13288824902) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224480056519836713138) (lf 12349472824) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118207768879239) (lf 1008892084880957468) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730989123407757334) (lf 7084333437505344225310) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549291054346862616) (lf 891820488761327684) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 1720439936224313406) (lf 9076689887159191650340) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 52228882882575) (lf 1080969471201902627) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362575917) (lf 864786790799114286) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 6789140484234552836104) (lf 1892515) (lf 1892515)) (node (lf 3244331) (lf 1153055658179723332) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548883) (lf 3408183) (lf 548883) (lf 548883)) (node (lf 3557138469) (lf 783709901133381648) (lf 3557138469) (lf 3557138469)) (node (lf 532543) (lf 1080962874132201524) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 9002839845076273135624) (lf 15906676933) (lf 15906676933))) (node (node (lf 4899086345) (lf 3178857) (lf 4899086345) (lf 4899086345)) (node (lf 11068532865973856010252) (lf 6420169582758764707864) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874311) (lf 16845488142) (lf 57729796874311) (lf 57729796874311)) (node (lf 132507192090799) (lf 828759098391986196) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013723795) (lf 117653516083216) (lf 12013723795) (lf 12013723795)) (node (lf 8929043885775664726162) (lf 6715389547731715719196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14161584277) (lf 828752501791981604) (lf 14161584277) (lf 14161584277)) (node (lf 16577880247) (lf 135253084520516) (lf 16577880247) (lf 16577880247))) (node (node (lf 48929945346057) (lf 810742494416699427) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558553) (lf 963857187447832606) (lf 35737953558553) (lf 35737953558553)) (node (lf 794717) (lf 140751447654427) (lf 794717) (lf 794717)) (node (lf 3547567) (lf 1153049059096592422) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 3154436103) (lf 1008892084880637968) (lf 3154436103) (lf 3154436103)) (node (lf 1441187619047702584) (lf 1080969471201968192) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040927463) (lf 1153051256106614792) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944059559947) (lf 3408241) (lf 15944059559947) (lf 15944059559947)) (node (lf 8707709976289488437388) (lf 8855148807692109463576) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99135164195684672269221896) (lf 10066550806) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 141303419363565) (lf 9076536757075279380502) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10537345173) (lf 878307490654584856) (lf 10537345173) (lf 10537345173)) (node (lf 99517816152213) (lf 7896017197248293535772) (lf 99517816152213) (lf 99517816152213)) (node (lf 65427317907479) (lf 1130534359494672422) (lf 65427317907479) (lf 65427317907479)) (node (lf 17248985273) (lf 134154915053656) (lf 17248985273) (lf 17248985273))) (node (node (lf 101715094446217) (lf 1008901984982138926) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 8264952087519248678956) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 1130537662727225452) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 140751985311832) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3244363) (lf 11074117765) (lf 11074117765)) (node (lf 7046750245) (lf 963864884028997648) (lf 7046750245) (lf 7046750245)) (node (lf 565315) (lf 738675560167014408) (lf 565315) (lf 565315)) (node (lf 131957033582820) (lf 140749300662284) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 6715425574329711493144) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966988943) (lf 11140382747) (lf 14966988943) (lf 14966988943)) (node (lf 132506789224625) (lf 134151425392676) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 47830836371475) (lf 810733698323603484) (lf 47830836371475) (lf 47830836371475)) (node (lf 31339772796951) (lf 8855401011470265925660) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076770979996205891734) (lf 1130511270958104632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7852630109) (lf 1153012775078117412) (lf 7852630109) (lf 7852630109))) (node (node (lf 1269899) (lf 1008906378532118582) (lf 1269899) (lf 1269899)) (node (lf 1564843) (lf 8855446056262632734764) (lf 1564843) (lf 1564843)) (node (lf 843843) (lf 91268592222216) (lf 843843) (lf 843843)) (node (lf 3490079) (lf 1153052358839484472) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 9597689991) (lf 9597689991)) (node (lf 90068884478223274941366282) (lf 100060390408208) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630279) (lf 1130533257969762312) (lf 1630279) (lf 1630279)) (node (lf 16175177963) (lf 7305649321597894688782) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745353871) (lf 3539327) (lf 11745353871) (lf 11745353871)) (node (lf 1080969475564880044) (lf 1008889885857742872) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1513271052884049936) (lf 14496235547) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 1675403390463279156) (lf 15570698344) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118209782145171) (lf 1080971123422527516) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 8855220868584682405918) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272279) (lf 1130522266879852612) (lf 15101272279) (lf 15101272279)) (node (lf 141303419248833) (lf 1153040262869221412) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10551960982613777399822) (lf 117660831105096) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4094074909) (lf 963865983540854830) (lf 4094074909) (lf 4094074909)) (node (lf 1597603) (lf 792724803009429512) (lf 1597603) (lf 1597603)) (node (lf 3391789) (lf 1153040265150922822) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 6778429477) (lf 83567715745808) (lf 6778429477) (lf 6778429477)) (node (lf 4228243487) (lf 864791188845625398) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 7969876220142187741192) (lf 1892455) (lf 1892455))) (node (node (lf 83572078723204) (lf 3178861) (lf 83572078723204) (lf 83572078723204)) (node (lf 95119232770189) (lf 702645109585575960) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259986953) (lf 1044920335231418382) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 1153035863748902932) (lf 16040943791) (lf 16040943791))) (node (node (lf 29139004465171) (lf 123158389325840) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864371) (lf 8264916049926136627228) (lf 64325255864371) (lf 64325255864371)) (node (lf 134154915823812) (lf 140748495478820) (lf 134154915823812) (lf 134154915823812)) (node (lf 1112522164304265398) (lf 127556637229126) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 48932092846101) (lf 963864884029186092) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825639449) (lf 8855401012569777553438) (lf 3825639449) (lf 3825639449)) (node (lf 6510338135) (lf 1130533263338471512) (lf 6510338135) (lf 6510338135)) (node (lf 3178765) (lf 140749837828152) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3260741) (lf 4630585349) (lf 4630585349)) (node (lf 30239724199943) (lf 810734797835190288) (lf 30239724199943) (lf 30239724199943)) (node (lf 175926223011896) (lf 1008923970718318664) (lf 175926223011896) (lf 175926223011896)) (node (lf 16040911047) (lf 90169349013516) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740152582149) (lf 3195253) (lf 24740152582149) (lf 24740152582149)) (node (lf 61026049777679) (lf 7084324427007554584600) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906513093) (lf 1130494776001740822) (lf 15906513093) (lf 15906513093)) (node (lf 132507192074417) (lf 140749300744214) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 99516339626117) (lf 1008889885857439768) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702591025317) (lf 819740898920677404) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 101166881374235) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17248887001) (lf 17181769832) (lf 17248887001) (lf 17248887001))) (node (node (lf 972861642219094152) (lf 1080971124630487086) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499739) (lf 7896026213243641315372) (lf 499739) (lf 499739)) (node (lf 1585320401457348688) (lf 76974940848136) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408153) (lf 140753461706862) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221798021) (lf 3277139) (lf 13221798021) (lf 13221798021)) (node (lf 3825508361) (lf 819750793317302288) (lf 3825508361) (lf 3825508361)) (node (lf 1614019) (lf 138000521560072) (lf 1614019) (lf 1614019)) (node (lf 7315742763) (lf 9076842996352382992396) (lf 7315742763) (lf 7315742763))) (node (node (lf 25839664226311) (lf 3391869) (lf 25839664226311) (lf 25839664226311)) (node (lf 131404458745999) (lf 8264952076524132401176) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040845455) (lf 1441947) (lf 16040845455) (lf 16040845455)) (node (lf 9445818464107209818288) (lf 101166210285606) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 84023517546404981246148614) (lf 878307490923020316) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424767508503) (lf 6715389548831227346974) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348809) (lf 1044936279022436408) (lf 53332287348809) (lf 53332287348809)) (node (lf 208914994659388) (lf 7969822192339821985828) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 10478164998020038606860) (lf 107215269199936) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 7896017207143898185774) (lf 1466523) (lf 1466523)) (node (lf 1892581) (lf 108860778528776) (lf 1892581) (lf 1892581)) (node (lf 3326245) (lf 8560181070686570725444) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134610055) (lf 3440993) (lf 10134610055) (lf 10134610055)) (node (lf 11745452171) (lf 105557948629008) (lf 11745452171) (lf 11745452171)) (node (lf 12027736542807803314182) (lf 1130537656016338952) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 132507057823917) (lf 1044931880103510030) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 44531361898505) (lf 85766403489808) (lf 44531361898505) (lf 44531361898505)) (node (lf 131954281685164) (lf 8855446045267516456984) (lf 131954281685164) (lf 131954281685164)) (node (lf 16175079633) (lf 16846225512) (lf 16175079633) (lf 16175079633)) (node (lf 2007269) (lf 2097328) (lf 2007269) (lf 2007269))) (node (node (lf 118209782145159) (lf 810734798842003486) (lf 118209782145159) (lf 118209782145159)) (node (lf 135801968320663) (lf 7896017198347805163550) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272217) (lf 1130534361507938372) (lf 15101272217) (lf 15101272217)) (node (lf 3195139) (lf 1153055656032239652) (lf 3195139) (lf 3195139))) (node (node (lf 999903581552459926) (lf 1008923970718318627) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 499741) (lf 8855401021365870575662) (lf 499741) (lf 499741)) (node (lf 7852597349) (lf 8560036922513145774088) (lf 7852597349) (lf 7852597349)) (node (lf 3359023) (lf 1153055658985029712) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 711654505045000208) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 963870381587365942) (lf 12953575599) (lf 12953575599)) (node (lf 7047274535) (lf 7969885227341442498568) (lf 7047274535) (lf 7047274535))) (node (node (lf 10201669764) (lf 3309933) (lf 10201669764) (lf 10201669764)) (node (lf 130304007577741) (lf 6346391613663047041048) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333745221) (lf 16845537300) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856946281) (lf 11812388886) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 86321931657363) (lf 711652308504789016) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339638464533) (lf 7084333436405832597532) (lf 31339638464533) (lf 31339638464533)) (node (lf 134154915709076) (lf 1130504672680280102) (lf 134154915709076) (lf 134154915709076)) (node (lf 17249001705) (lf 127557308317776) (lf 17249001705) (lf 17249001705))) (node (node (lf 10330573028832560988180) (lf 1008913530458210348) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717107974297) (lf 7084333445201925619756) (lf 101717107974297) (lf 101717107974297)) (node (lf 6376054815) (lf 140754334449752) (lf 6376054815) (lf 6376054815)) (node (lf 3244303) (lf 140750643134532) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3211591) (lf 2483200005) (lf 2483200005)) (node (lf 127005875364007) (lf 963857187447488528) (lf 127005875364007) (lf 127005875364007)) (node (lf 141300197728433) (lf 137999715434523) (lf 141300197728433) (lf 141300197728433)) (node (lf 15503777959) (lf 127552744914956) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049483) (lf 3342709) (lf 95118293049483) (lf 95118293049483)) (node (lf 11142328842320922066958) (lf 8855211858086892765208) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15839396036) (lf 1130522263792844822) (lf 15839396036) (lf 15839396036)) (node (lf 141303419347177) (lf 91270471270436) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6641530511650192507012) (lf 1080947480969371672) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 6936804533563976614036) (lf 864776895194464284) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 138002669371472) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153056760913527000) (lf 17181818990) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 972878684850651272) (lf 1008905279020367907) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 417835) (lf 7896071249239915102252) (lf 417835) (lf 417835)) (node (lf 141302345490649) (lf 792711608869699592) (lf 141302345490649) (lf 141302345490649)) (node (lf 3440925) (lf 1153029269094957112) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 2617319431) (lf 2617319431)) (node (lf 1333096278577676296) (lf 1008901980485435408) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 1459221259681833026) (lf 1130511267736879112) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1126030764565946538) (lf 91268994875406) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 9961448974183116652550) (lf 3506557) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 8781505959783715651726) (lf 7896026202248525037592) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130856783577230) (lf 13153894427) (lf 130856783577230) (lf 130856783577230)) (node (lf 7852679219) (lf 127554489745446) (lf 7852679219) (lf 7852679219))) (node (node (lf 87421443301511) (lf 963856087935901724) (lf 87421443301511) (lf 87421443301511)) (node (lf 93694038668630720082395158) (lf 8264916051025648255006) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549291054346977352) (lf 1130534360702631992) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 7986864191) (lf 7305793448880598712356) (lf 7986864191) (lf 7986864191))) (node (node (lf 103364630364300) (lf 1008911876090232867) (lf 103364630364300) (lf 103364630364300)) (node (lf 2056347) (lf 819750794525327406) (lf 2056347) (lf 2056347)) (node (lf 1876131) (lf 135249057988616) (lf 1876131) (lf 1876131)) (node (lf 3408169) (lf 8560262135479863541828) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 13355901063) (lf 13355901063)) (node (lf 24741897609229) (lf 117653516124176) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430036103) (lf 140754333794312) (lf 14430036103) (lf 14430036103)) (node (lf 1957999) (lf 90169885884436) (lf 1957999) (lf 1957999))) (node (node (lf 1225023080250851336) (lf 107213926793232) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 7717953587) (lf 6715326497336932417564) (lf 7717953587) (lf 7717953587)) (node (lf 1990867) (lf 16846323828) (lf 1990867) (lf 1990867)) (node (lf 2023543) (lf 129754720993336) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 107212987498526) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 819741998432305182) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778267) (lf 972886381565771846) (lf 778267) (lf 778267)) (node (lf 3285391) (lf 140749300875302) (lf 3285391) (lf 3285391))) (node (node (lf 319523) (lf 1080981565829988419) (lf 319523) (lf 319523)) (node (lf 12685058221) (lf 8264961099116549947444) (lf 12685058221) (lf 12685058221)) (node (lf 7315693637) (lf 936845488643768328) (lf 7315693637) (lf 7315693637)) (lf 3506479))))) (node (node (node (node (node (lf 155659) (lf 3473717) (lf 155659) (lf 155659)) (node (lf 1400995) (lf 702645106632753168) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 8855301945472603127860) (lf 4362592311) (lf 4362592311)) (node (lf 15638241477) (lf 140749300629512) (lf 15638241477) (lf 15638241477))) (node (node (lf 13745036271621) (lf 3309923) (lf 13745036271621) (lf 13745036271621)) (node (lf 11068532865973856059428) (lf 1080987063388209168) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729259987013) (lf 1130533258238197772) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927727) (lf 135249863294996) (lf 7449927727) (lf 7449927727))) (node (node (lf 5570224147) (lf 4832124944) (lf 5570224147) (lf 5570224147)) (node (lf 12282388627) (lf 8855148809891132719132) (lf 12282388627) (lf 12282388627)) (node (lf 14564352197) (lf 2097403) (lf 14564352197) (lf 14564352197)) (node (lf 7986667575) (lf 114362363281476) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759301653) (lf 1080950779503992862) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655861) (lf 7896071241543333707806) (lf 3825655861) (lf 3825655861)) (node (lf 2056403) (lf 140754334302278) (lf 2056403) (lf 2056403)) (node (lf 3449251) (lf 1153035864956862502) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3440961) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 864776894657298448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 864796144030826654) (lf 8855446061760190873654) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7986798631) (lf 8560262102494514708488) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476787339) (lf 3260783) (lf 11476787339) (lf 11476787339)) (node (lf 8707655931444491223180) (lf 711652308840333336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874249) (lf 1130531059751780372) (lf 57729796874249) (lf 57729796874249)) (node (lf 1657386792662171728) (lf 17181098006) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 12147925139) (lf 810731500307120152) (lf 12147925139) (lf 12147925139)) (node (lf 93091568025198314593337380) (lf 6715425576528734748700) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 1044926383417786406) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577667257) (lf 17181573200) (lf 16577667257) (lf 16577667257))) (node (node (lf 119307280507029) (lf 963865983540813870) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288703129) (lf 7084360466799689891884) (lf 106115288703129) (lf 106115288703129)) (node (lf 1827031) (lf 1108013062084804712) (lf 1827031) (lf 1827031)) (node (lf 3178773) (lf 140751448440912) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 819749693805658128) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1153027620231151792) (lf 698140414741495816) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 13282160193960349040712) (lf 9076545758776975998988) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11610988677) (lf 3277175) (lf 11610988677) (lf 11610988677)) (node (lf 97318524477583) (lf 7895990173451506008088) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730823) (lf 11006148635) (lf 16040730823) (lf 16040730823)) (node (lf 132507057660081) (lf 118758262374436) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 47830836387863) (lf 878296495806578716) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 1008892084880998428) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 17181311003) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153055660596461752) (lf 6789149506826970382372) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1286299) (lf 963877534855512118) (lf 1286299) (lf 1286299)) (node (lf 1548443) (lf 1080958476085690412) (lf 1548443) (lf 1548443)) (node (lf 140752589668560) (lf 6789077433839769534472) (lf 140752589668560) (lf 140752589668560)) (node (lf 3408159) (lf 1153040264211398712) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3359067) (lf 2617434119) (lf 2617434119)) (node (lf 3154485291) (lf 963869282075574288) (lf 3154485291) (lf 3154485291)) (node (lf 1876165) (lf 1130522262853320712) (lf 1876165) (lf 1876165)) (node (lf 7584194605) (lf 135249460641806) (lf 7584194605) (lf 7584194605))) (node (node (lf 96217938911367) (lf 3441023) (lf 96217938911367) (lf 96217938911367)) (node (lf 132504104607919) (lf 8265006119719660945432) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843385361) (lf 16845946950) (lf 62127843385361) (lf 62127843385361)) (node (lf 2007157) (lf 13154779204) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 1008913529384468508) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730988573316399126) (lf 783713201413275678) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272279) (lf 1130512371275055172) (lf 15101272279) (lf 15101272279)) (node (lf 17248952545) (lf 1153030367264423972) (lf 17248952545) (lf 17248952545))) (node (node (lf 10551816850382935736334) (lf 1080971125838446656) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362575901) (lf 7896071250339426730030) (lf 4362575901) (lf 4362575901)) (node (lf 1990891) (lf 7969732104954111623176) (lf 1990891) (lf 1990891)) (node (lf 3309867) (lf 7969930297422576746566) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020201989) (lf 810731499300257808) (lf 3020201989) (lf 3020201989)) (node (lf 4228309039) (lf 8265105214304626065460) (lf 4228309039) (lf 4228309039)) (node (lf 15906676901) (lf 1153022668803866632) (lf 15906676901) (lf 15906676901))) (node (node (lf 4899151881) (lf 3211625) (lf 4899151881) (lf 4899151881)) (node (lf 97318390292645) (lf 6641530511643681980440) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453641) (lf 738675560569667598) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194343) (lf 140749300727828) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161207443) (lf 117660831105040) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 7084324429206577840156) (lf 1482805) (lf 1482805)) (node (lf 16443449541) (lf 1044925283906158628) (lf 16443449541) (lf 16443449541)) (node (lf 16577781975) (lf 17181474884) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846103) (lf 878307491996762156) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825655833) (lf 1008893184392626206) (lf 3825655833) (lf 3825655833)) (node (lf 6510321693) (lf 140754334384208) (lf 6510321693) (lf 6510321693)) (node (lf 3178761) (lf 1153051258119880742) (lf 3178761) (lf 3178761)))) (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (node (lf 6912598055) (lf 1080949679992307728) (lf 6912598055) (lf 6912598055)) (node (lf 1441187619047702584) (lf 8265105220901695832128) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577798375) (lf 1153055654153191432) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740152582155) (lf 3457393) (lf 24740152582155) (lf 24740152582155)) (node (lf 1433647) (lf 6420241640352802766872) (lf 1433647) (lf 1433647)) (node (lf 99135754491495030974873608) (lf 10403102742) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 132507192107185) (lf 1153011674626949142) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 99516071190661) (lf 83567716098072) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573477) (lf 8264952078723155656732) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 1130537658029604902) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443580633) (lf 135254426697816) (lf 16443580633) (lf 16443580633))) (node (node (lf 119307280490633) (lf 1008901980485607470) (lf 119307280490633) (lf 119307280490633)) (node (lf 864792845495992472) (lf 8855247897879028072492) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12986944728738600517712) (lf 140754334613612) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277079) (lf 140753059053672) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 13221601413) (lf 13221601413)) (node (lf 3825524745) (lf 1008900880973791248) (lf 3825524745) (lf 3825524745)) (node (lf 581699) (lf 1130493675550572552) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 8781478918390379118604) (lf 1925227) (lf 1925227))) (node (node (lf 17043571204107) (lf 3187075) (lf 17043571204107) (lf 17043571204107)) (node (lf 96218744414351) (lf 7084360455804573614104) (lf 96218744414351) (lf 96218744414351)) (node (lf 16040730767) (lf 11141341222) (lf 16040730767) (lf 16040730767)) (node (lf 141303419117745) (lf 135250937036836) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 30238650327047) (lf 810733699330375708) (lf 30238650327047) (lf 30238650327047)) (node (lf 65424767508531) (lf 8855446047466539712540) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002144061472918) (lf 1130512370469748792) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7852630077) (lf 828759099465728036) (lf 7852630077) (lf 7852630077))) (node (node (lf 1286173) (lf 1008913531129298998) (lf 1286173) (lf 1286173)) (node (lf 1564827) (lf 6715425586424339398702) (lf 1564827) (lf 1564827)) (node (lf 876611) (lf 11812274184) (lf 876611) (lf 876611)) (node (lf 3522847) (lf 1153055657374416952) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 11745468587) (lf 963870381587218448) (lf 11745468587) (lf 11745468587)) (node (lf 56630687899719) (lf 1071941932593037320) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507057873069) (lf 7969732108252646506510) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 783713206178758790) (lf 131954482479139) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131953275027628) (lf 1080947480969412632) (lf 131953275027628) (lf 131953275027628)) (node (lf 1843409) (lf 14496784472) (lf 1843409) (lf 1843409)) (node (lf 2007283) (lf 15973351534) (lf 2007283) (lf 2007283))) (node (node (lf 100615985488007) (lf 878296495940796446) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669479) (lf 6715425577628246376478) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384921) (lf 1044942876092203076) (lf 14564384921) (lf 14564384921)) (node (lf 141303352131776) (lf 1153049058962374692) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 86441664369572064459407374) (lf 123151745351747) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 499765) (lf 1008901980485648430) (lf 499765) (lf 499765)) (node (lf 8929278100447367282850) (lf 6789149491433807593480) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440941) (lf 1153051260267364422) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 963853888912556048) (lf 55528894341157) (lf 55528894341157)) (node (lf 516143) (lf 7896071254737473241142) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 8560172030501967134728) (lf 7449944167) (lf 7449944167))) (node (node (lf 9195012228) (lf 3195245) (lf 9195012228) (lf 9195012228)) (node (lf 103915728511141) (lf 7895909108658213191704) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933703852101) (lf 1130531059349127182) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911023) (lf 1153040261795479572) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004497941) (lf 131948911812624) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 8855211860285916020764) (lf 29140480991253) (lf 29140480991253)) (node (lf 118761350267028) (lf 140754334023716) (lf 118761350267028) (lf 118761350267028)) (node (lf 17249001717) (lf 135253218738246) (lf 17249001717) (lf 17249001717))) (node (node (lf 48932092846089) (lf 1008900880973791267) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362543129) (lf 8855446048566051340318) (lf 4362543129) (lf 4362543129)) (node (lf 794719) (lf 1130534362850115672) (lf 794719) (lf 794719)) (node (lf 3244301) (lf 891820490170613828) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3293509) (lf 1409392645) (lf 1409392645)) (node (lf 56628540203047) (lf 819741997224149008) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691389105) (lf 1080981565829988424) (lf 106115691389105) (lf 106115691389105)) (node (lf 16040911015) (lf 91268860657676) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957921293) (lf 3228021) (lf 24740957921293) (lf 24740957921293)) (node (lf 61027123585039) (lf 774702703623634968) (lf 61027123585039) (lf 61027123585039)) (node (lf 14027366541) (lf 138000521674774) (lf 14027366541) (lf 14027366541)) (node (lf 141303419363537) (lf 1153022669743390742) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10537312389) (lf 1008889885857701912) (lf 10537312389) (lf 10537312389)) (node (lf 134702591025301) (lf 7896026204447548293148) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038389123694614) (lf 138001058758712) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248886969) (lf 135255768875116) (lf 17248886969) (lf 17248886969))) (node (node (lf 972878684850667668) (lf 878307492533633076) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 516147) (lf 8264961094718503436332) (lf 516147) (lf 516147)) (node (lf 1585320401457315920) (lf 9076428662987640897544) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424537) (lf 140753864360052) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 7046897701) (lf 864786790262095888) (lf 7046897701) (lf 7046897701)) (node (lf 1630403) (lf 828747552714588168) (lf 1630403) (lf 1630403)) (node (lf 7449960523) (lf 6789077437138304417806) (lf 7449960523) (lf 7449960523))) (node (node (lf 25840603766799) (lf 3416479) (lf 25840603766799) (lf 25840603766799)) (node (lf 7010555477762724118670) (lf 8855247886883911794712) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130856783577286) (lf 2056368) (lf 130856783577286) (lf 130856783577286)) (node (lf 9445818464106941382832) (lf 107763280150566) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 87421443301523) (lf 85766739091484) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633258023) (lf 7084324430306089467934) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348761) (lf 1130531062167699512) (lf 53332287348761) (lf 53332287348761)) (node (lf 208914457788476) (lf 8560118002699601379364) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 85837127663780156267462668) (lf 963875879145439267) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 8264952088618760306734) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 114358336749576) (lf 1925349) (lf 1925349)) (node (lf 3162407) (lf 1153030369411907652) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (node (lf 15772016811) (lf 963875879145439248) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 1107970729612066824) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177901) (lf 1153022669206519822) (lf 16175177901) (lf 16175177901))) (node (node (lf 44531361882121) (lf 107212852920336) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 6346391615862070296604) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 15838961772) (lf 1728595) (lf 1728595)) (node (lf 16443547829) (lf 114361557975096) (lf 16443547829) (lf 16443547829))) (node (node (lf 6715326495144419672198) (lf 864777994370547742) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 8264952079822667284510) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 1130537660042870852) (lf 778333) (lf 778333)) (node (lf 3219847) (lf 828759099599945766) (lf 3219847) (lf 3219847))) (node (node (lf 999903581552459918) (lf 1008923970718318659) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559221) (lf 8855446057362144362542) (lf 12953559221) (lf 12953559221)) (node (lf 7047258181) (lf 1153012773199069192) (lf 7047258181) (lf 7047258181)) (node (lf 3408175) (lf 1153051261475323992) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 1335431) (lf 1335431)) (node (lf 810742502000967812) (lf 774704900767711248) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575583) (lf 1008906378532159542) (lf 12953575583) (lf 12953575583)) (node (lf 7986864231) (lf 8560181037701221892104) (lf 7986864231) (lf 7986864231))) (node (node (lf 1006739467) (lf 3342701) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 6420178589958019465240) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166948361) (lf 1130494775867523092) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856946257) (lf 101165136543766) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516071190675) (lf 774702701744513048) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864357) (lf 783712101901647900) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 1130511269750145062) (lf 1761367) (lf 1761367)) (node (lf 17249001689) (lf 129756331606096) (lf 17249001689) (lf 17249001689))) (node (node (lf 10330573028832560988168) (lf 810743593928343587) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12416639157) (lf 783720897994670124) (lf 12416639157) (lf 12416639157)) (node (lf 778271) (lf 1130533264412213352) (lf 778271) (lf 778271)) (node (lf 3293455) (lf 936857585956028486) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 1008893184392282128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 141300197695665) (lf 138004279394331) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266164902) (lf 135249326424076) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10537246859) (lf 3162487) (lf 10537246859) (lf 10537246859)) (node (lf 11142328850567594852366) (lf 6641611576436974796824) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13960249484) (lf 1044920335768289302) (lf 13960249484) (lf 13960249484)) (node (lf 132507057856721) (lf 11812503588) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 1080971123154092056) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 7896071240443822080028) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 138003206242392) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153056760913526968) (lf 135256305746036) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 237595) (lf 1008905279020490804) (lf 237595) (lf 237595)) (node (lf 11584834534455200006170) (lf 8265006130714777223212) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 141302345490641) (lf 1152999579059339272) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473693) (lf 7969885253729721565240) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3178841) (lf 4764803079) (lf 4764803079)) (node (lf 1333122668064718884) (lf 1080959575597105168) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 1459205866317692932) (lf 891797947497889800) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1941613) (lf 11812323342) (lf 1941613) (lf 1941613))) (node (node (lf 9961448981879698046982) (lf 3539325) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8781505959783715618958) (lf 8264961083723387158552) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130856783495310) (lf 13154607172) (lf 130856783495310) (lf 130856783495310)) (node (lf 7986896947) (lf 129753513033766) (lf 7986896947) (lf 7986896947))) (node (node (lf 100615985504407) (lf 963856087936163868) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730989123407855654) (lf 8855211861385427648542) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549291054346977304) (lf 1130537659237564472) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 210014640652350) (lf 1153029267752779812) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 846763051944411276) (lf 1008911880586788928) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9224227824150015983770) (lf 7896026214343152943150) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925351) (lf 17180983304) (lf 1925351) (lf 1925351)) (node (lf 3424553) (lf 1153040265016705092) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964965) (lf 123151745351696) (lf 59926403964965) (lf 59926403964965)) (node (lf 15503777927) (lf 1130494775330652172) (lf 15503777927) (lf 15503777927)) (node (lf 7584211051) (lf 11812372500) (lf 7584211051) (lf 7584211051))) (node (node (lf 1225023080250834952) (lf 95660598910992) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 92487031301390908245950482) (lf 7084261378811794538524) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728659) (lf 16510050422) (lf 1728659) (lf 1728659)) (node (lf 7986896983) (lf 130854232637496) (lf 7986896983) (lf 7986896983))) (node (node (lf 7896026205551489900678) (lf 963857187447529502) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653869361651826838) (lf 7896026205547059920926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12765570287955020955674) (lf 1130522267014070342) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3293443) (lf 8560118003799113007142) (lf 3293443) (lf 3293443))) (node (node (lf 352291) (lf 1080981571400237142) (lf 352291) (lf 352291)) (node (lf 12685058205) (lf 8855256909476329340980) (lf 12685058205) (lf 12685058205)) (node (lf 7852564549) (lf 972874285662797832) (lf 7852564549) (lf 7852564549)) (lf 3277107))))) (node (node (node (node (node (lf 548875) (lf 3506485) (lf 548875) (lf 548875)) (node (lf 1466531) (lf 711652306021711888) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 963869282075738164) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 7305739390291907379208) (lf 15638241445) (lf 15638241445))) (node (node (lf 1677860873) (lf 3342691) (lf 1677860873) (lf 1677860873)) (node (lf 11068532857727317475340) (lf 5829873772398985314328) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 40136939708425) (lf 140754333827084) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503521126143666995246) (lf 17181081620) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10134659219) (lf 13086818320) (lf 10134659219) (lf 10134659219)) (node (lf 16308953267) (lf 6420241642551826022428) (lf 16308953267) (lf 16308953267)) (node (lf 16443449555) (lf 747687708499165220) (lf 16443449555) (lf 16443449555)) (node (lf 13798700558169410289718) (lf 118760409858116) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 48929945346069) (lf 1080971123556745246) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339772813337) (lf 8265006123018195828766) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728667) (lf 1044949473161969744) (lf 1728667) (lf 1728667)) (node (lf 3482023) (lf 8560262118987189125158) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3473729) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 85766739034128) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 963875879145504832) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 1153040260990173192) (lf 6912794663) (lf 6912794663))) (node (node (lf 765696608578928779) (lf 3285391) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 8707709976289488486540) (lf 7895918115857467949080) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333745161) (lf 1130533258775068692) (lf 57730333745161) (lf 57730333745161)) (node (lf 1657386792662138960) (lf 7305649325995941199894) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 86321931657349) (lf 819738699561877528) (lf 86321931657349) (lf 86321931657349)) (node (lf 93091568025198314593337364) (lf 7084360458003596869660) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 1130531060959739942) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248985321) (lf 127557845188696) (lf 17248985321) (lf 17248985321))) (node (node (lf 101715094462601) (lf 963877534318641198) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526453) (lf 810742495758942252) (lf 12953526453) (lf 12953526453)) (node (lf 14967038111) (lf 1130538761970434152) (lf 14967038111) (lf 14967038111)) (node (lf 3277077) (lf 1044953872617767000) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (node (lf 3825524773) (lf 864785690750451728) (lf 3825524773) (lf 3825524773)) (node (lf 1153027620231119024) (lf 10402988040) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16175145191) (lf 936845488912203788) (lf 16175145191) (lf 16175145191))) (node (node (lf 11611119757) (lf 3309943) (lf 11611119757) (lf 11611119757)) (node (lf 131403519221927) (lf 8264925054926368129048) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027382927) (lf 11007123492) (lf 14027382927) (lf 14027382927)) (node (lf 141303419314385) (lf 127554355527716) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 47832447000599) (lf 783712101566103580) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 1080949679992668188) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 17181925552) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056435) (lf 7969741127546529169444) (lf 2056435) (lf 2056435))) (node (node (lf 1302683) (lf 1008906378532012067) (lf 1302683) (lf 1302683)) (node (lf 2056381) (lf 8265105209906579554348) (lf 2056381) (lf 2056381)) (node (lf 942181) (lf 1153003977105915912) (lf 942181) (lf 942181)) (node (lf 3440927) (lf 1153049060304551992) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3391835) (lf 4764917767) (lf 4764917767)) (node (lf 3154468875) (lf 1008905279020367888) (lf 3154468875) (lf 3154468875)) (node (lf 1613957) (lf 1044920334828765192) (lf 1613957) (lf 1613957)) (node (lf 7315693613) (lf 17181032462) (lf 7315693613) (lf 7315693613))) (node (node (lf 10671480967) (lf 3473791) (lf 10671480967) (lf 10671480967)) (node (lf 132504104607917) (lf 8855301930079440338968) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192721) (lf 13959913552) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679221) (lf 13960085584) (lf 7852679221) (lf 7852679221))) (node (node (lf 100615985488019) (lf 1080949679992365084) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957927) (lf 7895990176750040891422) (lf 101717107957927) (lf 101717107957927)) (node (lf 1777879) (lf 1130517868833275972) (lf 1777879) (lf 1777879)) (node (lf 17248952513) (lf 8560262117887677497380) (lf 17248952513) (lf 17248952513))) (node (node (lf 10551960965571011592206) (lf 117653516124195) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 532541) (lf 8265006131814288850990) (lf 532541) (lf 532541)) (node (lf 1925315) (lf 8560027915313891016712) (lf 1925315) (lf 1925315)) (node (lf 3326251) (lf 1153035867104346182) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 1106053) (lf 1106053)) (node (lf 6778363941) (lf 819738698689216528) (lf 6778363941) (lf 6778363941)) (node (lf 4228309023) (lf 8855401024664405458996) (lf 4228309023) (lf 4228309023)) (node (lf 16443547813) (lf 7305793433487435923464) (lf 16443547813) (lf 16443547813))) (node (node (lf 79791760533807327459983364) (lf 3228009) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 6715317487938654404632) (lf 97318390292621) (lf 97318390292621)) (node (lf 57730333745223) (lf 828747553117241358) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507192058031) (lf 7674674278363839266836) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7748434236364146507923) (lf 123151745048592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 774704902646890524) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564237461) (lf 1130537657895387172) (lf 14564237461) (lf 14564237461)) (node (lf 16577781943) (lf 114362497499206) (lf 16577781943) (lf 16577781943))) (node (node (lf 31337759285257) (lf 107213927022636) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543157) (lf 1080950779504295966) (lf 4362543157) (lf 4362543157)) (node (lf 761885) (lf 1044953871208480856) (lf 761885) (lf 761885)) (node (lf 3211529) (lf 1153055656166457382) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 3691307015) (lf 774706000279355408) (lf 3691307015) (lf 3691307015)) (node (lf 175926223028284) (lf 8855401031261475225664) (lf 175926223028284) (lf 175926223028284)) (node (lf 15638257863) (lf 78074720927756) (lf 15638257863) (lf 15638257863))) (node (node (lf 24740957888523) (lf 3482023) (lf 24740957888523) (lf 24740957888523)) (node (lf 61026049810471) (lf 6641602569237720039448) (lf 61026049810471) (lf 61026049810471)) (node (lf 99135754527527676485861384) (lf 16845553686) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 141303419363561) (lf 972874286602321942) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10268876933) (lf 107212584845336) (lf 10268876933) (lf 10268876933)) (node (lf 103916265447589) (lf 8855247889082935050268) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038939215151174) (lf 1130538757541249062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443580601) (lf 17181638744) (lf 16443580601) (lf 16443580601))) (node (node (lf 119309428007049) (lf 1008913530592428078) (lf 119309428007049) (lf 119309428007049)) (node (lf 516157) (lf 7084369473998944649260) (lf 516157) (lf 516157)) (node (lf 12986944728738600517712) (lf 140754334629998) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326231) (lf 140753327489132) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 11074183301) (lf 11074183301)) (node (lf 7046897703) (lf 1080958476085461008) (lf 7046897703) (lf 7046897703)) (node (lf 614467) (lf 747682759421771784) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 1153022669072302092) (lf 7449976939) (lf 7449976939))) (node (node (lf 25839664226315) (lf 3219847) (lf 25839664226315) (lf 25839664226315)) (node (lf 131404458746023) (lf 810731500642664472) (lf 131404458746023) (lf 131404458746023)) (node (lf 14966907023) (lf 16845684774) (lf 14966907023) (lf 14966907023)) (node (lf 9445818464107210014928) (lf 17181212708) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 47830836371463) (lf 819740898585133084) (lf 47830836371463) (lf 47830836371463)) (node (lf 31339772698647) (lf 6420241643651337650206) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 972878684984377400) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208914994790492) (lf 1044931881579905060) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10478020865789331144716) (lf 1080963977066709046) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056383) (lf 7084360467899201519662) (lf 2056383) (lf 2056383)) (node (lf 942147) (lf 101164197019656) (lf 942147) (lf 942147)) (node (lf 3178789) (lf 7674737355146901635140) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 1008906378532012048) (lf 11611234443) (lf 11611234443)) (node (lf 56630687883271) (lf 1130534357481406472) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906726061) (lf 1153011674090078222) (lf 15906726061) (lf 15906726061))) (node (node (lf 9346855575561) (lf 107212584452112) (lf 9346855575561) (lf 9346855575561)) (node (lf 1080969475564880044) (lf 8265105198911463276568) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1974481) (lf 16846094424) (lf 1974481) (lf 1974481)) (node (lf 16443662517) (lf 16376004724) (lf 16443662517) (lf 16443662517))) (node (node (lf 118208171532423) (lf 783713199668355102) (lf 118208171532423) (lf 118208171532423)) (node (lf 100617327796375) (lf 7084360459103108497438) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843417) (lf 1130531062973005892) (lf 1843417) (lf 1843417)) (node (lf 3162371) (lf 1153051257985663012) (lf 3162371) (lf 3162371))) (node (node (lf 855771350710796430) (lf 123158389325896) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094009373) (lf 1080959575597318190) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 7674593206973476683784) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 1153055658313941062) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3440955) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 1008889885857349648) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 516127) (lf 8265006136212335362102) (lf 516127) (lf 516127)) (node (lf 7986815079) (lf 1153029265873731592) (lf 7986815079) (lf 7986815079))) (node (node (lf 83572078723204) (lf 3244397) (lf 83572078723204) (lf 83572078723204)) (node (lf 97318390243469) (lf 8264843990133075312664) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874309) (lf 1130533258372415502) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080995317913796782) (lf 90170020102166) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 29139004465157) (lf 131954482479120) (lf 29139004465157) (lf 29139004465157)) (node (lf 64324987412517) (lf 6641611578635998052380) (lf 64324987412517) (lf 64324987412517)) (node (lf 134154915823764) (lf 138000521805862) (lf 134154915823764) (lf 134154915823764)) (node (lf 16577896681) (lf 17181491270) (lf 16577896681) (lf 16577896681))) (node (node (lf 10330428896601853558792) (lf 1008900885470511148) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11511056563710617616408) (lf 6641611587432091074604) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510338079) (lf 1130537661385048152) (lf 6510338079) (lf 6510338079)) (node (lf 3293453) (lf 972885283463430212) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3342661) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 864777994168942608) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197744817) (lf 1080987063388209224) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577781959) (lf 11812306956) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957888517) (lf 3277173) (lf 24740957888517) (lf 24740957888517)) (node (lf 11142112669538808283150) (lf 7895981166252251250712) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15906513037) (lf 1130504671606538262) (lf 15906513037) (lf 15906513037)) (node (lf 141303419363505) (lf 1153029266813255702) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12147990677) (lf 1008913529116033048) (lf 12147990677) (lf 12147990677)) (node (lf 103915996881045) (lf 8264961085922410414108) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748167) (lf 138001864065092) (lf 119311441748167) (lf 119311441748167)) (node (lf 17248755897) (lf 17181802604) (lf 17248755897) (lf 17248755897))) (node (node (lf 7969822186296669536392) (lf 98960878886964) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516139) (lf 8855256905078282829868) (lf 516139) (lf 516139)) (node (lf 1585320401323098192) (lf 5534662808028219293704) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375389) (lf 7305793459875714990136) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3408215) (lf 1006706695) (lf 1006706695)) (node (lf 7046733833) (lf 95662343831568) (lf 7046733833) (lf 7046733833)) (node (lf 1728707) (lf 1130504670667014152) (lf 1728707) (lf 1728707)) (node (lf 7449960491) (lf 8559964868217642598414) (lf 7449960491) (lf 7449960491))) (node (node (lf 25840603750411) (lf 3441021) (lf 25840603750411) (lf 25840603750411)) (node (lf 8781505959783715651750) (lf 7084369463003828371480) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122059750949006) (lf 12349300792) (lf 122059750949006) (lf 122059750949006)) (node (lf 9445818463007429755056) (lf 114360350015526) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 100615582834835) (lf 85766739353628) (lf 100615582834835) (lf 100615582834835)) (node (lf 65424633258007) (lf 774706002158518302) (lf 65424633258007) (lf 65424633258007)) (node (lf 48934106505241) (lf 1130533261190987832) (lf 48934106505241) (lf 48934106505241)) (node (lf 1711431637323710524) (lf 8707691955289546227748) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 86321998758028) (lf 963875879145463872) (lf 86321998758028) (lf 86321998758028)) (node (lf 1400987) (lf 8855247898978539700270) (lf 1400987) (lf 1400987)) (node (lf 1990885) (lf 118756383326216) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 7969930296323065118788) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 13355835527) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 1008911876090232848) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12027736550504384708614) (lf 1130538755527983112) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676909) (lf 1153029266276384782) (lf 15906676909) (lf 15906676909))) (node (node (lf 1224988445433233416) (lf 86865915133968) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3691421747) (lf 6420178592157042720796) (lf 3691421747) (lf 3691421747)) (node (lf 12470512451469747699730) (lf 16846258284) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2007221) (lf 118759604551736) (lf 2007221) (lf 2007221))) (node (node (lf 7895918115861830975622) (lf 878307491057238046) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925158) (lf 8855247890182446678046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 1130538759554515012) (lf 761939) (lf 761939)) (node (lf 3227907) (lf 936845490657034278) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140077751713934) (lf 1008923977362178134) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 819754093060210740) (lf 12953559213) (lf 12953559213)) (node (lf 7047258149) (lf 828759097586679816) (lf 7047258149) (lf 7047258149)) (node (lf 3440943) (lf 1153055659521900632) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 1026919682631049378) (lf 783712100156669968) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819292335) (lf 1080963973643829302) (lf 12819292335) (lf 12819292335)) (node (lf 7449927751) (lf 1153030365385375752) (lf 7449927751) (lf 7449927751))) (node (node (lf 2885787659) (lf 3162479) (lf 2885787659) (lf 2885787659)) (node (lf 130303739076749) (lf 6641539518842936737816) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 138000521658388) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856913489) (lf 108861718052886) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268876947) (lf 783709901133471768) (lf 10268876947) (lf 10268876947)) (node (lf 64325255864341) (lf 7895990175650529263644) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254355) (lf 1130512369261789222) (lf 65426915254355) (lf 65426915254355)) (node (lf 17249001657) (lf 130855843250256) (lf 17249001657) (lf 17249001657))) (node (node (lf 10330573028832560971784) (lf 878307492130979886) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719513) (lf 7895990184446622285868) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101321431) (lf 1071984265065775208) (lf 15101321431) (lf 15101321431)) (node (lf 3408145) (lf 972886382975057990) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652258) (lf 1080950779503951888) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 869299194305118384) (lf 1130480481410842632) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1908841) (lf 17181016076) (lf 1908841) (lf 1908841))) (node (node (lf 11610988683) (lf 3211639) (lf 11610988683) (lf 11610988683)) (node (lf 11142328850567594819598) (lf 6715398552731947221016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 129756332327052) (lf 1130531059885998102) (lf 129756332327052) (lf 129756332327052)) (node (lf 132507057856689) (lf 101166076067876) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 17044108140563) (lf 711654507528044572) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424759956) (lf 8265006121918684200988) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 138004279984232) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153056760913395896) (lf 17181868148) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 253979) (lf 1008913530995081268) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 8855301941074556616748) (lf 1564861) (lf 1564861)) (node (lf 141302345441489) (lf 81372987424776) (lf 141302345441489) (lf 141302345441489)) (node (lf 3490077) (lf 9002902921859335503928) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543626759) (lf 3211609) (lf 1543626759) (lf 1543626759)) (node (lf 1333122668064718856) (lf 819754091852234768) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 11953940559313576148996) (lf 1130512367248523272) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584194667) (lf 101164599672846) (lf 7584194667) (lf 7584194667))) (node (node (lf 96217938911371) (lf 3359103) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 8855256894083166552088) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 16845930564) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 135251071254566) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171548823) (lf 1008892084880695324) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855638) (lf 6641611579735509680158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549287205854838808) (lf 1130538758749208632) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 210014640521278) (lf 7969885242734605287460) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1302559) (lf 1008911876090257472) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 8264961095818015064110) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 6125057697579801018376) (lf 1990887) (lf 1990887)) (node (lf 3457321) (lf 1153051260133146692) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122313) (lf 3195235) (lf 1122313) (lf 1122313)) (node (lf 59926403964941) (lf 131948912115728) (lf 59926403964941) (lf 59926403964941)) (node (lf 1035945575395639430) (lf 828747552983023628) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211047) (lf 101165002326036) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 98959536447504) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 711654507863588892) (lf 12282405043) (lf 12282405043)) (node (lf 16309215443) (lf 16846340214) (lf 16309215443) (lf 16309215443)) (node (lf 7986896951) (lf 135252279214136) (lf 7986896951) (lf 7986896951))) (node (node (lf 7896026205551422750854) (lf 963857187447791646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 8264961087021922041886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 1044943975603830854) (lf 1827027) (lf 1827027)) (node (lf 3318163) (lf 1153022670817132582) (lf 3318163) (lf 3318163))) (node (node (lf 417827) (lf 1080987063388209187) (lf 417827) (lf 417827)) (node (lf 12684992669) (lf 864790089333997620) (lf 12684992669) (lf 12684992669)) (node (lf 6778560549) (lf 1044931879700856840) (lf 6778560549) (lf 6778560549)) (lf 3326259))))) (node (node (node (node (node (lf 286739) (lf 3359031) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 774702701744422928) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 1008905279020531764) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 8560117987306438590472) (lf 16443613413) (lf 16443613413))) (node (node (lf 40133852274697) (lf 3424615) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068532865973856059404) (lf 6346382606463792283672) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852103) (lf 10403037198) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194347) (lf 6789140490831622602772) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161191059) (lf 117653515821072) (lf 14161191059) (lf 14161191059)) (node (lf 16308920467) (lf 6641602571436743295004) (lf 16308920467) (lf 16308920467)) (node (lf 14564352149) (lf 138000521789476) (lf 14564352149) (lf 14564352149)) (node (lf 16577880279) (lf 127556503011396) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759301641) (lf 878297596391964716) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543159) (lf 8855301933377975222302) (lf 4362543159) (lf 4362543159)) (node (lf 137453853360282) (lf 1130537660848177232) (lf 137453853360282) (lf 137453853360282)) (node (lf 3514795) (lf 1153040263003439142) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3506497) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691372583) (lf 963856087935844368) (lf 3691372583) (lf 3691372583)) (node (lf 1441187619047702584) (lf 1008911876090298432) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 108203214782563847118569510) (lf 1153049057083326472) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (node (lf 8707709974640019669132) (lf 8264852997332330070040) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99135754527527676485877828) (lf 140754333892628) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1657386792527921232) (lf 7969732112650693017622) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 99516339658901) (lf 864774695835664408) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973740197) (lf 810733699665920028) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426781003799) (lf 1130533259983028262) (lf 65426781003799) (lf 65426781003799)) (node (lf 17248985305) (lf 130856380121176) (lf 17248985305) (lf 17248985305))) (node (node (lf 119307280507017) (lf 1008901980485435427) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416622745) (lf 7896017206044386557996) (lf 12416622745) (lf 12416622745)) (node (lf 1826975) (lf 140754334580840) (lf 1826975) (lf 1826975)) (node (lf 3326229) (lf 1108004267401068632) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3195211) (lf 10000375941) (lf 10000375941)) (node (lf 2617548809) (lf 94562832187408) (lf 2617548809) (lf 2617548809)) (node (lf 1153027620096901296) (lf 16845438984) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16175145189) (lf 1062946278478807052) (lf 16175145189) (lf 16175145189))) (node (node (lf 774704907278172292) (lf 3342711) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015240155279) (lf 8855220865286147522584) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040845521) (lf 16845668388) (lf 16040845521) (lf 16040845521)) (node (lf 141303419314353) (lf 129753378816036) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 30238650327059) (lf 878297595318222876) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772796967) (lf 8265105201110486532124) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571222) (lf 882806692436803640) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 8560036937906308562980) (lf 2056427) (lf 2056427))) (node (node (lf 1269907) (lf 1008906383028650038) (lf 1269907) (lf 1269907)) (node (lf 1564851) (lf 8855401020266358947884) (lf 1564851) (lf 1564851)) (node (lf 827459) (lf 90169080578056) (lf 827459) (lf 827459)) (node (lf 3473695) (lf 1153051259327840312) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 4765048839) (lf 4765048839)) (node (lf 7181033515) (lf 1080962874132037648) (lf 7181033515) (lf 7181033515)) (node (lf 15369543813) (lf 1130531058946473992) (lf 15369543813) (lf 15369543813)) (node (lf 13429734148749317144620) (lf 6789140487533087719438) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11745222791) (lf 3506559) (lf 11745222791) (lf 11745222791)) (node (lf 105564995961004) (lf 963853888912949272) (lf 105564995961004) (lf 105564995961004)) (node (lf 1513271053890756680) (lf 16846028880) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 7852564533) (lf 14496956504) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171532435) (lf 1080949679992627228) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091751) (lf 8264925058224903012382) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384921) (lf 972885282054144068) (lf 14564384921) (lf 14564384921)) (node (lf 17248821441) (lf 9076770951952484466724) (lf 17248821441) (lf 17248821441))) (node (node (lf 10551960982613777399830) (lf 117653516124227) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094074925) (lf 8855301942174068244526) (lf 4094074925) (lf 4094074925)) (node (lf 1990851) (lf 1153011673687425032) (lf 1990851) (lf 1990851)) (node (lf 3375405) (lf 8560262136579375169606) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 1138821) (lf 1138821)) (node (lf 3557072901) (lf 864774695634010128) (lf 3557072901) (lf 3557072901)) (node (lf 516151) (lf 8855446060660679245876) (lf 516151) (lf 516151)) (node (lf 15369543845) (lf 7674728314962298044424) (lf 15369543845) (lf 15369543845))) (node (node (lf 83572078723204) (lf 3309929) (lf 83572078723204) (lf 83572078723204)) (node (lf 130304007577771) (lf 7084252369413516525592) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933166964745) (lf 1130522263255973902) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194287) (lf 1153022669609173012) (lf 16175194287) (lf 16175194287))) (node (node (lf 1220629) (lf 123151745310736) (lf 1220629) (lf 1220629)) (node (lf 31339638579221) (lf 7895981168451274506268) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443285653) (lf 140748494503963) (lf 16443285653) (lf 16443285653)) (node (lf 16577650871) (lf 118760544075846) (lf 16577650871) (lf 16577650871))) (node (node (lf 48929945329673) (lf 963864884028997667) (lf 48929945329673) (lf 48929945329673)) (node (lf 35737953542169) (lf 8265105202209998159902) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826911) (lf 1130531064315183192) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 1044936280431722552) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 2483101701) (lf 2483101701)) (node (lf 6912663591) (lf 783713199668314128) (lf 6912663591) (lf 6912663591)) (node (lf 175926223028280) (lf 8855446067257749012544) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638257831) (lf 81373255860236) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944059559941) (lf 3178869) (lf 15944059559941) (lf 15944059559941)) (node (lf 61026049810447) (lf 6715389545532692463640) (lf 61026049810447) (lf 61026049810447)) (node (lf 1486246156182241290) (lf 738675561106538518) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 132507192074449) (lf 1071953478404653078) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12147957909) (lf 963853888912908312) (lf 12147957909) (lf 12147957909)) (node (lf 101716973625493) (lf 7084369465202851627036) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 140754334040102) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443449529) (lf 135255500439656) (lf 16443449529) (lf 16443449529))) (node (node (lf 828746454143238280) (lf 1080959575597105187) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499755) (lf 819749695013699628) (lf 499755) (lf 499755)) (node (lf 1585320401457348696) (lf 140754334679156) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375385) (lf 1108016362028974190) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221666949) (lf 3293521) (lf 13221666949) (lf 13221666949)) (node (lf 7046750217) (lf 810743593928343568) (lf 7046750217) (lf 7046750217)) (node (lf 680003) (lf 1130494775062216712) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 1153029266142167052) (lf 7315742795) (lf 7315742795))) (node (node (lf 17043571204103) (lf 3375485) (lf 17043571204103) (lf 17043571204103)) (node (lf 131403384938639) (lf 7896017195049270280216) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040648847) (lf 1441819) (lf 16040648847) (lf 16040648847)) (node (lf 8892402629997261095088) (lf 11812519974) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 47832447049751) (lf 864776894858919964) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508519) (lf 6641602572536254922782) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 1130522266074546232) (lf 1777753) (lf 1777753)) (node (lf 208914994790460) (lf 140749300858916) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10478164998020038606868) (lf 105557948653632) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 810743595270570030) (lf 1466539) (lf 1466539)) (node (lf 106994141370981130044981282) (lf 107761266884616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309861) (lf 7969885260326791331908) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 1080963973643681808) (lf 15772000427) (lf 15772000427)) (node (lf 12027664485213765386246) (lf 1098963530357309448) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16175177957) (lf 828759097989333006) (lf 16175177957) (lf 16175177957))) (node (node (lf 44531361898509) (lf 85764256006160) (lf 44531361898509) (lf 44531361898509)) (node (lf 131954281685166) (lf 8855401009271242670104) (lf 131954281685166) (lf 131954281685166)) (node (lf 16175079633) (lf 15570526312) (lf 16175079633) (lf 16175079633)) (node (lf 16443662517) (lf 16510222454) (lf 16443662517) (lf 16443662517))) (node (node (lf 118209782210711) (lf 878297595452440606) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642742935) (lf 810734799177547806) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777817) (lf 1130533261996294212) (lf 1777817) (lf 1777817)) (node (lf 3187075) (lf 1153052357497307172) (lf 3187075) (lf 3187075))) (node (node (lf 999886538786652302) (lf 131954482479176) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 499757) (lf 8265105211006091182126) (lf 499757) (lf 499757)) (node (lf 7315726437) (lf 7969741112153366380552) (lf 7315726437) (lf 7315726437)) (node (lf 3506477) (lf 1153040265822011472) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1138823) (lf 3473723) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 1080947480969019408) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 8855301946572114755638) (lf 12953575607) (lf 12953575607)) (node (lf 7047274567) (lf 7674737322161552801800) (lf 7047274567) (lf 7047274567))) (node (node (lf 10201669766) (lf 3260781) (lf 10201669766) (lf 10201669766)) (node (lf 130304007577765) (lf 8855139800492854706200) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120437257) (lf 9932333076) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974385) (lf 91269531746326) (lf 1974385) (lf 1974385))) (node (node (lf 10182836929063844724740) (lf 702645109250031640) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 64324987412501) (lf 6715398554930970476572) (lf 64324987412501) (lf 64324987412501)) (node (lf 134154513055892) (lf 828753601303609382) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577896633) (lf 118761215164496) (lf 16577896633) (lf 16577896633))) (node (node (lf 10330573011789929414664) (lf 1008900880973979692) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288719541) (lf 6715398563727063498796) (lf 106115288719541) (lf 106115288719541)) (node (lf 778327) (lf 1130538760896692312) (lf 778327) (lf 778327)) (node (lf 3162383) (lf 1044942877501489220) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 86866250678288) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115557171377) (lf 8855446079352376918102) (lf 106115557171377) (lf 106115557171377)) (node (lf 16577781927) (lf 114358605185036) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652990688889487364) (lf 3309941) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11142328850567594852390) (lf 8264916047727113371672) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 15906414733) (lf 1130512368188047382) (lf 15906414733) (lf 15906414733)) (node (lf 132507191877809) (lf 1153051257046138902) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12147925125) (lf 1080947480969109528) (lf 12147925125) (lf 12147925125)) (node (lf 134702322458773) (lf 8855256896282189807644) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 138001998282822) (lf 122610110881991) (lf 122610110881991)) (node (lf 15638143161) (lf 135255903092846) (lf 15638143161) (lf 15638143161))) (node (node (lf 972878684850667656) (lf 963869282075697204) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516123) (lf 864785691287486508) (lf 516123) (lf 516123)) (node (lf 123710025179345) (lf 78074452492296) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391773) (lf 9002893914660080746552) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3424599) (lf 1543577607) (lf 1543577607)) (node (lf 7046897673) (lf 963865983540641808) (lf 7046897673) (lf 7046897673)) (node (lf 1613893) (lf 882790748243132424) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 90169483231246) (lf 16040960235) (lf 16040960235))) (node (node (lf 25840603750407) (lf 3473789) (lf 25840603750407) (lf 25840603750407)) (node (lf 8781442908838841073806) (lf 819738699897421848) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130855843971214) (lf 16845832248) (lf 130855843971214) (lf 130855843971214)) (node (lf 7986913395) (lf 118758396592166) (lf 7986913395) (lf 7986913395))) (node (node (lf 118207768879251) (lf 107212853280796) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633159703) (lf 7895981169550786134046) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287234073) (lf 1071957876786708536) (lf 53332287234073) (lf 53332287234073)) (node (lf 7986864223) (lf 1153022670682914852) (lf 7986864223) (lf 7986864223))) (node (node (lf 103364630364308) (lf 963877535526600768) (lf 103364630364308) (lf 103364630364308)) (node (lf 2056363) (lf 7084369475098456277038) (lf 2056363) (lf 2056363)) (node (lf 1876163) (lf 127552476479496) (lf 1876163) (lf 1876163)) (node (lf 3375401) (lf 1153035866970128452) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 1080969471201902608) (lf 1417261) (lf 1417261)) (node (lf 15503909063) (lf 140747891343368) (lf 15503909063) (lf 15503909063)) (node (lf 1080994218402152620) (lf 1153049057485979662) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1225023080250851340) (lf 107212987154448) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 3557187603) (lf 6641539521041959993372) (lf 3557187603) (lf 3557187603)) (node (lf 1761491) (lf 16846274670) (lf 1761491) (lf 1761491)) (node (lf 16443547829) (lf 127555697705016) (lf 16443547829) (lf 16443547829))) (node (node (lf 7896026205551489900690) (lf 86866250981406) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925142) (lf 7084369466302363254814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 140754334285892) (lf 761883) (lf 761883)) (node (lf 3260675) (lf 1044931881714122790) (lf 3260675) (lf 3260675))) (node (node (lf 303139) (lf 1080981565829988387) (lf 303139) (lf 303139)) (node (lf 12953559197) (lf 7896026217641687826484) (lf 12953559197) (lf 12953559197)) (node (lf 7852630117) (lf 891809492369981448) (lf 7852630117) (lf 7852630117)) (node (lf 3457327) (lf 1153056760509939822) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204363) (lf 3375425) (lf 1204363) (lf 1204363)) (node (lf 1026915284114751620) (lf 810733698323546128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819292319) (lf 8265105215404137693238) (lf 12819292319) (lf 12819292319)) (node (lf 7449927719) (lf 7969930263337716285448) (lf 7449927719) (lf 7449927719))) (node (node (lf 5033287691) (lf 3211631) (lf 5033287691) (lf 5033287691)) (node (lf 6936768500368374268044) (lf 6715326495137909162008) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333810761) (lf 828747553519894548) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129722695761) (lf 127553416003606) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516339626131) (lf 878297595049787416) (lf 99516339626131) (lf 99516339626131)) (node (lf 64324987297813) (lf 8264925057125391384604) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587159) (lf 1130517866820010022) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577798361) (lf 134154378182736) (lf 16577798361) (lf 16577798361))) (node (node (lf 84122774184073) (lf 95662343831587) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526455) (lf 8264925065921484406828) (lf 12953526455) (lf 12953526455)) (node (lf 1843423) (lf 1130534363923857512) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 1044943977013116998) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 783720896249823248) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9445602264933595545776) (lf 698139315229851656) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7047274569) (lf 6789140486433576091660) (lf 7047274569) (lf 7047274569))) (node (node (lf 95118293049477) (lf 3228023) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524510375) (lf 7084333434206809341976) (lf 97318524510375) (lf 97318524510375)) (node (lf 15839395980) (lf 1130533258909286422) (lf 15839395980) (lf 15839395980)) (node (lf 141303419347153) (lf 108862657576996) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 47830433718291) (lf 878288799225069596) (lf 47830433718291) (lf 47830433718291)) (node (lf 9002839869819446395028) (lf 8855301932278463594524) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068439) (lf 138005085290612) (lf 135804653068439) (lf 135804653068439)) (node (lf 1108019664322756792) (lf 17181884534) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 221203) (lf 864791188510081078) (lf 221203) (lf 221203)) (node (lf 1548467) (lf 963864884029227052) (lf 1548467) (lf 1548467)) (node (lf 123709958062288) (lf 82472499068936) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522845) (lf 1153030368606601272) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3277145) (lf 2617368583) (lf 2617368583)) (node (lf 1333122668064702472) (lf 864790088797028368) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 11953940559313576148996) (lf 1130517864806744072) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742765) (lf 114358739402766) (lf 7315742765) (lf 7315742765))) (node (node (lf 10671480971) (lf 3383707) (lf 10671480971) (lf 10671480971)) (node (lf 106114751783085) (lf 864774696171208728) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192777) (lf 13288128539) (lf 62128917192777) (lf 62128917192777)) (node (lf 16309182643) (lf 17181229094) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615582834823) (lf 1008895937198424092) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104703966975552176150) (lf 6715398556030482104350) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12691792317210438467608) (lf 140754334187576) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 210014103650366) (lf 8560181053094384680996) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 34636696838159) (lf 1008913531800387648) (lf 34636696838159) (lf 34636696838159)) (node (lf 4362575925) (lf 8855256906177794457646) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 792723703497785352) (lf 1892547) (lf 1892547)) (node (lf 3162411) (lf 1153052359644790852) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13745036271623) (lf 3228003) (lf 13745036271623) (lf 13745036271623)) (node (lf 59926403915789) (lf 1008923970718318608) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453701) (lf 1044920335097200652) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584210991) (lf 118757188632596) (lf 7584210991) (lf 7584210991))) (node (node (lf 3422724115) (lf 105557613084688) (lf 3422724115) (lf 3422724115)) (node (lf 12148170899) (lf 7895918118056491204636) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 2097179) (lf 14430134419) (lf 14430134419)) (node (lf 7986798679) (lf 17181376568) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253401) (lf 1008893184392323102) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 8855256897381701435422) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 1130531063107223622) (lf 2056415) (lf 2056415)) (node (lf 3326211) (lf 1153029267886997542) (lf 3326211) (lf 3326211))) (node (node (lf 1351843) (lf 1080987066810892384) (lf 1351843) (lf 1351843)) (node (lf 864795044384964764) (lf 7896071253637961613364) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15906709733) (lf 1098975075229401096) (lf 15906709733) (lf 15906709733)) (lf 3375413))))))
set_option maxRecDepth 524288 in
private def p39674 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e30d864d0e0a22f446388cd103a21f43d685cf000e05428b1c6b10c91224e4668892a2c317ec374479791961e5a450c8c11141204646f8811077511be046878f103a20fc225846e8b8b11240c885c4a2bf06ac8ae48c5840241ea430c70f06f120be0cf80948b8b00ec2ae885d10c22334435882f118a117c2e28704a2bb010404a515b8e1e15228a4c82f119a019c8a45159807603f422f8151105a1ea646587a8a2af0aac34251558c9a199a8a9c2c3215d45462ef85e18bc2009a8a7c61d08e1453602d913aa297233443e85ce90670804120477d8efa20ca45dc705115e232c45d50e9a1d202328a4c83921ed44f689e808c86d70dac1205147889200c422f50a38342428a8a2c7b70f85450e13983daa1d343a441751418062152a89fc62f216544f63c7881d107e43da89dc44b0c4214842395139858a42ba89bc1ad012d44d683e88388a9711242fd845e8a9315242be854aa267159c85851318c4214ac239512f834e435a1bdc63500de11f21bcc379078e0dea3ccc8c10f3144b6008800d02e51eae0068174868722943d5433f86860efc19f507b80f641ea895c15d0b4a151a894c1290a29449e277859f0b8544961f283ef174505ee0bd8e7d031e3bd20bdc18d032639fa0bbc17b003205da79ecf3d224a3b141288ef6a24b095412b8ebc9e7b375c6e682531b8d3a1679e8ecd063e3a12891c1ff0092086a890c4070b2a432a88fc1050271447646b87ed915a1fb288dc60f044544662848586a22f0284063511581be009a889c10502e944462e885d30d29408681082baa21f04d419e510d814203aa885c5a30b0d41260e290490b0d4426090842e888f1064223510791d2206e1dd882b103544161ae910391c6202e464880a83e710840f941d983860762880c5a10b7d43fe27c86e09163222c46688b0a1fb080c1368026a1f7106421e50f9803617aa87bc62508e3112c23850f58896019c23948b5914a22d2879c2fd07b543c610086330bd543be2cf84d4a1db18cc036823ea1d701a405150e9919a1e32427c86b109d20de41b88cb0f15439e13582d28dbb17ac3a286dd0b0d43960fb87cf0429438e2028428a1c30f8c21550df87ca1d3a86ec5890e991176224845ca1b7232c41b50d99d763ba41248ecea1af01ac04850d5942628340a78a04a1a70fac3a750d180f61352147c28f07b5433e2cf85be814709ac05180eaa19b05742d281f4a053107c81450cba18616ba864c1bd081a05040f3485f880a217a863c3e50b121644862c5b1218710b4860c87510ee209a0f8c1c503e1111e13582df05b111160ff80430c1a0cc41104099888e0ef422240978132003404b477380d6025a3b8c00b0ee61dc285fc5b1217b1d7c85dd00d10d9416e16f905a8f6723243d950b98c0a192285bc201047d42ce10090b2a16b080431c823ea1670da412050b189ee151a857c2010c5e08fa856c0a3059603aa855c30507b542a637a873ea14f114c316847ca14b0bf41ba485f87ca10b23bcc77910be1572851c10502f1203e452880e8477080411d48b788a207fc0288026913b232c44e477d8efa22da3e8c6c905dd1e063c087d08f4f1e043d350a1804e02960e480a4a13f0b0415f83daa13b229442f509b89d612ea846c4c509860b623c4c7cb0b621e2443c47c1a11a1f0284cc67905b1425e43685b0a12b18dc12042438402090a084c10902e5424e0828172a12303a416c508f87fa075a846c8df10d9422e0998121004d422608e812d004d421e074908584d60b62841c8590b6107ce2d381c501d207ca840c2010c72090a3c9c8c10f2541de0e19076a0ff045c41887a5914a1e9244ac8c1112941f6466882ea0f718e4120485391be214a83cc7b710dd1fa646987e890b32344437485790ee21623c1c78310ad41de1fb81d88f9f20cc43587cea0eb0fd482850738aba41c641788cd10b941be40088c90f7141b641788cd111541ae33390098b9e402444850698cae19da46ec8dd0d45419e13582d4a0cb082475e50638f0e2362830c0a70cb6414246ec8dd11be229a82fc0851b9522ae09b84650a311e163c288aaa07f0fb481f505da01a233a82dc3f5087941661d1900aa0af0df41e782dca0ab03040ec5053840608141ed505184d60a92827c0c905b91f4e3e988cb105941361248ecaa09720843dbc8d30f6d1f7e81b84288edf1dbc3ef8268a093042c0f8504788aa161a822c0c3042e0a9a80bd0170d4d410e08786e30a2941063318286a07f16343318752a07b0bf481dc26b07f20f6a81cc1bb0b1a073a81bc8d1104140d61fd9033824e10ba818c2ef054940be1138ecea05b16343a8502b825e06e2814c1c502b607c2813c0d31cb540964749023885220a63c4882890f71dbc43d85cea0431d7c80fc8e50fef22b43fb47f191be1fc280ec105004d406e0e281f2a03313dc28a50179152234646988d0a02b06f4203842d03d2404e40f901191be1f02807c8e70f9321dc3e4500d91be2372805c3f308794026465887aa00f10b4802c8dd11be207a801c1c3018a0ff40ec5001880a3ffe1f181bb085a02cc41381d10f0f1e1c3de479d837602cc0e880f708631edc469879c83af070c09481d6885f070c0eb43ad88620eb42174ffd8376162c1f181ce8b6b06f42ca840703cd16ce2da85730b653fee1c48403085d3fe632c83d50b0d) (ReplayFast.packedGroup 6 0x11d28edc5a309b147662d18542a3af01bc04951d58b4e07c28e9c3fb085d474601e845c901320241ae4ea98ce61b3a464c2cf11913a9e75385231d51473e013816501d5473620f8376a2db01948b651cb8dae152c3828863106147261ce843ca38f1fb43fd51c58b5e206443751c385fa0ce28e0c30521fd46fe13985eaa37b15f426c51bb8a4a1c127b0c88b0c853a967b08ea4a37317cc32185f3236f222c8dad07d08b141b68368642a367106c22151af85560baa8d5c7b71ff9468e2f7869f0c850cce1998510a0e316a43b54f67a1b643da764d07108b1220e091810c8f3300dc22e46098f3203620d3c1a7012d0dee0378094834f3d9c0d681ab2356220c1bd81a70c123afc395833f1d2a39e476491a3063a3af28d1cc050a561c7c7654609807e458c0d68608a3430fdc21750ef883607b27b3d0ef1cad3aa62958f669d4f3a9c2908ea8a1df069c44191ab1d82135c8779131234646bc06991a117d230c434784e5186546c620f81eca35f46845c451ad85fe04328d5c37b235301bc8d2c03f0125458e03680929ff329bc0a78a8091073b048b1888303563fe2441c56f11054676181810c9107458c0d38ec10366220c820872d0a29458e760806f214e15bc8b148cd919a3d2a1bdc37b09751e663cc87749ec3148c2928f60a1db0b148764e3187420de21bdd19d23520dec8ce8ec11c62467c8d2437ba33a0dec8d4c1ab035a142c7608e31067e298475e8e79063a3b221bdcec11c620dec8ce91a4a34f222432151a5834e468e53c91a19d7e3b0c2918e948c133ae475e824d1d89143e30484be86f715bc0d3806f06f6461426c857d0a1e45a428a87291d99467e03790a6a33b15bc8cd806f1ff23b028cdc0450125456643384d6a0af107482b450f8366143c39f51318b4e07ba0d3d19b00d644c48539159008201140d3519b80d6456400888ac834f069c8cd4e319cae03bc718519ba082144a898d159002201ac456806b034a44c475e484f909e223a8c2c63108f945668ac806b231a3af28b1cec5093e3b0a8acc06b012a44bc0cf9131214e135c820862922b219243568ecca2b3180c28951319d8a456426b913111963aea8acc8811d8a44c61268eb8a08315f426a48b191621ba27fccec3090e3afa174c6b505d13d7e47088df91a240fa469c5a12035220e4418f5d09123d92466cf4d049a3d02465c2c5119318cc85b48c38eca0262460c7a5001522b60ba8179114b107c443c5a72035221645086849107127c2438f5e910318e423e487f830a45623cec3ed0f3921de3a38ff890eb0fbc820486b807e023a434c069011d219e314916290cb112c89841cf8376073a0f1c1bd03c507a60de81e8842b07dc10a41d1837607420e9c1bb03a507360dd81cc88b3112422c445b8892116a230c44908c107ae0de81ea83cf06f40f341e5837a079211ac1f9046911ce225847288eb112c23a482b893246123e5c82b0f951efe41587be8f4320ac3d0484590ee211240ec87710e90bee40e82fa8eef20743bb477f903a1dfa3c7c81d0f1d204e43588128ef721ac3bd483d90d620f23cdc86b0f351e564358794908722b442147dd915a1f723cfc8ad0f3d189e46486269003232440047db91921f6a40cc8d310311f9646987e4908f237c423480791be201a27ac8a509e91f8e45287e290c7229446144af918212ba3f0c8c10fc12136460884c902f233440b4815919620523b6c8cb0ed9189e44386268b9f22142e748519106173a425c8810b9d212643f85ce8af721a42bd484790c615ea422c8670af52066432857a89eb214427a44af909212ba40bc847095d205642284ae9027212c25743bb90320eea3fec81507751fee40b83ba8fcb204c1dd42fb8ffa0bea3f1c7fb05f509a63f182688fc31f8413447778fca09a2005c77700151dd63ba800a8edb1db4005477b8ef6002a3bfc77f001546662f18676a29f01848a7437b88a60dea8a6c48f2299446e0ff911aa1db080487650ff8e8a43fa87bc06721ed43360e290cca0b7106482d50b380ee42ca8cbc62f217142b603990ac821b071c08646e18e8a1b8213ac20304e908f6100823c83ab070c0ea51958386076a111c1ff044508860ff8220843b07fc10e421f83fe087a32cc7470cb111f6229847c86130814184421b83fe086a0f7c1c503dd07d60e281f483db07140f6502d87e240b21b8c07706e1150631a8540a27f01dc89f515380e6454a840c07b2101464e1e783c906e908fe01385df047d46460a98026a31f18f439f518d834a02523b9c1a50ee50aa60368201058608fa151c2a307820aa28c5c68f0d9d462608781b2a30f1a64321517f8af60eec8bf8866a30b00ec22f51838272007c063518185de40ec178503d883a40f23dec7bd077645fe43b8818a2fb01b41b547d5903a1f528bdc1ab008242528bcc36507b54256036809486e308041b890948ee31dc441c517786a214ac60c5175855603628b9c5a709a509061008241047e0d9484f436b84020daa22fc4490be6117a8b8d04b084d45b6225916c88e3185c238507b840241ea8b7c0e1004d45b62918472a0f70da483d436b8c6e0daa8b5c0fd030a05428b4c1a922b9141e2838586a2cf13342c3454188a601e42a0847ca2cb193443ec6850b9e227c466887c8007000c06c50bf9186229445148c78b2642fa3d6c70f1189)) (q (ReplayFast.packedGroup 6 0x33ac66d8cfb00c612043bc538380d201b4037938326fb33449be938119894e0e2c0935109b54e06021917ea6ff1af42ff920ea6bf071c0e4935ea6fb332c1248ceea687176c33b517f852e4b6a0f0c1a5268646320efc1df03c245fa29bc60d0a6d4dee39b833ca6f318148f3537790ce136a9bac2dd05d54dce0e381c9040201ec0135371919613629b7c1c30392031c02584b8a6cf0b0c03988cb26cd4db61978514a6d71a3c16c53698b3607a29b3c581216a134a9b2c58d07e21d4a9b1d0130855359e24e84a51acd42d603d90b4a6c3208421353518036007431493509183230408b535d902221b26bcc5ff0c9135866b0935d090612646bc4d619ac235ac2468d66a6bb4d746be535f8bae1764013535d890236329adc45309a54d6602081b2a6af071c0e48451008a009a9aac3d5079607240e280eb099e0b5222dd07d08b54d4e3908546a6a317fc1e885850cae17ac39687210dc14d3e1cd833c88e7146c239534d809e447a239c05b08e54d2e32b90f0a6930da40be907b0a850cce0e381c30b0a0ccc09c5151838e07248a85347a1ca11729a2c6ed06794d0e1b4912ca627165498945398a720dda11fc201047d4d0622984daa67b071c0e4933ca67f132c25f533d843e07fc2eb8026a277101c21547798a421de489d51eb8c7201ec8f5533b8662087299cc6690cde17aa959c58925654cde2c59266a3e304dc8f8533582ce05b401353338b2606ec2c58818a66309c416c532f88a212e2996c08501f54cae20f85a502de07c2994c41f02b607b2993c5a502ba07ba992c5a502ba07c2991c41f02d607b2990c58b26154c7e2c5930b20f216ba98ec58b26164c6e83c85b0a6331f042d947a18f4221e298bc08901f54c560609194a62707a4144c7c10b5d0a1614483af05094c468069011082a4b840f486790192136a987c5a309b54c3627684d8a6170fb405981d09c0b11fc24b8e04a613049c19f42db8b4611e426d42d785b60f2416b53078252075296ec3fb25b94c1637c837483d704ec06481eaa60704a42895301a3260b5297fc8e30eb94bf6802875ca5f7098492652f9900e1ffa97bc7f105694bd6306821ea5e718dc11e52f189fe0432977c41905d54bb623c84d4a5d70ea496352d78b36105438192d6a5d30fcc1d18440a5cf01cc11d52e58a8222041ba52e38cfe4b8620a859b0ebd4b7e0538280a5bb049c8ca52db8c16087a949c10f252548c61319230a5b3440c3b052d7829e1d8480781eaa133032484c52d590221f9c14147f98ff20aea969c3a508814b4603b823a9f5b3d3c7d692cf8c1608723fec80b0ff91fe63e487f8a59b089c15a52cb87ee49ca964c76524e54b1e1fb8440a58b10641718442850f098c14352c390021faa960c77b10a14afe338866b0bd549ee204875ca24f1d8c89351c9882e472242bc76524f514c642b8530a57b0e3421452bb8cfe1d7a95cc2fd06794ade3ef8750a56b1be409d8378a56710a4958d0370ea54abe1ae91030eb94ab60978514a557202c3e252a98c6608f2277c59f09de16fa953d00d0ebd4a9627d810ca547091c7bb52a1875210f294fd29b053d1d3680b874ca53b0ea4220529b8c16088294cc12706794a5e1fa82df24b14a5627b8544a5271b8c19e5291844e0d6a947c2e5251b1d94945c3a901314a26097833ca50f01cc01348dd8cfe2372942c767250715c4940c59f0b8149fe3fb880ca4fb236440e85aaa4f70e9404c48dd91ba1d7a93cc769224d49de2d090288ff70bd411387fb24eb1fdc15b51078e060bd48835273882e49c61cf8440a4df104c20a8b62a4db10543ae926ba01e07a2934c7770b9d499e08981cea4cb0f3c150526389ee1442930c3c90541497e09a842ea4bb41743a8525b8b3a15a42e05107a20e1d8292cc4190885495e20c82d88a0b14142c352558e061d72929c767249d494617a8810a49f15b42e0524d844a0b52925c62f04791ec63d8819490af215c47352498df21d723d8c7b70f61402e20b83972015491e026821aa48b04ec37c8376a487181410e5241843a086c2e8800d216d48fe20b839d088148f63cf87c6a477158484e803b1062117291cc19f222541ce0c8803b20e6117291bc605246b010c10f501d80e24072919c2bb0fee1fea464c073119148c640887e7050d48be3578648a45b012410f522b9022233c3a75229903e10b2913c60d043948963018648a447452422e5215809a48528e8c5fd23a148862d2901aa3d7183c02891eaa43f013430683370441487642a852ca437174c13a83daa4330b0c17545378662088229ac5370a6a161a90bc05123d948563029213865e0882908c8db0ea9483e3168648a41b0bf41bb520b820a07c27b3cf670f15482603b91eca40f0a4c12085d10442087c193828b213e0f6c1b3823a85270a4c196821a8fa30a2c1ed42c7858e10cc3e85205805603b4901c055229e20dc04647918eda1e4405b5135a26a1172900c043225d47fe17e841d06ed47f61fc9050a3f7055487e51f9808601b48f651f78c0a087a8fac3a70e7d47ce27b910aa3e31bd428c51ef80d6024a8f6c62f0c0a47ae41990b7044240f410f51e98c1e08828f3c6c90c914796307821ea3c70a5410f51e1830a20ee8b685230ef31de441d477181fa026c0198770a31b01ac8c6477188961dc48b651df8086086a8eec77f107e) (q (ReplayFast.packedGroup 6 0xe601c8c6498c31294630529987ca4aca8bac6f522e9479620992ba98b7184c62d4c4da3ca3132936c59b24d94a4e1fd9298a4cf0fa493352878c06479a932c03b08b913d622784f485f707f417d47e383fa1f8a134c1fb04d11dde0fd87768edf07ec3b747e183f61f82257c44d095d205e2268816902711344094815889a2052874c59b21d1420e20790829b3b167c6ce4cbb8ade32ea645c3f1191548963169224a283126c8a052398076152a432c06b247101960328864a4ab106c469523d8fbe434a82ac1c320a948661fb81d69afb169c6be51e588a64dca8e5c05123c9220603d8880a237014488d5187882a40448069186a363106c99251878b3643a40f386f90276151a845c42f03b202848454133826646528bac2fd026a4d3a8b0c8db21f320a442f50e9882a1d72868c3f10b1a1edc46881cf252640b2841c59724a9368e384870d2671367627584d89b1b0f842134d858b36404480681e706a21d726bec42101d207d26b5c5930b5d359e09a86f50a29143e28784ba9ac30bfc6484d5790da16ba6a8c5910b1616ba6a6c16f236115e6806875f0eb615e41a988109a8f07a491e80f89183026c01988c09a4716640a181e69a1716542d888c710da19e48088447019207a2684c5a10ed2170a682c5af19e742ec3ae4cbb8afa32be37a92ac993f056c20f837299230b5416c80a1250d32361fc92650675322e2c681d098ff13ac25f4c7d8f7e236c3a94c6b98d6136263bc58b0b6131ce1f881d098df13b425f4c6ba21a01d426943618c0e4d2a1afc36107660d7a632c31f022d31862f9906d2281316e2f7918698af18dc4194c53a3e6467a626c07b189347cc8534c4380d604140cf8178987f01c40be49c399b633ac2408ce0938301d49aa47a9803a43e23bcc6bb1af1188e8418752866721643a940038006334214ec0490539000e6798003066632ac3118cc5048e332a311c5ff052e1af49a186bd1af117160c98778866732ac4e18d090b0a0ccc2e286231a0a192c2894623988630fc6308185189a16041e583d10b0a1c842a3837d18e60d5c29281b115b117164e18333188631346848c610d7a0f542c083cb07a216146248d050e42151c1be8c730c460d5c2928c210b8a27049a88c6b0cfe2f6c07382dc8b8b270c3908c730052013c62b87a918c90cce4e18c4d0b8a0ccc6828c49809a45fa199c9c31a12071c0e28721242a06846398c490c46314c1a28c5b18ae0ccc3d4803d001a05d428d8c658e5a472c6374c5b838e070c027839b0271314e2c08585038a424c0bb80790a8517164e185c50c9634143998c768c9701448bf45c5938630fc6848c6118ae1ea4325872d1a0a45fc006871518a631340e383cb07a207141ba8c7302fa0d3c311851b0b89192e3d489c3187e00ec2248c4d03f21af42ff8c6f0bf6152c4168831116a316c3908c730c461b5c8b0887b063e192c9c38c4898b7270c1e183d11a0a0cf414b92428f53270c6848c6109024dfc62d400399e6000c305829718ca4cec684917f00a20dae026851882a322d4374400380064e2a02bc07326a5000e4e18cbb18fa000c00680731916015c0768d6118fd015e6848c65138632ec6468caf18fa3634001807b1afa148c2478d0b005e062402b846e8007342463289c3197632346578c7d1a1600bc6c6818900ae16042c2836b1b46151c64880030f16023424788811af9000e292818900ae436c3cb87a9229a35f485a88c505560b0c1a28c8b00060542648c9c3197631f49a98c8b01da03c463f84b51b0932360e385810b0a071403b8371269131f612a8cc498cb270c63e8c6526ae4e22632cc5326fa319263ec9c31a2e34248bf8297009a0124006802900a2232c69186c3243231144e18d17191a324402a8c7d1b1a354463f8d6b0936064c04d80ed011a480c3c58d7d0f2e45d485a4c7d80aa359c12b8c9f18fa351c6a6818f105603b48744d239a2e00344658d229a13270c1e183d127064344684860b22fe0a5c026821d067a1cac68b93671aad345e68b8c65189a09346294d57a70634248bf800d0b024dc2648cd5704ae3672646cc9104ae3232684d0d1138634146848c5326fa32ac6324d059a0a3124626824518a543469c189c3270a1cdc8685385a2fe012402884baa1a3160465d936726e216048688cba9ac3070c0e48d609a4716049b384d89977348c9c28c648efb1df48b04c8b992209546454caf99760954657538b938631129c3c2970ced4e0e4e18c450d863424305917f052e013410e82f1074a0f0c1e8833d0e5633be66a825719dd345e9c193869a134e2c39b8cab1a0b3424128824b1a09342668b82471a114e2e662825519dd4e266a882551a114d5e12b93569a474e2469182471a154e2612782551a094e1e6a8824f1a2d4e16626824918914e0e12b824b1a454df6129825718914d5e63282511a1532ae35e8caaa6a707240e282c301d5358614c80c6853b182c14e821e938733449a986bd138632ae3178d789387332c6558cd5048a35824e0c1c7039227044e18026a6a732ac66a8cef04a63586662938119a132ae2c08585012e05fc0d681a527064d4c100836b26ae151c9be88811ac232ac6708ceb19f601943bc537d8c5e0e844195353812e06940d685810b0a4e149be9353233d4e169be9383012e1c840d281ad02fe466c6558ccb19c2) (ReplayFast.packedGroup 6 0x39bc410900d0ed64fd47c890cd289a2e4c5be867f1dfe4aec1a7875a9f230fe48688b3505de3e42866c3e5081210b441088d10dea4c543db83f9040a0f1c1e782ff12fe163464590310ea525fe204842d103e403459a896321062d1c88a90cc9137226ca3283e5081210b441087b7277240d420483e5085a207c8088e6f10421edca2083e5081210b440f900d12fd519e03990b6a8cb515c34b83e528ca2c7c204809ca8cb4fd444d54638ad60de4a30d0b522b5517e3a3826f07b5516e1fc82190de60cea9fac40507f20bf41f2842d103e2084808900d21a225fc9dfd44b28b525fe17e841f193e056c1bb86f90c6e1d742c781f501ca42da44dc89b277e0f9421688210f6e25fc9dccb9f26e240d458f53678b464c324bfd035277e226c1f2842d10421edc40f901112fe5104737c59b277115e62bc82b692ff226c9df83e5085a20843db9413103e1fc417386f512fe03242d38e6f021e40e45888263261a089c9b34e6f81920cfc103945f219a0f1c1de833c92ff4efc1f2842d10421edca09897f044e4bda4bfc38727ea4b9c737489b92fe515c44d5435919e236ca08cd85204525fe1fc944f12fd402637c918e92ff217c41088d1103e4034a0883f904ee4efc34b83e5286a034ca25897f13022df42c6942f205a1d4c13382af0bee1d6c33386fd0e024022a1ac85f10421edc40f901107ca50d4087903928b74da4580543590be208446883e5103e4044a1a87510dc64c5441287dd067e081ca2d936916f9516e806945b0ad647baa08c3f9282240cc44d519182b2464244dd3bf0d2e0f9444d541187f240cc42f88210f6e207c806941101920f94a30810f20722cd48419327168d5186a0880c907f21bd419e83c7110d517e42f88250fba20843db881f201a420c5a38c8b070e089c0768258a8235044a2bc3f9206550469df869707ca504444dcb1f013b10b42c683f904ee2084a1787b711a2322c8168753013a17dc44d5411a77e0f9442f881f104240343db9457021e40e459a90830dea2d1c0ae856b28220e1c11386f90e7a1cfc2a486c721023dcaa2bc85f104a1f743cf881f201a0fe49df86f5262a0cf419f8205078e0bfc103945f28b6307c60d89cb0b2e02243af80f90cf213742d39456a8b7420c113945aa8bf43340ae856b036a51760348092a8b730c41c3945981120962a2bd11509b151565cf9357163d514e3318263050551465e4937116954fee9fd8bf2a89b0fe4a26944f824e4e12a26d3bf07ca10b441088d10f6e0fe4a25858d285e322c3a982612063029c32d9030a8972c040698b1ea893501c81c52bb880a0af495d885ea88f0fe41ed8339042e43f2a22c2190de60cfaa21d371178951065ac9371160150fe5cf9371163d504ea098bb2a87b054c952511581ca4452a1dc4272873404c0f35411900e1fc41138387282147be0dc91ef036550de2b384f7225150d62b9858d03d22c02a19c261054150c62c68752913719443bb889b0ccd50be410881f03764344a16c2f3102150ae20881e8a2df039c8b754298b1a0fc4a0c81cea84f0ad41dc8362a7db038c9f65315842e04ac19f413182624c52a12ce6f25ce3dcaa11cbe5182a4b9ca10c38b2835507e06984112735507672e92e71da1506e1138ed0a833418c81654178fda1eeaa0ac0d316f9504e9b88b34a8234a441dc82b4a81f1b5c3be540d854e1b0414f540b87f219c410c82a6a81343443e152f7880a217c13192f7103d501e825842ca80b056c6be5403a02610b2a00c3fb2526049c97ad1950672030497a510f87f6443a9ffd01303d14ff699a81f0a7f7034c5c953f5973e4fd45d953e3a7c62cd29fcc0a719154fde03b90b6a7eb089c1c38f72a7e70f3c1e083d5237d4fc6576814f154d4fbe1e783c106754fb606e8026a7d72b6c60f814316f94fa618086e0a7cf2a541c98ee08efb1df491c53e586760cf4026821e932b26544cc85eaa7c70e1c77053e197660e2455b49ff93fe28042f553df85fe009a9eec38713953e461c38f90a7b71bcc39d53d987f240ec82983010bd531f61f7858d18fa4dc29ebc82127ab1edc9b853d385aa4f3416c536fa6de12fa730ce591cae092473051bfa0a646fc1ed53d1880e100c5be53cf809247da9dfc405277d4f360398832a797412c1d653c99cb64f1e5f28c1525ce40ba9e2c2271cb14f0e72b8e6104aa09246db93ab1cb14f0671a8ee501de396a9dfc40317b94ef60798e34a7770c041ed53b981a607a29dbc14f03c54ed69a783408013002408b5363a6c643229d9c88921b6453a9d8c3f9064e1f429d7cf23096a07629d6cdcb1d9e4eae036823aa7530bb477853a785e23bc29d2c0a7097d4e8e37488b510954e8609a9194a73f100c3ef539d821e1b8c28c539b8b3207a29ccc40703d14e5e431884aa72b0ff406282a4a7270bbc7785391883e0f6a9c7c13b03654e361378658a71701248f1525f87f6497a9c4c14f0b32079a9c3c3f9026a4e160629194a70704bc28c537d86764dce8e584b8a6e3163498553678cf20ada9abd03f0b1a418c985535587260eb29a9c5eb267608e41ba53518cc63cd29a7c3cf054d4d2681e82eea6771c2438685eaa5771fc440f52b38d0e1a2c2f551cd85fa4732956c7070e164ce2911c3f905c2086413582a08d1b09cc32c46898d121a342f548dd88262372632c4e32445)))) (q (q (ReplayFast.packedGroup 6 0xf6c038826d01d5508e1fc806b2916023a9e2cbe5182a508c9e25421a842530417e94c782b6530c64f54c1a95e5302a62cf7d1be609447a454c182da2f94a1082ef02da305411389db13be3b7c36394c1042e50d62d381f1286a406aa60ced11db2094c75c542182da2b8c0429421295e0bf4a6094c386ee18dc85b807303d9530617e94bf038a0fe40b590af188e1f4479e54bf87f24254a45c217291550860b681c513b6277c1fc942105fa0dd4a2f945b267552f63ae90d111c150860b68be515c6508460a54bb844e0e2c6f54c8780ae321aa5cc56b036d52de07482d2a96b42b41ed54b380ee232aa23c3f907b6511c09590fca01f09ac1699067019219e48079368a96301b441954af84764b9c03b81eca8af515c70554ad8e8a4f62a55c67f1cde403e80792e082db10940b647af900e1ebaa54cbf31846021411394a79c064eac7bc54a5810a380aa51c59723c95286896918ca4470b8413590908ce319c4911509188424242a4fc0c5053d527633984bea9371c3ca4cc16f06ed525e09d81f0a8db4aa4a3654958b3643228d3c87b234d524e5628adb044e420c576809715d202246f6c25d1bda37cca48d2a921024b9c9874ded8e6a51c46f686cb1bd1359e27b8d66a91f031425f548da0821512a41c0891b9951c69799081047601dc2a4416da00605b2a36d08125ce135a6f6cded093e37baa06cde70492389a9c9d47125c14d2617e945b207a1d14a36416d82da1dac6808d031de24d2402f816d0ed6340468190d90812520c40f900d15b6420c8f98aec9c671dac9c9416d82da017c17093e308120f94a41882120622a54449c085012e372a0b6c8930736224c719816ca77f0514381835e82db0dfc204805f07ca109c40f9011201a05b486cc08528f905b65628adb1cde420c1138aa715da3b7c2d2823b25ce05b40f74e339126017c39987350e3a1ca42049483103e4034808837f1c663b9c9df8085275a372c11290d9065e085c73d918d030a3a629dfcac515b639bc8179083154e420411d8aed02da1522719c3e50812520c41187b3104a1f743cf88210f6e207c80886c10d9638cca0693a5277d5036042900d07f252341e383c9274a2c7c59a8227210609645a382070b4a0d04a06810f014e065407a813b019207baa46d00d08124e9458f8b35044e420ca4685a5168d4e969d28c8a9c67403480883f9158a2b6c54a8e6f2106322c81c8227154e2bb408785a5291a0f1c1a0820704b201f407680f31c664b9c72f548d900e1fc480d81f1019204ec9f3c2b507720d62449c89305fa102402f83f907ca10b440f88212022434437a8a95163e0cec73793e705162c041c981c5083e335c1ed489380be224ca448efe9127017c34b827729123b8436086cb0d8e1ad477c8ef31dee3bec2f786130c9a468c44588930ccd468e8d180892909522e0208338a9130e4c1c38adaa90f02140448ae8a90b025c6e65483875a10b41f19481952a0e2459a547f87ca1d42a3ec0971bb551ee3f687c68ff319fc3fc54798ad61d0a848c68f212151de37c90e8a8eb0f1c17f9473a22a406aa38c679285d51be8a28e6ea8db0bf481e841d0e8e4d4aa35c5a3110151a637a812f067d519637c86790ec14d3e1fc934f0671515e9d58f7ca86b054c88a43af875e0ad29e1d3c32496396202fc3a700bd50be064930ca82b19cca00c4ed27493b5611394149c673b3c6e486cb052a3b540798e32913701a403881b080bf017c44d82f128014bd697a8b58a803226c9eec76b1de14bd65c993571601381661193571669226e02f942f07f6049c44d82fd25e9226e44d942f00be1a3c2769401286a0f1c1e785df27ba4cbc9e986c1024e0fec8ca868f09da50d40608fc108a2007422989ed1f72024c7025435a8020814a1a544f918a152297ad2f5252535861e383cf1ac150d609383fb232a0304a0083c7079e0bfc8b784d7118a0b72a17c05f11360f94204942f05fa50d4216544da1d2510e80781e6a86b107440f8821202240343db94052882166c922d0e9248a079a3cdc5a70d1e1e6aa17c40900be226c1f2842d103e208480687b728261bd4841897f285e51041c390e90ad63bfc77086f90d8e1cfaa17c40907ca10b441087b7103e4034a099083277225fa9efc12f05fe50f2866c207067d25fea218b4692bf2084216479b81d24c3204ec20527bd017ea2b809d0ed6340444d90cd08120f9421688210f6e207c8069011013a1dac1fc827711360aac02f8eff070e308c59a8b7d138a27242c6942f1916073c2cd936925c200cc05481e7019e19ec13480fd0ef5017e1f28409085a208437a931507f2108402f833d21a2046c4af897e80bf0f9421081dd081210b441088d10dea4c5441287dd0f6e09ac1fc82770556081417f897f0b1a50bc64587530ca2029c054865b054e09a4103879b286a4f74074805ea86b029c9f68d7d02b2428202fce7301da036c02f8258a7eb1024a1a5099a5c242649b453b982ba35f204ec89b0d2e1024155809d28ae0b849dc93e399a63e429dcc2e127c54aee68090cd9a0640f2819d063191540c646887b70b1a322c3a980a70cb647f204ec3e501393e46668903c9137226c3b593a911360f941fc8409085a20847c89031289e2c7a818c8d10f6e0fe42c690d119161d4c1e790309f230fe4819840911360f94216881f2022) (q (ReplayFast.packedGroup 6 0x435c6438edb073652ba86bcbe5170a034c1fc8cd32792334472d82fd07320f6c57190eb20bd3b6e0b68edb17ca321c0be90a1873640bc60a4ff780d601a40f64faf83e201c480d4edb874a321a76bc08f10d601048ca4ed5919e3abe80690829b8744540f64db9844a08f411d92e70c5e01dc6dc8bdd158a2d9c042838b0282370a6dccdb901a62df476b8aa693530fe44d44e718f86079a72acc511a66095c69e4529a16a089411e92a925e608ec973862f00ee14a472a94208a531d9476a840b1b72034ca2593fb261e3b6c33f8b8f201a3abc7d785290ebd36e66dc942504ae39c268acd331a2a092c6284edb8b1a0fc41fc87b5119e40e464586f50ea6043c053833d0cb60f3c15240a3814644341524ed58eca3b5276bc085071637d268bc22707163dca643c16d02fa321c1fc843d17ca277c6698ee119a2345c17e83db1dae0ddc31b90b700e64c8c72d80d317093b5e7708d1705fa01dc85b862f1dd2094c12b8ebb1b96085c8fd94229a2f089411e93ad0c5e322612b8ee8990f0fe421e8be507f210f44ef902f19a63b846688ecf182a092c17e83731b9601aca118155288d05f60be8d1702da0e941cd8be5044a08ec973807703da2e140698c89190e4ec49e14e77a81a37ca68bc17d0736345a6ddc5a309a5345e0be816d074a2f94677cc15044e0e9c5718085012e37224d4c2190c020cea335cd5f1b4e094c689417d9a2e19ac0be89a905ca0fe422082fd07f2516c6dd83770c6e1c2438c90b700da1ea4a2f8cef188936ee17e820107f201dc85788cb216e39dc76b94bf1e7a085c145829722a20f6c6dd8cf519e233dc34c93fa9daf177c17e81551db63b5c79e4edb87f2067c19c8ed7842e0a5414590a09cef01dc8578057215a03ac1ed800f19ae33c412b8093188d345e0be89a905fa345ca614e538c6e519a68bc1c505fa0fe40ad816b284642bc79e828b07b6311c66b825719e1157e2af930f2841157e2af8ed527f6034c987867f171e1c0c7fb49a98cd60b940be89a9047a18bc9d583f91e7a0a5414593ab047a18bc79e823b00ee4b9c97992a9044a39dc68b8ac517ba02141c58dcc9a2f3b5468b93fb01a62a9c33f838b1df5345e7298d17283939de96e81b7035e15ac19494211daa36ec069944b171e434447090829b77321c64483da9a2f0d4473149a9a95e05f22afcdbb1cee095c739417d8cd6157c0be83f908820bf41ba870f06e60b941fc87190e2626a419e88651a2d05f633582e50abe05f44fac9f51d2f3b545ee49f593ea2b145b3808519ab0e2c0a08e9b1b9a44b486b49f59dae102c768838b15e252ac553417d8abe05f433549ad991610c407a432b8b36105475981e7069e1f2447390e882fb0b94974817d0ad60cac0d9810f024e26b45ee8b67163e10542cd83f120721ed4808900d1b0a079c87483571da126b61fc8ed51dae3b446668ccb1d2e0d4476e87191db63b62195c17d0ad604ec0ab816113ea3b5c4d68bdd16ce10542cd81e70f8e1f243ee88e721d21be41a78cd519ae511c19581b91b9a0ca41238ebc865701f40cf832b067e3af439282491ded0cae103832b231e097a76bc2271da927d61fc8ed119963b5c4fa93c49daf3b5c049417da8423b540be8227199550865ee8bef16ce50262cc84152106053ca21417d87f205f476a82271da2333474b83511dba1c6438d8ed903663b6e12994cb1d713b566118b7d13ff1044a55417d87f23b5476d811b10ca05f403889ff278b272c14583db188e092c6664edb87f20cf419c872505160f6c6668cd7049a33c276ac2ff02fa01ac03889f513ff3b4476a8e5c93eb271c39881b90652272e4e5825104963ae24e5cdc9048a371a4e3c9c7049a092c6eb49c79db2095c6e4455f8cd607142af83f905ca11044d4c3f905fa517c1ba945b0e1a1c2438989ff0d2a0cec0ff828b26760f6c4d6867f19ed157e33582e50abe46c44d48c1f18462f744e389cb0b2e4794470903511a22cd481686e3278926a64fa91b117de26b44d492e90e063b6c77e8713278b4c54a1a4edb935a26a4a1a93151dae1c94389824d1e5d27d61fc81c5044e333482992e923623b5ca1a85e70bbe27d438887031db93b5e7688931842e502498a455f8abe2b145ee8085071652123d8c3f10f6240e22afc1c50cd60fe49e284410abe2b6c0428dc9188e373412682451bae371c398828b1baa0f6c0c883291b79157e172822728423724768893112662bc4044825704a23b6475c87190e620a5c76e8ed71db61c0437e87030abe1974330909d1095532e14594c986520f6aa5dc4e301f152d640387b4a8430214a5d54099d72094c3928ed8a78b4754035808f042e010437a833e8cd705b41fc8be528422e1420893c50cd652d417e81db167a502473741db87f2070c0938339052a076aa5acbe501a6305411e93ab04764b9c31780771ca6053c6158e558ad651c2729cdb51ca6095c72a466b82da50849e28be5170a034c20882ef13b6277ca5a8c1505fa0dd41b986f90276058c0f18c2b0f92166447387610cf2516c99d866b271952d60b68be5044e52d4a60cdc90112309aa5ac16d17ca089ca108b8501a63964a45c06901d6003c04953c597ca2e1406983f915c602149e28225190e522c17e94bf188e52d46db548b982a0e2ca0e53c595c60fe49e282fd06e6508c6238db7188a) (ReplayFast.packedGroup 6 0x138c07d54258ae61d7aa11c6f30dda4acaa0ec5a72619506627684d6a81b169c814540b8192221a982c22526094f663c388e6a7934034a5153c782da49869e3841325ea49844ff8b4aa78f2d644ff8bc8a78b50649b852a3a82e0a02702ce0517654a4e1298f76a4231efc90850eb883643aa4d6c0b31359394e17e8c871ca60dda930d46f26e137c63aa8deb8cb631ba6eecdeb1bba094c6f851fb8f6a0d2440851898eca0baa4e3c9c71dee50741278dcca25b160c28950eb8eca1102850d41316fa40be3da8f4d882640447374ddfa896034ca208b5907e21eec05982630fda0a026dcc9c71b9a3b441278ef6833304ec0cc4cef982a2f949e393c9205e034c11d8b8502b30564898455f8abe3d349518dfc8abf157c12782551e81223644a888c98af498421f470d9c063de41238f4e8abf377c1248de88a53106c220432b8c661a52166d2a91df5067e1e3844082fb166c20a82fd06ea321c37c813b289905b6166817d033e10640b6841d182a10845c2832b15c602140a0852905c21dac6ed94a11d4514a60be819f083205b420e8c1508422e141958ae3225a5252195c3a7059b05f40cf841902da107460a8421170a0f1c1668ae3010a05041c58e9b28463732166c19f02da05f420c832b058210849ee8671083a23141668b850b3630544ed89df08020f2429491890f6a40440f3813b029e30ac73890eb0c6e27d2294c16d02fa067c20c832b0582108480193dd167a2e142cd841d182a100433991fd014e322c3da901103ce04ec0a78c2b0ad623140da90eb00da315a195c16d02fa067c20c841d182a10845c28401078e0fe419582e10ed63b7c9ec8eff0abe093479f8b3d1e621c54949432b82da05f40cf841908422e1420083c707f24f7419580c926d21f0c3db91890672085ca2e90a086571a3c16b419f82fa0cac0cf852906ce1c342114529833e08940b6832b17ca05f420090b519de2e1421180d30b3639bc1b787c70a521fdc57182bd010a19e46a384dd09ae01cc07584d3001e168c0478c2b028636fa677c41f0e1b4b9c11d8077226114a60cf816d06562f940be8401170a108c0698e6f06de1f0c3e387b70f3e46246dc81ae875f0ebc3a8419f833e05b41958be502fa14a420f8cee8a530e6c211419f865605b40be8529083e30545f28227298205b40be841f182a089c768838b15c61c344ed89df0082046c0cf918fa22a44c2386c17d078e0fe437a833c8a5314a40b6832b17ca05f420083c9078e2e1421180d313fe39bc61787c30f8e1f243cf88e7231e2b8c04280f5014e502c3868379284637344e386c71bb51c362cd89db13be1be43b086790e121c344fa518f8f6e05f41e3816d07f236e48509189821e049c59e915187e240e2850c33d03721cac61389c7290536e60be83c702da0fe403e80f5014e4b748688b3c8a5305b41958be5214205b4195817d07f22f948178ee11d9e3054125841f1b962e1406989ff1cb630bc034867301450d86322874086570e940be841706c20cac20d823b275601dc04c8db90a52049c0d750318ce63b6e27686d086c30d8419588c29ce313f438386ed27d127d695f89a98cb217aa335c7e10ee9157e2cd94bd21a20d5c738436182fa106c20b8e97065602647708ecf069e093477787191dd10cae0be841b082e0b9421a832b210208f495492f325ce4eac317855e865705f420b841b05ca3a5c172817d0836105c21a83c707f23b7c4fa8eff27b2089c1a6824d04963cfc5b3832b1e62376c38a819f067907861138ede83b704ac049417d82fa0e6c76d816d23f640c433c8b85182a46240bec1e103b605b476d89db13be05f41b082fd04723e448c782190ce226a43b5866a86c33b6c0b6817d182a0d84347903182fa07840b68edb23f62e1420a859b04d64f1416c43619db605b48fd8b850b3610540f081db13be05f413583f90ed63404a0682d90cf218cc34890d725c245440a088e10baa0864571903105422cf41b09308a81b2e149e2c0c903d244b63e1903120062cf20f0d12d02da3b6c0be82e103b61dac8fd839b182a0e9c5c28ae3010a05046ed81e11d4544b60be82e102da3b6c4ed89df0ed634049a48edb02da30548018edb02da44b45c2841502fa0b843b581db05862cf47328eff1b0a0e2c3da8ae319161bd4076931522c6376a896c1c502da3b6c0be81db13b6277c9a488c505860b142d384da83b705b476d817d03b64f140be826b296e076e76d816d23f62e140be82e103b609ac1cd8c15225a0b7433c9189a1ae05041d38ae2a25b1dac0738b85182a0e9c57180850282376c751912d011d076e0b68edb02fa076c8c493c5a01e2e128c4c17d03b609aca5b41db9db605b48fd8b85281a19e40ed8c15190e04ec86bc4150b36510c97041dba81a47ec9e28edb02da2e14206867902fa166c9708d0111c2239c3db87c9292a079c571813b029e1a443498c2b13be15ac8c481db024e0f4c86b5189967a0fc48c49038a81b3b6c0b691fb170a05f413582dd0192503460a82fd06ea1be4936540d82fa09ac16e8edb02da47ec9e28b85019249b49eccedf069e3bfa9e2cedb02fa4f0e170876aa3f707cc0be518f9f221d143a385eaa2a352b487850eb8ad6152276dc3a51db5403e20a900ea1af51149ec503187e240c276dd05b02f9321e17e837282fb05b40be8c87074a))) (q (ReplayFast.packedGroup 6 0xe246c6405f82da25fc02f8b59170a0fbc11988210f6e497ca204ef9881a2eec9f08ab707ca076e21590132929017e4bf805f02da522477082f102da25fc02f94891dc2076c0cf82ab0d2e522477f86b50d961b043638efb1de63be477b865f0c26468c444889d0d095226a448c1507162b8a4bfd25f12fd33562d1904683b7076c5d9497f87e6067c20c843d05c6017c0b692f51c0a076c0b6819f07e6106421e82e31c0a1054a43809729c636146e641db956e37fc66a405fa06a05b40ed805f177630545c28b3d081a52320edd4f1033e05b482c82e325ea3814206859b03b604ec0f387c911ce43a484186f929e615ac0b6812f0dea0cfc0dc92370e7d076e2cd816d12fe43a484186f929e615ac2a481b7036601bc0ed54f3968e30dc9ab8bc492ff10340b688e111ce1edc3e481e7029e25fc2b5812f036553c60cf816d0802106402f8bbb182a2e1459e948d8b3602cc9b887b50f7640443cf936903ce032409d814f185615ac0db81b302565232a77c68f2619523603e80fb09ba475ca4654ed849a37caa75c0e909a909c613880bb014953a62018426a9cf2adc9ab8a94a9cb021457854e38f6a229c9b894511686198c32084e30d4d52362d1948ca9c305140a08b8ea9bf19e406482d6a9bb1ecc3e254dba04a1d7aa6cc2710149535e101820105a938d68b78e34a9ab44743a752aba5560d62935d2e1082a166c93554d38672526410f54d18c1619daa67c7030ec11bb617e86f30dda4d4a8a1c747228553362cb875ea9271a4434985eaa777185488b533182d605940134e3585ae4cc411b802686ab103c2cd90e906aa079a6b3c745277518560238049067d067e0cf839b0c2933be6eb8dc90492371a427c085158918560b6819f1ace51bc677861505ce38d477887290e6a1c7439980971b9637fc059884f010a2a5230acd6702da067ca378697299a0b9c77887290e6a1c743998eed1dce3bbc7748615109e38046e58c611dc612cc0258ee5222e03c472d4e0190d600fc00b80c69bff021455b4ded810a2b6a677c16d00be0b9c6774d67874a067a098c3fb0261213e0b6819f1ace37b41f7869708260b9ca49808509da025c7008dfd1bfe37ec6fc86150be2127c273884f0c85524e1bf8ae3084e207c412900d0fba524a6f6c41306fe2eec55b8bb307ca109c0428227103e209480687dd21062f145e080971bd9359e0cf837f17ca2f741d6881f201a420c5f794cf0e6a359aa67c16d158a021417380971c0553361d3819ea99713fc2c353e1a7c22eeaa39c5a7208e51caa61d1f3185553061f0842ca97f40443f881e3056a04eca5ec22506e552de0ff82050675526e20f949aa95f070c823510f8dea443aa3cc6f528f148b6a4c922d067152b64678752833f497c0cf52458b361054808900d2489526619c860d067951d62d39474a90b01e40bc42fb85f6173a3aad11d0ea94e4617e9390a903519c73747f981a61fe2a3cc13521991fe63fc8e6ea8cf1f241dd54578676182c9f254258f8a1ecc0ca53e7a39612f29e3c141044e0e2c9f35305814e41da4e3d00d21d1067e4e3819f167a017c58f840502da2c441f782630466207c808900d0fe239bc58085a7278e0bf4995841f168e406c2cb80c90eba4c1415a53db844a0dd29e3cb3d29020b9c77052618c1641a2875d4250ea515e620987f10af1271e0cf89c707e62c7c0b693c7083651e24e3c3f321d6067c9ed89c7163d067e0cf842502da51bc0cf90a18b1a0f8c11988210f6e23446efcc8b0ea6345e0538dea910f1edc4108233881210b20cfc1bb0dea05b40cf8be517760fc4059826326e2377ca428d17077a519c06480d3110e2e12118c23304624b02729c07102e5377e1f687b50fce07346ef82809a2f0fb419d833d040e043c85049db82460cf20cfc9db033e0fcc37a816d1ca6345c17e833b067a081c087841707e2498481c87b50f7640343f694570166520e1318280a8af2f24209867f29461d6ca418bc49a2f276c0cf8e5307e61bd468b826301660fb40dd93710f6a1eec3f6828110ea081c611833b081650b268bc16d13b6067c7298d1724c143362b290189cb347cc5e24d1788362ecc55b82eb295e345a729c19f07e61bd40b68765138e106c72c82fd06760cf49f28207021e191c3a1854f1ca60fb4059826321434a8c0e64e5382da2adc1f89039010a1ee43d981970276394c0f64e598eca0fcc0cf86f503760fc472c80b304c64dc43da87bb0fda0a04103833b05e6104c4084e5982da2adc5d980850716089ca2b4ddf821e43324e3c76507e61bd40b6844124e60f1c850833b067a4f941138207009a17443238ddf047a271c4348e58a9071be4a4c543fa61a12fc25c804b222d067e0b6945507e61d940cf876502da50fc3dc87b3158a0fcc37a833d021e1104939841b17ba2d9c0a0838b1e9b02140ca49db83761bd40b6948317ca2eec1f793710166098c3da87bb0fda0a04103833f0256521419d83bd26e21ed44ed89df1e9a50d45c254a1882239baa42c2f305fa20442058c14a90705b49ed9455278e106c1f9947985d610f2a2ad45517e54f6e1f986f502da1d9491f8441078e0cec9f285d50ba218149ed94790e2140de81b842ca21b44340069116a8df0bb49ee54678826098c3da87bb0fe21e7c3f6944d856a512e07a82470501511e20d901aa887) (q (ReplayFast.packedGroup 6 0x3eb610582df17e6104c73787c727f61f1440587f707ea4f1c9398c229e6b0e0ca0d4e058b4a42c2105c20b084a4e9a632c41d2a1d1fe6967912322361302105c05f1c0a300402f95090ff210649758ad1010a0fdc5d48c0f0cc6415479a8ddb275e41dc10d9095011e12dc7668edf00de3c2c105820d18ca3c52724c2091d9938f697784409c0b017c7028e3d05e230bc5dd82091f5938f69658e3d17660bd41c18eff07522adcaa18bc50386392271ec05f04124c1471e4e599f8e4b3c7ab4e499a0647ca13cc3e704f20c6c186922a9c0b017c70282f117764f841048e489c0b560c9a8950d1c0a39645888e05226607cc5ac4e59962244cc5ac81c5132e264c17594551a8a53fc72c550d9622105c1cf84411de23bfc1df82eb0722543455b92452afe2d629a8d58304124d427d6c6631f594d4602f8ecd259e4d42ac1c05f16962f2405982091c7b38f48918ecc8ff3017c60782eb23661fe2a12c40f0b360504a124803900609843f68282a84b50940f3558184123aeaaa4c4172a9155fe64f82c326511fee33f82630ff555f640f94c0aaf7168c8c3557981820752abbc3e50ea555d627e85868e731b8c39c4159a22a056401346dd8c6a1b72ab9d099119d55c613183e70fc946ce1fb91b2aadf19cc9ca47f980be2ea45b987f917a555b6468874f2ad71fa43f283150505551633183ef11a255ac2bb8752a0d341a432b95448ff3098c3fc556b84c60fbc3f487e5061a514a9edc7c30f8e1f943fb82f327b60ad2829c5a70386414c82a904928e555a61c793cb24cd559e4058358aacb404ca745563aa021f0aab0cebd29fb53f481c555f8042006c075552baa560f6aa5ec3b905e652f415a555d870a0d72aadc65b054549462059250aab30fa408994f124cd542e83088208dbf1b7c27f8308a5b30b7c20c83f52a15076e20a81da86470bd419146e18812536a280c5010dc1441620794cf0e0605148824363881e4b641b1555799162caaaaad54b0ebd554e2b78740a13340448069098aa7f0fa4a9f8af0aa5f0e1419054f9822653e2a67c597299d508658f83e916ce50842d1856509ee461ca975551a3e62d1aaa5c3f12a95553e1c7917124cd55362768ea8aa9723844749023aa02408aaa4c39f087d54a61dc82f32a514a8620d92a0aa8f4cc46e155458ba21a5299ac0bd2669550e0a29524aa830c0c1bb553f822640e2a7cc3e90b1a53e481c4fb18cfe3ec2a89d513103d54f68418c36aa6f4044806817d25c20324a9b553b84fa2042a9cc03f036954de33c82dcaa6b04ec087856f036541be83781cc8ff310443fc55338c5a17aaa98c3bf06ed549e80691e4a38f0c6418791c70501539e1f3952686270c4c1405133881a166ca048bc50b4654c4808900d03ce5254874813b29ce1be4899553187e254be3da88cf2a5b40e4816810f0dc643328c1c047230554061f89500aa5713ec27c8308a49b19e49265107881619fc2cb9106aa4f1ed43dd88110fda549aa94c375044a0adaa93c3b9061a0a02a7fc67f08160bd41f481bb2946165c38188e111c6403488387b711a2202ca86826504ce322c81c902d06b602bc08894feaa4b103c38191052105548e08881150efd539ea738af0aa43101c216551f86da0b4aa8ec2a12a370124a8cc6050441545e18295158dd643fa15fc2bf2325392672491231e9d544e808817caa23010c110550fa022403492283cf213154361f8805f0f6a233c9b89039205a0c745d4550b84d6418447087c321314da633f8fc8857b021408987b085730af41da82b8a4d310543da92692022032c9b454638e1e058ca315269882a16340dd83eb0f6a1efc806924511b64b8417987530ea219f433d88110cc21b94934550980be2cac5d49357181d541e34d8752aa0b196c25e54bf882252fa972c16b25c9540e0b185a3226554063db88d120720c7481654ff8dca1b9c1184edb8d1e3b6aa7ec31f20593be677c9370a0c30fc42c687b711a2418284cc415213153ee0208138a9f31ee43df880111b60c843a982070cb60a829c4c40d2711418664590610ea553de0a98308a9eb18ac38854f380a247a2a78c7b910020c82a71c2e3083210faa69c8010f895236a468bf9071a3052a46c383070e3002a44c0110032023aa2bc9ff181d1bc637885eaa8a30e0c7be52118b1a0fc49088c8aa8834cec38d941388aa114428853e1977602cc59e53d781e2372a9e8d49515e1271e4e3881ea67b169c0529047004d4bd62d390469d63050475851a3867a013419d4efb804600540634dff8b3610540f34d85882a36120cfc03f22c505f620a936880bf067c0f9805e82db534c021833880bf017c1cd817d033e017c20e82fd02da497c6ff8b59170a51041f788869bff37fc92283ef0f6a207c9b88233167937fe5dd83e5080e10b4922881e82fb497c1f9805f072e067c20e900b05c63bec17e816d25ea1bd40be924528ae0cf419d8237057e1ed4026933d28a242541ed8c4719ea198c6ff4efb87e6017c1cb82fd12ff1bd4944405f80be3bec0b682f127b9017e92f8efb00be0dfc0b6897f17663054a0993d11df3412c6c6497f80be3bec1d3819f02da3be41f7897f170a221ca20497fa34610344bf81412192078c2c780c929dd468e1f78ae3152a4f5c1194ef99df22d6277dc3a500bd25fe3e190110f6e207c9b88a95167a) (ReplayFast.packedGroup 6 0x128c6308f65096e37f2776d0b51dc2372c1258ece99133b846448dca9dc715445094c619b963bac7778eed1dd23b8c30d8c60a7d70f8411953e18c724ce29ebc6010c0a0cea7c2c5891f094f462c9840921954ef62049036a76b21643a852358b2610247c2c3e521953dde0288f769a0b164c6824f7b87ca44ea7b2ca6927a229c2441c2ff110517868f984bb22ce11f423284fb0bc13d1e3059234866f472c28983370a213d16007800d01d538de0ab81b29b6f36dc7a28e3701da374a7a2c0ef01e236c272fc06f1c5b010c04947c18f82079a6dbce5f1c5a03cc6db4f439cb64f5c77242898b2a0a240f34e7f880e4ffa703c04328b9379673f8f290efa3c126eecde51e86381c12482551bb93d0e6f28257049a3772703cde1049e3d0a6f2cde51c0e09141288ddc9c0f3dec1238e069bcb3d4c7a3824b1bc9046e095811b222937be7b28f45049209546f74f459bc6093c7a24f659eca388c1238f849eef0fe4025804f276937f677293bd1b9537a66fe8f731eee095c6f44dfda7c237f41268df4a7c3093c1258f8ea7a3100c94c53c7903a16c29d7c67309da523a81bc3e5206e51fa9d3c5b10f8207a2965c38716bd4a462089312a4b3102c9485103903a16ca254c557010e13842544ff785ce1b3a79cc5910a591bc637586f099ff33fc14347fb84162994105938525961fec94b8a6d05ea0e0c2078a590cfe089c8818a7f0b463fdc51d859b24b20d640a08f389fef106c7fb52599016238c8f24cffaa4e1f9a3fdd2cb270a33fc1fb820b149629b49d391b3147606f43fd925914b11fee20783e70ff54e9e10582eb08324e9c9758a14a74f082c1c18a4b04120fdc0e1927105ea082caa18d1323e629fa965d2cb19fd4e161058a82a6a30a7c152804d253549fe8e592cf224612f2916c39115e144ce1048f4e9cb30e7c04c4cff841629945149385147633fc1bf8383072229b450a80990b36105489982df0416299452582091506198c81f88cf201a1d7437c927f1eda48b433b85db1af2554a67fc20b147629945148a83275e33fc53682f5274e4d4450a92971cb14d4617a811327a24d441239424a74f082c5368a8314b219fc113910326a229fc50a856b075251c47b94cffa75e082c51d8a8314ca33fc94b93a699ff0e7caa483f519fd4ebe1058a3b14522a0c53293af14da4f1c16f8a4b04124f4450a8e5994ca292c10483a91cb14f4617a83e902265254a698320a78f082c5328a6d05ea2a0c52c822726a23ce650a8a5914da0ea479c5351882a05049a853af84162a0c89982df274f29945258209073e39629c2c20b14ca169c9c28383072229b48148a14a70b169c9c281f304162a0c53280990836296433f8413073e29b417a93a6a70b169c9c281f30416299453682f5081e106c5418a590cfe4e9e1138ff6a70b07cc8994e598cc63962899d13305d54da61f887b711a2322ca1880a72ab54d469559494a0bb41743a94cff841629642098a830cfe292c3318cff2a8a238497052dd85ea55c2961c15f046e0de293fd22724861cea938d123248e4652934d2c3064148b62ff86070e75471e91693ea987f557c8e385ea803f007c61f4e53803e394a916d4e127e13a4618c8e90803f007c00c80eaa38f1ea401180eaa207103c38194cf22064a42883c1bb037a2c0281cc1252af1405681290829fef07c480d813b01920d6493f82b89f5b169ca4b4f39844e4da49548f7c9d2f098c8834ded9daa40fa67fd36920d23f1a4dcc5a527f9049e1d1812725ba4ba41e3922c835f00fc0d747778376539c8e381d2857b0ff49c241e3832a53740f1420b80be082c15e8c0f0eee017c5b9900300be1054a558bd30b3626ec4dc8b2b07e2163496c8c01202a10b406780cb103e2084808900d0f6e23440f390e925c2555c0e7902d0ea603f436b867b0cfa02bc33092c08eef017c15e8c0f04163a5c1fa8ded252e017c568808517a619fc3bb8bf9044e529c76f8ddb21da3ce23bbc3f5083649c215ec20b20060af47d68ef105de0aac105827726a23fdc6818d0124d210241ef842d103e20843db88d11a061ddc5808b35281255423bbc05f19fe1634a7e87530ea2322c81c8ecd0cc2197418b80a9015e20443bb883508c253cc7855269970a3054a0494c29fef082c13b82bd1fee3eb477882ef26a20e84155805f1dfe52341c6841d13b2277459e8b8507d254042c69269082a166c3e181cf2a6a079a9a8cff7057a017c6178b4b08120f7c216838d2a96163441087b711a240e464587530ea253f408780a70cb61b8c86684c12a7a11942318c2304420e847ab529d849e3de2099c3fd017e04ca7fbc097290e376a7d6c2bd1d2f3bc40f982ee9bdb106c94e42bd84160fd415e9297247e0ea42948eff07063a5a427c07702110af615e900304150af61059297057a082c1fa8ded24e6213ca108e971bb639be11393ab1dbd37b615e820b07ea106c220839f28fa213e4278ded0cfe089c79c92a91dbd0af610583f5057a0ea49398eff0706308a15ecaf10722082c1fa82bd04d6106416f954918460bd420794f9169646cc5c993d1201e05043e282252acd0af6a728af104160fd415e8e6f17263eb4aa494a89cdf106c6ed8ff71dad0af65f9841315e20e445a5953f057a1ed409d90111cde2e4c20d91d4a5df103ca67522b81a6351a899c3f524e5))))) (q (q (q (ReplayFast.packedGroup 6 0x1402348c6910d19342e20a8d0a83bf06f40ef4c91a9ae3242840c59b26211dc603087709eef01c48e7487f889221fa311c5890c453dd62078bd6991b0f8c6464f658b2642f42d74f1f88a608049f04f1d87de1d4278dc3ed03a13bb63db8fd89dc74f647fe4e6187ca44826fed08316ed37be19985ae9b6f0f148f94d61874e51a2646d17103a102766fc82471ee90086010809d0d821b2c393873518de12e430a812308c6478c19f40a38b1216ba04ec021013a1aa435980a3097214348e941238a1a12e2051c09d0d521acc33c80210a9e048c0518f430b2616242d7886d10de403464692e1143132363db93a493eb142c19e48b181a64a4204ec0210e6a027405184ed09ae476c4408de8915b101c691463580ee444a211c40721c10bfe5eb940917c5086644084d68407034ca15409d8e62008601082030d6a028c36584d708a61b1c360809d07f212fc25c82950dea42a423194b7067618d44564203813a40ac04e802105fe0fe435482030d66028c7a18ee711061bd47388c8d2826086495942ff89da00840518ea907f21b1435c8d61237a080c229862d0c8e1c6439289f4813b0e9c0918021013a0b9417080a30d6a1b2c6f284d7216a1b1c360830b0e520e6c38e84231bde0bfc8ed888285ff135c17090b51b6e0a5417f88b09bdf33ac9d88dee9bcb15fc26c409d874e028c6f286b31e860274820871d1dce4764441409d874e028c6f286b31e861aa40108ee7110611e425f80bd01393796399954d0041358636286ad09ad0a462d1854480430084148902a9a9b15f426d447d80f211f24d4c017001a031a3e0c7c10b611a1e31c85ea826f2eb4a048bb880430a4405181370d521ab435986870d6a3d0c37a925f215226a444185a3265e22ac25c846326de135463780210db904de27682911a9a42a492f86f50146135c8de89a90c6a145409b91db08fa220c00b80c71b6d353637a829101461b1436384d7237a0cdc9f7867105b23bb24d4cdd51dea095c79248ad879e0c044d4429187361ccc148868f0d6a4aa4767429189da0e9c399871d07361ca4051830b09ae0a4446286c1115a22c425c91db23960bfc441c8831422154c53c48ad861637bc78b8f251baa3ca4795832f2396128c36b8de485ff33bc0788e608523135c4628ece83df0dc42a141238146169c0f783f905221acc34782ff0e6a1c9c2b785650246135217fc0a305221acc2d384d505221ab435a82ff014607bc1fc86a90406169c22994231a990bfe05182910d66169c26a8729014607bc14886b507f21aa410186b30b4e114c7bb901b22620f2403c82a5266a4612091c4cd0246358419e83c705fe22b26e9d3b318b527d69f4826f8bd609bc4fa4d6185fa107c9728c8699e7164c862455f9c223d9471141ef8b4e028c2af82910d6613542b285a7230a01e40f748ada90a07b2091c12300f244c22afc5a701460a4435686b30abe42a426a85a719e5157e14886b50d161a3c35986ad0d520e6c11e84b92396157a091c12f024622b48984d4d8e7e33ce2a081ee991307cc17349dba78e239a45bccf30b611bbe27684b88ce30f1c1de833a89a34aa499190b6899b42046a6888080430084063429181465072146c5b3040b43041d640a381461aa4347868b0d0e1ad4268820505220a342668c8d043230fc3a284f919a2161a266c28d0d661aa438e84b908c630fc18090fe8523081405186b501ca037c35688c91bd2027637a86a90d6a0fe410186b30e3a1cd425c846311564cbc959809d21fd080e0ff8202840b028c35986a924be0812146c6f70dde30fa102c4b908ca445c99f40a389da133414680a30ce619c413582e10dea47f48c58c8d0186191438c81ff265e27d46b090fe81471334339828d099a028c3638c6f052a3cf2051c4cd0dea0814146955f07f21b3c0518c8d0c8a191c38c801d18de31ac148857d27d227d2441c5571dc5178622985818afe134a266c4ed051a1bd492f93bb099a1b0463744cd851a1bd4102858101ce038492f93bb019237f466884bb0a1e12fc22884650cd202742f084cd0ade1594286850302ee0cfc44188b6899b1ae481590a90df23b9c26692ad23e60f34a6b45e1883a535ca2090ff26a516063b282e7051a1bd4102925f27763d146fe84bb097e114435c85810a1a4b6c19f4581aabe032481590a90df24ab477384cda4da28142a98a38896f0fcc87d4205851a169c37a84b7040a4d6c36586c5191108161fc84cd06760cfc102813728e913361fc80e501be07fc10b9115013a276a25bc4ed0dea0a3492f93bb01ca037c2d381c526b612ec28784d308ca178404e83c527c90d061fd93a0851b1d9427687350e661c741cd8341096e1b046e983f905c24b9c21184b9097e118c635828d0b02133432c8d670c7630fa6e9c6f524be22ac88b84be896f1ccc36787350e3a0e6c37a837f0d2e12da1a0c4ed073603a43b287350e661c7437a80e501be169c0e2935b27f61b0417383f9097222ac25f809d052a0d0488c8cf1188e095466348b19e363c746e98f191e423c7c2fb84a518b61b5c45853fb86fe1a5c25b86ce9d9f372c774824f1d9d4e460e293909eef030c7bb84bc9fcf164c2d84fd987c60742630cc611fb212147f3420384060a829f8cc611c223d962418e1898c3124424e8fce84670f9411944b78cb63b946e58ee91dce) (ReplayFast.packedGroup 6 0x30a41c9838715d63074984870f168a30cc20485970eba276c47043c38e32180c1e18f0a93b71edc8a8480f8e321c7c79643c38786120424d87190e3e1c5439086050c8e180c029854b06f6203c1c38bfb1ac2276a5fdc7190e2a1c84302854b067e1c3c17e833b106a180c30294231c3a2ebe0368bae878718142a58d610e321c7c38a87210c0a191c30180530a960dec4078671070e276c17e833b07860f148c08fa893b70e4c56e480f8ce235848f88ae501160e2c60b870f185a1554712809500d601b4643437b8a961c6438f87210c0a180c7e18fb9101e35848f8837a901f191c0298c290e3e180c2a591f10e2a1c84302833f026a358438c86471f863ee41f2833f021e0dec5a2880f29d2412c8a8480f901e30743878c3286f7120424d8fbf06f6382a407c6f90812165c2acd02524f5152e38c871f0e2a191c30180530a96300c2ac8519021e1be41c9838715a62fec094870f165a30342cb927b11c21edc7fe93b3181d156638f86030c8e152c60487190e4217fc7e18fb90902126c7df8ec91c15152e38c871f0e2a1c8430286470bfe180c0298dc518520e347e5838d1f863d647158749101e3d5c107854b1062427470486f90ab2164c4ed927a9c1314640878e090aa616445758129168a4c6c7fe4e2b871a3f1a704d3b31869371638c871f0e2a1c8432385ff0c06014c7158e090e321c8430286030e3e3d647b88dc51f853dc638c871f0c8e014c1c1831b182e1c3c7144f599f720c6c7ad4e099c120e0c60b870f185a3fd42a893b3185d38267e18fb70902126c7de8e091d9346a42604e2b8e321c54390838d1f961c6438f87210c0a180c1c68fc31f723716240849b1b8938a630186051ed23d6c9d2849b233e379a6e2ce0b1eae3efc18f806f1d1e2ebe0208092906b0ef41df854111020dca22cc10f0a310ace2ca85b1217643a2029c0530c0617fc32386050e421c5438f8719056611623e7d41b1c2911669ec8519021e11646b0921927664e142c487cf18122d141f581cf0f6e21bc7f3880f89ba12e23e7c459036e15043e792630f1d1f3e24d848f1f6a09447ac478f8f1e379c1228e0a8f1f531470a88810902387222cd2630f1e3714577855108b11e3e5758c330aa611669d993848567025c30185ff0e2a1c7c15983f528550e56294809907ea0baa159c6030baa1c54315871f0e32498c9e3422fa45a303a029c7190e4218142ff805327f638a49f08f6c80a70acc38c87210c0a17fc38f862b0e2a17b4323860327d218f48728663175e315c16f817f084a4eec11793fd072a3d5c705803d23a2091c41a80531ef90e5622c878123a2094497988311c560d14407831b072911666f38f71228200c412588351e92014e3c790b700a60232117c63d0e321c7c38a87210bda181432385ff0c064fa48728663175e315c9dd844905660b7c1fa865d276e4f8411787811e923dc43e7845908c24e9401491d68f9f07e40bf8425105a20c440787cf0dca0e0c764887a8f9f293c11383948f0300f43e78f8c845f11247ab8fcb1efa07dc01e8461105a20d43c082150dca21ec1178ec9845649cc52842b38e321c7c31587210baa174c323863d0e2a17b430285ff0c064fa48728baf18ae4a0416f83f505664ff476484409f1b0854122831b1f19508e9d28f81048a3efa764c3f50792105c15386950e22030c8d485a30abb517426d42b38e321c8438f87150bda181432385ff0c064fa431e90e5175e315c16f817f0df20acc9dd8ec90ab94eee30186050e421c647ad8fb9048a09447bf93e11c290ace105859109ca16242d888730f0a1a9410585890b6221cc3cf886f0f6e21b480685192432130408780a722a203dc58d82b30eb92ebe33193b327761624a118a4709ca2ebc5df85912432130458680a707e24c6c0e84baf8df21c3ca188baea847198c9dd8551284a50aca115431881e22de2c988b6a857146490c812d098226a40495425a4c629229ddc20b14954396331809727764394a118dc5140d508e33180891c2a379c7058e2b284300f418d8ff0a1cb025c3318ab321ca291a9ddc0970cc6315c16f94212502508ca1290e5158213042728589014e031454883f127760742a12d2631105508e1058a7aa8430b7c04b93fda7fa126ca0dcf5b04a23ee2872c0851c2a379c705803d08b20e4487253fd9c2a379c7058481048a387485a8df29f173b047eb8f8b007a3fc687284609f173b047f8831b1f813db67e38f6d048a3e2a9fdcf6d04a23f1a9f7c7ad11014f667e193d91ed14fa630287210e3e1c647e18f6904a209147128f8727c3180c2ff819f09814f661288e24a6b34d648b14c5787ea315a6e2cdc50326126c7dc4dc59c2a382c240818b1c3a15046e253c7a4e61c429ddc7bb0f0a19fc35247cf8f9e11829dbc67125d14ece288857d0b814e967b184811eb526e620d89b8a743105c1cf843ca47b0f7c331923ca67f05042068288a033158c80c48598b1a16ac42c902ca66f1edc4688c8b26ca029ca825145a2a245140f35335a4ce4514691532385ea550a988d51307594a2617e839925114b961f2866325625302956c5a720522882948d27f04123b028f1d0bb0b65474e1f481cea39f104c68251758436087400685d1106545c620693b6a1ff0fdc29450fb823a50f2870c3fb22e942f61f493368a030384a6c4307860e)) (q (ReplayFast.packedGroup 6 0x1d1c3a284532a6538763618e1c9a4f114c36e4d1f9a3e346c2588d269c3b1d1c70e4e218e8e1a5c34c8c691c3b0a5ca684e15892212746b14e099b1e12446314cb586ae32d26f9cd4f091a352a6e2c70b0a85362e6c58483091a35a26c5cd7b0932358a688c7470e8a07fc228860f0bd5321e6bf8d6d090a319a602c5f30be235ca4f2c06d1c5920d63b283a529c520be1fb9194901f148431087048d5b18a435686488efb0c743be47d38d36193413f866685d310ec17447cf865e448a3e6ccef04aa093c75c478f879e547a3c0c3f505ca110a3b7c67f118d1d6e27280d30d5d1c7e203859521891aee1f786630c451abe2ca8589274d1a362ca86228c3f0fd483045ff8c5619222ecc5a1083607c22e9c5fd1fe10dc60248295043e17449fb421580d601044174053842a17fc70e4035806a18ac38f87190c92014c00a800d00260dc402285d927de42dc41985d326761aec357868c8bb31c64031805306e20114390805106f5174e2e985d91fd2122c7f745d9891e12847f245d39c4a38842438e1c86f7531412585d286e3014c38a871f0e320dc42ec80410a310dc601a862b0c921c7c38c86c906e24fbc30f437180a60dc4021837a8c3f3ea47d084811f310dee01a862b0c921b2403187191ef209147a74371806a18ac32486c90e3e1c641bd4053806a18ac32487190e3e014c1b885d90d920dee1bd8f9909363ea22ffcfd309363fa21bdc0350c561924364837a8bb3176470a8e25092638822ecc5d90942126c7eb45d99fb6125c7f743718e321c7c315803500c6014c1b885d91c4a36647f48c4d04963e1a2ecc0350e321c7c315805306e2176425085ff006a18ac324871909da3e8a2ffc62b00c61c649438fe51b1631341258f828bb318ac031871918f238746268df306f64a1c9bf84bf03be174e1228de686f71c6470143718c9208541b88487091e38849438e0286e3389424584ed1fdd085610a8e25090a3f6a10ac481091e3852029c71f0e3208540298f2d09023c2a029c215006a18ac38f871923ae3f4c7f4849300a6479c7d04215842a0dc401a862b0c92018c38c91d722c63e042e99237048a0dea2e9c7190c5619cc7d08541a50e12fa1b8c21500c61c641b8437b9a2634446298f6286e3475c8b18f81048a3d8c0ef8fa0842b1c6410a880f090e12cc7914215806a18ac324871f0e3208541bd83710e321c7c10a8fa886f7479c7d44215890e085401a862b0c921c647d183718d7a12fa10ac0350c5613b432441df852a472a081c295279d036e31290f480c71c643908efe80a73f5c2408fe4806b014c30186050e4218ac38f871901b600d43e793d9093612043c78de70e1e0914a628e1d00f620ca01ac7190e3e1c542ff8603006a3f6c06d837b0c0a17b47b48ff51fe600f418d86631fe100d606d837b0c0618142f687210e2a18ac38c81030cc6018c7f08f5b1eb209147cc8f7f22a6067c8768371296239d47278fdf1d6a1c3c02e8035233e08547e987cd0a46187486d847480c70dec081866301b6014c30186050bda1c8438a862b0e3e1c6424984811f16077c38794b128461e047a48541235213142618e411cda3aac0318f6f006e0d34158861f08c21f4c11a41df890217b48cf8e2928423fb2081c0530c0617fc30287210c561c647ee8f6d090201b44198feb0e1e467a06dc0530c061c8438f87191f863ee424d8e0b00a61c6438f87150e4217fc7e186031f721204249844906f618142f68fc11f7e3d5c7e38fcb098a15048cf91a903ee00f432e86630e961d247398eb309861c3c726846100ba026c7e488c5105a1db47be8797102a040c08082b101b61dbc0ef43fb863e3a32177cebd1da2091c6e6405386f6014c30185ff0c8e18142f687210e2a18ac38f871907f60bbc2e985d91b8a0e1c5fa45d98e321c7c31587150e42181432385ff0c06014c1bd83fb05de0f942f686f9071a3ee47e58fc71eae102422486e50cba07dc95e91d1103e20b4806887b0cfa1d6a2e9c6f90e321c5439085ed0c0a17fc301837b0e3e18ac323805307f60bbc38785d30bb20f94204883513ca279c1c692bd1f723f2c7e38f57103e1b9432e900d23a21d6c416867d10f520d638c871f0c561c5439086050c8e17fc301805306f60fec17784090df217b42e985d907ca165c93d88e910524af22eccdc50726503456645d38e1e0dec38c871f0c561c5439086050c8e17fc301805307f60bbc37c85d3078630122e9c70f0e321c7c31587150e42181432385ff0c06014c1bd83fb05de1be41f284090ba60f0c5738b890726409487445d39d0a043c09484090786321c5a042ef8baa1be45fe88350e1e30941778b81082a43a447088e70f6e1f246918adf0a3204a4087915116710bbe2e985d90bae38241c88adf02b635f45f0869505de3ec2704c41f1f963f1c7ab8663063e2edc74785110982041c05e80472a8d20d628884f70e210fee2f683fb106a30441858dc50716358456f48358e1e0bf4612945b06762edc41a86631fe63fac7b6852306e23ada1fdc30b0bda1be46b08dc5070e0e4c56b870f05fa2b9ca2d833b0812165c55983fb0eba198c54888e111a24d926e2cfb91f8e3d5c331803d268d321e1f2944897f7501c7fe49db8f6e152e4108232878710242cb92fd04650dee02986470c0a1c8438a86f90a960cfc087837b0786) (q (ReplayFast.packedGroup 6 0x17b4a598d2e8bdb09341278d5f231a31e21b8c7470e8a005402190f118f2093c69741a3805200dc10f82951909000625181a300021a646a28e1d1b55000628580010ba2128c0d186210df200141b88c050e76190c445907d0b9636bc6bb8e2b194d172e026921286e3128c0d18621000a487c6bb8ca70be600ec31f41a389461be433c850b08d2000431d8621000a15fc2c181a31ad2150c2f983710d0e364434c86431116222483e90db00ca32e403b83692146328491c87291b290dc60d1868703461be4285873f034600142518d9118b6222c83e8d690be6487c9328ca08347128c37c86790a1611a4000863b0c421374002857f079a16f4393876b0e6a30140d185cb0bda190c44490db00ca453c61a85890eae16ac436901103ca2e34a2381f105860dc426045ed878a0f3421e45cb8d3233d2251c50b19e1068e1e283cd0945000628587470e8a07fc2e580010bd61ea40d185ed0e4e369a2f6c0050c1a1cbc285832f1caa1b7470e82571aa90cbe00a8092834707fc3a287470bd6005411087a90a1600141e283d319e218342f6832f067a068c36ecc691c3a3952197c0050c1a0c2c19780050db917b6002860d061617b419786dd99ea387464e8d35281e34fa306c69913dd17b6285807d1caa11ce70e8cf4834706ac04a40018b961be4285800503fe17b42eb860b0c1a000467a86991ada369c39a8d530efa01340828c67006244d43108473034504160d580968003142c306860b0bae17b4310800503fe00046cd8d6f1b52190c445888920fa436c7158065229e329465f8c95009a0414038802701421e6464140018b961594326860d0bae17b42e586210df2142c26e844b000a07fc0008c3b1b421b5c3ab87591b4e16f439a8d530efa01340d18839229607ec0fe89fd0e921d2c9ae85aa83471be41e683d300ca453c65e8c9300e2068c082911302f24fb485b837480031934310844b0c862224000887b0df630ca000c6210c86222486d800108e1172e31086f90a1611a422580050afe160c6c78d690a8617cc2e5860b0c1a36446ca86990c9a1b5c321888b1112452c86d81f900ca348439f90b31971172e2f980050e8e1d140ff85eb0b963644343ce1d1a7518fe836845c8b971a6432688eb13f61bec8d3450b8a1618fc03e85cb232e34543998d448b971b146a2450b8a163874669450b8b96142c63445cb8c0a11a42bf864b1c0e136a285cc590bf2142c2c18c790e621442285cc59000a487c3958c4118c61cb438a8c5518ea148483940098012122c2428d648013317c23f8c58800b142c34394f3001200142e5850d19c6311c2478cec8d0f00240028ce3188e121466e464b8c5248ba31fc29d1c3a040c260429d89760a7425c45cb878a0f4c2c186f526f61452285c50b19e114de70a8c5d09063162285c0050012338c2488c468947387421e41df8d7e110a004c005008638b4004951929e6077c6bf8d8b012e01b468e81ad049a352a0efc005001253cc02195191c5a01b40ef848319e1077e6b68d1b1b1644dc1268d488013025c71680690afe007400287470e8a07fc00484a31afe18140ef85ea894738b4002806d1a3a09346a581ad09450026716806d00121234241850b06fe09341e283d31a42346c0d589f48a170f141e984a3035a06ac4fa8d48894700142c18df3088a4db2004c00919e238b403480050afe18149bb40099c5a01a42bf8005001233c40efc62909b50026716801d0e8e1d140ff85eb0c0a34f2002c0051cbe172a002c7d51c5207fc2518d6d0c1e53cc3438d2503be192c0158d9b000a17dc0048da083bf38a469e402b8c96077c25f4005894638a43ea8d6d03fe183c3438d2529e60014004802b1b41002619880088057160c3718515065e00261258d52800b128c71487d51ada183c2598c81005634443188d9f0962366c32691cb03fe1a1c69281f90afe114c3a383d90dba369430894f3061609dc286850b1946368436b86e9115e22e4002887b0f4e021c0044005915e22cc43d8793000a02da251c7d50946129463686410c7e095c12785371aca35a469a8d491a363874391872f216a23144408d6f1aea35cc15582c5068a146c36b8d710e0a193444288be8a6f114c3a383d90afe07fc02891cb0c1e53cc68882770d0e1b7418586311a3e34646968d290a6e45546958151912e1b5c0a84d878c9a1a643334c6d8faa31b46b48c050e4e35da636d4f30dea361a2e5c7d51c52319c62c94f30b9617c437a8c708b971f5462c8d110c6231b4a79830b239609dc7148c671cda172c2e68e2118be127c34e8c630a1631c437488b3112a199c7274e219cda17343ea8c5903fe183c3438c4f29e60c2c7148c671c42225c45a824d0dd231541988c709cdb07fc3ea8c590c1e1a1c62781f91a2218c4636857f08a61d1c1ec86dd18ea18440288e2918ce39b462f84b11c4231a444a864d10921b5c6388537049a3152736c1f91a221844a79830b093e318c2858c710dae1ba4457887b0c9a393e634864b18a13886688863118da472c13b8e2918ce0f5c1e284b109660a946348e2122a939363658c788fab393424e8e4e846b1f5411a4e4f9cbe311a726ccf11c5307fc3028e288a73231429c88808efb36846b68da519461b5c3be46878e8e1d1422986869c8314344fa4e2b890648e26c3c5ef0be236a42588d869c53) (ReplayFast.packedGroup 6 0x1d5c2408f25090a375c2398ef7003a005471c803722be44bc0488e811d3e05fc07e875b10de16cc31d89108eb7540483f88d1205a17ec2304473803a0054239432f8b7a114c31487571e2212746e8801d065d1d5e2ef85d708a61d6c78687571e291d6e3ad801d002a12143be80931bb51df63ad84810bbe175c39887571e2d1d6e2ef85d708a23c2c3ab8f02892b124c23f8f0e8913114c22884951e021224783449588fe1254788475988a61144785847f1e2917b62f6845308a21d6470684871c1d1d6624984811c2d17b624d85ec8eaf1b14324463b8c7617942ef85d70bce11443ab84c10dc64f1439389950ce6082a3abc45108aa145c260810f0cb61ace35991508e97190404486a501f219e406493408e9307ec0fe87e48e5f10443ad471587e620d22dbc5b719ca339c3068f228c77114422a85130c76504a30fc7150c3e11442dd8cdd19b6411a391c10f22a11c562288f028c1b16e482345ef8c1a153c2c685ef10de35aa36ec3f308851ade204842a8d0f244402f89bc8bdf137422893368b7b1a1c4f685bd0b1a17bc43785930b62183626e860c8d67418c9b2462989ba18a2343c4eb0c5118ee371810f285116f62a7863a8b6f16f468085b68c7718ec31486b312f207142db86868d67165427589ec8d0f164c4f6463b8c52137434385b70c7627b22dbc5bd0b6e340c823468789ba18ec4f685bd1a0118ee2c6845108aa16bc42c886f0dc61edc8a8810f0a2d18de6459365014e18ae32d84c08c53114499784bb0cb6029c310d03326c9187e2288f0a8c1b114422a8511097212ec371865b014e48422fcc45108aa27a42a985110972144c49684bb0dc6196c09480a72422255a2f7c8d10f6e1144816939d22a117b622984510942123c7e645c59f4e14ac756455d86ce45e2290c06d22d1130e91c831d20fd127e1fb92c488bf0fbc33185890ea511761fb908a86e30b7c30f434f8bf21e62015c02b1e4a3c5c2448f0e86630cc474e85251e250cc629185211d41016e2b78518805700ac78c848d1e1900ae24f84871e2100163018866800300ac673800129e61bd40008331000a183c2e585830a29001600094f3078a0f4c19e812f0662344404b800506e2016c854809704ae00046888637049a313a02dc3c507a60cf4097809706e231548548637049e3462002c00129e60f141e9833d025e12c404b83311a2218440028e290c5218ac317805b18aa352c6aa8d4f1ab2357468c844b0c9a45340fc88391ab617dc36b914a80b70f4c1e6862b0c5e0dd402d857f0b06150c6278c7518ba318c1a785211831016e317862b0986092c02d8d210b8a34b21b8cd5318ce1174854433186620004a7983c507a63902198c3310056339a198c00106e21d1c22887450c1e43c439a8dad000a0004a79833109621cd42ae91cb04ee36bc6d585f108bd15760008d1106e218bc67843718e6a0dc439a8d2f0e6e093c678454d87e21f7c9b2402b800213740158cd2853b1a6c8aa40018002137414e450b85863792239c1ad0129117e62d888d1b0d00060008ce708be11cc2858d7f1cbe319a285c6051c523174325855d1b0111ce22f8ce7000211cc6bf850b0e66360a285c00109864de469b44c39a9618bc1258d1c88e738a4678845f88be339c0008ce3098633da22fcce708e6117c34c86130bda142c12b8cd68a1711cc2f780051ec2316423985ef000a46d222fc54d0bda184c23986990c9a17bc002845f1116222483e889d19a6142c31d862118b231c43cc9239187a1834620463ba2ae42d2310c50b20fa11cc2f78005049e346c6958799247231ec64d860d852a1f3a285d21f0a15117e23985ef08bd17b623985ef0002001472f8d63236e316a2aec0430cf215fc2ae454d8002338a239c47319a5142e397912c80030a74000854f0a16487c896450b8002153c251c5830a2101960c5883a8003001400080650946142c6a78d9704ae09346318d211a7618dc70e90ed055236446c98dd3191d142e25180650002340c38d8d5d04ae093463a89e51a59117631b863a80cb000467e8723000201946cb41a3a29248e2032c71d1b3100060d1800108ba019466e445f800a190a032c0650d2e188400291b880cb142c34b806524021cbc310844b0b06368463385fb0dae117c41685170b96174430590b31b3634940fc887b0c9a367c3598da688bf17ec002914680cb33c400286210be6190c44490db00ca32b222ecd690002142c6c781a30bda318c01885f3000a34ec22e8e1d0d6e41f46c88d931116316a0d1cced0946068c000850b0be61a5c31080050a9a095c321888921b6019422f8e4d1ca915366af86cb1a65117e9008cac834735dc00086cb1a6900060d180010e6a33b2000c45f034600041e283cd0a9a33dc30685bd0ed610f419586871a32093c62a4687849a33322a6ccf70df20f341e9860d24020ddc66b8005240209342a683511959153637c857f0b0611a42a68c190a5632c48768cb288bf068c00086f90a1611a4002857f079a0f4c2c18d8f1b3e1cd46a9845f240232f42a6837722ed117e6a98c6708be18ee1258d248c1b353c1268d3b065634822f6c583088a144222fcd3d06571d1c162832a834700042858da71b3236b46bb8d450e8e068c2e88695058a34bc126824f1abe0dc689b8c78834700140d1845f105a436c0328cc106e2)))) (q (q (ReplayFast.packedGroup 6 0x1aea0efc57f03be1cc43e741df8bc20f141e685e50bae12d436181df0ced1b0e25a8451098234f4000801d1a0e09548d28c50896b178422888b90d86130425a8efa8d8717942eb86c30ced12d683b84b519e922e6228865b09823bec1e2801d1172457c21748b988a217842298537131a198c27689ee8bc300242f0474b87ae1d2a04ec09d1d81170e3b185c28013002423980948d7f334482383c507ae000414f46ab9ee609247c746a38ae2187a34ac765093d18a61ce905a85a3103c463400985a20024228862909721aa43558fa28c5313b400442d188a2137425c82d1001219cc32d862911ce1f2447088d1001216243a983ef12d623e4a50868f130d18a62c980090cf24b843af84130d1e25ba2f6d05d25c10b46004865b0ce618a416886a90d5646cc2f684c78b12131c3a945ed8012196c339862905a21aa435591b3119e403400486790b261d7c20484130d1e2672263c3e507de262a168c0090cf2250c2c9858907de1a3c3a98947119e104c95342c9880e530214cc4050859002633c85e50bbe114434a84c71396002416482d113d217b404a859f21364cbc14c8d3919a2411a2f6c969130a10542c588c68593179426385d708a20b244ef42d1898e17942eb845113bd0b262ef85e50d2a131c4e58009130a17b416882cf0592403a2f7c7b727f117b64f4896908a613542cf85ef012900262ef85e50d2a131c4e585d708a600242cf932f09aa0b4416782c90cee27a480788be8013002404a84e5098e17b42a786790b6621cc3c284510972196c35140098cf217b42f285df0d2a131c4e58009012a1afc473881d0a9e22e42d94009939623dc2298025003a0054228859f0ae215a426a88ed120a024448581750592050c6689047001232da3a5c0010541131e27584c68a6f14dc64344c78bbe179434a84c70bda19e426e81f3012a153c2d9886d10e640343cf87850d7e25e40f9845321021d2c4c2497988a642044bc49ed80020f5c1e282df054127a622880c50975272e22985a729d511fe16f847e8bdb19e42f285df0d2a272c2f649df8cee12e24e5c1f30c3e025402989ef12f24b8447088d12006117c4c6491587ee10f22e2c5c51229270e1c083df2aca4e224cac8ad202644ea496c99512591226244845308a23c0c78684831e3126f6809885e9363162499f49998d76250a4cac55313d1258e2c583e30e3d24d62c483e50e3d1f7e22887df1e152446197896891e70cbc4a348eb865e23ca45fc32f127d22e645c891509c227ba45cc4e509be241244ed0c1085516b62d690792179225e2089334911b0e2c10482f52ab1222e208922a9113107c0ad920c8d0f1bd42b793828a2f08247a54095910a244449a80850a2e277c343838d07ca0254204842710461ecc0ce854f00a627b23ccc08b0339145e44487990a2e222c1d487989117244400e8015126a023c82f4517937a0cbc4b183f70386145c2f285d7004a007400a85e700460b8c172843b0866244413a89990446082466383db061248fc49a808f010a371a3ccc889137a145c04a85d7004a007400a802311160b8c172823f1332088c1048ebd1cf20e444e5893503561e62445c8c30a2d222618586868a2f280428b89990d0e0c2c00a85d70446179433b866304123b1a28bc32f2006258a04ac01d002a221404a8517111227b4229845109221274780488988a2145c2298dd11b9e120c4f64517802a007428b88850129145e4428935021e114422a8911010a222428b872b1bad222622884550a250cf61f9833c910b15bc3cc485987ca4ada41dd04b039d0cf617e8397067920d620d92d28fbf114c78a875709063cc23eac4131ec91f3e6818d01208d1f066ed82471dbd1ea627285b08f4f3ca477a831b1d8517b602985ec85df272c177479980a6114422a832f2606255a3c9c38d07591df641482328eb749ec37c860c8eb3164c93d46bfa5c223da31dc2df20e917b619789568b8b261406989b08abf17147ce448b88364882242c3a3096d11fe20c90e680a7005400e809308a2114c242848b0bbe175c324845308a211fc242848b0d8a014a245cc61091e129424d8fd0890b11fc24285ed0d8a157c2298451091612042468e128bdb114c228805288ff17b423f45d3807a174a2afc45308a2157a242c48508a2114c9f88e230bae177c32444858bae177c229863b0902121231dc45108a6177c2eb8e0d1c2212343248e128c1b114c22a91d88917383424c8e1a890b12643248e1a88ff114c22884851c22386423f8e1e890b114c22884850916125c7e7448588a611447ea84851fc512562ca840d0f8111ce1978473092a13ac893860c8c3f13ac867460d8bca177c22984550b3e161c2c084d50d2a0b2466945bd8b3e4d6a2ddc6bf0d960a822dcc59f0b0d12560e1895688e7114c2288472865f114c22885bd065e11ce23985b9092a270c670847f0b6d16e62298ce3090611fc3ab8cf0892b183423984550b7612542dc8586892b114c24a8757005516ee22a85bb0b0d183623984531e2a1d6424085b71e5911ce30f845308a233747858f0119b6121c3068f04865f16f4229801d002a11443148757065e3c0478384910126373a197c5bd0c521d5c00e832f090a12042418f251bae11cc77b863b014e322c8af87b70f7e3a0443788db0b6640b418e86868c7716f419784830c52) (q (ReplayFast.packedGroup 6 0x2499d46bf8012422235ac00926711aa60048f768be3002487e45eb801217aa013c009004d17a61cd90a48bcf01348f643338b120cca1e9c06d23350cae1e9832b0b76094c66b45bf8b26233c46c900d103a1d7c34e85b08aff20a4285c38129d10f4e1958d0319e21c941e984a38b76142c66b43d3865633c46698d030d8e179c39887250e3217a400083d3078a0cec2bf85830946011491285430a2a085435485f10b7e194ea2e81a68be30114002800107ae0f141e684b328ba0a9c9ba45bf8be215fc1e685830a860f4c1ba85bf0ca51aa62bf83cd0d8e1c942c18731008a145410a8719244a150c1e985e906ea00041e2833b096216fca2e81a70be2194e3298bf917ea15445fb46538ca6346465a8d5c8ca7091469683511961128e67884a31a0517c66a782451a4117a6317819f1956192430184c08bcf33c46818cd30d8e0cac2c185e70e621c942f4862f0c92180c28845e98002312c62a8245189d179e6788cd31a060cac0008cc70d8e128c30186490c5e09441238d1889471c9439884a28b6f0e240ed450b863633e2195c5f119a616ec1248d0308760cac365876b0b521c7439a85bb0a1616dc2f38ccd19da0954623806d0a42025c64c817f233648ec66e45e78afe160c3298d210bd238242f38d7a8ca715fc2c1848d0932129432985e90bce31722f4c06d012e06948cd85e91b15194e68e8d1b0b02313a285c7290a150cae2f8832b000233341248cc68be316dc678458180de466a285c0010bea17c4686432b9a06142c66986b50655142e66985810a1642d22f3d07b0bcd18ae2c68c8c8bd315fc2c1917d0bcf151c44045c58d5241a22ddc001198d16de3998d02899300242cf80df09920f341e281f120aa407421744c9801213ac0e1859f0b0e132406091150a6f041c82483bd085d13260e184bb22320752263c40707c6162c229d40703a111461c789948733217c80994a086731394862432f879e0f0419c428d80a2472c8fe91e882eb082414240958012182c9a5409180221eaa029c39923fd00f60fb85fd007a4b02011c3df257900763298685102e227a004c8850011005617e92448013005404a861f0b6e005404a800902e9005600a854f28261b8c00e858928fe233c8068593003a00542a780530eb624b200ec0150a9e0cbc011892912a2154c4eb94792826164c4d986e307d616243a888cf11b2404440e801d0b610096272828c802b177c2c485c510da404400a801d8012114c26e85e709a5005601185df0b1217144369011065e25440e1802513c614dc26492f50046177c01289e30b12171443788d1065e25442bf80150b761f3a00ac57f0046114c00e801508a2131c32d84b901221f3a29bc0230b12171443788d1065e25440e18453003a005422885a3208e340c2dd84c70cb612e4048c6c5012214dc4e845bb8386411c1eb80010012114c1fe85bb09a5009601185890b8a21cc3cf886d201a40442c9832f12a2070c2d486970d7647943b5898b133a00946818cd4804b09ac0118901125217a4012801d002a1324047808501f203ec63c80c9014e4cf22f3c5a30b4e13222f2c5891ad5177e2c492348b8b002422985c48baf162c6b590c1018d17162d785b30b1e137426945bda35621ba239c3df08e51326011892912ea11544eb4473871e10aa110c39b248905d626e85bc818f0f8c35b40238046031c80188ea8047031c004802308320b7c22381750f0223ca0bac0c513d2132435f40238046233411080090bca177c2eb8453004a007400a85e7187e136c26b85a309ba05d40488473127626142e289fb13de050c0438db488e711cc04a862b12de247c4d284151a46154c98c462b88e602542c980c708a222e446e80c50c552336063900311e6106c3c0c0c707ea00242ef88cd05be09ac9d093d280471e0401188f384422442011c009018e008c15888cd88e602542728589047e23ca45cc473012a13944ff893f0b1608fa3c0d003018d1d5e04280f8896b105c25a470d872e4292361c59323c908fe209876e8047031c00485df0046106416f826b0c524f4a011c025003a0054011823e8563106416f906684873b7479b82b11cc5088e20d87808443088494780c68443031c3b282e50132007400a808f0bbe031c1fa876505ca552411182430bae0e94110870c8447031c1fa95490012177c20c826b27a5031e11180c709ba11cc04a88cd0ead12d61cb920c88ab105469142238d861d94361925f08aa007445c8015011e175c11180c708e63cf404a84b50e6a014a361c8cd0d8523b673b824704aa3e22361c0c709ba11cc36180948f831f0476648cd89da031a22ac73108a2115439285108d5723343558245252522fe3988f3e83bf0b0c0ef48b9818e13b490c80c709ba11cc04a87579222164c3ab47df9c7a02623abc32f13311b0e3ef84b48c1b06f420a94808a7f426484b44898b2623721bdc37b1dfd0cce1998d6a83bf54c48e440c783be00542288023018e12ea0efc1df295e163c22884b90cb614fc029854f08e6025430684e10eae1222306c8f907de16246f745f988320b8c21e453f88e602540ef8451131a164c2c483ef065e255c25c94af0cb61d4c46c881d0b12114c22a85af0a9e17e4306853f052119de1fb91c88bc3164c98f41df8012114c2c0847309da077c0298095096b13744c689ef0b26) (ReplayFast.packedGroup 6 0x63c01680591cc6015403e88371d4201e403b8f131dba123c62489692279312630184b30c9638ec9028f36906f3a0c795818f005a016403e813b03623cac06d8ecb01e615061238edc81e7398c02a807d0c5e01ec9438f13066225a4247846e81b700347958e63020638ec07680db0a920cc450940db820645fc316854080b33a0c079800d00e201a403a80731d4237647898edd030200b46a48ecb1dde47dca8c88bf1e5634f42478059106e036a079c0f3058f22fc79540f399fa33ec6a78ecb18923c4c68d8edd00a23a0c69f8dd9005a063c2478eef23ee54647b38059820638ec02c8cfb0496023477e80f319da0b1c7904d538dea1cf26a7cd491dba352e8a98eee9a9334fc1238dd89a7f0114a2e472b8e563cea69ec07100ea0cc269dc709060a0dda69cc4f90b0d00d639e80350e8534de17090508a07140c2c34179802200340bc4d358b2610241c994da994b329485e4d2f8812164caaa4d2d854653cc25e4d2b925235f2694c3e32195349638795029a430f94a01418587c6207c41090110f6e16d40c281ce9217107448546ed87361bb2228c3df08a1347e00091ea8bcf00042f3483587e620d23c7c3c70f1d34761c29322919301b443544d19192134268dc001242d346600092088e1b105c38641e58b36079245cc3c91171345600091f8966f14d459b4d138c0a54423a5c3c50e953446336938c989700046254d0d8002344a61cc0011871341e1f3956a84f309fc13c477787da1dda67cc3f12a5908c60fc823087670ecca5e4cf7876654a267ac1c528e533ce20594268eb710743ad445b8076116a678c3e71d2d33be1f494fc9217535c48546ed883a1bb2268c63309a109be480826e99db00049d84ce787de514a442c39b1109338e0009206995f15bc657497f874e25fa45cc3d71171338623284ba99bb032466dc5a329dd335619591f299a709acab74ccd9ac2472c343489d913a16ba663c13b05ea5492660d04d1db9258e1f184070b2a258c21680ef27fd32fe1f18bfa997b0f7c19c4cb9881233ca65bc4e50edd32d61d094628f9b08040ff87cd0e660bba659c31f206d32c61c887b0995b1b9c37285ce994f0e7c1ba4ca58f6e21bc2ec4ca38a4a43a2335c5511aa108b6113822d0cd531fe3718c7e9943101c97249db99421b8c19f810f13b64542650c58d277932762018ef89937101c1f28c998b36325649d922899271df443c4c918e663bc2647c381190f0f949cf8750990b16548644c838b1251fa640c17d29be4b8263fc10f203131ee4a1882098f3164c3af457984c619fc2bc4c758b1240da638c405219531b62c48f1c98d316541014c678aae4cfa631c22706b131863af869b0b61317e66883da98bb1d9c92d4c598ece07623e6c7cd19de3b641238ec4989f3b3477f8319189d31563db88d12a0255824a1c7b711a2250a628c8d10f6e0faca8094fd1ead313e18d942898833a9c7528f5c987f1f949b04c3d87d2553a61dc5430a8a1be409d92ae986b236c414847290b3163442c4c0593b64dc25fbce7f0759280617a955c86e30dc443749fb80be29ea4fad09910d916b62ca858b0aae16b24f7c4072806080a4f4c55113bf13842d949798286154c144453593be2dfc29a897893c719e426b45358556274429a900328dd277e8018535182e2ed41f089d118461654203842d103e404480681e903ce1d643af80c90cf227446118535182e177c49a852509ba476c61049d18ada187a29ad2190a6a29ba4e5c5891367154c0a18415051114d629a8c2313a2272c5bf8add0a6a308c2ca87dfa0ee029c4d988730f3e4cb229ac7670fbe14d41d48adc93af095479845358fbe14d46118a6f0b3e170460e8087226e376a29aca6f13962dfc2ca89d7136621c43d9886d201a40440bf87df06fe0fdc0e1841502fa4b8469180c90cf230849878479183a0cac2ab80870a6a0674712810f10d646524ebc9d114dd1e863d080f893a3138460e49cd8aa616ba3efd00307ee1f7a0ecc59f249d011e1fb81d9008e10ba4e5c41b07ee27344dcc5a7102f406c7d78816936716242d845d98aa63542169c58b1ad5011e2ec804724a90a7e1f292b10859025613582d320a2025414f49a584d602e407080a4933b0e9c0d9483b87c620ec06349998f6e2344a96498d8a2a4d34288498ba02216d24c3c409130b0f7c2c6954e92f307cc5ef49758f6e23448a890430ea125be2048d04808f028402380088bbb176c1cd82fd0bba17443ad496b867e472c2604657a7964c2a318c6570c6217aa4b4cf211cc603c46ec495781ea10c40e84951902609a24a3c3e52a4124fe47088e70f6e1f240f488c1a2a2230464548d38b3624ea264c58d191a24fc2a6410b89d644040e1859f0ad215c419584c90b0e234c26a91310216107ca42494399164d9449fc0a70cb631fa49dc415202240340be875f019219e46ce423d8c660b142ae823c8013002480e445d80121172496c009137109be004826e8237002408d46f180121bc2494c009266105660048158923f00248c849118012463a485c0091c691bb600486ec920b0024a49490180124aca47cc0091b8523de004943491e700248b748eb8012445246ec00927d9233600491be917300249f9488580124d2240bc00921151f3e0048c908f5700246d1478180124afa3adc00926a51a2600486888e53))) (q (ReplayFast.packedGroup 6 0x3cbc0178483093a12647898dd91e563bbc01d8e5f198100be0028f09005a3cbc2f9802f1bb200c477780390c7e33f467d802d1e5e3bbc12b8efd049e3b7412a8ecb00aa3ccc34c8f3f1e6e087c16292a9001a0ba41b2836705261f4202ac60b052e45fc10e800f001a0cb41938241213e176c13a855d047500e601680611e5d00be0168f2f00b23b2c1298efd007200bc76e802d1e5e016476582531dfa148474180551e26185c0028f09105620b486d916d0ee63a8202cc02f13ca3b7202aceef005e3b74440851b0c7251ac0368201000a3c240168f2f0be6067c15488c5216a398c1a2850100763cac02a8e8300b2010c76582531dfa41ec750805d10fd01660368201212a009c0b1830325e101560208215004e041c2a3403b833e42d428082c1118a22040368201005a3cbc29d91371dfa14e41818027008601ea01cd1371e5500be0178ecb00723ccc9c08eee807300bc7658043005a3cbc0028f091dde397c04b8f13012600e483e834f1c760a544d49035043500e6033883908e100be2fa802d805a3b740178ecb00e6091477e402f805e3cac39b80391bb200bc79592011d42016474180fd000a3c2401d80551dfa060c261872a80b300e46ec802f020a3caa017c0391bb201642a7802f1d06485403282150a9100be0178055000a3c240468efd1e7617ec839851b016d023601c8dd900b23c4c02a802d1dba00147848445011902de01c8dd9005a3b7402c8f1300aa001478480651d0600bc046c1a31e75019677e802d1dba00e46ec80591e26189491b8d1307f2015467e80651d42310c43291932721016668992370c0a07fc8cf862d0c9239c41374055807237640028f09117e3cac2408f1300aa397c7654055807237640028f09117e3cac2408f1309263c848d48e3b0c5a1de4799827f1dde479c8eb860100823cec741831f0ba500e602c8189005b02dc6ec80551d96064c02a8ecb030202dc6ec802d1d0644fc06d872d1d4220c479d80fd0f4a00e202aceef00aa02dc6ec91530206398c0768e3a80ab06340c080b71bb20014784802d1d0600ec3178eef22a6398c02a808d0f1a41f406d8efd04a24de4765408d800a3c24046849b26f23cac76587370327094477e418d9dde00b474180051e1202dc6ec8f21092e06340c0803b22a6398c02a808d08b61e320c6cd4b12d1060605b8dd9005a3a0c0c681811dfa44fc75040b7800a3c240168e83007618bc67d8d1529623b2c0cf8e3b1a96398c04d81931e4203bc77790ed1e6e08f405b827f046908f62fe879511321f4c11accab1e65064e3bc8f3304fe0014784809707423bf418c85d280b301cc77e402d858e064c6ec802d0a3622043178331227e01649fb4193805a146c8bd919f1e56085419840db800a3c2439b872d1e56450479d402d805a01ce3998f3e805b18bc77e8baf1bb2352c73180731e4225a401680051e12125c02a8031216a4fdc7898ea1030e11ba039cbaf1bb23bf431782511d964de47774059805a3bf2017c7251e7d00b667d8cfd04a23b2c777804d23ee5464160832920750016016804f005e376400291631db9001601680591e5e1434795802f1bb201cc789822500ce189410a8ea106623bbc69f80050486025c0d484751dfa20fc1a6823480e700bc6ec8cfb19fa314c02c8f2e805f00b402c8f2f005e3b2c90a8efd19f6013c0398ea11a320622039c02d00b23cbc2868f2b005e3b2c90a8efd032601f467d813b036e092c76e85e700e6036c777418984963b72079c62d23e611f2017c02d009e01647978cfd005e3c4c6268540805f00bc01680591e5e1434795807d091e091c1288eef1dba3bf48a9862f227e398c9438ea112d20624079878a843f232c7774059805a087c77e80591d9609541248dd90a423b7202cc60f0b9500b60168efd00b23cbc10fc257049a37641e98edc80f7094c76540618c2e01ec789402d894a3bbc02c8f2f1d0633ec67e85811dba180c6ec8619005a3b2c028860f0526347c671938b043e3c4c03980771c760a2c2488e631d4208f4076818100c118662c08edd094a180c6ec805904aa3cba301c045035a42522fac2491e5d160625280591e5e093c89b8dd8894b01647978cfb0b0237642528f130bea3b2c68f824f1db917d602c8f2f0b0209546ec407b8c32184c76e8f3700f6232a252c5811bb2016479784a504ae3bf2252c0591e5e185c7418f2b0b0237642528eef19f60954765805123c2093c7508edd00ee338a2c0cf2b0c3a3b2c2c08f1300b23cbc30b864b0bea3bbc1298efd0d9220f4447864304923b748768f370d3a316c30146c980b23cbc30b804522da4634750464b808a0164797848d23ae3c4a30ecf2b00b23cbc30e848d0c951876795861d0c97397c789461d80b23cbc30b860f1dde4e2c71d80451d0651744f280931cc63b7403581f90ee23a82301cf3309623c8202cc0591ddd063e44a88b280c3480c79b4059917e016473186031d0633ec67e8f2b031e3764629804510ce3c4c79b844b00c2187432584b322c638ec76e80930066026c0fc806b1d420cc407e91dc8c9733f467d8c530c0645620c7cf2b00b23a0c016818f106e398c3018c490d9212cc32592251c763cdc789848f24093126731807d1e4225a4250878b1e2648943638f3e8f170154046878b21b643dc9018edd22723cda41bce831e56) (q (ReplayFast.packedGroup 6 0x486410c85910d1225cc1f28589089e11348e283b721951a4e41494c08d23106c16a452d889a113c2c491c48433274448786891302165c4e8851b089e112c90c908f13ba265c1f2840713de530402f89ab103e26ec80888531386079c0f4852d139204ec06486f90c2e13b4347821920ad1a2681c812903ae4c1c1df80bb21f60cc401383bd0ade192e44d81ec8c7f108416081ec8c5f0e842f1c2f118c90da64e883691266245c2c489d11266178c381892513a224cc2c890e1124618fc493838d0c5d190e227844d037a471231fc9d11266438449183eb0b22113c22683f7082e187448c81bd082a21142fe88e711b221b4939875f0ea616ac3b2869b127118761fb80128bc71644227844b1e72178c3c183b725fd0da630e814306d224f40a2894d083e3eb2317c5890a6f0f9431743698a6e164430e8143028a0da431f8449089e11342c483e5238a18bc66c8ce90306143464b463f827625cc4df8639883e475230cc6190b0d18c61ef838f0c5f113c226889d076e47121b4c3f7085e043c09d81430b220da487788f524be25c405188710c4b1ecc290436986d201d4224844b1e021434787461d8a6e112c22785910a5e1e0c43880a28c3313ec162453793a214dc4b046178ed6082a29bc59713a2185c29b89808c2f274492f89bb0c12277468e89c9083e0e3c2049003132e165c227844b1b1a207c4298fad0a5d18261fb841b0025181e131849a86d70fdc20d836a8c071d9441a435f844e0d7a300c40f0e0614b43c192fe8bfb113c2268597108d178e227844b0bc514de20a85371a4517ee2b4861e8b831d9c2e045f591a21edc8a88c7f205901ee2ce807a8be747cc27b81c9038e14f40b08479252914f6124802708ca144a23ecc7b085911be0e2859f1afa03a46ce846f0d2611f429e85eb8656161a2f3c829018d178e248921c8bbb04640ac45db8e0600122e9c65b0d99172e17e949a8a67113c22587030a65170e0de844f089a15ec3e581e68a6f1f143c185368b0314941e1454591c251da2a0c7c302f914e6227844d0efa15ea29bc44f0896050c2974521810a0e440ce44f187e643ca261c2fd0736526412a920c83eb0b040fa44a58812098c1f08c3e893b3f14713824b1f11012613583bf06060a8469b8049004d126e20592cc892f499ca5a8a008927070c66a4491889a113c40c447587e2188a229c075214d09fe46887b70b1a4d9413f8f1a879b0ed413e84528013169c1628475079a0f140f88009085d11d60e185370b0d11c61f08cb888df13ac26a446793f6301a22ec04d2a31116e8418be8888b209c40e881f201a10242c9858918c2040a1ffc58907ca32e21ebc8a71152403446890ea87ab1b5c8dd4013802626e21e9c0131a550f2e009863086df004c2ee436b8026205a085c0130215011e00980468013004c0044369802611721b3c013125909be009826e8237004c08d436580261bc21a7c0131a4d0d36009892882b3004c0ac43318026247a196c01312210ca600986ec864f004c48242e98026240216bc01311f10b5600988f68597004c67a42c7802623ca162c01311d50b0600988dc8553004c442429380261eaa145c0130f0109d6009875a84e7004c344425580261ca2124c0130d7d091e00986b4848b004c3544243802617aa013c013004d09061ef8cb8847b104c810423589be1aea10fc6631c8d085686490131ff5080610492a283ff03f4019802c83df3b3479882491dbd068e1228f88833f3f147be82491ead064e4768e771e92093c7b5418d8b2605ca0c4c413196d061e2098589196d06062ca89ee816f4034808859b016e079a0b9c4e50d7505a68088c688037091476640138036004c049820103fe1f343e041078b42041627885c28207162414f40e1a02240346ff80b7a56a43a203dc4f70ac6151a039c18b030e3752022c5a3008a53ba030c4f70aca42c43d68544808b011416180e700c201cc1ec8cd480e7004c0ff809323e6331466582471889018602a80610dd601cc378406180aa01842f180738d6a1a42030c0e101ce159427b85a300c21c3c8588169004e4334027851080cb472c1b540618aca07cc07080e700aa168c03090b10e0e17ac2b284f70a2a0cac288911908ce4d7a030c4f70aca145435f9092808b1a3c02a85a300c2011427b856505ae0194462803b2529019616b85650e1e107485882d921661e3c1e083d507ae02da02ac4f70aca168c23b8dc4808b039c070806100ca01cc03d86bf0aca01540dc804524c61c4c778407b8e3a3bc2039c0650aca1a3c27b85a32162150ca81803b098a01ec03940db99223b3a05bc2732a2a233437886470e7d01ee1e683d727a50196195807b0596168c2b280650e1e42c41b6836909ee150c2628477083a018403388c301b602dc62f40dbaa2a317c32385eb04de1a441ff86b91aa502de8c5873f2152181c375826f07fd01ee2b284f700ca1c3c2d18543083a1a3c16a89c107ae47ca032c68f0b46019403d83cd07ae0b5203dc5a301ce15940f984f700f6131494a8173038e161a046c3e50b6d01ee34785a300ca01ce2d191f31382134a033c1c323e5019627b8565118a37149e640618d1e535c02cc3cb079a47ca02ac6bf1c6e009a01dc8c503dd00e63208089095900c61b7836d07b500be07e805d0ed900b602e809b0c1100160028f09005a) (ReplayFast.packedGroup 6 0x1a76171827f8eca3bc210ac27f206a284c2cd864b14e608cc1f285b7103e29ac20e82fd042a4912325c135234118c6222823284ff289c13f8a7f0c962924185859b120e18c453987150d372a0481f893b119d18c604a858d07da166c20a81bd29820a7c81b881f0cca197c1e69011201a20446ff875d0ebe04041aa86d90c360bea13fca270c962924155890704fe2a04310c0950b160fb422f8663119e236431090110f0e02d46ff817d0c62073a13fca2704fe192c20a869b0d3a1d94539469d9492162c238829f13b6137432d93728d37166c10ac39b074a0e9c5358a73042a284a13fca270b16192c52483ed082a3bc41718a732982448465f90371042153c08786e304fe14648e58ecc8c970aac20a89070bfa29cc1f1842d103e208480887b71bfe05f464581ff11a629fa318c0fd005907fe04a81ff1ff917f616f85eb874a12da2e6c3c92489170e1de92448af71f0c47090e91bfe1be409d84b4889f1d9c939444d85ca04863b29548812b02542c981210b16113c226933310de16c426e81bb108a23642bd87bf0b9a074405385c28b9b0fc409045c38ea6196c25f433d8dea0cf22bdc121012a162c0dd844f089a164c2bd456786ca1cec3239517048514de385870704850256090858d0a6e04844e8809513ba0f8c20481bb089e113442392288a671c3c25a449187ea4e8210cc39f118502564e88121121e16344e8856713e611342278121037614dc42387b5043224cc2488855012a14cc4c04095882a0252299c9d10836169c0f89029027614cc4e44095889a113c4e88121037614dc42387b500be26ec1f481d1014e4c2c4cb83f50ace27cc10c89330af61f2ca5085c302fa4e244d5813b0192272420c82df088e02541ce8d3a8acf2744226844f024206ec29b88470f6a0864499857b0f96211447384f72362159c4c084152942170c0be930b135604ec0648997088e168ca328546843304844e8805f043114de4e8859b1302165c4f9844b838a33521b3c5670be5086693389ba824327441b389610242112c4c082190a9e14dc49981d7077e0ef498390fb207202ec22483310c9514de1b389d10432173429b89f28bc7165c37045cd93a20d9c4b0812103861726866805506ca171e3a391f2889704841b389d112c2112c2e389d106ce04844b08407121e017c21789bb078a0ff41c789971b1a207c4e8836712c2070c80888ad23e627ca2e3c36713a224cc4e8836712c248644ee8121038608642a7925f03ae4c1c4dd83c523e627cc4e189c90a730e84296c1b302aa057c224444ba3422772090c9d106ce25842968129126604d409089d106ce258422480c5121e27444cb89bb0896448c04282091d7e01bc6e3452d93a20d9c4b0852d20ee2772296c40913a20d9c4b081c30a5a260429c89f30a7713dc2d285ea8a7327441b38961025224cc10c85378aaa27aa296c36713a2258409a89bb025224cc10c854f08e6114440f89f3076f13dcabd43b1986a55da1b3c589076e14e44ad859106ce24f41d889670a6e139429685b110da40343619083128a50144a64539876e0d9c49e83b112ce14dc272852d277246c44a2894f080a1dba1b3c3b70762259c29b84e5089e11340de859506cd14de1db88f087630edc47883b7043225542a8895b008a2514209859309ee14b4270853709220ec40de893d236243144a745378826164c29683b70432153c47087c30eba31a437c912b127914b61db89170432155c4aa44a9a982178c40f448b88f2112605d80c1004d0ede10c8493091615442a983b7095224aa1dbc48b0aa6154492f858908120edc49590030892336488d8cc30252325c65989b4895348644e7448b8b261624226844f091625f40de884710321f0c46790031322117c4fc8909076e31a44ea86951345122e245860913a9122e1db848b125e112466c925f211e26dc4c8911b0412330a245c55713cd0ede2c985890a710dae0e18db703ad028605081b1113600fc013436984c608f21b3c847212d002606f800886a319e406491da84330864296848b0b120da41b383b706a217f448c4351876e16242d2932b124a0d441b5892686a3103c2c9844f089611348e28d050a6e33a466f83510a7632a21dbc5930b12113c22691c50ad633a21b3c3690b12164c227844d0bfa0edc8e285890b5e21cc42184490896171c1b388f5095225da2e3c44919b2143467443b78b12164c224844b0b5e21cc42183b7139e12a447f43b78b12113c2268593238a0ec42d7886f11a21d4443c8829076e34142e685c90b8e18c47fd88bb0dd10da62c985890892112c1b4892f121216bc43988430952279a1b4c3690d1225f2245c52d0432274424989f286cf1694224844b0916106c41780a103e20d9c0258f050a763c02321c76505ca46ca300c5a506d517f6227844d037a16548e2411f89fe059c08f91ac8a5b27444b0858911e214b44a789d112c2164c10c895b0892113c225844d238a16bc0de8873127a210c8d8891709522552296c9d112c2164c321893d0432256c227844d12de471429b837f0a5a245c31883891296172c4a6452d8b4a05748148ca906a225321b4c5950a59086610c85fd127a0da4300940d129917f610c869b13a225842c881bd0bfa355a34dc21913a216244b046018b2e113c225860084330da410c85910d3614b60de852c8d37)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5dc751814117b6034c0428e651bb64154434474784fe0fdc5528b65010a1d949398ddb1cde2dea13fc27f05ca1eb43a38a9315862ad43e5d02f26e11d1e13f82e50f5a16243a34397872e1b223a3c7650e8e05dc3c08ea30f8605043db8b3326422ec23a3c765082e0e7c9398747077e0f741f992450e5a1ed458e926717a11eb62c98aa515fe2d5c98f855717111eae062863a8f4b1654397817317391e563e2880b15da048460f91c7070a0bd46314791958627fc577478f8b12164c2d8878d89ca1e2e2708c328f072d940c48b908f035284a4a8bda8efb0fdc0904779896a2f423b9c4150b12164c5e384e5010a0acc2d888c70df221b443990110fba37fca4a813b176247fc1bc8ba7044a0fac1c8825d0d321a3210ac593178e13942d8886d2022525410a8bb08ed3164c2c4875b082a1da40b98aef17e21dc606993130aae30ca3b4cb9d13fe2f1a3adcb5702e62e423a3c4150b262e7406980851a8e13845df472d882a06f4a5080d304c649b437c93da8e5704ec8774729a5ce08ec03b90ee8de309c401346cd84120e0c7ab4635896a18d438644c98842056c1d08d3b04720ddc024c28b00910df60bb8e9882030e9ca22404786fa289c023859314fe1b345398409020228e426484eb0de2284c2b891008de31b341c98a7286fb0df4023859314fe1b3453984090ae64b948938a808d9b3164023859314fd1afe88188d887af102480391e4808f0f5c513804706fb400c52440478d7e2a040808a3906fa29fc1eb8a27008e29cc20494c10e56207a35fc37d224e29fa1ebc3d714e60df453f854b9286152a2dfc421210d0f5e1be8a7f020228e427581f31286342452b88e123ca2a021bec37d2006040451c8a4907ae29cc394858908124b9454083ef020228e42d3837d1972217c08184dd103e196c806875f097219e463784d9009600221ebca4907de040451c858906fa07cc52b84130d7e2a04331845f0cfe0f5c2df86a08d7f1d940808a39083617ae1fb8d0320a50df63968a490d9a16a40808a390de22a043b583f506fa295c16f92a10d7e17ac53146f1812a040451c872d1492488c52b84130d2e289c3668589120e1bc480687650ebe1d7453986830d024ef408186d70bee41aa396c10114721cb451383f10d9a06ec2c481011472169c37884ed0f36403452b841304c61d7c3ae88110cf21be426c917301ca1d9453990a7277a177c65f86e3062e153c44191f514c51b360808a390d9a1cb6540837d0e511c1e1f88cb886fb289c36188e1201a23449b2865b06f91b363968a7308121c1c3398a27020228e42d386f109da40343af867922e61b3422984d88e5b1c1c080822314711c1e524810114721c1c540845f119e1cae80691e50e5307cc52b4707820228e42d38a2707da06ec37884ed0f3640343f88a570826098c3af88110cf245cc26c80c90e0e29cc081865b0e27114c366470788261d740808a3908360bcc37c826308260ad41128353194e29aa35fca270b12284c85e87b70c4321bc44185ae85f7017406a87b705f50df62c487b510da322c2d880a709ba12fa0ffc82110bd0406483837d04ee040454081ff14ae19fc86b92e311c21edc47387c902fa035c06a82fb2006289a17dc09507e216348a881d101fa00cc3c8410186fa07fc52b859b082a06f4483862114e608cc8b083e5103e2084808900d1bfe05f43ae875f01ae186c157868106aa1f9408086db0d7e025481693650d3617dc17d462186fa0fd417281210c410df60ff8a571492098c1be8a7307c210540de94c1103e20441aa90111bfe05f42cd900d0ebe1d7430d86db0d02032433c80952982208446889071b3a29fc63685df02060f54332939686fb29240ff8a570b360fbc1be8a810cc64b8c67f88e1014e23449b29077144d0df652481ff14ae10540de837d144e1c1c531872914d60bd4ab887c3292a1c4a394c70714920df4513841714c629243b2839f25d6284c10483911eae1bbe88d92cf0ddd1c1e0ff8a57149249e453f858907de098c2cd83a50e0e29ac3b2835510da233c2d78f1d0a9e1b8c01a8a7886ab10540de9011201a0d544084713a432284a310c76525161882383c3a514920df4513927914fe16241fb83ef0b360bf420b857b248a23444368f1d0ea616c4371865b09ba4df21bec3ef03fe295c131859b082a06f427686f1202240344088dff0eba0d540be875f05e604ec37c8a6b019219e420b84d7216a0df2378c7b5119e1bb66458d1726c91b261f982fd21a215ea35fd3af144d019610d922700c91ad6135841d207a403c6b3874b04720a2a10ac39f18c907fe10a81ff120e0aac5318a73088a29fc2cd841507be3252222c0950b3610541ef842d103e40343af875d0c3631d408184450dca1b9c8b246a9a4e23aea0ffc1ff042a1aa453f91a10ece298c94b8a49248e3922354c21514c60fac0ff859b0b121a5454086a914921aec26f8a788d53106413582df272a426432d94ac8c43284c0ee8a6b02ee3ac20ffc21514c6105451383e903fe29fc3108c9914e51a6e04a83e9085a20843db858d206e0a7c64591510c9a026ca918cac8c4307fc53f8a270b364b64524869b0ed20b8c77841ff842a298c513858b07d20aac2cd8415120e18845398cbf046631d4410831d0f6e4c4464681ff2875188651382ab120e4b6452486211502) (ReplayFast.packedGroup 6 0x40341928c3723ca163c0f8813b010a32c2192c04715da2d1c02f8c0b0b1a499c3dc88010f661eec3f687dd0f6a201c08983f10eca1e045e283f505ca048404c8c1f06fe0214290822705ea496412e854f064a1be431e87388f030fc43b7c0b30d3b098c1048280811f023c321c1f300d9097e83b9055221202ec1a6863e811f01b42c48047011e2b0c12f818915dd097e20d876504be2a4c1fb86430c062ad456782091a1a414a12fc765082616243c78593118e4c7433c8ab505ca40c2047c047011e097c3b790030f1a16242c985b110de1edc3c0823f0d391e0660690bd16911dbe12f876505ca011c04b94a48d3b2c7485e8bd084bf011c2c4841b04be17ac30e85d28bd71dbc2728bc68ba7164c3c0425f88361d942f5825e8777104c96e425f808e023c2c9825f09c22d040dd83f1177e4dc49e28c7d01661ed43dd85f70cbe1fb45f48315812a4034209826310221d7c3ae828103fa1b6c34183152745097e2c980470b1216c443787b704be4dc485e8ba684bf16242c985b110de234458e8b0f08260fbc463875309da19e42d3865b287d023e20d825f09ca13841dd808f18650eee12f84e507762f1c2c9925f0f010eee12f84e1074a1d9487f8be91682164c2098bbf26e24f1498f87b50dc6153c80692490e790b46436886f201a23443af87530cf2174a12fd25f074a0fcc2c4841b0d3a0eec04787d110da21bc439900d0f6e234486887dd191645449b282fd014e043c32d934f040e1f4c3618bdb010a0b441c5869904bd1f4e5f88c210716089c04282588fa316247f3408f8eca023a1ddc3a507e60eea3b7cb9d047e2f1a1ddc3f1037616242c9931d0b622e744378873103a104c04290d10f3e231c07c82f3055e0eea34ec589163a104c2c9876f0b62231c5a488730cf2169c3cf8085285e03e21eac7652365023e17286dc80db011c036808f15da2e3c615805f18160e3c1f284070c2e166c2db83990dc250ec2398c1f17de19e409d881f104a1074808900d0fba05f487480c90df2415c112808504b208245e2826b05c2426210ac38926c5023e2c4806d008e085415585930d3a023c20383e506720f543b58aef13ee340468185b70f1630845e3903d088a30321eac08f00da011c10a869d07aa24d43c7c4e115cd1e2e04a8589080e4fac14f9037103e17dc32f900d0eb24b8436b861b10f90f56023806d042a1a74047859307aa0b8413b8589008e101c1f28339126a13743c580c91e864f04119881f202240344648c808f17101c2c4817d24da1f0c80887c911a2207c4738c832aee11cc97086d70bee063e8aa818f0dd10f562c4840707ca0ce415585b7126a138464980a3177e4fac14f9037103e197c808900d1bfe1d64970861b0d0a42fc1ea408f808e01b410a869d0b26162457084150f161dac6168d011a0613940b986af0b620acc4638bb9019221b443786f90cf240443db8dff292a04ec6099057207a021411b8bff1bb642f4047813316751e2e570858905561e2c5dc826b05c21e3c436879584fe16c23c7d0112132525420e8c128f171a5c4e9878384fe1dce04a83ef082a16242d888c710da21bc80688d121d23c743a986d70c3617dc32f887c8d3b164c2c48b83154a0f94204833917221a7417083931a6a0a7c65c8ef11dc219e432d84dd0e661b3a34ec58916ae084c238427f89c2309210ac047042a1dcc34e827e8ee72b84561818187ca060234ed0030d3a2f8c58e874792c6131a34ec4150b12034c1cc874684ff011c2c9827f05760fbc34e8ae103022b0a34ec3ef0d3a139c3b989a117c6111492f8bd08ee710541f7858913de034c3a3c69526251a76059931f098e1a562ab8c2489cf2cec0c08b1c85772e741cc8bb884ff011c10ac58917060f9465c821389c22e22036c04700da084c5c7821525b2400c5a3421595da017c6058bc5042a082c61b9357168e0fdc938839104123aec21d8ebc842b0b8c10a8695168d08565c7859b082a2bb402f8c0b0226451410c91c68427011c5f78b8f08222bb402f8c0b13fe528461b8213178a0fd4172879484270254a5087c70fee1e7c3e187e90f6e27fc20880d300be302c1f581bd13e2098cab8937105760be45a386830d0241dc05380f701ea0a04043821309ce2134424406d8e8e1654023827f0d3a01b4577858909ca05cc6858ab480db011c13f87470d3a1064036826b05be27d43c7406d808e09fc3a3869d0f060fdc2ca8589082a08543c584e502e61abc15985b1118e1dcc06486f910da19e421d80852022376ca4a8ed700d62ec403690568f1716543c587de8f9b403487486f9202237fc09d8379046e49141818448842b16241fb85950832085448a8173074a49c4ac08c0c8f07011c3c187ad8b124b645a4879189ca342a3c1c5890b2a011c3c082150ee610ec86c478182e62d243c5931c8e8f011c13f85890b261d1c5c8875b09ca0fd480182df0b622bfc3bcd06110dd1d1e3b29297093e1eb213fc04704fe1d1a3b4c2fd21a11d1e3a390030ed11dc65b2818717211d1e2c987470f2216243b88bf1163a139415985b10df221b443790110f6e37fc3c0926702761de23b8c589082a27fc3b8474795fe16343c1427f808e09fc1fb87470f9a2b0c20994a101a649b43e387f720062ad41f782630c1a0ad43b2927306a62b623e6c0470e8e09fc1fb876524e6)) (q (ReplayFast.packedGroup 6 0x1edc64580a708ea196c1f882ab02d22ffc4428c5482d316242ca85b110de234481686e30f6e454408784750cba0fc443c8bb9037a274c1fc90d125720bcc609840d092a1abc40d805d01fa03e63bd826881ef03e407b808f008e0ea43b2816900be2fbc60583eb04022e3c1258bc504c6116c3e58b4688b7017c60583f7247e307c17a860c84970fd433982e5200610fc5a383c9054a1f4ca50420180be302c1f5822321fe2f145a3826326e202cc1004169811e011c12583a90986116c2c98169173a4c742708be882d316242c784e102d1163e5c48c690f861edc9908bbe82d316c498e886d02d22d5a22dc5890eca0fd433982e5089a10fc2c983c9054a029c64587b50f6e4044806886f0b6213845c48c1918d2116a261c58924322bfc58e859518d24044436858f0b61092e023841b07521d9429483bf298e180c87f82231dfe130c2d384ed203651b40648edf049617ac4d68b9c8bd7089c12589ad1761130e5998383165103de0238be3185603dc5c18c69202221b43e387f70f3e1f0c46887e901a610442ca84c31772098c15a83ef0b121d4c2d8865b09ba12fc053944a8987011c5f18c2b01ee2e0c63487c30f6e03e433993af167609fea008c8a81ef03e404780471856164c07b8bb90d122cec13f931c81ef2f8c2098c2b0b26169c07b435387f2071417e815b083e4ca4a2f811b098503de9d78b3b07e203da07cc78f01f2011c3b8835317de27fc61b4353808e03e43b881bd0b3610542c4867d0bd61e941f78bf113ee034c634826324da1f0c3e3823d0fca23443fb86830d021b6c3a982b50cca0d4c42a467d811e03e402383a907ea09dc3b8900310fe0fc433e93a10d921f845f88c0d18d21f0c62a8297052a2216a7984c08fc30fc42c4859b082a13944ff868d118e16c45e8869910da21bc43980b70f6e2344a8087dd044a33bc12d467d87e216242cd84150cfa2fc44fb8c2101a631a493687c320221f2438086fd11a221b4473902d26ca16c43af85f7053a193404a467d8b12166c20a84e513fe1a3446386af056616c44d08bdb0cc2197433e80cb0dfa21b41aa87e11071095e12b94ec90ff22145a440f9811e03e40238c3717de19fc209805f18160fac20d81c50b4e503416a901b1f5e307c007903901920bd45a381bb26ae48cc5e2826107ea15bc12484650a260caca9540f9811e0ea42c4841b008e169ca0682d5203640e443f888f01f20e52447c41b0b4e406c064858925420fd42f5878d0f3903e6023808f01920ea417592e701f22fc461082271da20e0c4988c0c81f31624272823f0b2616c4439879f01f202245f4487f90fe2d223c7cc2b008e16243c7487d883621f416a47718ee22e3a442cb1d0e5e2bfa43fcb4703122c7243ec125017e20ba43dc685114220e2434c5f710cf1ba445a883090cb1d1485548558e0a218c41848518cce025644a8838805f0254017402d812a00b2425c095195908b604a822c9093025449f483f812a230201ec095007920f604a9522846302541184775812a1dd2005c09500151dfe04a877e8edb02543b64007812a001a41cc095109120de04a8850906b02548a545cf812a173a418c095109520ae04a887a8ef702543bd481784da0d323efc407080a2d923e9c5ef0f851ce604394ba889b0fd422645d3810e510a163c76728f9023e4e8806c810746f427d82c680db011c036808f0106174c3cd86168ba7020c576808f1856011c02f8c0b071e0f945f78405084e20843db85d3168e1a562c692668ba7020c047804717de01b430b85a718560f94576840500be302c1c78427104207149d78bc504c613b40a8865b18de12e4060832b08c6161c69c861905d246f20a8c8d12aee054486f401387fa004a18ac3e5080a109c41092e50cc6098c91e81518aee341a041c08f008e1a540a8806d0ba61ce41ff879b010507061708cd28107011c3e984e10b4e08cc40f8821104a1fa4468879f17d202542c495770cb631bc05386650cbe320c80683e5080a098c14081f70b261d7c3ae86790d061b5c18a930d109606fc0e080c910c64bdc07a8705010608c23e9c4e1275e2efa39cc0470f1a1ce23e8c58908e11ce61ff85d3808e0544047806d0ba61e6c6169003031a2ee22e9c08f17c61ce461685d317fe1f445dc845f11ae1fb41048ce68fa3400c0a845d3811e2f8c39c8c2d02a21f44131845f11ae1fb42e988748fa3023c0a8900317711ce60478be300da05442d380470b26104c39c83ef01ef09fc2c485b1118e21bc439867911a21e7c98687530192196ca0080f68e734ebc5dc4643858209c22e9c0a70681054604780470b12190c0a88ae115de0f942728cb882a3023c03680470c8607cc2e985890e7205443c7cbe3031230b2321c08f008e190c34acae107ca16243c78cb88c87023c023806d0c861ce413b869502a31624ab483f10b2610249de85df197208cc5fd8103103e06442fb900d0dc20a740a887588d2b164c34a8781a82a322a34ac5890f6e21bc34a85ae8e732cec2ef85571681190e32181f30e724dc43db88210f761fb463e865f278a17dc3da80b307e206ec2c98233062a2f8a39cc3f10b122ee45ce84050b26432c2ab8bbe8c87162459d861d961e11c42c7c4e116810c9617a9258811f190c047806d08362fbc30e8aed0836011c5a3858d00be302c93381130f6a) (q (ReplayFast.packedGroup 6 0x25c1fd4061a7ee01821fdcdb921720bba0d1c26b0472068c2ae4305908612b2167c31b07f5012611b8c5f060a08e402442a5846e11fa136c26d01490a5e2d1836684a75474152405980b2110a0d1c7450cda1d2a0cfc19f034609341298f4884af127412b8e0b049e3df2028c0510fc1068e0d18f6a82f74d943a983eb165901462b2805082e30b7c13583f5253e18ea0b3c17b1b7a37340c88dd4821316142a34051865617c4375805108320b7c2fe826b07ea025c0b3843d27421c740f9810901b60b3c4628dba821313142d181090b0a150a0b3c44708fe18cc82d809d873e1c74859944e80a30cac2f8805080af10543e9405182e21bac1fa805100ae13142d1809d02ce4a5202bc051012e05c4375876507ea02740b3805709ca138457580851bea37ec0c58dc082cf10f49d0841b1ca5027602880970dd60e7c39994711d9d015e02b946128e1015e6f4809d0e321814907854880a3025c0b8832b0dd61d941fa843b086a18b42f984c500a2059c02b9471215a00c48ad41679e8a36e417787192a3215243868e5280a3168c7d7932b03e2037ca388167004e0bbc061829700a21302316c09709ca13845758085188a47ca2f9cce523e505c60b8832b0be3168c2f9417186561bac3b283f502e2168c45d86ad09b60b6c31686491af2181415182a101861f7c2f848bb8dd6025c0b883f511764e84a388db891770e7ca488ece82e3025c3758765087605c435691db0b46136c85a862d26f20bba356d1110d5905c6375843b012e168c6dc9471216a456c26d817111951b7e09d85328213168c084832b07b5151e2c186df07b5042636f85430a8e11e408448b5844e33ca375c6eb0fc11e3e2b283b68dd71bac3c190710f1e1baa454c3f920891d6e0ae932702361d6a453c403080a29423c7c09700411bde37b878e80f313dc2a180792161122627284889147138449a48a1a1f221e244dc82105311c2e2b28e050a6f159438585369133119406184bc911f13b426946eb9026168c80184f70aca015433984ed09720cac23284630be61f7c09c826f0dd6145243fc0c31a59218e808900d10af4e4c0be483784921452409d0710fc30cac68091f28f170b143c547df838e532a3c5c78b017a009a3e9c595274d1f36204886d282221e22e5c39b0b9519d632c82428cdb19d433682428f171e2c01347cba53622123d6c40908e5095e12b849c8f431e842d947a58002532227fc40908263dd2148c2c509fe459c148479588ee1c2c2a441f5884207d229bc4f706ca14dc3c7c4630a211e2e2f880a486e70c0c1b941639a9a0a42029c16300a5142e1ef90c482af0f7c28540bf82c2055a05cc0b9017d1e2611394508f0713dc657415782ae009a3bdc157023206ca3b8c2e510ad1d6e2b5899c82b34c941e3932702ba037c0ac85dd25e11c162ca878918d10b2e2d3920b05950d0ea3d94a086271fa41ef840504c60c4cab840bf817e009a005c34300151b6e1cd91fe8aff0f7c2bf469b9102134a33ec5f70b1d179e43788792a02179a30ec119085d17e63b292ea816f10741d080b71a761f3478f84be89cf15c42e044c787d20742109c5d5233103de07b86a3011d03de109842501ed0aee09681b28427011c10980f7098e27c415d8b8f080e017c60586170b3608cc40f8825202240343ee8dff02fa1d743af813b0192033c37c86790c3613b426b869b168e07045e28c311102415c60f8d8506ae0824a2c44c781ee0f9410982ab008e162415d859308120ce40818c75085a207c80685f70eb21d7c36b861b0c9a1a1444f88a3106a218c0fd897b06aa1c1215dc1f3042509fe31f857d02324672109c04701ee084c5f7827f07322e3a13fc21301ee023c023861717de1014023805f1816169c8148c1f07021a245a3858d0a9a345c646421381ee0f9404780470b1238cc34b827f0fbe10b440f9011098e164c86282bb0425131e1f287df085a207c80885890b26431427093af171207a427380ef098d09fe02385f908121a2413f45f98b1209dc119882111a2320cabb9003081219f42fc42bb98d20aec4d0878a84ff16241f28103085a196c13f861c8d93322c0538deb020519f6081865b07ca10b413fc8210f6e09fa2fcc81f201a17dc34b8b1d12b2164c3ae875f0bd71b5c34186810b1f02548aa44c38752416a242d03f08b7447443a429b8cfe08f20b4c44920ed03de04780f701f205a4171928c851b0fd41d485f884030b7c2424169811e011c0b48c3704022f149ab9219168d08061d4841907ea0b7c9508915171e4b645a34169811e011c0b481f324321e341004269902620da100c5890b261d6c2d8886d10de404480687b711a208049b88c8b22a24d94816898f178e02a405786610cba0acc0be8dff25c21b5c30d80cf01fa092e3bd883684032d240b98b0e82d316241d4841907ea0b7c95089150b2605a4830886f0b6213943d68b9082d32d243c88afe81f330ac07b804701f205a45dc879b1706165434b89d305561e0a0b4c04718561e6c5c1858903820b843398b3b02d24da4830829b051a13020b4c59510de1e5207ccc2b0b12274c07b82ab011e011c61684e503e62e0c0de859502e616c45dc886f10f21edc8018b3b07e211d464591510cba02a4057816907420e9c6098bff081a125417a81110d5e206c02e80f882d316242ca85b110de) (ReplayFast.packedGroup 6 0x5741d381c50f2a5074123811b052254e463740518c6201422e5c6f521990f2e2c58d2883ef0324a0e40ef89da0b140fb930d09aa19bc1e5405180a216a407785eb15a6285c56385cb080a01b40fe90c68bd716a42f58abb0b9601b464985891ad6154456045eb8bd6282c45085cb0b12220c6b545eb880a0f942c4885f103e40342f58955197117ae081865b18ea1b8c20f84250b520e6c2e5825500da164486384dd0ebe1d6433c86f91fee48343a590a481df01442d480ef0bd6102452785930b9601b42a986d9872601822f5c0ef00a21b642f585890a8e2e5423886e989c22f3a36cc5a90b9601b42f5c553081216447c240ef80a216242d4885f104e2074478932b00d9014602880ef0b12285c1f28cb903fb138457540ef80a216240778a6f166e2f7c42f9001104e2ed440e88f10a8d03be028842509d2151c1768ffb10420e2420183e50b521dac6a1874903fa122a028c05107ca16240778a0d1972138456b40ef8726102402883e50b124a64215881f1042209c80687e911a2207464180ef1ad6155c5ec44e98b22100c1f28589071223aa245c59308060f942c4929929d2321c37085f7103e193480687590dae1c0443d405180a20e1c20183e50b1210942d4929929d2321c32d881f104e1b8c806881d0b261d7c84185b10cf201b42a384dd1ce23fdc323864504860b9c32c86d1079e0f0439993e483fb100c2c483891ff64a64643881f1042209c80687e9103a03ba0fcc55713bd07de2d282c518de122c26a40ef8bee0f942c485930ebe1d646b585b10d061a0436b85570dd222bc459882b112a21340fd81f903ee0a7427492f701de0a02028c05115922fd42ab85de80a307142d481fd07122aec505885f103e4034841895b00a201b20fec3e50b1253a440f8821201a1edc84185470db207f45ca8a4f26162c520fec58907ca53a440f900d2106151c2019299190e17dc0fe89890b261d7c2f5875883fb0f94a74881f201a162484185a900da2084643840303fa4a6236cd0830b52124c03641fd8bee0f94131865f0b261d7c3ac81fd0d061b5c3f286e9115e20ac0fb8c3923e507f636c81fd0b261d7c341886692b716245058959955a11c44aac4e11599202617a840b2ae220224a7d42d248925362c6957d0a9a54ec646494b9e9e490c8ef92411f564a7470147558eaa0a0a4a2c3eb2ad924fe0aa9540927b0bd41139389029e4aaa49dc407061b1634972427984c6198c15b830d04f248c21d9c0c90765184e23184b8856f4b54188893a84b708ac15b861304b524eea6a828282a305444104939a4823d5a086c3bf021924d61048b5892672d641048b7282f305e488f4931801a04e2497c3a1298d24b6181811d2549031e4e380c690af404480685a310ad24ae232834c925349d44724927883e531a0b1c8c51a9a15ac2d1803b02c5249620490148b9b0f3c2e64267845208ac125423187e20bd408886e5063a1b9c3f2835904ce08c2491c1fb03fa204248fc3f10bd924661f883ef150d245e33f85ec84471d941114911957a1c0c561490f8b42494a484c38d1515241ea858f7a8d6b0fe435a449b8192126a482c3f112e9240606489e2894b0e0417a84a491e74e2433f88f28feb03f441f407b827601ea1afc7f510160d7a47fc58912f123e62c495768aeb162447845318aa6164c20787030a6215d468247af8b261ed43db87bf201a21bc46d92e12a0e16c2298d083028a14c2365c7af0d9523de41487ac91eb1934434481b8826473c40d86fb0dfe1f8a40bc3f324e50cd61138eb884ab0fe40e2841f07360bf495c91a30676517ca2d833504aa205a24bc145092d23ce3e488e725dd23c62c889cc91db4e245d648cb8816232a012c38f004923ae2a9889c8fc71f8c4184817902e4732190c3b90641004e20f801291bb107c1cd82fd28b60fe40e2945f04aa483409d8085032e043c37a92b8919b0fe43b4c39b0ed1232e1c58c629193051436545318e0614c2461c227277d230606f834c917f0fdc9d048bb87ee4b22427c2e304311f865ed90c916c91ef63818d048f4b1d041bb83750e9719149fb4745882225e21e6c4092afa0f949fa8355079a4d92386c3d91f21061626f85b283070f8c2c58595080e06142d7889d03060a2210ac3e104291bae272931c8d9702141c5819a8d7f16540b946ad84120a0a324c3e107be29021eac2e307a901260008048830b0f8c324818522761ed40c5898a8cdb0ef483046499ffa0f8c0c28191227518ce1648b068c5b0f84579460583761ef4985435f87160d7a2f9c4e50d7e117a2f8cf170d963cb22eeca9b0aae2d8a2dec5a32101060e0c185bc8b0b04942ee403989c600e20c2c58b03090cd619a87a489e3105c278455d8e8a34e21b6c36d109d151e02c80f686df10741b74543881e30ea267c3f118a908b60fd822c898b0fc44cc449d880e50ea030c58900c10d4647087c325c20d440be4443822645121fdc0870f410d9e1f090e2814b406c1e480a4813b0fac892406187ca227202cc6eb00b2018494b404984d60122030c6eb00b213dc16f83f50aca015482d93a10b46106416f826b0e3a02749e98543099e11fa02cc3670dd6018417283f500b10d9e375876500c3018406dc5a306560d9a030c7e10b46110c02a8061012e036c1fd44478cfe1f52221c5a30dd610ec02a806107f7)))) (q (q (ReplayFast.packedGroup 6 0x1b0c1fdc83116590ebe0048051075e003c30484d10b4e511c06485ef0aae18542d9886d201a0fec35245ef8b1217ba352c6c314cd185626f84e114cd17be5308189181113465058ad3155a4d5c545437b8d56477c6f441ef88362452007c05100120ebc111805100120ebc1bd839f0eca106c0e2872909a2003c0f744d18eca490c04b87c086f7014400483af0eca0dec244c5a7216a134444743b999aa01b2007c207043608744a5800f0022175421b83090002486c10e437b812e095e1bd924304ad0ebe52f8acb075e151c2a983b918061b0c27291e28773154c34b8831275e2c921d7ca5f17460ee41d78c028773297c5658ba309da098c20981c5224a162466a8bff0aa623c47b2833310da21bc43986790cb61fc43f4879f283a12fc06480a728990e8e32d88a886c713943ce42d58c821a920b2c58909ca11d42d8865b10de17bc260411f85720ee4064872b06c500863619083182d00260048021074e047c34886f526290086004805102ca008402c83f901dd008601082d5148a29dc7af86c285ab164c2c58189177a09be98e821789c230a20b2c0090b4e0714276856f0dea04ae309897109b100860109035023e180c8d883531166238446883a30d2204ac98a821701861b8c9a7865b21b904c61d1841b0ade1bd465d902b11563ebc049411f8c06106c1759058804340d4511802100b20fe413780ef8b521e52010c5890b260e9c5858263075e0fbc59f84ed00422cbc3ad8b3b210623844688c6d0ea61b8c32d80ef05aa04ac30a93e7067d03be1e383bd12fd008620982fd2652222464f80c90df208943ae901f05690026010805102ca002492f8a8e8013059408f8131091203bc00446718e7647dc338400981ee154c20985891eca19e40988009283917a630c941c8913059408f85a909121336a3c806c891312242a981310a6216242098189239e3d9459b86f90cf2107c1cd85e9239a2304266448994ee1b0c47088d12006117c522411f838a162466a811e869f19e40fb411f9446062459f85a708262cec2a98531239e3d9459786f90cf2107c2f490b5111d03be738811f0b4a03ba0b2c16524be0d3a1d7c66309110d3e1a78603152d0d3e501867f0d86139447287850d4a19045484165a4be112c1d2841b02ca1d941a786dc82cb03dc2a984130b260e941f9841b014621b4437900d0fe223443ae8c7911661be433c82fd0bd212d40b28589044a133406482c523461b8c1d744cd8b4e133426d48c386fe230a4bdca2b08be286a4bbc45f15b925ae2628c2c8e2723443db83f1191645443a980a7021e196c4b5466fa1062b521a7c4ed0b4e071430986f50e2645cc33786690d7a0d3c39d4975810e138407d471389da169c0e28613283a1c4c8b948318826162c7b291cf0d021a0c37d8593263e25d227ac831107213d425791c492eb164c2c585af10de23447b281bb07e20ccc3a887490cf90086010844b0826164c2c581bb01ee21447b291cf0b5e1a0434186fb10de23441f883330ea21d2443449738dea0952428c0f70b16154c2a88aeb0312220a010c0510896008442846cf89da184c986888f08a61b3a428c4130d2e162c0dd80f707e225cc6a88f65239e0ccc43786810d061bec42849738aa61544559886b8ce613b42d381c51037184c44c886b261903fe209826307da162c0dd8d511eca473c199886d10de21e434087030cca20443db8749103603fc0e740218826169c0e284ed0c264c34072888f01ee16441f6858b214e1bd401089710a9e354498f82d10eca283a4b8c5a7038a22ac435c32b0c3100862c884ed0b16154c2ec833305a2196c010886b18dd214646887490ea217dc428496989c24c724b3c86f12c7155c2d74961a1062af24add08317bd1b261fc86c891d7102436c468b8cb60cca309c68b0aba0ba41238612830b155c0c248b38d862cdc8418b48915f154454848a78b16164c7b286e118f20644771489f807e445a44ac86f0cd51d2e1c3892488f7162c3a540518c620142148c4030b160f8c19c411b85da16a49ee405180a20a4408d847b172a063c2a3484da81a2f2a0c7c4090b12063a23dc29100a2046c2c48a4f08123ffc3448b148237046c1a986850b12229c23d47958ed61b2208dc11b14b62e842c4903516421d2e2048ffe82371a1451f83a7023603dc3a5875921061be44448a508e971024806957c8237164c2048a3f0ad6046cabe46858812164c2c49037020608cc1ff85f7103e1384806875f0eb2193430d86d70d0a227c4cf88348d930e9c2b786f512fe4a243a1873d060253d223dc3e50a8e1644865903707861544371870304aa29a20c7c3e50b22063c21642918522151c2c88277080a162442f818fa06e040c40f900d0bee0f0c3af86fb031d09be27685a7074e07140978d6127be15bc37a88ab0a2a1574a2280010f161864820847b04dd0a4636482911482217c40f900d080a040c332865f0b1240dc47e85930ebe1d6434186d710cd1b2602882910d922eac2c490010d122cb2364c6c90d120142364c425224a0a6441087b7080a1b242f5c3ff0b071384593429180a210942d4946f0522164c20283e50532207c806875f0eb219e437c8589074e101486290cb09ba153c2d3888f09b2039485390a88523164c202856b07ca0a6440f811ba01a1d7c3ac86790df244ac2c18e710ad6) (q (ReplayFast.packedGroup 6 0xc1618280f6879f4b9458743058b521dac02c93a885672a1481f8a9883c3198c1f78916825713943824015801203bc5ae812b03c22f341598015089a50245e5401581de293c5ea84e5025600245ae8595037a00548018b150b1616c44378305103213cc2b78904860b00240778b5d0b2a293c5ea84e5025600540f08bcd20062c542c585b110de1edc64580a908ea19741f882b310da40449c48bcb082e0ea413b81bd082a25444a742b38a8e04ae0778b95149e00240778b5d0b2a266c0b9812a83c300240778b5d149e228c5e74131876e1ed2077c015001203bc666928f026233341f9854703c20acc17fc7690af50ace1f89409082a164c2c48a5117be13943d786870b6211d446386af1916115c5ec88730d3203b42a8830483c3151c1f99219096a0aca098cccd0b2616241f9854703c216c4436886f201a420c5af90350ed22bd2097c4e117d90406272813081df0054004840105fe04041fc805901de1a5c09783cf096b0bf44bf43cf8d0a2942097d4090a8d0406004801508020bfc20483e507f216244b68593025e1bd44bf810125120f3c1808b5f25964a6464386b70dc2196c32685f7103e19e432c900d04861d6430886fd10cd0bfe1fc8b610dea4a243c182fe892b34849c44401999a00521a9c5950b120ccc2d7886d10de0d543db827d19150acea048b168323162422f84df24f9062e02e87f5039d01b62ca90111b0a16d40f48c8d1076051c24a4015802a2aec0048b5d0b1201b44d98bd080db0054036800916ba16544cd8059149e2e54095c6e90ee501b600a8abb00122d7403689cb17a101b600a800916ba165402c8a4f02e62e5200ac353001201b400a8a9b0eca0fcc0958ac3281249cc55e412b8b2a247434b8a0900b22aac3b984e1158101b60048353025601b400a8765074a0fcc047858912f21004220412b80da165400a8765074a51e409585571636105477f819103164512095c5890b2a16bc42b886c80db00541f985890b261a943b283f328f22d94298927316bd00560368a9b074a0052028c10f0b9500562c48595158e282402884e500b20acc2d88911002a21b2036c5ef096a04ac2ab8553096a0fcc2d4854700da13345ec857b0ed20fec50e44cd8aae32143e184c5163504ae2c485950b5e1334355812a899b21b41d28014896b16a425a8553099912d62c4933f096a1aae4d98546896b16542c485af10da404420a8d051bfe1be409d84b514a22f7c0b98b96802b105c00a45ef8b2616241f985ef0d4b2bd435285dd0b5d1a962c9886d10de40443b484c50fc214c45af45ef8b262da45178173270e2d32095c5890b2a4cfc2d7812b172e2f7c46f886e86a700241a98abf24be2a2454d8747141113fe3188abe892b00cc01643538012497c1a98495030613fc2ab8b1a89ff165447544958b2a2c642c489b317c62f841dcc4c512cd0d4e5b084090bba164c36c8b60847b1da443741e1945e13945b44131829e1252095caf513622c5a028ca09158e05cc555401b8b123982004c01b001201440958bcd149e46c45e885910262078458a858b251e2f5427285b110da4034841884c83c30024028801b02562f3443e813180a2002400d812b179a46c45e8841b149e2e540988b1526421ed43df900d11b60ea422f8bd50eca14a41df892f21062f2a098c00900a2006c0958bcd083617e436e412b826240d45298b190b16164c0958b9906a6151c5eb84ff0e0622dc2708be0825707149ab93c5263a4c7c5f386e309ba153c2d3812a8037002400d8a4f03c22f542728abb0b26162435d85b1172a21bc43990030a8e1edc4218b150aa611d4645865b014e13042f78bce8037006c0f0800907e608f45048ac70b12164c272860915124d5c2d88aab10da21bc2a3900d0ed2258211ec3f30b5208f452d8589077228fc02c900300da2874478853110de1da452843b98b12117c1f788d90f0e207492f8a1d039e23c408783698b96011a11ec60907e608f402c85470aa60da4436886f10e621c480687b711a2210c3d983b90ed2322c9b2895b014e196c260853117b217be22b80388773154c29888dd162d08f60e285a9047a154c1dc43fb96420634582423d8b5208f42c58d6b10de1edc990876919aa2e5c298806c86d316cc2728b210bb22fc211ecb210be62c120f0c0090036180c5278abb0b26182458a844b17a2154c298931f179611345ca401b801201445e68a53157e16a42c4844b00da154c29888f117ae21c43d988dd0b262e6498f90e11631003e33f83688013002411e800f0036014452f8059008e078435288e311ca202c3fb841b0b4e50340f8901b14ba04ec0648703116908f600d80590012078407b823d030e0fec2a885ee847b003c00d80510012078443e8c030b261394361900311ce2c9440e8c7683c321ac00dc00903c2006c533800f00a2297c8d880470b22106c52082630cfe502c11e41e18036003c004805114be106c3b283a90a520efca638a5d0e5207821b1c58b06c5006e00786ab2362002407b859100361b741d7872b09c217ba395c58b263a08fc5d546dd87520bac0f7401b801e1aac20d83a90eca14a41df892f0e52002477f8edf09da49fc00d46ab801201445d18593001e1a245928615a63a13462708bfc875f2c1c0b98b2c801f002400783af2006151c2f786150aa216cc436900d0d4a) (ReplayFast.packedGroup 6 0x8865598ad7079a2a4210ac30b01fe0acc0288715044201440c582b3061603fc38a925f0b121bd473884f70aca1bdc6748f2904e63c9c48c82150b2a16bc20a8d05066621bc3a4861b0dae23d2110c5930316162411085af10de23444369011061603fc20a8d051bfe1be409d86db0db20f9447c8c830f9a17dc56c8289837a16bc436901110de10547b28d0502fa37fc3a4864d0c361bec2938839238a027c25742218bbe2a8210ac91927a22a820c5c18b0aa6014426680f6831708840de85950316101c2c483e501464cfc4bc886f11a21d2447c8c830bee25bc7b2861b0dae193442a418b844216542c485af10de21b4808933f037a085418580ff082a3d946828dff027604f492f86f906161b6c0c5423d8be23b9a0c5c8d10f6e2eb4597818b191609f49b24221a4be08542c485930b5e21bc02882b30bbe12b210ac05106161c5407f418b8c36234481686d711a20fc49b2902d0e9220442fb864d0fc504c61f2833880a3497c159830b01fe0144098818b0b122aa455c8a9715ca101cabe83cd04422b720c5c13100a2062c10a8589047a2d2459f840712f108f62c48183185a1bd42a985d9267e21bc11e8c16842b0acc028818b026216245818b87172213a42ec8b7f051221ba0c5c13100a20c2c07f818b0b2a0bfc5898b3f07de085438786db02760e4c24e42ff8b12165428d818312d621bc4b18c2883170acc17f413180a20acc0988589066e24641a9830b0b260e5c558891b080e34842da81e90f5e062a1cbc93b0d610d4e5478ca1150d04c602881310b260d4c2c4841513660e5c1e78b3a872f16244d98183177208d461243538566014409885930b121d145ab8b5315e61764274886f16a20a2637a823d87361c4a110c41d05fa0882098c81300a30acc028823d15522ae454b83ef072e2b74a04835315de153c2e5810f0262454211ec05105660fcc144823d0b1226cc07b423d96062e442ec823d0dd10a26159805105fe10542c4857b0512155c5a24289a67e0a2436f8b368af7162415982ff0b2a0e5c26287c310de32142d7855718390bfe2c48b030b2613144b38b8c80a30acc3088051066e164c1f9857b156a2a1ca0482ff155d15ee159845f02e6233c46890110af643546ff43378b262a6411a8aa280a30acc308873b0d0e2a1c02883368d0f0acc343873b950a2a649ab8a048c231cec308875b0b1226cc5878337021e0cf45d88c67177d1d6e308873b082a16542c4817312f2011a308c73b0eb60e941f9877105fa18423b8c5cb021e162419b8b0918ce2c3219bc58907e20cda3adc73b0d0f165422f86870d751cee1f982b30b121cec3ad877116ae2bcc11e88f08ee3164c2c487448eb71cec17e83a507e61846308870f05fa0e941f993d70aca42a239dc2b30b121cec2c9874516ae14c45a8474588be08d446c881d11e22e2239dc2b30b12164c39d8af309ee15944828b5510de137c2d8473b8b260acc35d84e50e57137c51b46d98db22b8210ac5950306101c59b821516251c46203840d15a91bc666a80f6846f0b0c11b86f08ce3144433884b88d4b1024453467189f2091a194d143065118d68418aae88b7117c52142b3861607cc07fc2b3060a03fc3b283a507e6146c04c927308820b941e386f523464f94338843f8baa1744388412b8eca205a07fc009002a0c1415980ff074a18d421f841705fa49143da833d21c2043c2c49151140604ac54b443f8c6a146c2c4843f0aa2116c42886a488b70d049c380a715d6116c55946359552061c502443f882216442d7828910da053c80694a315b904d6087914481ff0c1400a86af0566002400a830501fe154c28d833d0c6a162437c91ce81ff0acc0048015060a154c28d872b0ee204d42988af901fe2d4209ac6f50eca0e941f98341026a443c19f83c7060210fc9c593cf0ba21c4439d472b8dd2154c2c484468dd314c45bf42b38dd20c1400a82b300361644376c40510be1604a1c42b38dd20acc18280090dba177a374c0150566002455083050dd2154456f46e98b1222c450746d9a8122b52159c2b3060a0054004858911e221e4414885f0d5e1624478886f24be12b62f78afa85670c1400a8009056612b436c925f0dd206f42028591003616241f2885f1a4220849cd81e70f6e1d240c588ae8dd310142c88f850dbb154455146d995422b943978a0e895b12b42c488a111e112b62a990030b121d144788afb170e21bc43983f10f6e234442181d10ea6029c32d84c108ae2e0426f808b0c8212b2355caa127122b52159c3050b220054004925f0d561b6420283e5085a207c41090110f6e234415981bd2736079c06b81490dba24dc41f8a968dbb10141f2842d10421edc2c492e50e92062c54342b385662aa236cc59115ca2ac4358c23515bd1aae2c487450d551abe2c487448d5723c4437887911a220a442f8b8708be2d4a352ca9711e62a3234cc53116ed0c1618280f68d0f13744688350866f1ebc0e74305866e0c12342c4ed0b46223c635847707a3091c637433780b20fcc27b8cd507a20e9437a8565066e0cea33ac6450d621af433a462d8da21b4c32282468c231bd49f2445b84c6116c22f41ff83fe17be3db88d10dd913362d18e7109ee159402a86f7048e090c174887687b30f6414b430581ee0c14738854709da335402a824726dd100686583cb0c59))) (q (ReplayFast.packedGroup 6 0x16d4806875904ea1a4a19cc68705ae045c19c8b13160e25044ff844486730b5c343858907c2101c2ca871f067213845a246938a4a03da343c00f15e60b5c2c484710cb3138457e42d7801e28642ca8a1b022e287c2c482d71ad61964376867181b603da32cc8ef0889193e204811714620f8c2c581bb197e4ef41c683171299190e20a858b184a17bc47087c310de43a40f385250b5d18765c080db0bde22545c145cb8aa20f3a2d5c5512812304229ed011037a088620a89230441057e1d0815f036914d640f8821022a044480887b70b6a07a47ec8749005914a65b7855116e1127624e8bb88a2f1ed4252d011201a02b66518dfe80db2c2c9488b24801701b41f1858b080e16540de885f110e207c65f81d1202240344918115022202b42da81e90eba149406b800b22d501b60de84a507c6055c036881e89f70e3428b4131870204c216bc4070a690ace223822083ff2c9c5309321174907d628a851909f611940fa40f382b653da007c00f013b0714378400f8d12003c08b81ff01e60b5c04e84dd09c20d1415983a90eca0f12159c3e9176e1e6c2f7889b1735027616b800f0566027225dc4c12236133a159c58b0b2216c443783a9251a1d941718eff2a02002204ec2d70b1616440ff85b110de23443db886d037603cc0078697022e15bc04e8c7301524d943a889050bee13cc15942d781e607fc00782d709c22c3216bc117160e0ffc58583eb0ade0ea43b28101161903ce0ff800f0b220b5c079931d09ba045c1d4928d0eca0b8c00483c5a4fe313a079c00f05ae045c1e284dd083607141d4928d0eca0b8c195927f0b4e184c2698489033e03cc0f843c585ae003c20d856f07524a343b282e30a5200241df83dd125e040459883831dfd04062c485910aa200d408085aa85af07fc00782d7068a0f1426e81c50a7a4f121e2c4e11672138426e85910a36102426694c1103e40343ac875f0df219e4598815b07420de42d3869a868b1e6c00442d783fe164498e858908e216c4436886f201a23442748f1d02b6107c371892d06620b5a0ffc00f022e16240ff8a4114360f1425d84dd022e2904007834502b6107c2b783a1125a0e5416b43c5822e29041e28a4509770ea43b28529077e106c94682e3147e531c3088a42878b045c52083e90b2216c443788791052540435b43bb8cd629521cac12d08ca54e425d4345868a172c5344345899a0d143358a7083ff003c0ff83bb09ba106c08b83a9251a1d941718529001249fc1df94c70e52313c1ca43bb801e07fc0e2811707524a343b282e30a5200241e285a709da184ca0e86191f8249fc760812d1d210e561ca8a1d1442238410482570776477c68746118e521e220ffc00f03fe288c2f8ca710b970dbc33541ff822e003c2e585a70f3640a400484cd03fe29422f4c5ef1041172e50f84cd255914f6371832b0662169c30985e8872b420c956400f8d12003a1bdc4e50237162c383400f823616441bd83950836169c0f9940d0d22406c064800f08ca0cc43718165278a2ed2007ca4314de003c52843958b5207cca37437b823616441bd811b0b22169c0f9902900122c2459b8b2f162e0f9c1eb437b8836169c0f9940d20362c2459b8b170192003a1a2ceaf10d909260f881ed0afa038c06e82490a7a06c4008809282370d1408b81f302360ea4348833105d60e54394872506f5170e31f811d03650cc6096846500b509fe2a88190835f0f9463840a18022049405081d482a7056c1d0827f024a06bc0ea410da07204340a9864306610436210863f03e2046430e857d021909fe814815b04fd15eea8088e08a6b1a4c43c41df873a077c1bc44e9a1062cba266d083200a055a256c3811249127622f8c2c88b721b4437900d11a2420c22d8534892b21b4437900d11a218d48418976891707cc00443cf8666199414443978b861da21b7c5ef10dd07ee579921916a5045e666805081b329145de85890f5101b62c58747080e01b40fd8354816b1d1c2c584070b2a530465f881f104240443db85b503d23c6c02e80fd016a02b408b80d90f2e1e8a19bc8ed17710ace423864f0cce205444842918bee0a2213ac2c910ae207a029c70f00a5091e1349332844337fc016817c842b0a5c07b4131829e1272080c6e3276900ee2d188c50586353401d405180a20c2c07f85a90bfa040415493e327863402080d25f03160144080830b01fe0acc13b85470d2e0fe42fe82e1031e0882080c30b01fe01442fe85470b22062c15990030b120854388813115aa283c0808ae4826316242c882470e8e04c454b4247892a2832110c6ab151e41843e1421595522a845028a9f05222a120c5c05107f20c2c07f85fd042a0b840e093e30a8e154c110818b081223fa110c051061603fc10a85470aa60b849f185fd0566177c34c421580a20c2c07f85fd0b521dac95d85a9061603fc02885fd0ed60acc11082150a36050c0bb8ea28443014418580ff0bfa0acc10a85910aa61a642048f84842b151c028418b8b12165499f85af0ef22cba028c0510316085437a82b3061603fc38a925f04ea164c2c4854f06a6088420e82fd07360dbc922886d0b6213743388463048e1c24a8a42218db208842a8833686a71b745524275899a0142123c27305fa0e6c1b78275048e22e432c433795262ad41e68ad885ff4fac2458d85103d) (q (ReplayFast.packedGroup 6 0x233c46c881d094a16ba05ac3370b7a16541f6858b01b602d22dec5e1000e16f408b856f0eca486459380651c9117862c485bd066e165400383a90eca15bc01a86e31e3a236440e85aa8b7b0cdc2ca8007243216f45a28173144916f600392190b120cdc2ca82351456259427080d88a83446c923922700b50cde0038337251a045c2b78065000e48640078589066e1d941d4854105c616f457e8a3716c602cc104926f04c61ddc7ab45bd800e0cdc2c4856f0eca0ea401a86e30b7a236478e45bd8b1220742c985ab8b5e1544338454195ee2dbc2d58a30866f001c90c800f066e15042dacb03147a16ae270859326390cde19b8a368a83164c11a427f8b2209fa159c5950b1616bc4369011056514ae8088dff08d214ac2de80f689f30f0492b44d785c619da269cf2d1dce10ec3d344a784ea3b0a222c2090c823b1216bc2d715ed0ebe131860c86c705cc604418d831a2e3219bcafd171a164c375432396c606245c6432196821e345c4859526390bfe533823514c106460c88a3c85af17845184275a48e477c0dc426f875e287a0e7c3a9297104de20a93130a4a49b206cc59502e61c143b940cf87ce08240e740b786420a0202bc59304dd006e252881e801705cc5c340078016070c378805710da001c00d8a4513d22eda02bc057000e003c00d8b53082a29142c9800b2022403410181e91bfe4b845cc80c9027619e42768cdb09ae02dc09b4057800e006c2c980d90016070c4368cd50036001c522800f16a62ef44ff8b990c5e04da00dc00b0386335408b800f0016001c2c9801b019e015c13a80f70b1215bc09481c30b6216bc26e85ab094a055446783ef18da1d4c371865b0a2a31bc2be84490c26134c037815e84eb1624139c2750b61015e06786970b2621b44379011201a09cc0de820302fa37fc87492e10192032c33c861b003a162440c852700ad09ce43788d110da40342c48f1d0dc604a42b794370a2a14645c08b8309e615f427c845708c613846fe83a1042e11a4174888e842f1544439884310da214c79c9009094d040e27c846304e613b404140cf8b2628d42c480cf119e23644689011201a20742d885af09ba193a067c58914be0f9c78e86e314e250dc05ac5cb01ed015e9b380f68037006c003859300ae02d42c482170b6102d60c6801a80af015c00d80070b2621b4808820302e6278410b877280af006c0078007031a2e1a00dc0070b261112003c00b000e006c64980b50b2a251c40f88212022403446880a3190602b43718056816b003c2c9858905ae16c200dc007001e28b400d85950016070c0518a470aa21bc200dc407022e19248614007864602d40bf801b080e040c33281bd07c20b2440f892318ea16540b9901103d2033c2da900d13de1d6463c82ff0dae001a00dc3230592207c80885b50b02006a05ac323080e16541f0800b0386335407b858925ca172c05a8a7c8647002c0e18cd5066e0c8c00581c3001e03dc1b187d109c21624094856f081213341e193bd02062de437c86e30cb60e8428a873d0e7e15f436386ce86c70ffc272833989c22e3219bc00b0386003c08b8cd50a52177a191c00b0386003c66a80f7146e15442ef426f88122272128d0830dc649720e7c383064501b681c81d50a0204640134057a86e03da005c057001e002c03681cf0c3a03242f7854080af073c036800f00ae2ef45c3859504de29da02bc1cf0b1601b400580c904a2165419b8a4509ca015a19bc36306710946007800b00da073c0648b5306c628d20e7c06d0016003c57d8a23019210542c487d309c22ce2036c25100da073c2ca800b0192101c0f49011103e108c3a38117071a2902128c1cf0b2a002c064840703d24044abe41cf80da003c0e7825116b617a40e7800f022e1e4c5a74251801e073c516837b00d9073e036858b001e073c41088270f6e2074985832b146e0a5c33580f6839f003c036800b0192045c3c983e30b1628c4059930b2982195c4ab87bb076a1fb4128828082ab0554496406d8016032408b86870b2a101c0f49011103e008c319400b80da002c00781cf0b260cdc5a980db0b1603dc2f7853591c21f0c43780ad0b5d0cde007800b039e164c276806d0b160cdc29a930b263e1ed43db9011201a193e1a8853d815a03da29ac00f001601b419b85930ce20fb42c585cb14e10cde2c98a35263a09d62708b80839f01b42c5800b001e045c13a8b53148a2e8c5de859507d213942d8886d10de40443db81cf021e0cac14b800f16a60cdc6ff856f07424e3a13ac06d001609d42ca85350dd609ba29ac595088b29dc19cc6bb09be29c213ac06d0016003c5c39357146901b6007800b15f6045c511827500da2c64173902680db13b45858b251446336c3fc806d041203c672b81a701e2371a13ac00f00162bec2ca8b0b144605cc59f400b84ea002c007847b0e8e0f8c2c58cb905af13845aa400b85ae09d400583e30b1602d62039121085a207c808900d10c616d43ac85a30a4a011a005c27505ae045c0058a41149a16541f183d7080e162c65f842d022a044440f88210a7a3bb2005c17f022e02d4203859507c6162c0dd9121197e10b40058534816b16541f18a6707ae02d216bc275001e193c51642758d0e165416b811704ea2c1c4a083df13de111213ac5890d0e0ce42ca83e1080e432c164881f2022) (ReplayFast.packedGroup 6 0x1bc406a900302ba1abc069926d0df25024634901110da27a440f87c3000e045c20881bd159a2acc56b83e7298255c41e78adf05e6153c3b2839f082e1e920aed003000e045c28d815d11061abc0038a0707d60f3a09fc0a90bee09a206bc5a3065655d434240d581aa035c0bd8b69027e2c0c0c380ff15522dd4652854716b616d40c641878b12104c2c98983000e151c2b783390b6222dc0c3886f0e062dd44668b7e830f0fc42c484130b2616c446388b710de1a0c34086fb0f6e234448281d1205a13cc05486e7048d04fe2c48b690826164c4c181c30d32335407f8aa917222dd4478855307d618bc437887310e21f546828333170e23443cf87b30d061a0437d83f70ea21b9c4258b8d10561384043889101f6199c05380b10156465403f810f0efe04fc0cb417b81ae03540bd85470b26061c0b98b4c82f7035c27280d50b2205ec1158015153632942a98af50b6621c43d98173169a0af411fc10f0a4108ae28d84e50d86239c40e85b30aa60d4a0bdc59101ae139406a86990b1206242d8801512da2bd443781e908ea06ec3db88d116c2198432e91d3098e40b42b783a9021e02a437186e50a32145422b84f3064605ec40c41e9881232f2097c3df0531035e06a8a3d145e1624395823e81ab035408b805107f203bc18280d7025e31a4808886d13d250244bf82fd183904be06b80d5060a014408b940914de0bf42de40d781aa03bc39780ef08220c2c182811707f2062c02885952812479433f90d7029a05249c38589047e137c06b89031091035e25a8a2081ab035406b81e9135e08ac2a38ba1025e0a42115c415002a50245ef858912f22b1c1d0856f0d322c840978589082a165445b85b110da21bc252852b01c2540485a8fba83d3035c06a81e90a8e03dc115858b053908ae27285950b6221bc3db822b053b124c1fd422b800e005485e86eb155507a606a84e501ae00542ca858907d61a342d881858cc221b4252828882f7085c235826881af162406a8c690f92239c970867901a649b437c89ff0f8622c4382854f09ba138406b817b01ee01e62d18cd523b601e40e480ea80cf019c07b417b8aa60b1206bc6810d06019400386990a8e1bec60488d1082206f41f5875102f61d2414e40d581aa296c06b8547000e2824023801519aa070c52a8a1d09be16b206bc58911f600544d98a09000e0fac3d7908f143a322c8a8811502220acc2a88a5481ab165420880d514ce479433f88e721ae1f2440e81e901ae08ac2a3800714c20614505422b91fa16540a181491416001c8478849143d035606a80470a8e001c2c4822b142e33542b28a7d0aae33aa115c5950822479447387c903d203242a38047047e13748ed8cd520d24dba06ad4090b120fac4d980d5058a29bc1d0813714ee105c115855114f908ae2088595037a16bc3ea931310da0abc4a7413787d616242f040d58b120fac2088595037a479433f823f088e238447188e721ae17b429285230a3e23443a481370cc2197434f88450ea2035425786e5107208ac313429d8dce025414e415d82ba282a355c59108a2154c3178af48d370e845eb42058b120e3c10288f0802f005c0034699a006001a2e3c007153116160038ab1263e2a3a2b3c007022e2ab45058ad30d7e2a72068c547000d01fe03f80d10f4108c62058230858b162450b8aa903fa1c120aec6af146102e60288a0a814b09d475e4017857a04642c280a5002e02e2052c5a7024a04642c282c50149056602280f681434c9c0ac815d01410ece1d9932886cb08240428361812e371a02ac1c50b8e015427b85650e160d944c642938cd20a4c1b085668c4b18943dc460584c6181222cc3e90616081ca7984590cad1a4e1048a2c8d0f1b2c4654675a0062912338c2e120cd0c961c183248cdb448c92381d48caf53c48e9464f8706193a309c61304122a62327c411127919261138f408c67347458b462f871e1014030461d8aa616442d78879105232944d987ad15f50f3e2c48591079d13e627c93a08c331294632837f00ad184e07f8009153914f613585950b1616c4437866d0a7917a61d084152022403407081e925c2220448045e1a242006c11945bd87f225fa29fc3e910de408c43c453d8b26162c29f44c98c8e19d2244c4ed0c250cde20e9300816b169c05a43218f36122214bc01517a5019613b8064831705fc0c540ff861603fa136c0bd04d903be18580ee8523166c3b941fb85c2132205ac1c50c31001e338829103f6001c05a80650b2a162c14b85b10b5e13945e185ef11c21f0c0564297822e2e941f485950b1621b443784a50bde0ccc1908bc28523001c0328a4683f7001c007806516a9001e19580b50b16003c0038065022e15bc1d4829701ee164c2a8866b10de23440fd83f10ea60a443a843218cc20a220fdc8d10f6e2d3c0fd8cef0a7a3d420fdd501169d02d63388065000e48642c48a1b161a019400392190ade0ea408b8b0707d6109400781fb0b2a138408085510eca0ccc14486611625019605a83370b7a001c00783a90ade019499093c50f6a1b8c80683210eca51dc39e4321a6421ed42ca931f0656486414b84a5064101962de8337000e02d41d481170bc21d94032453da23618da032ca610ade019410486cd18a23da453488e10f86349429e45e18b7a0cdc05a858b0b2a29f406d845f01ee))))) (q (q (q (ReplayFast.packedGroup 6 0x164c004851b0aa623c47b2876507d619e4168917308a64c32079c0f300ea164c00a8009038a1bc4652855303a103ce00a81c50de2162400a85a700f201d40e280090aa6122498693af09da23c443c88290f5a29141f383330656196c05a80c1097d01e603a80150012071403c860901e6062666a804681e716246528553088e28aa03cc015038a1bc400a8075001216242a988f1088e21e447b8a7680eb06bc03c8015038a335407987650b4e0024185855d09da12248b9930d0c5a01d417290a70ff20c8404b819281e706bc13980f30b26005400481c519aa162407b8189126e2a5c147886f27aa091a147c9e915d503ae004830b01d509ce0798593002a07142c481af140633541398a170bde1882139c883088d06be03c8187802a00241858007027f0fd407540798826164c00a80090b4e01e4097881f201a1d7c33c858907fe0a7c26e865b09b2012e25c84bf0656012c05a407981e6061c03c8015038a2a3c2c5818915ca06bc2f7886f13d22b7a03cc18701e6104c2c980150012019400385470b120624139812f00f24ef414f83c3103e138437286e70dfe403409f875f0d0245544488953105509ce0c38007002a169c00481c5045616240c480070a8e01942c989e1048e27a4614424787d6104c436886f201a23443af875d0ea21d4c34186810df61b9c2c7423d82b638c20d7ccd515c1061e00a800901e6061c20981c51406283c29f82d319aa220a0c3c0150b4e07140038187035e08ae2768673103506be00a8009000e151c2b784cd0b260fac1eb8589082628ac537853f2652056c1d081550b6203943c584dd0729061e2c480070a8e288c0c385f114ed061e0038547088e154453840f3802a182407985890312005400483eb002e104c2c98187053201e440f829f09ba1384806865b0ebe12e433c832b15d6119405a941c830f169c0e28ae502bb13b4244941d02470cac05a80ff81823382079c0f30c120052079c015038a005c50786f1002a005c28d88830bbd03be2c58c3c81d74a842b783f5083607142d386910aba07c409680c308ca03cc260912d051d03563948f3480f31014285401581d601e400a80ff153628bc07780d516c617740fc808710f220a43d68b610eca048c07b8565012e3892091ca9b145e34745af844d169a1fe41b240ff81d601e406a869915ea0dbc003807901d628bc2a389e916c503ae03c80d50246057407f8589030e06bc2c98413039208ac2a3808f047a03ac9339321169d03ae2c987b5201a1d7c33c80ea847b171c4b48aa2845701e40ae80ff01aa048c0c381af0eca08ac3fc8ecd0c2632942a982d7169d08ae3b282e51de107262c98589140a28c485e87b710de16bc2ab8a36835f286427687650cb23c8a0c3c58902ba03fc091807901aa1a5c0d7859308260724115854701ee061c2a784f7120a2084437885f04e508ae209858903023ffc09f41c9940a28c44c38a34835f16240ae80ff024601e457d8a8515ee104c1d883ff0d56196c26e854701ee06369b78cd4830f162c98f840116a506065508ca516d90576091807901aa0194003854700b205740c082e50ce613b463783a90eca1b54364951b18ad06062098697030204fc2f7886f13d22e020c0cafb15fa1384863415d81aa01e42098589000e151c0ae8a35089a28dc51985510f79057600384130a8e16447c28551146d04fe0dd84130b22217c1e183cb031e208437d86ff0a3a34bc9998681027d048e0e186f101aa01e40ae869901fe4ebc09181810a621d941fb818724e62daa0c3c07902ba1a6406a93af0b1203fc091818111e221cc3cf855307d60ccc32d8c6f0ff2029c4ba836516a906063b2851b0b12104c2c98a9d0b8e2a8c1a983eb09da27a427082d110de36247f7873711a255c477983111e39048e2c4851b00f2057434c80d50b2606042a988f10bbe21cc5c0879f09da13844ba8ee5047a3c8c05386c1024607520c0caa106a606ba0aec1c30de201e434c8a0501fe28c42c980d50a62154c519858907d618bc4788333146a21bc32d844d0fd228b463782630d264b7a03cc0d502ba060403c818701ee151c66a84ed01d634042e2936e830f16240cb89b30bde2a2203cc0790b2a03542088c690f92239c3af8679030e03dc075ccd509da4d9c6dd81c900ea03aa0c3c15d030201e463487c911ce1654208875f0d02034c936861b0f8606f437d8589116226cc28e8819027e22ba03cc18102ba01e400a8a1d1412061c85e80f70f1e1ed203cc15d0b1206042ca80d50822063407b822b0aca1314470886f0ebe1d742d886790df2137403c422b81fe165450f8a0319aa340451287650aae07463178a22831b16244d981970bde280a0c0c15d01aa1a5c0038547031a060400a84150b12065c0bd89e90bde2c6a0c0c18d000e151c0ae8595037a03542088c6901a61f0c80887c910da239c4f4940924da1d7c37f86fb0d0216240c088b10a3a206409f8b31089a2ce209fc8d10f6e0fc4645902d26ca1d2409f418d82ba1624003854701aa06342f781978b2a14d20c6c0070a8e50242c480590b2a288451284ed0b5617a4436415d8386057434c818d0de200542ca84150b120fac4bc8ac10b962aaa0c6d3af01a9061e4e58a0882f70fac2ca81bd10da21bc80684a5124623443af875d06661d4437f86fb0c9a1b9c43d415d8386) (ReplayFast.packedGroup 6 0x182045c1c30de2003c045800b001207041f583330b12164c2d7886f11a21d4432d818b13662e0427084ed09723c5c791911b0a1a1cd41678ec08117003c045855714e1022e004800f001607040c58a71148a05fc3fc80970722022c030c2091bc2379c39a8de28017003c0e1800b002f154c378400b87d6003c2c485930316070c00485af066621bc32d88d100c2002c66a849c8017164c00780170012062c1f583330cb616242d7806110da214c68e89b30016070c19580e90b4e35f413885870aba04ec279852f08d2136c1938463098203041e98c11182e09fc5d6400b80162d4a030c3fd04d6031409987cb054d005e0078017004b154c079401787d60ccc53b86630ce9003e00480170d320144057800f0b12009456581c112b10096007869900a2005c4aa8699001e014400480af03822ab4490869705560a441ea8a9c801f02bc34c81c3001200940308589038203bc26e810101ee1a3c8ed85a3001d040600b8699004a01842c48009015e070407784e1099a2b5a077c5930b6211c443c857f155d01860798061002e13840578699001203bc08083d5154504060128061002e138434c940915ad01862c480af0b261a6402880090b6204042a380f7024604dc1fb82e30c02171c3b28060826f070c29d8aa082471624004841519ba1f4a080c86d201a162401280af0d2e1a6400482ab210619bc1ea8a9f082a05ea012c1c30de2005c012858904821384057800902021e6c34c8aa2820304dc01240ef8d322b7a012c0af00120364012869900a2005c5588adf0ff2025c10480891b8d0366171877c804b002401280af8d3202bc0e1800901b22b740f98aa901cf502437840d9a00602bc2c98699002e13942c485b1092a03ca057c699002e02bc31881fd07fd02be0049003015e005c34c80d909ca07f206cc0170d32164c80180e7001203bc49b8ab90b1203640758aa881df005c34c85932006039c00480eb01de03ce24980f681df164c00b858907d605cc31185b1030a171a075c3f704bd039e5728173156102be0f98566814707cc54e407583e60022030d2712265012634b818e804b0ff40e189a50d1e0b84135841d10ca19c411c804905160a8200bc1c303121a6400480610d320094503801707ee0024a048a0d0b12065c468845f142e0b8c090406183e62812012c699002e04cc0048051018a05c200bc699141e10242c480250a8e281c9728017142d009634c8a0f0812164c05c851b071a220c030402185c21ad200bc0090d1e070c02380158b464d9c007c0e701e50026004809d0029002600b800f09da00542d38009038a154c0c9400f804200540e280250a8e33540078ac2804b009400b80150b4e00840e280a300ea061c54484ed091215743b284d90c5a012c172865b18fa2aaa03ac0750147009400b80150b4e00840e280af0456028a057c015004a00840048a53143a102429f83ba804b005c00a85a7038a057200bc015004207142c980af01d6335400b854717e22c743758b9c802f00542c98017015e0094075841b0042002465285530c662c8427285b310e61e7c1fd83eb0c46196c58d85d30e72029c06484c103da09b449540eb802a02bc00b80210012071450e8ca50311009605780170042005400481c519aa03bc652855301d62c840128b1881df2f8c58e840901dd03ae0048ca5143902be00b80150b4e002418581c50b52182466a80f71a3a154c3b580af05da35147d485070a0a3a2c7d9831f0ff23d3a057c0150c12071466a80f700420024009820517ad01e62a98060802f164c00a85a7004200240e2801700f201d4080854701d624745638a8909ca06ec2c583e90b6221b4437900d0f6e234484184c723a62af405780a902220cac56084750ea20e7c2c385510cc2197437186e509e618dc8e284570a0612bc134821708da1dd2075c01500f200842c9801700ea04041fa80ea8203003c5558ac70dd62a2203ac0150836169c0108009141201d4a0681f114a20e0c663407980420054004807902022b1c0918abe8203005c03c80150042071466a80f70012040420481af06f614fc3358bec835f2c84091c58900fd04062d4801500421dac00483eb0b2616245f384e50b6215bc436900d17c2420c34d81008147003c5558a8908f62afa03fc59303d101e60108a5b0c62294a03ac02101a2282200bc021002a005c56386090042005400b84fe804301d400a8009038a169c01084ed19aa122407b930d0aa6048a010c075002a071466a80210aa603da010c5e500ea00540e28cd5004218242d380790826164c004886d10de21cc80687b711a21e7c361875f0eba42f44b28b490d061a042a986fb0b120fac3a98751048e17dc425832b168a161c270897509e601fc05880ab04d21dfc0df91c4804300542d38075001207140108cd501ee154c05184ed0327122426c812387d61a2c02540a38b26028c436886f10f240343db88290d8642f43d68b3e8043005403a8021038a33542ba80f6804301d400a85a70826164c00481c510da21bc43c900d10521d7c3d6867919aa03dc2a9802109da048c9864021838a335407b86c311a2169c20980090b52008400982ed177a0f9c3b58fa91a8a350c2c487510a0e55c418b8e8a81e7223c19587df08ee161c22484fd07a101e600a81c50312005403a80f30b1201e427685a70826)) (q (ReplayFast.packedGroup 6 0x13949ab85b108ea2ab443788730cb61edc4218c8b014e130422b81ff0aae00e2030c04f015e01d4030854700fe0092057c04f0b2601d4030800f017201e417f8a40809f164c03a80610b12003c0058009143e2cb41378a8b09ca151c68585b10a622bdc4398b23038a1e7c02740798a8e154c012407580c2003c004800700b20fd416f92a100ea009496c852880eb003c030800707ea002416f92a10b12002c50f8b2d0f222bda030c589001e0024057859300f20fc402a807500c2151c03f85af066621bc468902d0bee0a240f9818106f62dd2057c00f00ca0344057818f180502be03c80af07e203442c88589001e13941bd86230b62196c43788730f6e210c64580a709822ff422b8551007102be03c800f14be299c08d84df14c101e6007800b165a18c459240758b2611ec3758c0280c32e8c1bd8baa80ab003c05c8a5f0306122c518404f80c211fc0648756801f003c004804f00ea01e405780f7008a003c027807500f202bc07b858b0b26002c262886f0b62137427084e500aa0d445c640af8012154c2a880af017a2acc23d8c7d15be196c17187651db502f62a9851b0b1600242f79223032e0d4a057c5510aa601fc559935715d501fe2a885530b16164c0048aeb06f6139456f83710b6101e603a800f009e164c03c854701ee01fc022800880ff162c03f90bd0f6e1efc43788db0b624d9426e865b031901fe5038a17046a284203cc51b110501d62c9804f001e002403a80790a8e03dc022800b00fe155c5868173168901fe0058a8702e62a5a03cc00b0aa622ba03ac00f009e002c50185571449013e003804f075201e2027c00f009e162c06885910012001c135805900ea0b84339807f081234bcaa5853f0eba19e42d886f91a221374368887f1d521914323872504a6546412183bd05460c1c3e7407f800e002400780d10aa216443219223170101d603a858b01a215442c8800900fe1024266874706f614fc2d88339280a307203fc3e90b1603442a885910a9e002461484e50b6221b4437900d094a2344482908317021d442be81650a1230440ad86e303e901d60688551000e002403a82df07ea4a8496c8a3680eb162c0688591000e00245388409099a34bcaa5853f0cf21d642d88d110df213743188a7d05c219cc75486d10c8a191c3928243238229a2027c00f01a2154400380090986001c068800b0012013c03a8b39099a2cc40aa867305c21a3c2768899121501d62c4800b167201fc5a2404f8016289200bd0110441003e00780170b26013c2c585af10da21bc80687b7217a01d401280af098a03da057d0830c6a4c8450640758b26162c2d7886f0f6e42f443c882910da403400580bd2a02175c2c2866f0a8d013e2c9800f002e002c2c483eb0b5e21bc46887510dc601d407b84f70aca4334288804f0272071c66a4075801e16242c985af10da403400b800b21062a344d9807515f1005e00b858b01a2354443787b723a62344a808cef205a1b8c18b856f08b23b0a00bc0d10b220024003826b0016005c20c82df07ea16242d7886d201a426484192a115f1005e0688591001616242d7886d10f24034414879309d1003e00b800f0b160fa41cf85930b5e21bc3db84c7014e0094199865b0975009600480250a8d003e00b800f0b260fac05785890b5e21bc46880d901d60e7c3a888710f661fe41c880850a420c7c04b8de081d7002c0048a870be6213c54b40d980160024427897a815f0e7c03cd05b001101861fa82df0346416a007c00f002f164c06c80170b1616bc2f3858b0b2616bc43787b7217a234400583eb0012283c2c28333205a151c373828903e6060200bc0d900c2162400b406181b20184005859307d6162454783330b5e21bc46887510dce1b9403c80f7015e4cac57d40d981b2177c075410181ba07ea075c56f07420024003859300160fac2d485890b5e21b443788d10ea203ac3b582e118ca2bec0ad80ef8576170a075c6e31f861d0c18e831b1d2611747b440d981a2354443783a10ade540477a40bd941e055c5064079801600240f9861c80c3002c2c480171445015e0e2841d04d60fd431d83db018602f418182c1054a009a012c2df07ea1de46a8401787be002c02b838f1211003e0048629000d002e03a800b001e062c01280170aae2dba00bc00b001e062c0128593002e16242d788730f3e00240e08b4f07de0ccc32d806109da12fc5b780a712e90096004800f002e162407540178016003c0c580610b26005c2c4800f03860092030c5890016003c0c581c3146200964d986f0802f2dd40b99003169d002e0e18cd5001e164c0058409071e01e407b400b8012005c01280d901de003c2c4800b0012005c17181c107ee062c0bf85531a3a23c443887b3020228cc0308b5082030fdc8d081ef20aa4424087837f033218fa077c00f0b12002400b80eb9366009206cc00b0012036400b402581ee00560e1868f0029005e0078025002d02be2c985af10da403480881bd082a05f46ff92e121d2248c065813d0c36193427a4017801e002c2c985890b5e21c43d98017047e4682030d271012e0182045c3911d79005e00781c3002e002c2c980090b120fac2d783330cb61eac045860101d6116c07b408b8b12003c2c981c319aa03dc4d98a2d032228da005c00f0386005c004800b0f36022a030c391010a) (q (ReplayFast.packedGroup 6 0x5ee0038c2682e7001c6174171800e2ea20b2c00714c9057e0038ad082bb001c6054155800e30020a9c007181d04f60038aec8273001c56d4137800e2bc2099c007152904c60038ae88253001c5254123800e2eca08dc00716b1045e0038bba821b001c5e44103800e2c42080c007167903ae0038b4281cf001c4ae40e3800e2caa06ec007145103660038a1481af001c58f40d1800e2fba067c00717e502f60038be48173001c5a540af800e308a051c00714f502860038c06813f001c5f5408f800e2f0203dc4150b3617d447087c321d2079c37c807a80ff001c30f8c0e80f31024315406d800e01b203ac0071846039c5c9406d96ce2f74a04821480d7001c5d987031789016e0038b8f29462d9a027c0071816016c5b9401d8b2e10240dd858d2afa40448068dff02fa43a497086ff0a4e211c04f801c805700d41b580f6802b005401a80f70ad6187a00ac03501ee15ac05080070c2e13b401a80f70b4615ac0e1801501ae0cac027910b0fbe13f417486470a1e112423c802a80cb001c5dd820918010186003893280b31674273404f800e309c5f58399171500d681a86a3000e00d400d81f316e6013c02c805ba8122fe202cc00702a6135c5b98c010b32070402d8ba8809f486400380350c2e299201ad219000e00d402783eb0036043402c84ad16f90166003801b009e00d402c803903820fac28d859902622ecc164881f20224e64064868f09da04a42b791bd18361294289911b08ca008432980891bc5016601a804f0036043402c4035800e0e8400d8153009e146c01a81c100c22d6449a838d0ff213ec7ab86c100c901862cc806080b7016c16440618812008c02dc06d103d00d6003804f0c2e001c1d0801b1506400c525805b0dc615bc53d876b0069016e00381531476101c1c6923c809f006c030805b000e01ac00d9003021a2e140038c15081a053c17a8bbb0e065234027406b80c2006c035805b8dc604a42b783312252040c02d406b800e006c0a98b850b2e01ac467806d8742107420a900d0eba1be449f92c3089201b2035c00720062eec03082090a36434c32d87f900cb05542b7812909da31bc06084490ca6057a030c0070c2e29d202fc21d23be490c8919175087e36cc721824f1ca101660038a3b138629b2028c4090951006e35180070036014414b8a5900af001c02f4051a432014202aced50ea10146344801b206a001c5328b73180226f4a0f4025800e515a00dc68900a2449c003856f0252006c01284cd16fa0e840aa8055260d014600d8025084a423c1768051099a015c5af405182520754053908f10be333c73d881f1042403418994a316b5006e2b7801b09de001c00d8051004a101c28d940917ba0e848478b9f27d6207c808900d01c24e6c9708881019219e4a0c40518ade009402884ef00370094847842505da0fac2b7801a80af04a40ea856f0a7101560dc81b300d6112200dc4071dce006c21640518b320fac4f780070ade04a41f59307095a14e45364049837a0fac17a946722e1009602491270049012690c8048809f033c97c835c8043001c0104049a60e001c5c28be514ea034c0248c15074204a42b7852c809310440de83eb029e0bd4381917125ae1f0c3e387c50fca1fdc40582ad19e500963518007004a486430b4039800e185a012c007243229d2010c2091765002e00387fa801310840f681f101ba038c2be8836800f00240f9800700a2034408b800904020fe401282e1004200e4005906111c220841198dfc801700e4003811700a20024100800b004a034413b830b00922bea01cc007022e014400482010016009417080210d2e1624068827707f20c2ca04819720c2063c59740258b52001c08b8051001208043b580590d910086003811727c60022007c2e10e1a0082003c00900721e6c02a804f0b2600944b4800f16de01542c9804f004a4c7426e93210f6e001c0308351011d0096027805700aa009401c800f174a0dbc0fc4061809e164c02b80550b16009401c800f1366154c98f806080af013c02a8593004a001c0078aad12d22b3202ac04f0b16164c003800f0172015404783b914c10156007804f000e02e42c58039001226cc3cd81c8809f009401c80090d2e003c00582ab12922c1c02a8291009d0156007800b0b06287a027c79b15ed00960278007001e151c02a802500f2154456640558016003c0278039001216242a38007151626cc298867315ee2c8c4f68056809f00e40078593009e01d402a8065001e18545d14055809e001c02a4075809e0fc42c581bb000e003c2a3807500fe102405185530bb21a944b7833310da21bc32686ff0df6248c46888692059028e3a3800f0146002203fc0390a8e013c003800f15960dbc2ec40758a8e013c003800f0172297c2a983930bad01963a3847b00c30d145a7404f801e002c50f85eb1649001e01c8009000e0a3402780390012001c170869700c2488c0688065001e063c003800f00122db4268853c80c3013c068800f00c221b43358a6080c3003c027858b14be10241f880d10b2200e4004800705c209ac806908324f631e452e86f90cf210741d08619066e0b6496181011461013e01c8009000e0a34007800b007203440328697031e2c9201cc00f0b26013c057806100722eac4b483628073018402780af0b2601d42c4800f0016) (ReplayFast.packedGroup 6 0x95c8ef819e800300dc16f8003001a00a4102803124320b7c17180010016082c014800d040a01540818171099e23843e18d2501ee004408d8171042e04342b780ad21d24b846ff817d094e186c37d867b029a0524065820f0422092a02ac1030b1a05c4091838300aa046c2678cd70f864e2410a405582e2048c17a83eb277203dc01dc0552a4a1b8c09d856f001100c602b8002805300341718057005201fc0af93572432038a014c057001a0b8c1058439001600041048ebd198a16ec1c1803b0116029405780b900224dc40c387b501c217342b7803100510296171800d0016015c00082091d7a0e0c16f803b0cc64d5c763828b01d635e4222408b826e4d5c099403b85c6082c90c8137007604e2039c1f3031500ee30484390832057c110866320ee41540de80a702ea1f9c808900d007610542cd875d25c21be433c80b7221208da01dc41504c20afc4a2854480534d640db401188324ca40ad957f03be0c0c38d82bb0581003616f82e30002002c1058439001a015c0f9818b00c2022a006c085041607740088c45001900460bf8096801b05fc6238f3d05de3734398909f00e60db46df4003806e000417181e7001a004416f8129014a000c005803b05120364016802901a307cc0c2402da07e486406e4029806e0044000800b001a000c16f812907de029401d8165037a082420a82b704c2166c14480d90832233c46b88d9202240343f6878721d24b840ba86f90cf2029c49f92c30a02009c05b82c31bfe00a406e8125105d00a601482011cae00b40889150816f0b740f58378814b07fc1c1838b02ca358406c403b88320fcc17e832906750046006800b00020b7c094801102ca08247aa82e30516079c6bc80a51ea5004600583f30832110416f812907de00040058011067e1b8c20c800d00060fcc1978d67238602dc06c874f119e404480681ff21061c9c379804703660c9c9dc813b0076061482781e4816f004400583f3083211040058001067e05fc393809702cd0046006810f24be09a2006c2df02520b8c05b400b85c610ec1d2800a80030b8c16f800d087610dc10580d108320e9409483ef00060004103821b043a49c40b280110baa03741cf83a9061207fc06c83db100609ba006c2df001a1fe2068c129016f198c0f3400d80ae003492f80dc801b015c17181e705be04a400691cb040e198c9b288d70fda1e1414280a7097a137435380a58c82028a006c2e305be0a2c305865b24c24b6c0068f470002000c05282c31af236e2052c41904260a2c45c82dd09e220ca02fc7bb0f721fb440080b6806f07f401b820b05ca017c1fb80a5024e017c1fb8037014a48fc0e381fd04160b940fd829704120e0c1fb927107523af2052c05f03fa00dc10582e503f60fdc0fa808500ae0a5c938820906c1017e0fe803704160b9402b805f03f60a5c10481fd01ae02cc1f680d1038e0e0c07d81f5075215ac05240fb822641bc13740d1996a0e7c150405f83fa00dc10582e503f6015c14b820901ae017c20b9273073e0efc1e082a1124e16340fc930b0f6a40446ff817d027603242768d3b24fe13240d38f3c80bf071c14b80d10e06103c0fe820b05ca07ec06b80b30b1a125c0fa805f07521b3201bc1fd00ae10ec14681fb05ca0a3c01b80fb054215bc8f740fb8542035c06781fd0b1a030c23283310982027c371865b0c82138c3a6404da02e4d9201bc43b006e0034020804d05de42bc79e4037821e0a3c06b829707d210ec150817f051a07ec17280cf086a07f40f781ab0706071c65a80f70d6650a4a8086610cba1b8c37288e11082128c2b781cd0df21bfc39f8835105618f4a8c885d117a20b426981c9101e022427184ab01f600dc23041cda1d20a8a0d5c43b03fa06ac6e68089013d06ae21d8cd7021e0a3c150843503563bd40e682a3859607e20e6c1dd01ae01b465a91510a2e03da07dc0fb08620732150c0d703fa07d40428057052e044c1c8829d9cfa3734148d48929f50a3e146900303f50a3613b918880b300d402c80f6851717449a142898722059213fc3e704c60824934828083af0fdc13f81d701b109fe0ff81651a3a03ca01fc041007e20ba139c0d903fe34740b24271889a075469280f9006a09c4a068101031205f43e187b70f0109c606493290312034c05e826b083a0b849b5426f85ea044ca9740c58986061402b818b044203140c7905b252e0dfc089826b05be0fd42c694290d661b8c32d839f0e6a0a840c682f508b103160c2805704d60b7c1fa80c526a20af2136c76b1bb6275c766426980ae1acc06e425f817a089c0d7425381d6247c0c8424f86020e9c9a241539102011485a407f82a615b403f42478c9a19f2003c007126909060038466845f001c117423f800e471a105c007041508e6003948c846b001c883422b800e2712110c007154d085e0038992840b001c55b4201800e24320ffc00714d907f60038a5883f7001c5cf41f9800e2d9a0fac007158907be00389a683d3001c4fe41e7800e2a0a0eac00714e90746003855a8393001c2b041c7800e2f720e2c007166907060038bf8837f001c60d41af800e30520d1c007178906660038c30832f001c5a34193800e30da0c8c0071715063e0038b00831b001c5be418b800e2dca0c4c0071709061e0038b92830b001c51d4183800e2b8a0c0c00713b1)))) (q (q (ReplayFast.packedGroup 6 0xfb400781bb03fa00b420d83a90eca110430183bf02ca24bc30881fe805b07f4209812904c6033c0ea940d03fe007447088e311ca23a43f2880b0fee20a4214834b06920d1c00b834f19e50076841809c802f104c4948760801f00c406e81850b1a01740fe802d03aa005c0078129127600741e680f700a607fa007c3a703aa0fe4019800f0ed634041548078801f003c03cc38703fd00ce77f93c3120d005e0ea83f10b1a06ec0b2809b00f2108c41d881f0066044400b409b82ca0e340ea402d83fa0ea4000841920b64a3421e812900760f04ab9802c80bb0614100809b00ba054c1d4928f0eca13b40b383c502c9059e100809b00ba4a34947812909da098c3b283a905560fc42cd841503764ba41f98817078e0f240ff946d044e3b440b3810f22a247ec8a24167849e05b42648db882a708040c2809b00ba0fc42c681d522c2221c6ef4031830a037406c815307e2059c0ea89870b6e059401881fe82cf059c0b283a502e607f40c3c001096d05ce1d282010556026c02e8765102e07fc113838b02823b449688e9a813716340f0809a82cf166c2c684430d2a4cd409d81410f6a03dc0ff900d082e0e7c3878377077e49cc9d0876500021d7c33f803a806300c41c9842282a710540c24137838a089c06b413580ae07540ff80d907120f9409a81db030904d602b81ff03aa03641c483e5124a0272086c10d02aa0f8c071410d87be0fa408040f980420702067c5970173112c02340af83161824071407588960572006c00d02e101c63b2803b80ea04d40868071015e00ec09b80b9030e10340de82f5019e55c43e19494819f01d409a810d07ce01c4057803b026e02e40c38141081a06f407c838505ea033c000841921ae37fc33c87c30f8a202c1ac92fb0fc904d601d8071015e04dc05c8187028210340de80f900ea0e1417a90d71bfe19e43e187c510160fac1ac87e5044a0ab415880ce817300ec09b807500e202bc68e844b032501d60d5807e807700ec1d480f8807701c405780750326017484188e9105204d405c8001007502e603880af02e6015c0ab807e807701d40c9803502a604d4067842100e202bc02e908311c223443db80b9096e416c21e807f021a0f7417a80b30b1a1d440e9831d0075054e03880af2812061a09ac05d00ea064c03880af2106238c4058703064a015c03f409587de0834332828280eb112c03883d900e901c602e8039082e04d40c381ab00fe054c02e8071026e025405c86772006000408683e70e59025602e8417026a061c0d5807f02a607a42c68095019e000463292d90f6a4c2c086409587d25284069872d0f8649ac46886810d064d9481685f722aa1b9404a407180ba059c0d5817f045e04d40c3805d0366124c0c9814301a605fc0a991a11cba3a6c038911283670fdc20b8153000210f209ac135281a04da09ac13502ce017209ac13500b906ae02b805c833f0d341b9802682cf02e402b807f022605fc0a98391010a0a720a9c39f01f300e402e40ef85c24212004c421264a03e42b79405001203bc0d787170bb505462b78421049105360c583910441017e1f3805f03a505262048413017904d63048038824f04c4050838f02f504960f980d681fb023c20780fc82074d5c0b840fd90220fd4172943281f707cc0fe40e186be181a049c09328ba4bb205bc409061902b6202826302a20d9a052c38d02bd026e33f92e321ae49ac17d88e0811b089c09c407b8812156202ec07b1042079c02e8943145501760f3805d021628f203dc07b14ee0f94204842b011a0e1c537408d80f629dc1f284090856017451e81e724ee0e4c50b407b98b2079a02ec1e700f6285c942808d1456017453b408d80f600ac50b407b80f60234023809b08a229da04dc08d008e01ec20a809b1456163499a409b811a011c03d81e71a3a29bc1fb844e811b079c0468a770ece496c0f3408d83ce167403d840708e6207c27b8563230d01ee03f809b14ee01ec81a805d145501ee0f38a17011a0e6c03d813b0286011c2b4870f22b621848ff90b4811b285c537809b011a29da03dc09b00f629da04dc09b082a166c1d281e70ece029450b80ad016e192c51540b783ce451408786f50ada0cfc28c873d0e86183c2ff40ad8282050c5378533008d029620a859b03ce0e943b383f3247e40d42b88a2b0366043c8a2925b1ff1026e0f38767250604ec0ee84150b36079c1d28767013605dc20b92c7067a04d4515409b98ba079a03dcdff2022207c1c98f7a80bb16341f88913080e10b481b829f103e20842fb9011201a1edc64591510066166c3ae92e11bfe05f430d86d70c9a017407e809b049501563b38ae4806f05c408b8987040900c61cd82fd103e0e5c41040118b32507c44587c300fa1edc39181b8801b002c089800d0022449c5ad84150b3601ec5e3814322890046006800b021a046c047811322a21ee43d9801107221e62008c11322a21ed4808808f0a9e15540d189871bfe525408b813b0246456c1cf815310c1003600680110252023c00581130aaa021c0d185a52656048c01883850f62106ca4b40118b42002c01b8011249d00de2d0800d0a9e1702006c00d0ada002c09481130c4a4542018c117130e002a006c00b001a1684927890f00231d8c4c38bbc801b002c0868f2d0eca261c08b400b820615b430f81028007) (q (ReplayFast.packedGroup 6 0x37fa029c05300f310240098079016d014e0298083146d014e0098425013601740e1801500f600cc66a8052813710241f1842d0136208205bc05d07c611f204dc9430025020e64d801280f708cc40f900d210603ca03cc10b0027020c12080130066133403c40138106090421280a300ae01ec00a8131081211cc40f900d024e026c99580f70b2e1d7c33c80b7013e169c009808f015a196c98684ed009502de041879b0137109401c80a28107090421280a300ae01ec00a8131081211cc41287dd103e40348088127032252846ff817d25c243a4a4a809f0276032433c86f90066415c04b8225010a376c6e682590e66081c031826c80f701ec02e8c05014501ee204805d048201ec4c2813080f7017403d8033010634940cc408384820174041859701361b8c1c6885881370904aa5875f0cf21d7437c856f011e00ec03d803307421cf48e0873f0d721914323938d048501ee2b7809b00f603da04dc2410702163427b883b2086323a041c0a3084a1a5c01c407b87ca1d2a03cc44b033101b61c9839102a9018e03183e5008a03dc1c9899480c7018c1c783df080e11cc4ca881f10ae03da031c05707320a5a02ec05d167203ac031890f15f9018e0318b4100da5024019406d80ba2ce40758767073e01b4548805d1672205c77f8391164d01b607585710c3e03aa02ec05d00c717ec075405d944a0f945a084090b2e01740318b4500da2bf44f79409163600cc20e826b05c24264914406d81d6018c0838b4480c72d042cb83e501d60f5c64d8b1b08de2bf202ecb410b2e0f9407583c30e0600cc0318b4507ae01742378b1a80c703ac3b1806325062a42031c0eb1682002c20494c1103e404422a810715f9017635180538656326c5c48aa3146e4d5440f8821201a1edc468805316aa4dc43318afd2aee070c2b9805d16c610243af867909d616e407f808280bb234433195770aee1fa41f2840504c60a1c4a280a706822dba029caa326aa208441187b30f6e207c806805329462d8a029ca3715460cac04b8393010a311481e8b6f0d2a2bf415e810f1e9a01062c0819c806700cc6088c59037d00ce0df8233103e2084469894316f2042c59840318bde00e200ec1d70005005e00e9003000600c40198041002e000421d82e505be00ec02989ff0319014e4ff818b07063cd433f82cc802f400c0208017006600c420c80c504d6014c1fa94090b36010c80780f707060bd4462856b0212168c2a14053a5b2071200bd003008200cc001801d0eca00ec00b818d13fe071a00bc031006601041d48017052e01b41c18d32802f400c001801d006200cc02087650076089c4ff80170cfe4aa47754043a5b2038a020c3f523920b9401d80012006000c4ff80432006000c019839d0082373404481908087400c00180330c520fd48e482e5007600041ce803113fe062c0c78cb500b62384267829500861f2a020c3f523920b9401d8629006600c4801818b031e32d42bd805a806704fc018d003005b015c001401da006000c947820a802f062c1c183a91ee5003e8018003801e000c01681ff006200741fa91b12542011c11180010e06420c01d8227019e19fc47280170fee047a00ec02d03aa07fc1c380dd001e00b40ff81d508060f8c812801c8063003c06e8033008207541f181d50076033c0184041806600ec06c802d03fe000c007804102ca17f40fe80cf23ca0e2c11388e310164efc05c4041801e00b40ff80d91a3a02e2019c003001e088c06e80d9005a0fc40ff800f040207542018389019e261c42c86e100f6153436b864d0e0221a2016c00f281a00b40ea8003001e037406c898712e60592016c003001e03741fa93a1089a00ec1f8858d019e000433f91e511c223943db88d10f0a1d449b286e30cb609540b2802d281a0362016c03b0226074c05384bf09ba0b540514003800600ec094800f01ba00b40fe80cf1ebe4792016c129000600ec016803302ca01040ea80b701b901061cd82ab030d00ce155802d001e03a401986790082000427c404181ba16340ea9569280a0362019c00f0252000c01d80dd0cc60fb4067903f119e235c80687ed0ebe0ed4356402d80060374094800f037600b40b281ff0076112c0238cf101f500b60ff8003007604a401680dc80630f5c07d402d8cc640fc35988cf021e403484183688007037401680d9000607540188987026a0592018c12900060754204800f019e107c018839b2afa40343ae86f906424292018c02d0006075406c80dd130e0592001c02d01b2003c20d80030df200c4095816502520a24104839f0eca49cc04c83bf05c624e41ba4031801e180c094802d03fe103c06e80d90b1a0fb40dd816502260bd4104826f0ffe201440088110f0e23540e9827d0ea5000e3b2800f083604a401680cf01b2037400181fd00021c540b2821903fe0e1417a840f07da082413787ff258a403440383c10ec249341ad4003825200b420982630eca003c20d80cf01b203741f681bb006207fc1cf80330ec2005c47088e5044a1f943fb8cf7102e0a2403180028067003c094802d01b200c40ff839f0eca106c33c8817001e112c01680d9025203740b28289022608242d3941d064213b444780e501be49fc853819f1d0e01046ee403184c6033c11380170cf2112c023814503ee0382016c02d0f36003a016c0dd0252) (ReplayFast.packedGroup 6 0x94057405fa60a03d201ec2ef24963cf2018c1ad0c3e0012017cf971f3e02b47d240099f2a02e47c940058742003c018803d0752001400493ab017a0b9c1d3806523be1922004c057075200c40028117007a06940d6837f00fa00540aa806523be0404059818102fe163402f811502a206244d68ec31d2a032c017814f10b60742002c3a9001200141708038800b0e9c01883a904be02f49d5803d0352055466580050312193c2e480f6800b112c07b87031dbe1c740024009875200c403e800904be4eb2004c3a9007a00c40d28e99001206240a780f7008a00e201ec031075206ba018c37f005600f40e283e30812109c410800f084a00c203ac4c5104100f601e800f084a0dfc02b810d00fe06ec070892500e901fe007805701c6013e266809c807b003c212837f00fa08d402b83ad021a207c4129011201a1f7402780e3031e13341aa8dff0b3643a45fb92e101ee0d5c0a3814b0dfa1c0406480cb0cf2195412c803d05b6058c8cd8ed2809f0dfc00783ad104a1f7440f901100ae01f4070818b018e013c6ff83570b46218c12e801300fd03861bf800f00fa0bd41d688250fba208446887b7103e100c2a68c9d22a2322c67788110ca2045408880a9045a0962009c6410025037624c80128113022400940d989c6004a068c4a10025033e2aa80128183123c00940b9891a004a05bc487002502d62418012815b120400940a587d2195a02ac05500750126206804880370aac00d409f87de09e204cc3ef0ea9006600c89308123024488f4087831608844c2818e80e7015c0074043810e004a012c09900860094039841307ea027a04cc02500ae103c0e0404380ae05c4012807300864d5c01d4043882a103c209818b03820a5c000909107820482012c07300ae00940c5841b07e216340218297013200ec22585a702ba528c47087b711a2322c3a980a70cb613041958465016a406a04cc07300ae02940b882e500860a5c012818b089605743c087b5100e1d94226809911860702052c0a50025010e02b8025031601cc155800100860fd483088e1089616fc0ae86792999010e02b817126ae00ec012879b031500960398057039600940568297008605c49b887b52022348c0be8cdd02b902b62cd8057040613b43e187b719164dc4053949d02e1009602b803b0206015c03981cb004a010c14b402580ae0092039c0ad00ae055405b8405080e01cc14b40b780ae05540e5810d02fe10b440f9011016e062c456815d19aa004c0438097188902de02b81cb021a00ec0aa8409085a112c0f9881f01ee4f2414b40ad80ae42840aa40a58166015c9b887bb0f3e174c01d808702fe02940c5806302aa025c4d68dcb01a60002052c05726e21edc41080a504660552052c0a50aaa0272052c09d083602cc9b887bb0f3e174c01d87b90f66021c02b851b119207044d69317019213742d381ed283a13540b591848147004c043827700ae072c0bf8113014636f48c18db0814738041488e2e80db04f40af84cd0271011e03680a5030500763708100801f003c92f8002801f003c00e81d502ca000c01580d9071e0f7c05180ad008e265406840ad8926000a051c129003a07540b28003005603641c781fd01460c5401d40a3803a07540b28003005603641c781fd06ce207c80880ad0cb613b4637832b00ce02ec06088ad04e6061420f834d009607b200ec0030c12061400e83f702ca4e8493980010eca00ec1f592e320ee238405387e9200604a4331828681430964a4187e90fb1023e08d83ef04c60fdc185808f007622ec0c6806124e24c14a4187e719864942047c11b07de098c982808f10ea06342bc87e6811f0fdc0478263013f00049d0408f8cc60fbc98283f710ea1fb446b87530ae6020e9d08cff000101c602b8017010605c490c80e326ae01c2041c2070616082418c838306360e440418017000e03e43b2803b002e27fca1480010cee002a041c14d040a1d941fa803b13fe50a400081f5026609aca4f40799cce227c71f405d81c608248ef82ab275604dc7a4405380020aac04b801709da0baa019c123064a05c2009c01300a600cc3b381d9006701e401680b7013e020c098807900ba02841f481130d2a1acc3da87bb0f72196c3f68801011e02e40198e5900021dbc05140b9813e0284041813100f2017434a87b502261acc32d87b91002023c2c6888c811f01e402e83e9010604c40dd808f089a00cc17a826f040e03f205bc765013f028c01d8083026201e402e8241022645449ab87b5011e404480680b7013e12440c880012656528c0cc40b78066420ca4a81990896064204fc083026227fc000889281370d0ca4140838106076403c805d0146026c04193710f761fb4059824107da4a2c34e800081071d9404f876700f201748d88083006600ec04d8ded0331027e3b3803b00f2017404d903f119e198c0c8858d010600cc12983a90cfe36140008ee08137005c04740839a4a1d9c00b808f073a01e402e81990eca00ec81f8663119e235c80687ed2946027c00084b700060284059817480f3020c03c86090146015c120819107ee400c047809b007627fc00082090d51026e03c91a1021e41dc05380832006023c12083f70eca127c939809f00660e0c17a827e8107316403cc01300a727440bd40138026020c2cf805300f204145c6407ba026))) (q (ReplayFast.packedGroup 6 0xf5c0924077800604040c7807b0591014602880030202112c6be819701ae04bc9e4881e80a3000c080818f0592207c8068697041600b40e2827725c6035c028873305e2004c774402d801e000c080805701c6055c41082f500ee00ec201802d046a063cab889c301ae01140cb402d80ae038c0018101099a00b203bc0030d2e014e01c800e8007003c029818f00060aac0008029038a50246688cd5032d014e0f98002805b112c0cb4003805a063c06b805701c600a40e28053000601dc21d80d480ef035c029803b005a063c01481c50816015c07180770266005c1d4800b199e027c77040779a3a0272029c0530052071402b80e3002e04cc016818f01ae0bd404e8145019e1a1a029c00d005a063c06b8029038a015c07182f50016014c09983850eca112c2768197028a1c0c88288091a8219e469887210da5014e006928c805b00a40e280d700ae038c17a802d007600341f58053002e0ebc005405381ae034c0ee813300a63a647298e5a805b27fc06b4029805201dc000802d01c60e7c1c88ee080ef01dc037803b031e27fc0074029826601bc00b800b001e01fc01482ea80ff005c005802d01c61504ac0407980de00ea03bc077001e402c071940d02660e44042839f012e37d203bc00d00020aac17580170266000c99581970076105c33f94a30b2e23943fb87850b4e406c0f880c901be0d3414d82b904c201dc1c8824d01c60e8c3504077801a000415582eb001e005c099808508763734006800105560bac00b809680df003410c40678236019c10f80b3260a063a035c00100cf046c18591232b01014e0e28141031d012601280e2806b316409e8049027200d4a048220806b00d420d85a70446014c0f8404998b200d4226841700a601248ea8220809300d4226804918b20fd49d0800f13fe000201acc59040a04f42cb83ef00ce0124331806924be081483b80a719fe000401a40698116003a033cc59001e001c276876519a2019c11085a70aba122431640678eca003c00381dd1cb2017611f837c80a7316409e804900a605dc110859900ba04cc80183f720ee081405383ef0cc6020a02ec00f039601749ab820480a7316409e841b03e6169c0fa901b0192019c024800f0c1204cc02f8205294619fc47088e511a21fdc81682b90dc6014a033c609026607d4064815f00ce029c024800f00be08141fa859729460a6c470826111a24d9432d8885054d019e024800f0c1204cc0fa805f040a037c064858d07e206ec09d8597294619fc14d88e111c609943db88d11016074c9b2902d022a08c432d831d0272012c122839f0996030c725405f816600f202ec00f026608844ff8055a5b207d2029c2550119000e304820b0005012601d804915ca014c64d8aa880a70124572803b0216152c54b40498092109402a404983b200ea01ec263090900be0178009801202d406e8f9c806b057c10287f92b0100ce3479256804f00d407b402181c613340e2401f803e37e40608f9a803f02dc0688df6801b003493c800e803703c4760400da4f2001e1728001004e0c2c00680070042098c00d91b1281a01ac09180330706089c40687dd0112096200dc0010042098c003800d004e0c2c17286ef0236034c00d8e5705ca002c08d82e3221a05f43e187b70eca0ea48a8810f18de15bca4586690d7a0a4c3a081b50a6e007a00dc2e505c6009c003801b00190086003800d004e0b941718021281a006c172802706160034010940d0dde0e7420b800707d6000475e803d0016046c069876524e60efc30694bf061e1ed48a8403d804e0034010940d000e0fac000806901ce063c069841107d6026c306817d016202ac17c82f70f861f1c3f487f7012a0a0c15a865f04cd0086003800d004e0c2c17282e30042006c37782e50002009c006800707d60c2c17187650752014c024803d00d20172029d3ab047601dc2b781b680930cd4091401b8002006c07b830b234204640b4816107ee49c404781cf0ad6034ca45805300de39ac76080b71cd1008617186090e5200840dd81371991008600691b1004e0fac00082e50042048c035840b05ea1ff419240218c12001c01383eb00020b8c0108137038a102c17a838324a255c43eb87e70fe60964a4180ed0c0d0086304800108260b94013830b07d6000400380b305021f9c92887ef0f0e1fe42c681d304561fac3ed87f1001a1ddc408825b05f20c5c04c86650cbe173c04480a1045220f406683a900f23782003c00d004e000417282e3000e0ea4a0687291e6a0082003c207004e000417282e3000e105c2198021007a4eac79a400785ca009c0038209001a0fac00094a10f861edc46885f90016163464591d3014e0c7c6f8400d801a4684000800d0c12017c11080d3004e0b94102820904c6025c0448c4b00ce012445d813880bf1d940448097021e0b9400683f7004e0c2c938805f0722382a02fc609061600041bf839f011e104406981e3028203e46e3400d80be009c185820905ca081434b800c80d302cca41941726e1017e013830b05ca025c04487f91b8d009e03980270002057c042802500fa038c06994a10f8e1e7c02f402780fe000400d80f7207241dc05d80bf2342046401384ed0b4611e426a8069039d01fe00082e5005a038c0b8937104c61ed480887f12942062c20d85a7281a406c24d81c080fb) (q (ReplayFast.packedGroup 6 0x340c4801f00ae08e40028031002609d40328ebc800b00140878011000615bc004800d0312007c0d881f304be4b446e440058022000c004800d0312007c0d7805702aa0bd411c8001004a002c2c680a500ca004c0028dbd023a04b40d0832c80273b846e682e12756097c7684011801200340c4801f00ae08e4012817f010a004c1d5829c801b002402b8155001a000c04280110f861edc34a800b200619b403283608023003400180090002528422a81590179003600a800b0012000400687b5202205f4a5080c9017a1a3c9b380091bfe04ec0be80c900ae00042b784ed01ee4e240d783a104e206dc13a8065034d003600084ed0012322c9b880a7293a045a004c0010d2e015c204800904720f94213881f10421edc468800d002206f40318923000615bc00a800b0b1a45446459371022a04440549365205a33bc2fb86e3062e1f9422c8651099e199c01888911b8e02043b64011801a0024000869707ca102402b8239084e208446887b7002203dc26683c30bc61bfc37d822b031a0094005937126ca091c816401180120f9420480570472109c03a800b00560eac025400d80120f9420480570472109c40f900d0382420c07b8565076e112c0c540098012005400584090019002600f80010812015c001804700c602140c580230012208c3d9849301ee00441fe842f021e01040ca401180021024004800300c601843368360801b0f9400e8000801300040018063010d000e00182210042000c110801f0272060c09a804f02bd000e0018001006a001c10c8139001a1ed44678cf90011003602b815f07d60004003901106aa05f4a508261019200cc0fa40038002060c039839903ea000c022806c8007060c1f28073082a000c40f80470855000e1cc81f5083a166c0009011201a4e6497080c90cf213b402280ef24fe00b400d40018072006400080350896000c004c4930015000e00c8221007200ec0e5806913fe015410240018072082c00880090076000c21a8001001a475401e400d93fe00ea001c00900720ea4001856f0575000e01c801700060c2c348821b0019004600480390752082c00c800b00a6009c01b856b039e1dec01f907702d211e42a480930e3212cc0174009808604ec01c83a92432002c2b780db01ee002400880db01ee000c1f48039002e00ec01e801f0d22163402f833104a2048a004c0db01ee000c1f480390092002400f81f30d22071c198858d04a1002601c80010ade005c001803b03f2046c033841900521214331806b1c8a098402684b1211a0022024c03900020ea40018ee12ac637fa01ec017023600a401e400d801a3aea021c0d90075003601c8017001a082c0388ee08007015c02181550032057c00b817100764d5c90c80028087082c212876a803300e400c80570086014402c8049001600ec34a93570f6a403402e805b018a046a02ec05702fe004c73d801f083605e48ea40598002015c02180490016006407b803b0d2a4f243da405180ae010c02480130016006407b817f03ba050c02880010b1a225a028ce99012239ea021c01902fe1824028805900b900660bf849300ae002c00994290dc613dc2b285150032010c8ae8c4519a9016645f805180a2014c04482c680a70164028d003001900de2d1802700690036000800d235d00a600780a7016641dc0054021889600d200fc01f0c1200a499581dd0042005c01a844d12e600ec00780f700fa1a543da900d006e528c0004037803e0084995800f0c12005c01a81dd12e601f41cf800f002602141c88df505223a22010c1f3003e1824014802100f24d5c0074021803e07ec037932b0346165c00f86090052163401d91e500e623840b887b724ce01da00fc0530f36007c010807b001e01cc1f28149085a208402887b726e200da03dc02500f601cc0aa407b8042007c00581170306003c05980a2803f01ec9958053004e007c138407ba80a01cc9958027021a002c00783a100a601ec05990a1022d01ee0a4815b083e163464587b50f6e1fc44108233017a045c1d9860480ef503401a4051804a002a016c15f04120812012d003021600b43048097001e0224012404b801e025c0448dcc805b182400a800e804b32246e540138026002a010c00f007213b4339804b1149007e204800b07c6003c01c801d8bde257a009c1130049002e0018101001e015c071838d001e015c001810d0202007c0058039003a004c0c7922301ae0a6441187b30896065c31c813b02b601dc099401d8006003c01c805701c604040e2802102ae065c40f844b2022063ca50804501ad004e2cd8003001e015c08680e3003e002c08089ef01ae09ac20e838d075a4c4400e881f104a032433c95370fba03bc04482250076004c12e401f803e01cc071401f80a200ec185802d038a09dc0018101001e007c0c7806302660e843fc838d20c9007e01681c50006040499581970466208c3d9801f02660e3c20f800f23aa04ec03bc0cf0086066a00fc0510076000c080802d038a4cac0cb83c30df2056c1d0823d0ade01dc37183310e7e1cf444086c70d8a458c00f855e80ef00b40e2815b083e000c080932b032e0f0c37c83a106ee0bcc119882111a215bc11e881f08120c2c1f08277277a437c2bb881104f622043fc8c4080a3003c028813b005a0714001810107c201dc0b781970b2e) (ReplayFast.packedGroup 1 0xc2b680008007187c000c00f0002000c003928d012e000400180070112372a001c08900020044001856f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39674 : (runProg 6 (evenMask 217) (s39674,get4 s39674 0) p39674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5898 := (m.poolC false [17] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6297 := (m.poolC false [15, 18] [12] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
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
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h62 h63 h64 h72 h80 h84 h100 h102 h103 h106 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u106 (R u102 Z2360 102) 106) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u127 := (R u63 Z3211 63)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s39674 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3566,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4696,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,Z5603,Z1553,Z1553⟩,⟨(R u113 Z2550 113),(R Z6827 u24 24),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u20 Z147 20),Z3771,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R Z1116 u24 24),(R Z4890 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1820,Z6080,Z1820,Z1820⟩,⟨(R u63 Z2802 63),(R (R Z7196 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4008 u72 72),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1287 93),Z5068,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2128 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u63 Z3017 63),(R (R Z7444 u16 16) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩,⟨⟨Z567,Z4235,Z567,Z567⟩,⟨Z1414,(R Z5258 u100 100),Z1414,Z1414⟩,⟨(R u109 Z2321 109),Z6588,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3328,(R Z7604 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z933 u84 84),(R Z4756 u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1593 93),Z5694,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2589 49),(R Z6862 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3821,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1143,Z4926,Z1143,Z1143⟩,⟨Z1836,Z6208,Z1836,Z1836⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7305 u16 16) u80 80),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u106 Z492 106),Z4069,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1328,Z5111,Z1328,Z1328⟩,⟨Z2197,Z6424,Z2197,Z2197⟩,⟨(R u124 Z3087 124),(R (R Z7466 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z594,Z4397,Z594,Z594⟩,⟨(R u124 Z1449 124),Z5427,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2412 109),Z6664,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3399,(R (R Z7659 u24 24) u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3653,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z986 u84 84),(R Z4800 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1655 u80 80),Z5964,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u20 Z2647 20),(R Z6958 u64 64),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u102 Z291 102),Z3854,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1179,(R Z4969 u100 100),Z1179,Z1179⟩,⟨(R (R u102 (R Z1975 u101 101) 102) u110 110),(R Z6292 u64 64),(R (R u102 (R Z1975 u101 101) 102) u110 110),(R (R u102 (R Z1975 u101 101) 102) u110 110)⟩,⟨Z2881,(R (R Z7403 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨Z518,Z4129,Z518,Z518⟩,⟨Z1358,(R Z5151 u100 100),Z1358,Z1358⟩,⟨Z2235,(R Z6485 u24 24),Z2235,Z2235⟩,⟨(R u124 Z3103 124),(R Z7489 u24 24),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4490,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1486 93),(R Z5468 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z6767 u24 24),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3460,(R Z7711 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3730,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1042,(R (R Z4828 u72 72) u100 100),Z1042,Z1042⟩,⟨(R (R Z1737 u38 38) u42 42),Z6002,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u62 Z2745 62),(R (R Z7076 u16 16) u80 80),(R u62 Z2745 62),(R u62 Z2745 62)⟩⟩,⟨⟨(R u103 Z342 103),Z3882,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1231,Z5006,Z1231,Z1231⟩,⟨Z2048,(R (R Z6314 u16 16) u80 80),Z2048,Z2048⟩,⟨Z2942,(R (R (R Z7423 u16 16) u24 24) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z547,Z4171,Z547,Z547⟩,⟨Z1385,Z5224,Z1385,Z1385⟩,⟨(R (R Z2268 u42 42) u60 60),Z6534,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7537,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z742,Z4537,Z742,Z742⟩,⟨(R u29 Z1502 29),(R Z5532 u100 100),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),Z6795,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3521,(R Z7767 u64 64),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3574,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z894 20),(R Z4737 u72 72),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5613 u100 100),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2554 113),Z6836,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u20 Z160 20),Z3793,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1121 u24 24),Z4907,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1824,(R (R Z6112 u16 16) u80 80),Z1824,Z1824⟩,⟨Z2817,(R Z7227 u24 24),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z446 65),(R Z4027 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1304,Z5090,Z1304,Z1304⟩,⟨(R u106 Z2171 106),Z6358,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u124 Z3029 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z574,Z4317,Z574,Z574⟩,⟨Z1419,(R Z5271 u100 100),Z1419,Z1419⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6625 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3339,(R Z7622 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨(R u20 Z942 20),(R Z4763 u72 72),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5713 u100 100),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2602 113),(R Z6877 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z249,Z3827,Z249,Z249⟩,⟨Z1147,Z4933,Z1147,Z1147⟩,⟨Z1840,(R (R Z6233 u16 16) u80 80),Z1840,Z1840⟩,⟨Z2868,Z7318,Z2868,Z2868⟩⟩,⟨⟨(R u106 Z498 106),Z4080,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1341,Z5121,Z1341,Z1341⟩,⟨Z2208,Z6436,Z2208,Z2208⟩,⟨(R u124 Z3091 124),(R (R Z7471 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z605,Z4402,Z605,Z605⟩,⟨(R u124 Z1458 124),Z5438,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2435,Z6680,Z2435,Z2435⟩,⟨Z3422,(R (R Z7672 u24 24) u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z993 20),(R Z4807 u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5974,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R Z6981 u24 24) u64 64),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨Z1184,Z4979,Z1184,Z1184⟩,⟨(R u103 Z2012 103),(R (R Z6297 u16 16) u80 80),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2885,(R (R Z7408 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z525,Z4137,Z525,Z525⟩,⟨Z1363,Z5179,Z1363,Z1363⟩,⟨Z2239,Z6496,Z2239,Z2239⟩,⟨(R u62 Z3175 62),(R Z7500 u64 64),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4495,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1490 93),Z5499,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2497 49),(R (R Z6780 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3465,(R Z7729 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1065,(R (R Z4839 u72 72) u100 100),Z1065,Z1065⟩,⟨Z1765,Z6012,Z1765,Z1765⟩,⟨(R u102 Z2763 102),Z7086,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u103 Z346 103),Z3886,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R Z1249 u84 84),(R Z5016 u100 100),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R (R Z2053 u38 38) u39 39),(R (R Z6321 u16 16) u80 80),(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R (R Z2970 u42 42) u60 60),(R (R (R Z7428 u16 16) u24 24) u80 80),(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨Z554,Z4176,Z554,Z554⟩,⟨Z1394,Z5231,Z1394,Z1394⟩,⟨(R u124 Z2274 124),Z6544,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3310,(R Z7551 u64 64),Z3310,Z3310⟩⟩,⟨⟨(R Z748 u16 16),(R Z4568 u100 100),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5545 u100 100),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2520 113),(R Z6806 u24 24),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3528,(R Z7781 u64 64),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z898 20),(R (R Z4741 u72 72) u100 100),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u29 Z1567 29),(R Z5653 u100 100),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2575,Z6841,Z2575,Z2575⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3810,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1127,(R Z4911 u100 100),Z1127,Z1127⟩,⟨Z1828,Z6146,Z1828,Z1828⟩,⟨(R u103 Z2829 103),(R Z7271 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z465,(R Z4032 u72 72),Z465,Z465⟩,⟨Z1311,Z5097,Z1311,Z1311⟩,⟨(R (R u106 Z2183 106) u110 110),(R Z6398 u64 64),(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R Z3051 u127 127),(R (R Z7455 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z581,Z4347,Z581,Z581⟩,⟨(R u20 Z1427 20),Z5299,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2383 45),Z6636,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3372,(R (R Z7642 u24 24) u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z953,(R Z4771 u72 72),Z953,Z953⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5774 u100 100),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2613 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z259,Z3843,Z259,Z259⟩,⟨Z1167,Z4955,Z1167,Z1167⟩,⟨(R u102 Z1962 102),Z6244,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2873,(R (R Z7342 u24 24) u64 64),Z2873,Z2873⟩⟩,⟨⟨Z502,Z4101,Z502,Z502⟩,⟨Z1348,(R Z5128 u100 100),Z1348,Z1348⟩,⟨Z2212,(R Z6449 u24 24),Z2212,Z2212⟩,⟨(R u124 Z3095 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4408,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1471 29),Z5448,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6716 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3433,(R (R Z7684 u24 24) u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3703,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1003 20),(R Z4814 u72 72),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5984 u24 24),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2688 49),Z7025,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z306,Z3874,Z306,Z306⟩,⟨Z1194,Z4986,Z1194,Z1194⟩,⟨(R u103 Z2023 103),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2890,(R (R Z7412 u16 16) u80 80),Z2890,Z2890⟩⟩,⟨⟨Z536,Z4148,Z536,Z536⟩,⟨Z1370,Z5210,Z1370,Z1370⟩,⟨Z2247,Z6510,Z2247,Z2247⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7515,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4516 u100 100),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),Z5515,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2506 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3496,Z7735,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3760,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1082 93),(R (R Z4849 u72 72) u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1788 u39 39),Z6020,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2773,(R Z7112 u24 24),Z2773,Z2773⟩⟩,⟨⟨Z360,(R Z3979 u72 72),Z360,Z360⟩,⟨(R (R Z1253 u72 72) u84 84),Z5047,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u102 Z2070 102),(R (R Z6328 u16 16) u80 80),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u124 (R u106 Z2986 106) 124),(R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80),(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨Z558,Z4203,Z558,Z558⟩,⟨Z1406,Z5241,Z1406,Z1406⟩,⟨(R u124 Z2287 124),Z6556,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3319,(R Z7565 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z773 u80 80),Z4673,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5573,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2524 49),Z6812,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3536,(R Z7816 u64 64),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z927,(R Z4751 u72 72),Z927,Z927⟩,⟨(R u93 Z1581 93),(R Z5666 u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2579 49),Z6849,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z3816,(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1137,Z4922,Z1137,Z1137⟩,⟨Z1832,(R (R Z6176 u16 16) u80 80),Z1832,Z1832⟩,⟨Z2841,(R (R (R Z7295 u16 16) u24 24) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z486,Z4055,Z486,Z486⟩,⟨Z1321,Z5104,Z1321,Z1321⟩,⟨(R (R u106 Z2188 106) u110 110),Z6408,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u124 Z3083 124),(R (R Z7462 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4352,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1442,Z5420,Z1442,Z1442⟩,⟨(R u45 Z2395 45),(R Z6652 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3385,(R (R Z7651 u24 24) u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3644,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,(R Z4778 u72 72),Z980,Z980⟩,⟨Z1647,Z5898,Z1647,Z1647⟩,⟨(R u113 Z2617 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z281,Z3849,Z281,Z281⟩,⟨(R Z1171 u24 24),Z4962,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u110 110),Z6268,(R (R u102 (R Z1971 u101 101) 102) u110 110),(R (R u102 (R Z1971 u101 101) 102) u110 110)⟩,⟨Z2877,(R (R Z7398 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z506,Z4107,Z506,Z506⟩,⟨Z1354,(R Z5138 u100 100),Z1354,Z1354⟩,⟨Z2223,(R Z6464 u24 24),Z2223,Z2223⟩,⟨(R u124 Z3099 124),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4449,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1477 29),Z5458,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2467,(R Z6736 u24 24),Z2467,Z2467⟩,⟨Z3454,(R Z7696 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u20 Z1010 20) u24 24),(R Z4821 u72 72),(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5992,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R Z2731 u101 101),(R (R Z7069 u16 16) u80 80),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R Z323 u39 39),Z3878,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1198,Z4996,Z1198,Z1198⟩,⟨(R u103 (R Z2027 u101 101) 103),(R (R Z6309 u16 16) u80 80),(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨(R u49 Z2902 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z543,Z4165,Z543,Z543⟩,⟨Z1381,Z5217,Z1381,Z1381⟩,⟨(R (R Z2263 u42 42) u60 60),Z6520,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u63 Z3229 63),Z7522,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4533,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u93 Z1498 93),(R Z5522 u100 100),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2510 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3509,Z7748,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1101,(R (R Z4862 u72 72) u100 100),Z1101,Z1101⟩,⟨(R u103 Z1809 103),(R Z6028 u64 64),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2787,(R (R Z7188 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z3992 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1261 29),Z5061,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R (R Z6340 u16 16) u80 80),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2999,(R (R Z7439 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z562,(R Z4216 u100 100),Z562,Z562⟩,⟨Z1410,(R Z5248 u100 100),Z1410,Z1410⟩,⟨(R u45 Z2305 45),Z6574,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3324,(R (R Z7577 u24 24) u64 64),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4679,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1531 93),Z5593,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2528 49),(R Z6821 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3568,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4733 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),Z5604,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2551 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z152,Z3773,Z152,Z152⟩,⟨(R Z1117 u24 24),(R Z4894 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1821,Z6084,Z1821,Z1821⟩,⟨(R u63 Z2805 63),(R (R Z7200 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4009 u72 72) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1292 93),Z5069,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2164 106),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u63 Z3018 63),(R (R Z7445 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z568,Z4237,Z568,Z568⟩,⟨(R u20 Z1415 20),Z5262,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2323 109),(R Z6600 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3333,(R Z7611 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z934,(R Z4757 u72 72),Z934,Z934⟩,⟨(R Z1604 u127 127),Z5698,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2590 49),Z6863,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3822,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1144,(R Z4927 u100 100),Z1144,Z1144⟩,⟨Z1837,Z6212,Z1837,Z1837⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u106 Z495 106),Z4071,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1329,Z5115,Z1329,Z1329⟩,⟨Z2198,Z6426,Z2198,Z2198⟩,⟨(R u124 Z3088 124),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z595,Z4399,Z595,Z595⟩,⟨Z1451,Z5432,Z1451,Z1451⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6666,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3412,(R (R Z7666 u24 24) u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z988,(R Z4801 u72 72),Z988,Z988⟩,⟨(R Z1656 u80 80),Z5966,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2649 u60 60),Z6969,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u102 Z292 102),Z3855,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1180,Z4973,Z1180,Z1180⟩,⟨(R u103 Z2009 103),(R (R Z6293 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2882,(R (R Z7404 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z519,Z4132,Z519,Z519⟩,⟨Z1359,(R Z5152 u100 100),Z1359,Z1359⟩,⟨Z2236,(R (R Z6489 u24 24) u64 64),Z2236,Z2236⟩,⟨(R u124 Z3104 124),Z7490,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4492,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1487 93),(R Z5469 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2485 u80 80) u110 110),Z6768,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3462,(R Z7717 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),(R Z4832 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6004,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u62 Z2749 62),(R (R Z7080 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z343,Z3883,Z343,Z343⟩,⟨Z1236,Z5007,Z1236,Z1236⟩,⟨Z2049,(R (R Z6316 u16 16) u80 80),Z2049,Z2049⟩,⟨Z2946,(R (R (R Z7424 u16 16) u24 24) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z548,Z4172,Z548,Z548⟩,⟨Z1386,(R Z5225 u100 100),Z1386,Z1386⟩,⟨(R u106 Z2269 106),Z6536,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u124 Z3307 124),(R Z7538 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4540,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1503 29),Z5536,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2515 113),Z6799,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3524,Z7769,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z895 20),(R Z4738 u72 72),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u29 Z1564 29),Z5638,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2555 113),(R Z6838 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3794,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1122,Z4908,Z1122,Z1122⟩,⟨Z1825,Z6114,Z1825,Z1825⟩,⟨(R u103 Z2819 103),(R (R Z7237 u24 24) u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4028 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,Z5091,Z1307,Z1307⟩,⟨(R u106 Z2176 106),Z6378,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u124 Z3033 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z575,Z4328,Z575,Z575⟩,⟨(R u20 Z1421 20),(R Z5272 u100 100),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2333 45),(R Z6628 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3351,(R Z7626 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z943 20),(R Z4764 u72 72),(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5738,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R Z6882 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z250,Z3829,Z250,Z250⟩,⟨Z1148,Z4952,Z1148,Z1148⟩,⟨Z1841,(R (R Z6234 u16 16) u80 80),Z1841,Z1841⟩,⟨Z2870,(R Z7319 u64 64),Z2870,Z2870⟩⟩,⟨⟨Z499,(R Z4083 u100 100),Z499,Z499⟩,⟨Z1342,Z5122,Z1342,Z1342⟩,⟨Z2209,Z6440,Z2209,Z2209⟩,⟨(R u124 Z3092 124),(R (R Z7472 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z606,Z4403,Z606,Z606⟩,⟨(R Z1460 u84 84),Z5439,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R Z2456 u64 64),(R Z6688 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3427,(R (R Z7677 u24 24) u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z997 20),(R Z4808 u72 72),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5976,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2681,Z6988,Z2681,Z2681⟩⟩,⟨⟨Z302,Z3866,Z302,Z302⟩,⟨Z1186,Z4980,Z1186,Z1186⟩,⟨(R u103 Z2013 103),(R (R Z6298 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2886,(R (R Z7409 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨Z529,Z4139,Z529,Z529⟩,⟨Z1364,Z5183,Z1364,Z1364⟩,⟨Z2240,Z6500,Z2240,Z2240⟩,⟨(R u62 Z3176 62),(R Z7501 u24 24),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z671,Z4496,Z671,Z671⟩,⟨(R u93 Z1491 93),Z5509,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2500 49),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3467,(R Z7731 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1070 93),(R Z4843 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1773,Z6014,Z1773,Z1773⟩,⟨Z2764,Z7088,Z2764,Z2764⟩⟩,⟨⟨(R Z347 u72 72),Z3958,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z5017 u100 100),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R u103 (R u102 Z2058 102) 103),(R (R Z6322 u16 16) u80 80),(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R u124 (R u106 Z2975 106) 124),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨Z555,Z4196,Z555,Z555⟩,⟨Z1395,Z5235,Z1395,Z1395⟩,⟨(R u124 Z2278 124),Z6546,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7556 u64 64),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z750,(R Z4571 u100 100),Z750,Z750⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5546 u100 100),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2521 113),Z6807,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3530,(R Z7790 u64 64),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z901,(R Z4745 u72 72),Z901,Z901⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5657,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2576 49),Z6842,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3811,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1132,Z4915,Z1132,Z1132⟩,⟨Z1829,Z6148,Z1829,Z1829⟩,⟨(R u103 Z2832 103),(R Z7277 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z471,(R Z4033 u72 72),Z471,Z471⟩,⟨Z1315,Z5098,Z1315,Z1315⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z6400 u64 64),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u124 Z3079 124),(R (R Z7459 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z585,Z4349,Z585,Z585⟩,⟨(R u20 Z1430 20),Z5303,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6640,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3375,(R Z7643 u24 24),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3639,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z954,(R Z4772 u72 72),Z954,Z954⟩,⟨Z1637,(R Z5775 u100 100),Z1637,Z1637⟩,⟨(R u113 Z2614 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z261,Z3845,Z261,Z261⟩,⟨Z1168,(R Z4956 u100 100),Z1168,Z1168⟩,⟨(R u102 Z1963 102),(R Z6248 u24 24),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2874,(R Z7352 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u106 Z503 106),Z4103,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1349,Z5132,Z1349,Z1349⟩,⟨Z2215,(R Z6452 u24 24),Z2215,Z2215⟩,⟨(R u124 Z3096 124),(R (R Z7481 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4428,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1473 29),Z5449,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6729,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3434,(R (R Z7686 u24 24) u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨(R u20 Z1004 20),(R Z4815 u72 72),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5986,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2693 49),Z7057,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z308,Z3875,Z308,Z308⟩,⟨Z1195,Z4987,Z1195,Z1195⟩,⟨(R u103 (R Z2024 u101 101) 103),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2891,(R (R Z7413 u16 16) u80 80),Z2891,Z2891⟩⟩,⟨⟨Z539,(R Z4149 u100 100),Z539,Z539⟩,⟨Z1375,Z5211,Z1375,Z1375⟩,⟨Z2249,Z6512,Z2249,Z2249⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7516,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z696,Z4529,Z696,Z696⟩,⟨(R u93 Z1495 93),Z5516,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3498,(R Z7740 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1083 93),(R Z4853 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,Z6022,Z1789,Z1789⟩,⟨(R u102 Z2776 102),(R Z7127 u64 64),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z366,(R Z3980 u72 72),Z366,Z366⟩,⟨Z1254,Z5058,Z1254,Z1254⟩,⟨Z2083,(R (R Z6330 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u124 Z2987 124),(R (R Z7436 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z559,Z4211,Z559,Z559⟩,⟨Z1407,Z5242,Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z6560,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3320,(R Z7567 u24 24),Z3320,Z3320⟩⟩,⟨⟨(R Z774 u80 80),Z4675,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1527 93),Z5577,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2525 49),(R Z6817 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3538,(R Z7826 u64 64),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z930 u84 84),(R Z4753 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1582 93),(R Z5667 u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2586 49),Z6850,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3817,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1138,Z4923,Z1138,Z1138⟩,⟨Z1833,Z6184,Z1833,Z1833⟩,⟨Z2843,(R (R Z7296 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z488,Z4061,Z488,Z488⟩,⟨Z1322,(R Z5105 u100 100),Z1322,Z1322⟩,⟨Z2189,Z6412,Z2189,Z2189⟩,⟨(R u124 Z3084 124),(R (R Z7463 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4369,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u124 Z1443 124),(R Z5421 u100 100),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6656,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3388,(R Z7652 u24 24),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z983 u84 84),(R Z4779 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1650,Z5930,Z1650,Z1650⟩,⟨Z2626,(R (R Z6944 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u102 Z282 102),Z3850,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1172 u24 24),Z4966,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u110 110),Z6270,(R (R u102 (R Z1972 u101 101) 102) u110 110),(R (R u102 (R Z1972 u101 101) 102) u110 110)⟩,⟨Z2878,(R (R (R Z7399 u16 16) u24 24) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z512,Z4108,Z512,Z512⟩,⟨Z1355,Z5142,Z1355,Z1355⟩,⟨Z2224,(R Z6468 u24 24),Z2224,Z2224⟩,⟨(R u124 Z3100 124),(R (R Z7486 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4451,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5459,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2469,(R Z6747 u64 64),Z2469,Z2469⟩,⟨Z3455,Z7698,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3725,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u20 Z1011 20) u24 24),(R Z4822 u72 72),(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5994,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2734,(R (R (R Z7070 u16 16) u24 24) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z326 u39 39),Z3879,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1199,Z4997,Z1199,Z1199⟩,⟨(R u103 (R Z2029 u101 101) 103),(R (R Z6310 u16 16) u80 80),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R u49 Z2908 49),(R (R Z7418 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z544,Z4167,Z544,Z544⟩,⟨Z1382,Z5218,Z1382,Z1382⟩,⟨(R (R Z2265 u42 42) u60 60),Z6524,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7530 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z722 u110 110),Z4534,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u93 Z1499 93),Z5526,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3510,(R Z7753 u64 64),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1102,(R (R Z4863 u72 72) u100 100),Z1102,Z1102⟩,⟨(R u103 Z1810 103),Z6052,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u63 Z2789 63),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z3993 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1278,Z5062,Z1278,Z1278⟩,⟨(R u109 (R u106 Z2116 106) 109),(R (R Z6342 u16 16) u80 80),(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u63 Z3011 63),(R (R Z7440 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z563,Z4229,Z563,Z563⟩,⟨Z1411,Z5252,Z1411,Z1411⟩,⟨(R (R u45 Z2312 45) u61 61),Z6576,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3325,Z7582,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4680,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1532 93),Z5594,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2530 49),(R Z6822 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3569,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4734 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),(R Z5611 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),Z6830,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u20 Z158 20),Z3774,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1118 u24 24),Z4904,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1822,(R Z6100 u64 64),Z1822,Z1822⟩,⟨(R Z2810 u39 39),(R (R (R Z7201 u16 16) u64 64) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4012 u72 72) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),Z5088,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2165 106),Z6350,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z3023 u60 60),(R (R Z7446 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z569,Z4240,Z569,Z569⟩,⟨Z1416,Z5263,Z1416,Z1416⟩,⟨(R u109 Z2324 109),Z6606,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3335,Z7612,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3617,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,(R (R Z4758 u72 72) u100 100),Z936,Z936⟩,⟨Z1606,(R Z5711 u100 100),Z1606,Z1606⟩,⟨(R u49 Z2591 49),(R Z6868 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z244 u101 101),Z3823,(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1145,Z4931,Z1145,Z1145⟩,⟨Z1838,Z6216,Z1838,Z1838⟩,⟨(R (R Z2865 u24 24) u64 64),Z7311,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z496,Z4075,Z496,Z496⟩,⟨Z1330,Z5116,Z1330,Z1330⟩,⟨Z2199,Z6428,Z2199,Z2199⟩,⟨(R u124 Z3089 124),(R (R Z7468 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z599,Z4400,Z599,Z599⟩,⟨(R u124 Z1452 124),(R Z5433 u100 100),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2421 109),Z6668,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3417,(R Z7667 u24 24),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z991 20),(R Z4802 u72 72),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1657 u80 80),(R (R Z5970 u16 16) u80 80),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u124 Z2659 124),(R Z6974 u24 24),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u102 Z293 102),Z3856,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1181,Z4974,Z1181,Z1181⟩,⟨(R u103 Z2010 103),(R (R Z6294 u16 16) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2883,(R (R Z7405 u16 16) u80 80),Z2883,Z2883⟩⟩,⟨⟨Z522,Z4135,Z522,Z522⟩,⟨Z1360,(R Z5153 u100 100),Z1360,Z1360⟩,⟨Z2237,(R (R Z6492 u24 24) u64 64),Z2237,Z2237⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7494,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4493,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1488 93),Z5494,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2492 49),(R Z6778 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3463,(R Z7722 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3735,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1056 29),(R Z4833 u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6006,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u62 Z2752 62),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u103 Z344 103),Z3884,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1242,Z5008,Z1242,Z1242⟩,⟨Z2050,(R (R Z6318 u16 16) u80 80),Z2050,Z2050⟩,⟨(R u62 Z2953 62),(R (R (R Z7426 u16 16) u24 24) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z550,Z4173,Z550,Z550⟩,⟨Z1388,Z5229,Z1388,Z1388⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6540,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u124 Z3308 124),Z7546,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4565 u100 100),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5537,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2516 113),Z6800,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3525,(R Z7775 u64 64),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z896 20),(R Z4739 u72 72),(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R u29 Z1565 29),Z5639,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2557 113),Z6839,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z163,Z3795,Z163,Z163⟩,⟨Z1124,Z4909,Z1124,Z1124⟩,⟨Z1826,Z6126,Z1826,Z1826⟩,⟨Z2820,Z7240,Z2820,Z2820⟩⟩,⟨⟨Z455,(R Z4029 u72 72),Z455,Z455⟩,⟨Z1309,(R Z5092 u100 100),Z1309,Z1309⟩,⟨(R u106 Z2177 106),Z6392,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u124 Z3034 124),(R (R Z7453 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z579,(R Z4332 u100 100),Z579,Z579⟩,⟨(R u20 Z1424 20),(R Z5273 u100 100),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6630,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3352,(R Z7631 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z944 20),(R Z4769 u72 72),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5739,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2604 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z255,Z3830,Z255,Z255⟩,⟨Z1161,Z4953,Z1161,Z1161⟩,⟨Z1844,(R (R Z6236 u16 16) u80 80),Z1844,Z1844⟩,⟨Z2871,(R Z7336 u24 24),Z2871,Z2871⟩⟩,⟨⟨(R u106 Z500 106),(R Z4084 u100 100),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1344,Z5123,Z1344,Z1344⟩,⟨Z2210,Z6444,Z2210,Z2210⟩,⟨(R u124 Z3093 124),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z611,Z4404,Z611,Z611⟩,⟨(R u29 Z1468 29),Z5443,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2457 u16 16),(R Z6700 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3430,(R (R Z7681 u24 24) u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z998 20),(R Z4809 u72 72),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5978,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2682 49),(R Z6991 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z303,Z3868,Z303,Z303⟩,⟨Z1192,(R Z4981 u100 100),Z1192,Z1192⟩,⟨(R u103 Z2021 103),(R (R Z6300 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2887,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2887,Z2887⟩⟩,⟨⟨Z530,Z4143,Z530,Z530⟩,⟨Z1368,Z5208,Z1368,Z1368⟩,⟨Z2241,Z6506,Z2241,Z2241⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R Z7506 u24 24),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4498,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1492 93),Z5510,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2502 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3488,Z7733,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1076 93),(R Z4844 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1785,Z6016,Z1785,Z1785⟩,⟨(R u102 Z2770 102),(R Z7094 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z354,(R Z3976 u72 72),Z354,Z354⟩,⟨(R Z1251 u72 72),Z5042,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u103 (R u102 Z2059 102) 103),(R (R Z6324 u16 16) u80 80),(R u103 (R u102 Z2059 102) 103),(R u103 (R u102 Z2059 102) 103)⟩,⟨(R u124 Z2976 124),(R (R (R Z7431 u16 16) u24 24) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z556,Z4197,Z556,Z556⟩,⟨Z1400,Z5236,Z1400,Z1400⟩,⟨(R u124 (R u106 Z2280 106) 124),Z6548,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨Z3317,(R Z7560 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z771 u80 80),(R Z4572 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5547 u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2522,Z6810,Z2522,Z2522⟩,⟨Z3531,(R Z7795 u64 64),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3593,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z908,(R Z4746 u72 72),Z908,Z908⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5658,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2577 49),(R Z6847 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3813,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1133,Z4916,Z1133,Z1133⟩,⟨Z1830,Z6152,Z1830,Z1830⟩,⟨(R Z2835 u127 127),(R (R Z7293 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z476,(R Z4036 u72 72),Z476,Z476⟩,⟨Z1316,Z5102,Z1316,Z1316⟩,⟨(R (R u106 Z2185 106) u110 110),(R Z6404 u24 24),(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u124 Z3080 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4350,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1436 u60 60),Z5418,(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 Z2386 45),Z6644,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3378,(R Z7645 u24 24),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3641,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z962,(R Z4773 u72 72),Z962,Z962⟩,⟨Z1641,(R Z5779 u100 100),Z1641,Z1641⟩,⟨(R u113 Z2615 113),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z264,Z3847,Z264,Z264⟩,⟨(R Z1169 u24 24),Z4960,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u102 Z1966 102),Z6252,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2875,(R Z7361 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R u106 Z504 106),Z4104,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1350,Z5133,Z1350,Z1350⟩,⟨Z2217,(R Z6456 u24 24),Z2217,Z2217⟩,⟨(R u124 Z3097 124),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z615,(R Z4431 u100 100),Z615,Z615⟩,⟨(R u29 Z1474 29),Z5450,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6732,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3451,Z7688,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3718,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z1005 20),(R (R Z4816 u72 72) u100 100),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5988,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2694 49),Z7062,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z314,Z3876,Z314,Z314⟩,⟨Z1196,Z4991,Z1196,Z1196⟩,⟨(R u103 (R Z2025 u101 101) 103),(R (R Z6306 u16 16) u80 80),(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨Z2892,(R (R Z7415 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨Z541,(R Z4151 u100 100),Z541,Z541⟩,⟨Z1376,(R Z5212 u100 100),Z1376,Z1376⟩,⟨Z2251,Z6516,Z2251,Z2251⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7517,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4531,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u93 Z1496 93),Z5517,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2508 113),(R (R Z6786 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,Z7741,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1091,(R Z4854 u72 72),Z1091,Z1091⟩,⟨(R Z1791 u39 39),Z6024,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u102 Z2779 102),(R Z7136 u64 64),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z3983 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1255 29),Z5059,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2107 u42 42),(R (R Z6332 u16 16) u80 80),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u124 (R u106 Z2988 106) 124),(R (R Z7437 u16 16) u80 80),(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨Z560,Z4212,Z560,Z560⟩,⟨Z1408,Z5243,Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z6564,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3321,(R Z7570 u24 24),Z3321,Z3321⟩⟩,⟨⟨Z776,Z4676,Z776,Z776⟩,⟨(R u93 Z1528 93),(R Z5588 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2526 49),(R Z6818 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3539,(R Z7831 u64 64),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z931 u84 84),(R Z4754 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1590 93),(R Z5668 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2587 49),(R Z6855 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3818,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1140,Z4924,Z1140,Z1140⟩,⟨Z1834,(R Z6188 u24 24),Z1834,Z1834⟩,⟨Z2846,(R (R Z7298 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u106 Z489 106),Z4065,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1323,Z5109,Z1323,Z1323⟩,⟨Z2192,Z6416,Z2192,Z2192⟩,⟨(R u124 Z3085 124),(R (R Z7464 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4380,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1445,Z5425,Z1445,Z1445⟩,⟨(R u109 Z2409 109),Z6658,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3393,(R Z7653 u24 24),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z984 u84 84),(R Z4780 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1653 u80 80),Z5956,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2628,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u102 Z283 102),Z3852,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1173 u24 24),Z4967,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6272,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨Z2879,(R (R Z7400 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z513,Z4123,Z513,Z513⟩,⟨Z1356,Z5143,Z1356,Z1356⟩,⟨Z2230,(R Z6472 u24 24),Z2230,Z2230⟩,⟨(R u124 Z3101 124),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4452,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),Z5460,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2478,(R (R Z6749 u16 16) u80 80),Z2478,Z2478⟩,⟨Z3456,Z7702,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3726,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u20 Z1014 20) u24 24),(R Z4826 u72 72),(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨(R Z1735 u38 38),Z5996,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u62 Z2736 62),(R (R Z7071 u16 16) u80 80),(R u62 Z2736 62),(R u62 Z2736 62)⟩⟩,⟨⟨Z340,Z3880,Z340,Z340⟩,⟨Z1200,Z4998,Z1200,Z1200⟩,⟨Z2030,(R (R Z6312 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u113 Z2933 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z545,Z4169,Z545,Z545⟩,⟨Z1383,Z5222,Z1383,Z1383⟩,⟨(R (R Z2266 u42 42) u60 60),Z6528,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7532,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z724,Z4535,Z724,Z724⟩,⟨Z1500,Z5527,Z1500,Z1500⟩,⟨(R u113 Z2512 113),Z6793,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3512,(R Z7762 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z141,Z3767,Z141,Z141⟩,⟨Z1105,(R (R Z4864 u72 72) u100 100),Z1105,Z1105⟩,⟨(R Z1815 u100 100),Z6058,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2792 63),(R (R Z7191 u16 16) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3997 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),(R Z5063 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2121 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 Z3012 63),(R (R Z7442 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z564,Z4231,Z564,Z564⟩,⟨Z1412,Z5253,Z1412,Z1412⟩,⟨(R u109 Z2318 109),Z6578,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3326,(R Z7587 u64 64),Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4693,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1534 93),(R Z5598 u100 100),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2532 49),(R Z6823 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3572,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z883,(R Z4736 u72 72),Z883,Z883⟩,⟨(R u29 Z1556 29),(R Z5612 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2553 113),Z6833,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z159,Z3787,Z159,Z159⟩,⟨(R Z1119 u24 24),Z4906,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1823,(R (R Z6110 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u103 Z2816 103),Z7204,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4025 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1299 93),Z5089,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2166 106),(R Z6356 u24 24),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u124 Z3028 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z573,Z4316,Z573,Z573⟩,⟨(R u20 Z1418 20),Z5264,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R u109 (R Z2328 u101 101) 109) u110 110),Z6620,(R (R u109 (R Z2328 u101 101) 109) u110 110),(R (R u109 (R Z2328 u101 101) 109) u110 110)⟩,⟨Z3337,(R Z7617 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3618,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z941 20),(R Z4762 u72 72),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5712 u100 100),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2600,(R Z6873 u64 64),Z2600,Z2600⟩⟩,⟨⟨Z247,Z3826,Z247,Z247⟩,⟨Z1146,Z4932,Z1146,Z1146⟩,⟨Z1839,(R Z6232 u64 64),Z1839,Z1839⟩,⟨(R (R Z2866 u24 24) u64 64),Z7313,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z497,Z4079,Z497,Z497⟩,⟨Z1335,(R Z5117 u100 100),Z1335,Z1335⟩,⟨Z2205,Z6432,Z2205,Z2205⟩,⟨(R u124 Z3090 124),(R (R Z7470 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z600,Z4401,Z600,Z600⟩,⟨(R u124 Z1455 124),Z5437,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6672 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3420,(R Z7671 u24 24),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z992 20),(R (R Z4803 u72 72) u100 100),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1658 u80 80),(R (R Z5972 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u124 Z2665 124),(R Z6977 u24 24),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z294 u72 72),Z3857,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1182,Z4975,Z1182,Z1182⟩,⟨(R u103 Z2011 103),(R (R Z6296 u16 16) u80 80),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2884,(R (R Z7406 u16 16) u80 80),Z2884,Z2884⟩⟩,⟨⟨Z524,Z4136,Z524,Z524⟩,⟨Z1362,Z5178,Z1362,Z1362⟩,⟨Z2238,Z6494,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7495,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4494,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1489 93),Z5495,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2493 49),(R (R Z6779 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3464,(R Z7726 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1057 29),(R Z4834 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u106 Z1758 106),Z6008,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2757 u38 38),Z7084,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R u103 Z345 103),Z3885,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z5015 u100 100),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R Z2051 u38 38) u39 39),(R (R Z6320 u16 16) u80 80),(R (R Z2051 u38 38) u39 39),(R (R Z2051 u38 38) u39 39)⟩,⟨(R u62 Z2964 62),(R (R (R Z7427 u16 16) u24 24) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z551,Z4175,Z551,Z551⟩,⟨Z1391,Z5230,Z1391,Z1391⟩,⟨(R u106 Z2272 106),Z6542,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u124 Z3309 124),Z7550,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4567 u100 100),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1505 29),Z5538,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2518 113),(R Z6805 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3527,Z7776,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z897 20),(R Z4740 u72 72),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5643,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2558 113),Z6840,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3799,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1125,Z4910,Z1125,Z1125⟩,⟨Z1827,Z6144,Z1827,Z1827⟩,⟨(R u103 Z2823 103),(R Z7247 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z459,(R Z4031 u72 72),Z459,Z459⟩,⟨Z1310,Z5096,Z1310,Z1310⟩,⟨(R u106 Z2182 106),(R Z6397 u64 64),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u124 Z3035 124),(R (R Z7454 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z580,Z4345,Z580,Z580⟩,⟨Z1425,Z5298,Z1425,Z1425⟩,⟨Z2382,Z6632,Z2382,Z2382⟩,⟨Z3359,(R Z7637 u24 24),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z945 20),(R Z4770 u72 72),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5743,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2605 113),(R (R Z6902 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z258,Z3842,Z258,Z258⟩,⟨Z1164,Z4954,Z1164,Z1164⟩,⟨(R (R Z1894 u38 38) u39 39),Z6238,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2872,(R Z7339 u24 24),Z2872,Z2872⟩⟩,⟨⟨(R u106 Z501 106),Z4099,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1347,Z5127,Z1347,Z1347⟩,⟨Z2211,(R Z6448 u64 64),Z2211,Z2211⟩,⟨(R u124 Z3094 124),(R (R Z7477 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4405,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1470 29),(R Z5444 u100 100),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6708 u64 64),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3432,(R Z7683 u24 24),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3694,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z999 20),(R Z4813 u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5980,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2687 49),(R Z7000 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z305,Z3873,Z305,Z305⟩,⟨Z1193,Z4985,Z1193,Z1193⟩,⟨(R u103 Z2022 103),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2889,(R (R (R Z7411 u16 16) u24 24) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z531,Z4147,Z531,Z531⟩,⟨Z1369,Z5209,Z1369,Z1369⟩,⟨Z2242,Z6508,Z2242,Z2242⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7511 u24 24) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4515 u100 100),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),(R Z5511 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2505 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3495,Z7734,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1077 93),(R Z4845 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1787 u39 39),Z6018,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u102 Z2772 102),(R Z7107 u24 24),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z357,(R Z3977 u72 72),Z357,Z357⟩,⟨(R (R Z1252 u72 72) u84 84),Z5043,(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R u103 Z2064 103),(R (R Z6326 u16 16) u80 80),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u106 Z2982 106),(R (R (R Z7432 u16 16) u24 24) u80 80),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z557,Z4200,Z557,Z557⟩,⟨Z1403,(R Z5237 u100 100),Z1403,Z1403⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6552,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3318,(R Z7563 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R Z772 u80 80),(R Z4576 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5572,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2523 49),Z6811,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3533,(R Z7802 u64 64),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3594,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,(R Z4747 u72 72),Z926,Z926⟩,⟨(R u93 Z1580 93),Z5659,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2578 49),Z6848,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3814,(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1134,Z4917,Z1134,Z1134⟩,⟨Z1831,(R (R Z6173 u16 16) u80 80),Z1831,Z1831⟩,⟨Z2840,(R (R Z7294 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨(R Z483 u42 42),Z4051,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1317,Z5103,Z1317,Z1317⟩,⟨(R (R u106 Z2187 106) u110 110),Z6406,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u124 Z3082 124),(R (R Z7461 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4351,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1440,Z5419,Z1440,Z1440⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6648,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3382,(R Z7646 u24 24),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z979,(R (R Z4774 u72 72) u100 100),Z979,Z979⟩,⟨Z1643,Z5853,Z1643,Z1643⟩,⟨(R u113 Z2616 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3848,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1170 u24 24),Z4961,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u102 Z1969 102),Z6260,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2876,(R Z7391 u64 64),Z2876,Z2876⟩⟩,⟨⟨(R u106 Z505 106),Z4105,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1353,Z5134,Z1353,Z1353⟩,⟨Z2220,(R Z6460 u24 24),Z2220,Z2220⟩,⟨(R u124 Z3098 124),(R (R Z7484 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4447,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1475 29),(R Z5454 u100 100),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2466,(R (R Z6733 u16 16) u80 80),Z2466,Z2466⟩,⟨Z3452,Z7694,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3719,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1009 20),(R Z4820 u72 72),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1712,Z5990,Z1712,Z1712⟩,⟨(R u113 Z2708 113),(R (R Z7068 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z317,Z3877,Z317,Z317⟩,⟨Z1197,(R Z4992 u100 100),Z1197,Z1197⟩,⟨(R u103 (R Z2026 u101 101) 103),(R (R Z6308 u16 16) u80 80),(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨(R u49 Z2895 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z542,(R Z4152 u100 100),Z542,Z542⟩,⟨Z1380,Z5216,Z1380,Z1380⟩,⟨Z2260,Z6518,Z2260,Z2260⟩,⟨(R u63 Z3228 63),(R Z7521 u64 64),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4532,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u93 Z1497 93),Z5521,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2509 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3508,(R Z7747 u64 64),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,(R Z4855 u72 72),Z1095,Z1095⟩,⟨(R u103 Z1808 103),(R Z6026 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2782 u126 126),(R Z7162 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z3984 u72 72),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1260 29),Z5060,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 (R u106 Z2110 106) 109),(R (R Z6336 u16 16) u80 80),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u106 Z2992 106),(R (R Z7438 u16 16) u80 80),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z561,(R Z4215 u100 100),Z561,Z561⟩,⟨Z1409,Z5247,Z1409,Z1409⟩,⟨(R u45 Z2301 45),(R Z6568 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3323,(R Z7572 u24 24),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4677,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1529 93),Z5592,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2527 49),(R Z6820 u24 24),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3540,(R Z7851 u64 64),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z932 u84 84),(R Z4755 u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1591 93),Z5693,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2588 49),Z6856,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3820,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1142,Z4925,Z1142,Z1142⟩,⟨Z1835,Z6190,Z1835,Z1835⟩,⟨Z2852,(R (R Z7301 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z491,Z4068,Z491,Z491⟩,⟨Z1327,Z5110,Z1327,Z1327⟩,⟨Z2193,Z6420,Z2193,Z2193⟩,⟨(R u124 Z3086 124),(R (R Z7465 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z593,(R Z4381 u100 100),Z593,Z593⟩,⟨(R u124 Z1446 124),Z5426,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6660,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3395,(R Z7654 u24 24),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z985 u84 84),(R Z4799 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1654,Z5962,Z1654,Z1654⟩,⟨(R u20 Z2638 20),Z6948,(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨Z290,Z3853,Z290,Z290⟩,⟨Z1175,Z4968,Z1175,Z1175⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u110 110),Z6276,(R (R u102 (R Z1974 u101 101) 102) u110 110),(R (R u102 (R Z1974 u101 101) 102) u110 110)⟩,⟨Z2880,(R (R Z7402 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨Z516,Z4124,Z516,Z516⟩,⟨Z1357,Z5144,Z1357,Z1357⟩,⟨Z2234,(R Z6484 u24 24),Z2234,Z2234⟩,⟨(R u124 Z3102 124),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4471,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1485 93),(R Z5467 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z6764 u16 16) u80 80),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3458,(R Z7704 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3729,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u20 Z1015 20) u24 24),(R Z4827 u72 72),(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨(R Z1736 u42 42),Z6000,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u62 Z2743 62),(R (R Z7074 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u103 Z341 103),Z3881,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1229,(R Z5002 u100 100),Z1229,Z1229⟩,⟨Z2047,(R (R Z6313 u16 16) u80 80),Z2047,Z2047⟩,⟨(R u113 Z2939 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z546,Z4170,Z546,Z546⟩,⟨Z1384,Z5223,Z1384,Z1384⟩,⟨(R Z2267 u60 60),(R Z6532 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7533,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z741,Z4536,Z741,Z741⟩,⟨(R u29 Z1501 29),Z5528,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2513 113),(R Z6794 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3517,(R Z7765 u64 64),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z146,Z3769,Z146,Z146⟩,⟨Z1114,(R Z4889 u72 72),Z1114,Z1114⟩,⟨Z1819,Z6078,Z1819,Z1819⟩,⟨(R u63 Z2796 63),(R (R Z7195 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4007 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1286 93),Z5067,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2122 109),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 Z3016 63),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z565,Z4233,Z565,Z565⟩,⟨Z1413,Z5254,Z1413,Z1413⟩,⟨(R u109 Z2320 109),Z6580,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3327,(R Z7596 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4694,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1552 u126 126),Z5602,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2549 113),(R Z6826 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39674 ok39674)
