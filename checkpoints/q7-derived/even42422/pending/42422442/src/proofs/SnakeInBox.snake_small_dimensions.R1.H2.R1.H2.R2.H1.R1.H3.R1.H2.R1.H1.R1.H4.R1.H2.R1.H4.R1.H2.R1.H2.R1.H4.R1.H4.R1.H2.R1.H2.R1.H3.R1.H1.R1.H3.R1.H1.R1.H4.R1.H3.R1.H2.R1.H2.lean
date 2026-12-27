import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s17512 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138550679928886) (lf 57349) (lf 57349)) (node (lf 516151) (lf 891802890870849572) (lf 516151) (lf 516151)) (lf 7449944167) (lf 3211625)) (node (node (lf 112710479093893) (lf 8707502788712033533960) (lf 112710479093893) (lf 112710479093893)) (node (lf 57729796874249) (lf 108864805060676) (lf 57729796874249) (lf 57729796874249)) (lf 1957999) (lf 954862087988478004)) (node (node (lf 156132597465100) (lf 7305649320498383061004) (lf 156132597465100) (lf 156132597465100)) (lf 16309215443) (lf 69826975031351) (lf 1144030864524427348)) (node (node (lf 3288719405) (lf 134149948997646) (lf 3288719405) (lf 3288719405)) (lf 6241820701) (lf 3440925) (lf 7527172396562072010796))) (node (node (node (lf 7158066364012550996100) (lf 9371864833728054919240) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 680003) (lf 9076689887159191650340) (lf 680003) (lf 680003)) (lf 16577781927) (lf 3375485)) (node (node (lf 5435940877) (lf 9127198728) (lf 5435940877) (lf 5435940877)) (node (lf 1044949476249747592) (lf 8707908152260916215888) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 62129856946257) (lf 963875884313002048)) (node (node (lf 319523) (lf 8560172032700990390284) (lf 319523) (lf 319523)) (lf 9003002017000365523092) (lf 140204310192311) (lf 6715389547731715719196)) (node (node (lf 134702591025301) (lf 8560117993903508357140) (lf 134702591025301) (lf 134702591025301)) (lf 778327) (lf 3162407) (lf 9150666019036560490540))) (node (node (node (lf 13221798021) (lf 138552156323916) (lf 13221798021) (lf 13221798021)) (node (lf 8412634141899923931268) (lf 882806686598234160) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16712016101) (lf 10469531676)) (node (node (lf 3557007381) (lf 8707908112678497615880) (lf 3557007381) (lf 3557007381)) (lf 100344827939109294114897932) (lf 132506990739664) (lf 13690830915)) (node (node (lf 11208532105) (lf 6051198666989325418510) (lf 11208532105) (lf 11208532105)) (lf 1108003719927611542) (lf 136905708437736) (lf 8855301932278463594524)) (node (node (lf 3825655861) (lf 90170020102166) (lf 3825655861) (lf 3825655861)) (lf 1876163) (lf 3547567) (lf 112161863598126))) (node (node (node (lf 11208417415) (lf 139654083887216) (lf 11208417415) (lf 11208417415)) (node (lf 57729259987013) (lf 16375513136) (lf 57729259987013) (lf 57729259987013)) (lf 68727060930605) (lf 1144008871808360492)) (node (node (lf 5838921751) (lf 5534689831825006821388) (lf 5838921751) (lf 5838921751)) (lf 6510223437) (lf 136905641320661) (lf 16107044931)) (node (node (lf 59926672416781) (lf 936826793187737614) (lf 59926672416781) (lf 59926672416781)) (lf 778333) (lf 115457101795695841518534718) (lf 7527055302971760164908)) (node (node (lf 1007679) (lf 9002947939163911618582) (lf 1007679) (lf 1007679)) (lf 7047258149) (lf 3408215) (lf 9298059832039456702516)))) (node (node (node (node (lf 1204357) (lf 112163071557696) (lf 1204357) (lf 1204357)) (node (lf 1040447) (lf 11006246948) (lf 1040447) (lf 1040447)) (lf 7986864231) (lf 3285391)) (node (node (lf 918828892453707914) (lf 81372987424776) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 110514274869385) (lf 9003074065242245660740) (lf 110514274869385) (lf 110514274869385)) (lf 132507192090799) (lf 1144013272338382900)) (node (node (lf 1286293) (lf 7231871351402665394188) (lf 1286293) (lf 1286293)) (lf 5704818709) (lf 136905775538359) (lf 1135024762163740739)) (node (node (lf 7583703087) (lf 82473304375316) (lf 7583703087) (lf 7583703087)) (lf 15101305045) (lf 3359007) (lf 7822338316140471222316))) (node (node (node (lf 4630618117) (lf 131954818023496) (lf 4630618117) (lf 4630618117)) (node (lf 1728707) (lf 130852890460196) (lf 1728707) (lf 1728707)) (lf 108807751488355205487820872) (lf 3506557)) (node (node (lf 3288440841) (lf 7674728314962298044424) (lf 3288440841) (lf 3288440841)) (node (lf 15772262603) (lf 134154378182736) (lf 15772262603) (lf 15772262603)) (lf 62129722695761) (lf 1080971125838446656)) (node (node (lf 10773348923200854310916) (lf 8560181039900245147660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 5839052823) (lf 9372058511608756486326) (lf 9371720694350722990108)) (node (node (lf 31339772698647) (lf 108861583835156) (lf 31339772698647) (lf 31339772698647)) (lf 17114587351) (lf 3326247) (lf 9150395804158429397038))) (node (node (node (lf 2617368583) (lf 9372026965513663807564) (lf 2617368583) (lf 2617368583)) (node (lf 12027736542807803314182) (lf 891820483057057840) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16175145161) (lf 1080971123422527516)) (node (node (lf 117108525670547) (lf 134149546344456) (lf 117108525670547) (lf 117108525670547)) (lf 114912724033677) (lf 16443662547) (lf 963882476215304259)) (node (node (lf 15637717129) (lf 7305586271203111387150) (lf 15637717129) (lf 15637717129)) (lf 712789) (lf 136905708339384) (lf 112160655638556)) (node (node (lf 66524816023605) (lf 1098960780235505686) (lf 66524816023605) (lf 66524816023605)) (lf 1892547) (lf 3293509) (lf 136351119769646))) (node (node (node (lf 598025) (lf 9150666041026793046100) (lf 598025) (lf 598025)) (node (lf 44535120453641) (lf 107764488110136) (lf 44535120453641) (lf 44535120453641)) (lf 110016382146554406048989228) (lf 13087653934)) (node (node (lf 963870385950048390) (lf 7674512144379207122956) (lf 963870385950048390) (lf 963870385950048390)) (lf 12396716473473078755400) (lf 136905641205941) (lf 16643981379)) (node (node (lf 130303739076749) (lf 101164599672846) (lf 130303739076749) (lf 130303739076749)) (lf 1827037) (lf 17114710238) (lf 9150368781461153497132)) (node (node (lf 1581213) (lf 127553416003606) (lf 1581213) (lf 1581213)) (lf 6778560549) (lf 3490139) (lf 116560312827956)))) (node (node (node (node (lf 1204359) (lf 131954281152576) (lf 1204359) (lf 1204359)) (node (lf 175926223028280) (lf 8560172045895129923620) (lf 175926223028280) (lf 175926223028280)) (lf 6912794663) (lf 3482023)) (node (node (lf 385039) (lf 7231862342004387381256) (lf 385039) (lf 385039)) (node (lf 128107132035269) (lf 9002947965552190685254) (lf 128107132035269) (lf 128107132035269)) (lf 140203773485231) (lf 954863182198366262)) (node (node (lf 157236471513110) (lf 891789696731316236) (lf 157236471513110) (lf 157236471513110)) (lf 117112149942421) (lf 136905775440087) (lf 1117024662070427760)) (node (node (lf 7583834161) (lf 91269397528596) (lf 7583834161) (lf 7583834161)) (lf 14832804045) (lf 3490079) (lf 116559775957036))) (node (node (node (lf 9463472261) (lf 9298113886230101524552) (lf 9463472261) (lf 9463472261)) (node (lf 97926681115943859833552900) (lf 7231952430489609371686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 13282196226605860044872) (lf 3408255)) (node (node (lf 1225005487863463944) (lf 7674737322161552801800) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 59928820162635) (lf 130857453863016) (lf 59928820162635) (lf 59928820162635)) (lf 13577312605488510795824) (lf 1144019869408149568)) (node (node (lf 15369347237) (lf 108861046964236) (lf 15369347237) (lf 15369347237)) (lf 135804116164807) (lf 8121147497) (lf 9150368772665060474908)) (node (node (lf 135802102669463) (lf 8707908119275567382548) (lf 135802102669463) (lf 135802102669463)) (lf 15101305041) (lf 3424565) (lf 9150449847353957941294))) (node (node (node (lf 4765048839) (lf 138552693194836) (lf 4765048839) (lf 4765048839)) (node (lf 1035945575462789314) (lf 1044943972181000240) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 7449960523) (lf 783720904101576748)) (node (node (lf 954848892909928580) (lf 6051171644292049518604) (lf 954848892909928580) (lf 954848892909928580)) (lf 8117504253868195217548) (lf 64329148440629) (lf 1144026463994478659)) (node (node (lf 127554490237064) (lf 82472901722126) (lf 127554490237064) (lf 127554490237064)) (lf 794709) (lf 2072701) (lf 116558702215196)) (node (node (lf 12953526455) (lf 7305739397988488773654) (lf 12953526455) (lf 12953526455)) (lf 1925283) (lf 3293511) (lf 9371909855430677545006))) (node (node (node (lf 9597722763) (lf 5239505895649074839560) (lf 9597722763) (lf 9597722763)) (node (lf 5436416069) (lf 114361557975096) (lf 5436416069) (lf 5436416069)) (lf 132507057823949) (lf 864790095440904244)) (node (node (lf 188437) (lf 6051207673089068548108) (lf 188437) (lf 188437)) (lf 132506252353737) (lf 9298276040563618513076) (lf 16913031292)) (node (node (lf 61026184060967) (lf 7674737325460087685134) (lf 61026184060967) (lf 61026184060967)) (lf 1827019) (lf 3514795) (lf 7896017206044386557996)) (node (node (lf 2072757) (lf 135249997512726) (lf 2072757) (lf 2072757)) (lf 15638241445) (lf 3490145) (lf 138550545711156)))) (node (node (node (node (lf 1335435) (lf 8855392024062220468288) (lf 1335435) (lf 1335435)) (node (lf 1581241) (lf 107763145932836) (lf 1581241) (lf 1581241)) (lf 16577847527) (lf 3342711)) (node (node (lf 11678113926) (lf 8707610875103090622472) (lf 11678113926) (lf 11678113926)) (node (lf 1044949476249747652) (lf 9003074066341757288518) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1144046262788341934) (lf 12886237248)) (node (node (lf 1835164) (lf 8707691942095406694412) (lf 1835164) (lf 1835164)) (lf 1098999269653364932) (lf 140204310421687) (lf 1135043453861691459)) (node (node (lf 64325255864357) (lf 1062930883168043028) (lf 64325255864357) (lf 64325255864357)) (lf 6510338135) (lf 3227941) (lf 138550008840236))) (node (node (node (lf 10000375941) (lf 116561923440716) (lf 10000375941) (lf 10000375941)) (node (lf 125908377215173) (lf 108862791794726) (lf 125908377215173) (lf 125908377215173)) (lf 136905372803301) (lf 774708756574732316)) (node (node (lf 1225023082331209736) (lf 108860778528776) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 100344827939109294114947140) (lf 135255768875116) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507192074449) (lf 13423370312)) (node (node (lf 10847144912192639614982) (lf 127552744914956) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 135804116066455) (lf 136905775554793) (lf 7822230220953321111580)) (node (node (lf 135252279746710) (lf 6125057705276382412822) (lf 135252279746710) (lf 135252279746710)) (lf 106994141370981130044981282) (lf 3375425) (lf 7822320302841473335342))) (node (node (node (lf 13355786375) (lf 138552827412566) (lf 13355786375) (lf 13355786375)) (node (lf 1035945575395639430) (lf 13959299120) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1941613) (lf 11543273516)) (node (node (lf 1237015) (lf 7674485122781442850828) (lf 1237015) (lf 1237015)) (lf 8707854109071898083468) (lf 66528305913909) (lf 14362001475)) (node (node (lf 7181017131) (lf 9076536752677232869390) (lf 7181017131) (lf 7181017131)) (lf 794697) (lf 14020088513050675347548) (lf 138548935098396)) (node (node (lf 16711622837) (lf 107762206408726) (lf 16711622837) (lf 16711622837)) (lf 1876069) (lf 3391821) (lf 7822284277342989189172))) (node (node (node (lf 5167620109) (lf 76974940848136) (lf 5167620109) (lf 5167620109)) (node (lf 4899512329) (lf 134152767569976) (lf 4899512329) (lf 4899512329)) (lf 9298240007368016167084) (lf 918841538447507508)) (node (node (lf 466965) (lf 9002686724887965515788) (lf 466965) (lf 466965)) (lf 5839167571) (lf 9298276040562678857908) (lf 1008922877850550356)) (node (node (lf 11745411214) (lf 9076734911060837531662) (lf 11745411214) (lf 11745411214)) (lf 6510321741) (lf 3457297) (lf 105564659515436)) (node (node (lf 4362592311) (lf 9076545771971115532324) (lf 4362592311) (lf 4362592311)) (lf 16443547845) (lf 3228003) (lf 112162400469046))))) (node (node (node (node (node (lf 548871) (lf 139650191573046) (lf 548871) (lf 548871)) (node (lf 8523341879) (lf 1044925280483147812) (lf 8523341879) (lf 8523341879)) (lf 7986815079) (lf 3260777)) (node (node (lf 112711552966797) (lf 9002650693891923230728) (lf 112711552966797) (lf 112711552966797)) (node (lf 7047028745) (lf 8560226106682844512324) (lf 7047028745) (lf 7047028745)) (lf 69826572574767) (lf 963869287243235380)) (node (node (lf 156136825397268) (lf 8707601870102859120652) (lf 156136825397268) (lf 156136825397268)) (lf 14430134419) (lf 113038991888536552793096246) (lf 1144030862041055299)) (node (node (lf 62125695688749) (lf 675621311187435540) (lf 62125695688749) (lf 62125695688749)) (lf 8389369933) (lf 3473693) (lf 109962706092076))) (node (node (node (lf 2483101701) (lf 116561655005256) (lf 2483101701) (lf 2483101701)) (node (lf 1614019) (lf 108862657576996) (lf 1614019) (lf 1614019)) (lf 15503777959) (lf 3391869)) (node (node (lf 3288457225) (lf 7674674271766769500168) (lf 3288457225) (lf 3288457225)) (node (lf 1044949476249731208) (lf 127557308317776) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 62129856946225) (lf 963875879145463872)) (node (node (lf 1351843) (lf 8707745985290935238668) (lf 1351843) (lf 1351843)) (lf 1098999269653250196) (lf 9372063017957968363734) (lf 7379472334386467536924)) (node (node (lf 134702322458773) (lf 101165002326036) (lf 134702322458773) (lf 134702322458773)) (lf 1040479) (lf 3211559) (lf 9372026947921477763116))) (node (node (node (lf 1105927) (lf 139651667968076) (lf 1105927) (lf 1105927)) (node (lf 8412670170696942895236) (lf 891813885987192880) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638241481) (lf 13087506460)) (node (node (lf 5704491029) (lf 127552476479496) (lf 5704491029) (lf 5704491029)) (lf 114912724082885) (lf 1990771) (lf 13691805772)) (node (node (lf 12416508041) (lf 8781316789903305113614) (lf 12416508041) (lf 12416508041)) (lf 1108007568553853078) (lf 1121531563521933496) (lf 7527172387765978988572)) (node (node (lf 4362543159) (lf 91269531746326) (lf 4362543159) (lf 4362543159)) (lf 1876131) (lf 3178821) (lf 116559910174766))) (node (node (node (lf 13355901063) (lf 138555109113976) (lf 13355901063) (lf 13355901063)) (node (lf 40136939708425) (lf 16509747248) (lf 40136939708425) (lf 40136939708425)) (lf 62129722466349) (lf 864786796906020910)) (node (node (lf 100065692762246) (lf 666609713886167052) (lf 100065692762246) (lf 100065692762246)) (lf 7583965261) (lf 136905641320629) (lf 16107724912)) (node (node (lf 59926403915789) (lf 9529851918) (lf 59926403915789) (lf 59926403915789)) (lf 761931) (lf 140204243271902) (lf 95669054717996)) (node (node (lf 417835) (lf 9076734915458884042774) (lf 417835) (lf 417835)) (lf 7315693605) (lf 3277145) (lf 112162266251316)))) (node (node (node (node (lf 1335429) (lf 7822338327135587500096) (lf 1335429) (lf 1335429)) (node (lf 1581121) (lf 7305739405685070168100) (lf 1581121) (lf 1581121)) (lf 7449927751) (lf 3309935)) (node (node (lf 918828892453707908) (lf 7674521149379438624776) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 128107132035271) (lf 129755526299716) (lf 128107132035271) (lf 128107132035271)) (lf 140203907735783) (lf 1144013269854871604)) (node (node (lf 1286285) (lf 7305658327697637818380) (lf 1286285) (lf 1286285)) (lf 7852433429) (lf 140204444672231) (lf 1144031961552699459)) (node (node (lf 4362477613) (lf 738671705970737172) (lf 4362477613) (lf 4362477613)) (lf 15101305037) (lf 3408159) (lf 9150503889449974857772))) (node (node (node (lf 2483200005) (lf 136352864600136) (lf 2483200005) (lf 2483200005)) (node (lf 1613893) (lf 828753594659766310) (lf 1613893) (lf 1613893)) (lf 13282196226605860044900) (lf 3539325)) (node (node (lf 5435924489) (lf 8560172030501967134728) (lf 5435924489) (lf 5435924489)) (node (lf 13758980235) (lf 135253889826896) (lf 13758980235) (lf 13758980235)) (lf 62129722695729) (lf 1116998271643877440)) (node (node (lf 10773348927598900822020) (lf 8707754992490189996044) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 7986667543) (lf 2039929) (lf 7527055294175667142684)) (node (node (lf 65424633159703) (lf 8707800032884510294036) (lf 65424633159703) (lf 65424633159703)) (lf 1843297) (lf 3391789) (lf 100067235512366))) (node (node (node (lf 4764852231) (lf 9372081008709192351820) (lf 4764852231) (lf 4764852231)) (node (lf 98531217821732469624815622) (lf 1044942872669356080) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16712016073) (lf 1116982328255512604)) (node (node (lf 117108525670533) (lf 135249057988616) (lf 117108525670533) (lf 117108525670533)) (lf 130306960629957) (lf 135256306770130) (lf 1080976068271767619)) (node (node (lf 15637880969) (lf 7674521152677973508110) (lf 15637880969) (lf 15637880969)) (lf 794711) (lf 136905574121656) (lf 7822338307344378200092)) (node (node (lf 8120639541) (lf 1107967979624464406) (lf 8120639541) (lf 8120639541)) (lf 1892515) (lf 3342661) (lf 138550143057966))) (node (node (node (lf 13490004103) (lf 9298239993616737894484) (lf 13490004103) (lf 13490004103)) (node (lf 7047028807) (lf 8707755016679445807160) (lf 7047028807) (lf 7047028807)) (lf 139104396091627) (lf 954858789453594670)) (node (node (lf 117659959222406) (lf 8707529812508821061644) (lf 117659959222406) (lf 117659959222406)) (lf 123709085556937) (lf 136905641074869) (lf 16644595832)) (node (node (lf 129753983254668) (lf 7305793436785970806798) (lf 129753983254668) (lf 129753983254668)) (lf 1810643) (lf 3187075) (lf 7379508371979579588652)) (node (node (lf 2072769) (lf 129752439291926) (lf 2072769) (lf 2072769)) (lf 15906709733) (lf 3539291) (lf 117659824472116)))) (node (node (node (node (lf 1335431) (lf 136352327729216) (lf 1335431) (lf 1335431)) (node (lf 175926223028272) (lf 8707745998485074772004) (lf 175926223028272) (lf 175926223028272)) (lf 16040927463) (lf 3277173)) (node (node (lf 95667109314694) (lf 7305649318299359805448) (lf 95667109314694) (lf 95667109314694)) (node (lf 114912455598217) (lf 9076734941847163109446) (lf 114912455598217) (lf 114912455598217)) (lf 1144046262788374758) (lf 900825489529700416)) (node (node (lf 157236471513102) (lf 936825693676109836) (lf 157236471513102) (lf 157236471513102)) (lf 134705007206597) (lf 136905775440055) (lf 1135039060579942512)) (node (node (lf 3691421747) (lf 891794094777827348) (lf 3691421747) (lf 3691421747)) (lf 16980353237) (lf 3522847) (lf 117659287601196))) (node (node (node (lf 10000343173) (lf 9371900862525073948744) (lf 10000343173) (lf 10000343173)) (node (lf 117111747322053) (lf 101166210285606) (lf 117111747322053) (lf 117111747322053)) (lf 13282196226605860028488) (lf 3441023)) (node (node (lf 1225023080049508360) (lf 8560181037701221892104) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 44535388872717) (lf 134155988795496) (lf 44535388872717) (lf 44535388872717)) (lf 13577312604388730732592) (lf 1144019866924638272)) (node (node (lf 8412526040113556504708) (lf 8707800028486463782924) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 118211661586583) (lf 8121131113) (lf 7379508363183486566428)) (node (node (lf 135801968320663) (lf 127553281785876) (lf 135801968320663) (lf 135801968320663)) (lf 123709958095056) (lf 3359031) (lf 9371810776238875213870))) (node (node (node (lf 9597689991) (lf 139652204838996) (lf 9597689991) (lf 9597689991)) (node (lf 963880284776317062) (lf 1062958370958917680) (lf 963880284776317062) (lf 963880284776317062)) (lf 16040960235) (lf 810742501865848876)) (node (node (lf 954862087519248530) (lf 639588116121894924) (lf 954862087519248530) (lf 954862087519248530)) (lf 8707800064226900869260) (lf 68727597867093) (lf 14227767363)) (node (node (lf 1044936279761125512) (lf 6125057700878335901710) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 696393) (lf 1711436586065756268) (lf 117658213859356)) (node (node (lf 136902151184567) (lf 7674674279463350894614) (lf 136902151184567) (lf 136902151184567)) (lf 1990851) (lf 3342663) (lf 9150666020136072118318))) (node (node (node (lf 13624270987) (lf 5460866824533992112136) (lf 13624270987) (lf 13624270987)) (node (lf 57729796874309) (lf 127555697705016) (lf 57729796874309) (lf 57729796874309)) (lf 132507057823917) (lf 864790088998453300)) (node (node (lf 188425) (lf 675616913140924428) (lf 188425) (lf 188425)) (lf 131955422757064) (lf 9298276040563618382004) (lf 17046683715)) (node (node (lf 61026184060943) (lf 8560181040999756775438) (lf 61026184060943) (lf 61026184060943)) (lf 1728715) (lf 3547567) (lf 7084369473998944649260)) (node (node (lf 1417373) (lf 747687701318516772) (lf 1417373) (lf 1417373)) (lf 16443613413) (lf 3514795) (lf 139650057355316)))) (node (node (node (node (lf 1597579) (lf 9371900858127027437632) (lf 1597579) (lf 1597579)) (node (lf 565315) (lf 8560181053094384680996) (lf 565315) (lf 565315)) (lf 16040911047) (lf 3449251)) (node (node (lf 95667109314694) (lf 91268592222216) (lf 95667109314694) (lf 95667109314694)) (node (lf 936859236700815496) (lf 129755660517446) (lf 936859236700815496) (lf 936859236700815496)) (lf 1144045712696983726) (lf 12885450816)) (node (node (lf 1835200) (lf 101164465455116) (lf 1835200) (lf 1835200)) (lf 990909030104334484) (lf 135805995245751) (lf 1144050653250650179)) (node (node (lf 64324987297813) (lf 1071938082557001748) (lf 64324987297813) (lf 64324987297813)) (lf 8523620447) (lf 3260709) (lf 139649520484396))) (node (node (node (lf 11074117765) (lf 117661435084876) (lf 11074117765) (lf 11074117765)) (node (lf 125908377247941) (lf 114360350015526) (lf 125908377247941) (lf 125908377247941)) (lf 132506789388489) (lf 819740898585133084)) (node (node (lf 10134659219) (lf 8560226073697495678984) (lf 10134659219) (lf 10134659219)) (node (lf 100344237589254090412032012) (lf 135256305746036) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1085498367919587536) (lf 1080973869248479299)) (node (node (lf 12282355879) (lf 129751768203276) (lf 12282355879) (lf 12282355879)) (lf 1108007568553951430) (lf 136905775554745) (lf 7527091322972686172188)) (node (node (lf 1107986675685179542) (lf 738672805482364950) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 1892581) (lf 3408193) (lf 8855337970971087274030))) (node (node (node (lf 10134610055) (lf 139652339056726) (lf 10134610055) (lf 10134610055)) (node (lf 1646665) (lf 15570108464) (lf 1646665) (lf 1646665)) (lf 68727060930667) (lf 1080958479508570156)) (node (node (lf 450583) (lf 8559928838321111941132) (lf 450583) (lf 450583)) (lf 1712209) (lf 68727329169461) (lf 14362894422)) (node (node (lf 1417261) (lf 90169483231246) (lf 1417261) (lf 1417261)) (lf 991329) (lf 139104597410012) (lf 139648446742556)) (node (node (lf 16711688377) (lf 7674737329858134196246) (lf 16711688377) (lf 16711688377)) (lf 7315726437) (lf 3457357) (lf 109963242962996))) (node (node (node (lf 5167751181) (lf 6051171642093026263048) (lf 5167751181) (lf 5167751181)) (node (lf 57729259970569) (lf 7674737355146901635140) (lf 57729259970569) (lf 57729259970569)) (lf 9298240007368015970476) (lf 12080021539)) (node (node (lf 466953) (lf 9076473701182937939980) (lf 466953) (lf 466953)) (lf 14430150867) (lf 2023543) (lf 1080980466318344259)) (node (node (lf 15973343398) (lf 114358739402766) (lf 15973343398) (lf 15973343398)) (lf 8389402717) (lf 3424537) (lf 7822284272944942678060)) (node (node (lf 4362592303) (lf 91270471270436) (lf 4362592303) (lf 4362592303)) (lf 16443547813) (lf 3260771) (lf 117659958689846))))) (node (node (node (node (node (lf 1106053) (lf 8855401025763917086774) (lf 1106053) (lf 1106053)) (node (lf 516143) (lf 1098968476816900132) (lf 516143) (lf 516143)) (lf 7047274567) (lf 3244397)) (node (node (lf 774704907278172292) (lf 78074452492296) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 114912455614661) (lf 114362363281476) (lf 114912455614661) (lf 114912455614661)) (lf 13503521126143666995246) (lf 1008913530995081268)) (node (node (lf 156136825397260) (lf 9002749775282748817420) (lf 156136825397260) (lf 156136825397260)) (lf 1744981) (lf 140204444672243) (lf 1080981565829988419)) (node (node (lf 4362477615) (lf 7674521155976508391444) (lf 4362477615) (lf 4362477615)) (lf 6241755165) (lf 3490077) (lf 8855337969871575646252))) (node (node (node (lf 4630585349) (lf 117661166649416) (lf 4630585349) (lf 4630585349)) (node (lf 1630403) (lf 114360215797796) (lf 1630403) (lf 1630403)) (lf 62129454243913) (lf 3416479)) (node (node (lf 5435940873) (lf 101164197019656) (lf 5435940873) (lf 5435940873)) (node (lf 1663051) (lf 129756331606096) (lf 1663051) (lf 1663051)) (lf 62129856913489) (lf 1080969474624847936)) (node (node (lf 1368227) (lf 107761535320076) (lf 1368227) (lf 1368227)) (lf 1761367) (lf 9372063017957968363702) (lf 94568469331996)) (node (node (lf 1098979476296204436) (lf 107762072190996) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 15101321431) (lf 3260711) (lf 9372080991117006307372))) (node (node (node (lf 2617319431) (lf 9298113888429124780108) (lf 2617319431) (lf 2617319431)) (node (lf 8412670172895966150788) (lf 936849882931986480) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136905372803273) (lf 954848888547205148)) (node (node (lf 5704687637) (lf 9003074032256896827400) (lf 5704687637) (lf 5704687637)) (lf 130306155323595) (lf 7986913395) (lf 954875276826345539)) (node (node (lf 15637733513) (lf 6051207674188580175886) (lf 15637733513) (lf 15637733513)) (lf 9076798001593970114710) (lf 136905708437688) (lf 109961632350236)) (node (node (lf 66524816023607) (lf 891795194289455126) (lf 66524816023607) (lf 66524816023607)) (lf 1925351) (lf 3195205) (lf 117659421818926))) (node (node (node (lf 13356032135) (lf 139654620758136) (lf 13356032135) (lf 13356032135)) (node (lf 5436416071) (lf 7305793459875714990136) (lf 5436416071) (lf 5436416071)) (lf 68726792429645) (lf 11677319203)) (node (node (lf 117657878806662) (lf 6789068428839538032652) (lf 117657878806662) (lf 117657878806662)) (lf 7583965257) (lf 139104933028053) (lf 16643981347)) (node (node (lf 11068532859376786292748) (lf 7231952417295469838350) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 778315) (lf 17114775790) (lf 7895990184446622285868)) (node (node (lf 1581237) (lf 114359276273686) (lf 1581237) (lf 1581237)) (lf 7852564549) (lf 3359067) (lf 7822338320538517733428)))) (node (node (node (node (lf 1597573) (lf 116561118134336) (lf 1597573) (lf 1597573)) (node (lf 1441187619047669808) (lf 101166076067876) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7449927719) (lf 3408241)) (node (node (lf 1171471) (lf 8707538817509052563464) (lf 1171471) (lf 1171471)) (node (lf 114912455614601) (lf 130855037943876) (lf 114912455614601) (lf 114912455614601)) (lf 132507192058031) (lf 864791194952532022)) (node (node (lf 157234323701774) (lf 8707610877302113878028) (lf 157234323701774) (lf 157234323701774)) (lf 64327135043605) (lf 140204444672215) (lf 1117015865977405536)) (node (node (lf 62126769446957) (lf 7305649324896429572116) (lf 62126769446957) (lf 62126769446957)) (lf 16980386013) (lf 3440927) (lf 9298077842039919706156))) (node (node (node (lf 4630683653) (lf 138551887888456) (lf 4630683653) (lf 4630683653)) (node (lf 97926681079912863791333380) (lf 891803990382477350) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13282160193960349040712) (lf 3359103)) (node (node (lf 5436219405) (lf 8707745983091911983112) (lf 5436219405) (lf 5436219405)) (node (lf 1053954476615417994) (lf 9003074085033454960744) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 62129722499121) (lf 1116998268757762112)) (node (node (lf 88255274414894044026257412) (lf 9002902897670079692812) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 65426780905495) (lf 66528440393833) (lf 95667980976156)) (node (node (lf 93696104730989123407855638) (lf 9002947938064399990804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1585320401457348688) (lf 3457325) (lf 105564793733166))) (node (node (node (lf 2617434119) (lf 131955623329876) (lf 2617434119) (lf 2617434119)) (node (lf 12027736550504384708614) (lf 13153894448) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9150666052579048063176) (lf 1134992876326379548)) (node (node (lf 117110136348821) (lf 5460875833932270125068) (lf 117110136348821) (lf 117110136348821)) (lf 130305886822541) (lf 2007157) (lf 1117004865827602499)) (node (node (lf 101166211170440) (lf 8781325797102559870990) (lf 101166211170440) (lf 101166211170440)) (lf 712777) (lf 1024123) (lf 9150503880653881835548)) (node (node (lf 8120705081) (lf 10066722838) (lf 8120705081) (lf 8120705081)) (lf 1990891) (lf 3162439) (lf 139649654702126))) (node (node (node (lf 13490004101) (lf 9298276022413756923988) (lf 13490004101) (lf 13490004101)) (node (lf 4899528713) (lf 108863999754296) (lf 4899528713) (lf 4899528713)) (lf 132507057873101) (lf 1080971124630487086)) (node (node (lf 1543675913) (lf 9002677717688710758412) (lf 1543675913) (lf 1543675913)) (lf 132505178579145) (lf 139104664461525) (lf 16912769148)) (node (node (lf 1433647) (lf 8560172033800502018062) (lf 1433647) (lf 1433647)) (lf 1810635) (lf 3350935) (lf 7527082324569524437036)) (node (node (lf 1482925) (lf 130851950936086) (lf 1482925) (lf 1482925)) (lf 16443580645) (lf 3318163) (lf 131953475846196)))) (node (node (node (node (lf 1597575) (lf 138551351017536) (lf 1597575) (lf 1597575)) (node (lf 1441187619047669808) (lf 9002893903664964468772) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16577798375) (lf 3252619)) (node (node (lf 9597698182) (lf 8707601867903835865096) (lf 9597698182) (lf 9597698182)) (node (lf 128106595131529) (lf 114362497499206) (lf 128106595131529) (lf 128106595131529)) (lf 1080995317913796782) (lf 900825483422752832)) (node (node (lf 15101075613) (lf 1098955282677366796) (lf 15101075613) (lf 15101075613)) (lf 121510330671253) (lf 136905775308983) (lf 1144046255204073539)) (node (node (lf 1482805) (lf 936830091722620948) (lf 1482805) (lf 1482805)) (lf 14832803997) (lf 3178789) (lf 131952938975276))) (node (node (node (lf 11074084997) (lf 9298239987019668127816) (lf 11074084997) (lf 11074084997)) (node (lf 125907840344261) (lf 107763280150566) (lf 125907840344261) (lf 125907840344261)) (lf 136905372803303) (lf 3506559)) (node (node (lf 1225023082331226124) (lf 8707754990291166740488) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 59928820162573) (lf 135255500439656) (lf 59928820162573) (lf 59928820162573)) (lf 132507192107241) (lf 918844280247222339)) (node (node (lf 1368103) (lf 9002947933666353479692) (lf 1368103) (lf 1368103)) (lf 135804653068487) (lf 8121131065) (lf 7527082315773431414812)) (node (node (lf 101167352037526) (lf 130851816718356) (lf 101167352037526) (lf 101167352037526)) (lf 843877) (lf 3424567) (lf 7527172397661583638574))) (node (node (node (lf 10134560903) (lf 131955757547606) (lf 10134560903) (lf 10134560903)) (node (lf 1035937878814244998) (lf 1107994367903711280) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16040943819) (lf 864785697394393132)) (node (node (lf 954862087049461892) (lf 7231763265011608305676) (lf 954862087049461892) (lf 954862087049461892)) (lf 8707854109071898132620) (lf 68727597867061) (lf 14228676692)) (node (node (lf 127555698213000) (lf 7231862345302922264590) (lf 127555698213000) (lf 127555698213000)) (lf 991317) (lf 1711436586065756252) (lf 131951865233436)) (node (node (lf 16711622839) (lf 8560117995003019984918) (lf 16711622839) (lf 16711622839)) (lf 1990819) (lf 3293515) (lf 9298239972726016966702))) (node (node (node (lf 1155085) (lf 630578717843881992) (lf 1155085) (lf 1155085)) (node (lf 44535120437257) (lf 129754720993336) (lf 44535120437257) (lf 44535120437257)) (lf 132507057627309) (lf 900818886352986164)) (node (node (lf 466967) (lf 7305586270103599759372) (lf 466967) (lf 466967)) (lf 131956429430984) (lf 9150688575524852891828) (lf 17047249022)) (node (node (lf 61026049777679) (lf 8781541969884674048014) (lf 61026049777679) (lf 61026049777679)) (lf 122060556353738) (lf 3375377) (lf 7527091331768779194412)) (node (node (lf 2072749) (lf 7305658340891777351716) (lf 2072749) (lf 2072749)) (lf 15906676933) (lf 3162467) (lf 105565330604086)))) (node (node (node (node (lf 1335443) (lf 9150666030031676768320) (lf 1335443) (lf 1335443)) (node (lf 581699) (lf 8707755005684329529380) (lf 581699) (lf 581699)) (lf 16040911015) (lf 3187075)) (node (node (lf 1006739465) (lf 891787497708060680) (lf 1006739465) (lf 1006739465)) (node (lf 8560226109437932765320) (lf 130855172161606) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1974385) (lf 13087801408)) (node (node (lf 15033958556) (lf 7305793435686459179020) (lf 15033958556) (lf 15033958556)) (lf 1098999269653364884) (lf 140204310323415) (lf 1144052852273938499)) (node (node (lf 11363716797751741530132) (lf 9932505108) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 794719) (lf 3309861) (lf 8855392013067104190508))) (node (node (node (lf 13221601413) (lf 131955086458956) (lf 13221601413) (lf 13221601413)) (node (lf 8412670172896167502018) (lf 8707908129171172032550) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16175145189) (lf 864780749122306076)) (node (node (lf 14161207443) (lf 8707800026287440527368) (lf 14161207443) (lf 14161207443)) (lf 100344827885064449117683724) (lf 132507124990160) (lf 1135017065582231619)) (node (node (lf 11745419399) (lf 130851279847436) (lf 11745419399) (lf 11745419399)) (lf 999917328870719638) (lf 136905775456441) (lf 100066027552796)) (node (node (lf 135252212498582) (lf 7231862349700968775702) (lf 135252212498582) (lf 135252212498582)) (lf 1925349) (lf 3473729) (lf 9298059828740921819182))) (node (node (node (lf 11208351879) (lf 136355548954736) (lf 11208351879) (lf 11208351879)) (node (lf 44535120453701) (lf 15838576688) (lf 44535120453701) (lf 44535120453701)) (lf 68726792478797) (lf 1116987276527599660)) (node (node (lf 712727) (lf 8707502790911056789516) (lf 712727) (lf 712727)) (lf 5436448841) (lf 112434676557187077582389332) (lf 15033172035)) (node (node (lf 26941055082509) (lf 91268994875406) (lf 26941055082509) (lf 26941055082509)) (lf 991305) (lf 14093884496544902398014) (lf 8855392004271011168284)) (node (node (lf 1116998273120780468) (lf 108861718052886) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 7852597349) (lf 3539277) (lf 7822320306140008218676))) (node (node (node (lf 42334217805837) (lf 639585917098639368) (lf 42334217805837) (lf 42334217805837)) (node (lf 7047094345) (lf 8560181070686570725444) (lf 7047094345) (lf 7047094345)) (lf 9298226494919463764140) (lf 12080930868)) (node (node (lf 1261038683465875464) (lf 82472767504396) (lf 1261038683465875464) (lf 1261038683465875464)) (lf 16309199059) (lf 69827109511255) (lf 1080980471888609364)) (node (node (lf 15973343374) (lf 127552879132686) (lf 15973343374) (lf 15973343374)) (lf 6510321693) (lf 3375389) (lf 8855301941074556616748)) (node (node (lf 532543) (lf 828752495148138532) (lf 532543) (lf 532543)) (lf 15369543845) (lf 3342691) (lf 131953610063926))))) (node (node (node (node (node (lf 1138821) (lf 109964048269376) (lf 1138821) (lf 1138821)) (node (lf 8523341871) (lf 1107975676205858852) (lf 8523341871) (lf 8523341871)) (lf 7047274535) (lf 3244399)) (node (node (lf 918820095354028164) (lf 8707529810309797806088) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 128106595147973) (lf 127556503011396) (lf 128106595147973) (lf 128106595147973)) (lf 140203907735787) (lf 1080962874132160564)) (node (node (lf 10537312397) (lf 90169349013516) (lf 10537312397) (lf 10537312397)) (lf 7852433477) (lf 136905775538391) (lf 1080981571400237142)) (node (node (lf 62126769446959) (lf 9002686729286012026900) (lf 62126769446959) (lf 62126769446959)) (lf 8389369885) (lf 3522845) (lf 112161729380396))) (node (node (node (lf 2483134469) (lf 123158724870216) (lf 2483134469) (lf 2483134469)) (node (lf 1663171) (lf 127554355527716) (lf 1663171) (lf 1663171)) (lf 66528037642313) (lf 3473789)) (node (node (lf 5436219407) (lf 7305793433487435923464) (lf 5436219407) (lf 5436219407)) (node (lf 12175328511995280900106) (lf 130855843250256) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 62129856913457) (lf 1080969471201927232)) (node (node (lf 10773348927599370608674) (lf 7674737324360576057356) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 7986667591) (lf 9150697582724241866934) (lf 9150359765465805717532)) (node (node (lf 1499191) (lf 7674737328758622568468) (lf 1499191) (lf 1499191)) (lf 17114603743) (lf 3309863) (lf 7379508373079091216430))) (node (node (node (lf 4764803079) (lf 9150548943038434689100) (lf 4764803079) (lf 4764803079)) (node (lf 1630279) (lf 12348489776) (lf 1630279) (lf 1630279)) (lf 16712081641) (lf 963856087936163868)) (node (node (lf 46732801187861) (lf 129751499767816) (lf 46732801187861) (lf 46732801187861)) (lf 130306155323589) (lf 16577896691) (lf 954875284275494988)) (node (node (lf 12416491657) (lf 675618012652552206) (lf 12416491657) (lf 12416491657)) (lf 8120885333) (lf 1121531563521933496) (lf 7822320292945868685340)) (node (node (lf 4362543157) (lf 936831191234248726) (lf 4362543157) (lf 4362543157)) (lf 1990887) (lf 3260741) (lf 131953073193006))) (node (node (node (lf 1122313) (lf 139654889193596) (lf 1122313) (lf 1122313)) (node (lf 57729796874311) (lf 8707746009480191049784) (lf 57729796874311) (lf 57729796874311)) (lf 68726792233005) (lf 11677491246)) (node (node (lf 117659959222418) (lf 7305577262904345001996) (lf 117659959222418) (lf 117659959222418)) (lf 7584096337) (lf 136905641205973) (lf 16644333688)) (node (node (lf 11068532859376786243596) (lf 8781478919489890746382) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 12765696389844770111562) (lf 17114775774) (lf 8855220876281263800364)) (node (node (lf 1581229) (lf 8707908120375079010326) (lf 1581229) (lf 1581229)) (lf 7852564517) (lf 3391835) (lf 7896125296833490157620)))) (node (node (node (node (lf 1138823) (lf 117660629778496) (lf 1138823) (lf 1138823)) (node (lf 1441187619047669808) (lf 7305793448880598712356) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7986798631) (lf 3457393)) (node (node (lf 122891) (lf 82472499068936) (lf 122891) (lf 122891)) (node (lf 128106595147913) (lf 8560226107782356140102) (lf 128106595147913) (lf 128106595147913)) (lf 140203907735727) (lf 12214362166)) (node (node (lf 157236471185422) (lf 91268860657676) (lf 157236471185422) (lf 157236471185422)) (lf 134704470319301) (lf 140204444672183) (lf 1117024659922944112)) (node (node (lf 7583703085) (lf 90169885884436) (lf 7583703085) (lf 7583703085)) (lf 15101304989) (lf 3473695) (lf 9371864818334892130348))) (node (node (node (lf 4630814725) (lf 139651399532616) (lf 4630814725) (lf 4630814725)) (node (lf 97926681115941660810297348) (lf 11140464678) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 13282196222757368004680) (lf 3383707)) (node (node (lf 5436219401) (lf 107761266884616) (lf 5436219401) (lf 5436219401)) (node (lf 1679437) (lf 129757942218856) (lf 1679437) (lf 1679437)) (lf 62129454063665) (lf 1135012670153392192)) (node (node (lf 12148121765) (lf 9076689873965052117004) (lf 12148121765) (lf 12148121765)) (lf 103367511432038389123694614) (lf 8121147509) (lf 8855220867485170778140)) (node (node (lf 101717107859607) (lf 114359142055956) (lf 101717107859607) (lf 101717107859607)) (lf 15101321425) (lf 3391797) (lf 8855301942174068244526))) (node (node (node (lf 4764917767) (lf 136353669906516) (lf 4764917767) (lf 4764917767)) (node (lf 127008023060679) (lf 936857579513495600) (lf 127008023060679) (lf 127008023060679)) (lf 7449976939) (lf 1144000075715338268)) (node (node (lf 810733704834072708) (lf 5534662810227242549260) (lf 810733704834072708) (lf 810733704834072708)) (lf 8707854109071898132676) (lf 66528306159669) (lf 1135019264605519939)) (node (node (lf 127555698213028) (lf 9076473702282449567758) (lf 127555698213028) (lf 127555698213028)) (lf 991319) (lf 1040507) (lf 9371864809538799108124)) (node (node (lf 12416639157) (lf 7231952421693516349462) (lf 12416639157) (lf 12416639157)) (lf 1925315) (lf 3211591) (lf 9150539919346505515054))) (node (node (node (lf 109960357789828) (lf 9372081028500401651824) (lf 109960357789828) (lf 109960357789828)) (node (lf 57729259986953) (lf 8707800052675719594040) (lf 57729259986953) (lf 57729259986953)) (lf 139104396091621) (lf 819754099167117364)) (node (node (lf 3825393685) (lf 81373255860236) (lf 3825393685) (lf 3825393685)) (lf 132506252353741) (lf 9298276040563618513108) (lf 16912449603)) (node (node (lf 26941189316623) (lf 107761669537806) (lf 26941189316623) (lf 26941189316623)) (lf 1827027) (lf 3482023) (lf 7822230229749414133804)) (node (node (lf 1482909) (lf 134150485868566) (lf 1482909) (lf 1482909)) (lf 15638241477) (lf 3408225) (lf 136351522422836)))) (node (node (node (node (lf 1204363) (lf 139650862661696) (lf 1204363) (lf 1204363)) (node (lf 175926222979120) (lf 9076680879959936892964) (lf 175926222979120) (lf 175926222979120)) (lf 15638257863) (lf 3277175)) (node (node (lf 11678113930) (lf 90169080578056) (lf 11678113930) (lf 11678113930)) (node (lf 128107132035209) (lf 127556637229126) (lf 128107132035209) (lf 128107132035209)) (lf 1144046262788374702) (lf 918839882200670272)) (node (node (lf 1573020) (lf 9395634188) (lf 1573020) (lf 1573020)) (lf 134704470204565) (lf 140204310421719) (lf 1144046259834699888)) (node (node (lf 31339638464533) (lf 1044916484390125588) (lf 31339638464533) (lf 31339638464533)) (lf 1826911) (lf 3195173) (lf 136350985551916))) (node (node (node (lf 13221568645) (lf 9372081006510169096264) (lf 13221568645) (lf 13221568645)) (node (lf 112713432342661) (lf 7674737338654227218470) (lf 112713432342661) (lf 112713432342661)) (lf 132506789404873) (lf 3539327)) (node (node (lf 1225023082331226120) (lf 9002902895471056437256) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 59928551661581) (lf 130857722298476) (lf 59928551661581) (lf 59928551661581)) (lf 132507192107217) (lf 13422362691)) (node (node (lf 10847144907794593103878) (lf 114358605185036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 122609976533143) (lf 8121032761) (lf 98966515908636)) (node (node (lf 135252279746726) (lf 134150351650836) (lf 135252279746726) (lf 135252279746726)) (lf 942183) (lf 3350935) (lf 109962840309806))) (node (node (node (lf 11208302727) (lf 136353804124246) (lf 11208302727) (lf 11208302727)) (node (lf 8486466154191170060422) (lf 13288128560) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 130857723322570) (lf 11544059948)) (node (node (lf 954862087519248516) (lf 7305550241306580729868) (lf 954862087519248516) (lf 954862087519248516)) (lf 8707854107422429315212) (lf 66528306044981) (lf 14362632278)) (node (node (lf 3154485291) (lf 9002749776382260445198) (lf 3154485291) (lf 3154485291)) (lf 8120967241) (lf 1711436586065690716) (lf 136349911810076)) (node (node (lf 136902151184565) (lf 101165136543766) (lf 136902151184565) (lf 136902151184565)) (lf 8929278100447367282850) (lf 3375437) (lf 105565196386356))) (node (node (node (lf 3020136461) (lf 7674476113383164837896) (lf 3020136461) (lf 3020136461)) (node (lf 7047028805) (lf 130854232637496) (lf 7047028805) (lf 7047028805)) (lf 9298240007368016167116) (lf 918833285130903604)) (node (node (lf 172041) (lf 7674521151578461880332) (lf 172041) (lf 172041)) (lf 1728595) (lf 9298262528114529304756) (lf 963886874261880899)) (node (node (lf 131403384938639) (lf 9076689875064563744782) (lf 131403384938639) (lf 131403384938639)) (lf 1810525) (lf 3408145) (lf 7527136367765052981292)) (node (node (lf 2072733) (lf 9002758795676143108132) (lf 2072733) (lf 2072733)) (lf 15906676901) (lf 3195235) (lf 109963377180726)))) (node (node (node (node (lf 1597587) (lf 112163608428616) (lf 1597587) (lf 1597587)) (node (lf 614467) (lf 9002902910864219226148) (lf 614467) (lf 614467)) (lf 16577781959) (lf 3219847)) (node (node (lf 3288457229) (lf 936823494652854280) (lf 3288457229) (lf 3288457229)) (node (lf 1044945627757707400) (lf 135253218738246) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129856946281) (lf 954868679756505152)) (node (node (lf 303139) (lf 7674728317161321299980) (lf 303139) (lf 303139)) (lf 1098995421161226388) (lf 140204310323383) (lf 6420241642551826022428)) (node (node (lf 12416622741) (lf 7231952420594004721684) (lf 12416622741) (lf 12416622741)) (lf 8523604055) (lf 3326245) (lf 9371909854331165917228))) (node (node (node (lf 13221666949) (lf 136353133035596) (lf 13221666949) (lf 13221666949)) (node (lf 7822338331541218279556) (lf 130853024677926) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136904835899593) (lf 918820090991370268)) (node (node (lf 1220629) (lf 114358336749576) (lf 1220629) (lf 1220629)) (lf 100344827939109294114947084) (lf 132507124957392) (lf 1144024264971190339)) (node (node (lf 8486322024707295297670) (lf 134149814779916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1108007568553951382) (lf 136905641238713) (lf 105563585773596)) (node (node (lf 1515577) (lf 7305649325995941199894) (lf 1515577) (lf 1515577)) (lf 1990885) (lf 3522881) (lf 9371846805035894243374))) (node (node (node (lf 13355835527) (lf 138554572243056) (lf 13355835527) (lf 13355835527)) (node (lf 4899528773) (lf 15972810800) (lf 4899528773) (lf 4899528773)) (lf 68727060930637) (lf 1135001675037114412)) (node (node (lf 5838921751) (lf 78074720927756) (lf 5838921751) (lf 5838921751)) (lf 62128917192781) (lf 112434528969722038816768052) (lf 15033983072)) (node (node (lf 59926672416805) (lf 891790796242944014) (lf 59926672416805) (lf 59926672416805)) (lf 12691900407449786155080) (lf 14093884496544365527102) (lf 7084333445201925619756)) (node (node (lf 516139) (lf 8560226081394077073430) (lf 516139) (lf 516139)) (lf 7047258181) (lf 3178833) (lf 8855337974269622157364))) (node (node (node (lf 112710479093899) (lf 7674485120582419595272) (lf 112710479093899) (lf 112710479093899)) (node (lf 5436416009) (lf 8707755023276515573828) (lf 5436416009) (lf 5436416009)) (lf 9298240007367613317292) (lf 12080144436)) (node (node (lf 1286173) (lf 6125057699778824273932) (lf 1286173) (lf 1286173)) (lf 14295916691) (lf 69827109511223) (lf 1117009263874179139)) (node (node (lf 130853629116558) (lf 130851414065166) (lf 130853629116558) (lf 130853629116558)) (lf 8389369941) (lf 3391773) (lf 9298023798844391161900)) (node (node (lf 8523358271) (lf 882795691481890852) (lf 8523358271) (lf 8523358271)) (lf 1892455) (lf 3178857) (lf 136351656640566))))))
set_option maxRecDepth 524288 in
private def p17512 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd8a125c54d0ab1049e08f81268257047c0954231843608c209bc21d0495048609081368ac3153c2b0455d8a9e15722f9c54d15a517c62a68ade8aab15342aa424d843a09322abc54d0aad157e2a7855e8b8309dc5b445938b82164a2c3c5c10b0d179e2f985e68bdb17cc2f842a78bda0a9a2e8c5ed0ba1176e30885da8af318442bc45b18c3616c22eac6250ba9176631285d88bcb18bc2f245b38c5e16ca2fcc6090c2d0ee62fe83b88bd717ec1dc45e98bf20ee21b3c5eb06cd17962f283668bcf17a41b345d58bce0d9a153c5d5054d2ece1e6847896f7106c1284b5f80a22dea5abc22516bd0f8e0918b5682530f8c0944b4580a22d12592c22716492ca61118b288597088c165431384460c4a156c227055904ce0918132847f088c11f42458446091212bc22504ad09061118240847b088c11e4b8d883e2e3257dc06515f52c661118b1897630b241204baf85f60cea5cdc27717352eb626385289733107c0d885268273101c0908b9902712eae02c8b1296d300b45b44ba9820e2e9e067801701092e9602c8ba388362c4a2dbc45308ed16a62db85a8974300cc59b4b9f80a601ba5a0c12102e2129c5a04b9d967e10b2248c223098e2dac2488528973700b40458aed16d12e6659f842e97272dc421644f58a7613d25b4c21b07be2da218ac21d17250c4618a8310972f04840ba8136845f086c1174b95824204e209fc061024a06cc09f4b938652092a5b7c12116dd2e462038b788c3b017c57f45a18c3a16845b044f5898e0fe427a4b8f80ca2bf2198c33506612e3611280630672095a30ac20b022d181e30a86069717096c0374b89806e01ba5bcc12116f12e1e019806e84ab089420b828f04a9186628186190b510c8e28a81ba863f0c7c1b583228487088c1214495877a12525c2c03100dd2e0e0d880e696ef041c08b461f96ee1742198c33106e918662db86188bef187c2fb83b889eb0c5c0d084f49703086c012822e961b12d45864b7f8afe162a5bec121081e06ac09c4b7b8242104409c4b7982de04da04dc16d0135173e2e285ce96ef17b42d34b7586e20b3a5b9c4190a520f3424d4b718b9a17fa5b7c171026d0d0e10d83e5060e08ba1a0c34106de0d0a585c06516152db617d833e96d7131c1fc83d696d30c2411745bf844616fa5b3c039020e2d2a5b0c12116c12d96004800501c52d8e00280e496c3101c02681388a4f131c29d852684a308941284b5f80be095227cc50d0a1e039a075cabf0221039e075801101cd13ce05d80ce88ff13e41df84f288f711fc1de847a96bb0bac1c582d896b715341c1807b06c6119c0b286270b5b18442d64b59880a10ba5abc3fd02652d560d981b1029d0c46188837496a7131c1fc84f096a302ec0724b4f87ea2baa51bc405080e28da094c11f004e058c094442188a611f209fc421027d2d36111838907160912319c1ad0c6616d630d85b4969701c404342fd85fa132a5a4c07101292d1e0b68494968b1044124c21d0491166e2cd86138c12184a5a1c125083a0f5a5a0c42d026e2cfe24b85fe967b17342ef412d823e009c1f0812c9677047c578812c845b086c11645cd8c3a173259cc11f02512cde02a806e8aa715342a94b3588261132599c21b07be09cc11644c989920dd2045c3df04ee10ba044c089000e022a598c39104660b42597c3a90a42159a596c20101b60442595c1fb04250d8e233855685830e9c2b442bd857a0d8c160460d8706117c30640d78616040a069c0d30012035a594c03f047d2c9e00b801101292c9622a82ac84b3018c12c4b238a0a159c1b784ca8af7186c2bd4259844a0ce420f825886270fbc11e430f861e0c4c1ba4b1583d20462001c11b071e045a000c00300022c523c5c39105a91d3601f80d48e4f1e2c3a6807b0e4d2c8605d80e8963f0bec1ba42cb87ea0b2c1224b1d8b2e180258dc28516252c661fe8041048117262f685c88127038c00b80928b2f187c2cb4b178516167e20b8b128adb15b42cf4b1587be10bc576822e8bc718242f14af380e602522c4caf30b11094e11282529627089412a4b0b844a2c2a588c48102f92c3e04a801701c52c3622984929617108c12a4b09824a04fa583c0bb01c5032e06580c900412c161e684f096070e4418d4b01883e2bfe112825895fb0894211825895f70494211813e95f30e2c17582d08c0b18543024af7898e13ba57ac38b05a1171630f85c48b5718942d54af38c5e1882578c5c90bda1672577c1db08961522576c5c50c3e1802575c45308f12ba620a844c8a4b0eec2924ae787760ef4249460f8ae218a22b7c56f0c1d2b9631686208f0b06440c587848beb15342fa4ae380b60252570c54d070e2b7e26a855495bb16ec2bfc6250afd2b6e566820e8b5f06742dd86250b5d2b66113822906e92b5e0c8821295ab02fc266831c95a70e1c230855695a30e1c0814acf8a9a072426a820f0aa62b3631185ba8beb0e1c2aa45bf87f2090a24cc595092f18742d04099892e0f1424c4097812e003c04c45738ae616fa2b5c56b0bea0ee2565c2fb0639183625885570c1a188e31286229593014c04a4ac784262b160898ac38b722b063178588957f18d42c8c5f30b2118b6317862c8b0b18b431785b88ae315c42c240b580ee041405a857f0c4a15da3c5c07700f21e2a55ec37d020508560e181f90429) (ReplayFast.packedGroup 6 0x2c261018b0893ff00bc4ff417780a205da4c6c37f177d0cde20d833680770fdc01d43e387f22632020c04107c5309e1048ac10c5a0e8c612811109f6036419f4471870a11c2612c2090ab9308e06c8b6898430dfc60fc0c30205307609d81b496130e7c5844c138a12144c2364585873e07fc27e85851825306e1c582ef076530661c08bdc82d30e140b44c17819a3056275831c9827073410b4c118226287c05b4c0f8742037408840b5831e02d25fac387020905a603c8104807700ec0b4813296b3101401283df17ea2d641aa834f0c3608ba5fac0250c0217fc2e285cd045e0d245fa498d807e2632312c2950c493036229841b0925302e0028b12973b2e74090460987be09dc3044b478822014424b8b4702412ce601783e916713026062812a980f05b40904781850a1e02602c03301a1300e1d1811298030e1c2ab4bff958608425fec50d06752fee0b68096858f0fd401b8293058d2c16582847897f3126409043cd879a11f25fbc03f09e52fd602381368f030fd4163c2c704811c8e39180790f012fce25c82f297e307f4108410f81ba043a238c07d020911b6236847107ad2fbe1fa83f30631115622a837497db04940bc4beb86fa2d125f4c39b0a9e0df42ea4be785f60c6a5f2c223044e0b3a5f1c46f08d60f5a5f0c2a30536105c57f424f886e093c14c4bdf86e60dc419f4bdd80ee04125edc3cd09ed2f661fd813297af111c2a44bd58a1a0ea42b34bd3827606ea247c48f0ad12f462b98366841f083c2c2c5850ab9136626a84d910612f3e1b5833e979b08241d1855e97970e0c2ab4bc98a1e159a5e3c13b02f50d8e1c18362978b07fc5ccc39f17312f0e0ff855c978318ac5874bbf89b6155256dcadb0aa92ef6566855697770c741b982d4977316d42c64bb787f209025d8c6230aa92e6627e855c972b0bec19e460d85c618325c9c4d309aa1f725c8c1a108fd2dbe0318b0696d710642914b55883e09425a2c0c102052c861bf84d30aa92c3e26985f4961314042ae4afd8576176c2c14af1883e2eaa56fc2ad06e9289e09d81789443018c1294a1f8af2163a0bbc4110241017602e817680b7016c07245fb85c617ea50bc3a70acd285602f8ba28bf708b42e78b4487fb0ff42fd4337866e2bfa013c3e1004d28461fe8041048917ee020824285230fbc14885fa941f00fc5db45fb807a17ea503c40d16dd27e60cc89f89407018c2cf49ff87d208b24fac41713e927e61f3812a93ef096c4a949f585162d5a4f9cb93049126fe1168aed0859009e013815d167126f6017826102562c745ac49bb87762c4a4dccb79167e022a4c5c02f07d2262c0cb85cb0ada04aa4c5c309045d256e02a829500dd060e01783e112b608bc2e185c5092e180409081830859256e13b895292b3014c5c2495387d22ce4578822e84ab016412a462580b2167a20ec59702550c56146806e85b3101c4a942d385a60db416c4257882201440b88624813710440288497013604820bbc177083a2c22027c04f062900064ad8001028a095a4a0c5d50bdd095e4c5804b144a000412b825b014e280c4ac8405049217342ff89410769262e512898b014e2802281c32b0a05263618b82449317000402b8afc92b314dc0a189fc92af13ac18c494587160eca30fc38d0ab516861d5811a8a4f01545a844f588362bfa036c5e50af9000612b825b00020a3c4fd895b141201b451140018002289a09cc389063501b60248a0e8003256c5128257029e000403681391776095c12d85310a660a644a28a09166a169c2e88b45143e13d4078898c8273096c14489fb080e14c4299894102722cd424b85ff15bd04e620389ff140e2814587841f0a4e17fc0d385a080db096c4ad806d13f500064ad8a2504ae053c000813904b626fc5dd825b0a62187c0734945809228845078a068c3f069c5aa861f144104e6035825b0512262c09c89450a6214cc4ac8b9912ad262e4dc85310a6627e45cc89f692a72cd42578b908273101c02485310a6604e41ef8941085a18042ff85c5092e170459a8b9513162dac4dd4941895e282209cc9bd142e2e6450a4001829e096c000895b00da27cc4fa84af00961014508406d97722822000c06b00da096c1448bb1128a254c4aa840707be2e6c4a080bb1642069c0e7813901aa0c140004bb197622eee05389f297632ee45d889fe97732cd4257849708612ec6203804907be022c5cd81390bfe069c24b8b3513762c844c54adf961e2862505c02915bd095e5d489c104ae0374412461787de090212bca2504ae2ed40a5861684af28945d48257176203d4505425784ae2dc601b805900dd28461248b71076926fe4dc8049137e283c4dd461b8b9e04da219c31b06e60b4212bc61b00b2095c50844318bfe0ed621983b508612ede18b85be976b01641294a0b84ca282a5d8c265137d2ea602a8b37001203925c8cb3f161d284613e827114212dae0d38b2096d32b040884b41880a092259ac04917212c3e1ef842c8c3f2d1430f8b5e95bf0acc5994ad38a96131c2a446258c4a2d1250dc4051735283e5a2841102de1892317cae7166918962e985a90241186e1388265141d185e13e82651435095e20b825681af0df406b449188321242306c54d0c19184601c8ba88c13101c5a0409380b6024a2fec05b161d17ee1118bb08ab3088c5b543638a9a)) (q (ReplayFast.packedGroup 6 0x2e341f2441584b618940a4814514da28345238a3304ca104453882c7052229d448d81290b2a125c5bc8b9f12d1048629e8257082a22943128a6d052a00dc0a28a3300a2104429c89d7009e174c2d4806f00a60484523816f12d114e612b853d082a229401b895a89bb1454071441584ae14f452380a912360a440578a7084af14f412b88a5148e02a4051891b12d201c40798ae313ad0f9607989d6876f229407b89a284af14f4523853d1a0a14e453c8a6907ca31d422084150a56341c53a8149141a00bc1a185c30b8e172c24b86130ada112c223814512a628cc0ad83b714ee095c5038a6d009a2e344fc43b7892e114c5758b470aa229b426e8a15076e2de44b44d078a7a341c29c853d18ea29a4682895302be341e0a48a0c9a0b14f4534841504b634124fcc9ef13ae270401789f898a7314c55e4c7598ea29e2682c25f04f222945d58a6c9a070e2418c436d86e60db418c4d01874a2e5267fc36f07652cee59d823099fb2894554819914e1329e0088ca696eb0e2c5ba83b299f70e245654b7f95a22dfc0884cf9968a2dfc6074633832618ca67bc18d042533d60c68461177b2ef41094cf3882e0942678c20917312d660238b58866f018c19b4183880e060a677c51506752b7656e810499db15fc6104ceb87f20912307c60f06c533a60fe8c0e90ef0274051809f014e21da438c0af015a21c2673c00f000a021201ec2cd007933961b9836d0639338e1f78242879b0efc1e64cdf8246337a328c18b030a1942670c1fd0425337e092814c807b0fd401e4ac583fa2b12644cc890aa932ae2708caa99bb314c2384cbb872632ea647c3f317b611da4afc201191d14d64b48535130104ce194895e8083010409983f7059d336e2548a5899b303bc4d74b4b80622d2a66bc007000a0252070c20101c133561f984f6988702446084207840e310a07ec2030746036c07e811098e71184639417582ea28ba669c461159d334628383010675333e58a811a991f16342da8c5e98e713542a94c5f832607046394c1d8412323c5cc419d8382067209dc13b04120e8c60e8c5f036d132626484f697db00640098bec835b07040d64ccd8072033a664c09f180532861048ca0815733244508917015629625d6c549175a152a664ccc9015a02bc43c4ccb92f6296405188be8af715ec0a64cc9926e02a445f4cc7917e26bc07689e4998b005c00480869987005c0434cc1830a319265fc3810c1e263265ec123024a053a658c5150a9118ce06f8632993f072410844d7958218b46018c9f1799133e22484c082ab053c65881548773133c26b83b8997713942ad4cb9827606f20bdc13b1972164431a8bcd090205ea65ccc03144f02345134ba780722e9a658c03517b12c266588cae8c67080c280863316112c161f98b048a8713342a14cb789c20bf265ac3f102d532ce64d8373166132c62c3862b15c132be1c38b4487030e04063810283f307e41084cad8066033a617c1690c1e2f2a5dcc201185d038607083a1035a2ee40884cab89ce0f5a44fc387113e2fd2654c22904460c62653c00501a132961d182090221300e1048c0286430e4416b8373064110c624b825b086127fe12d89fe99472d9459b4ca184222b0c6384c9f890202340bf4c9d85f6326e1198b0299330fcc23c4c9783ca046a5f6c09517d932560298b48963f0bec489c39104660c6243ec3c508f121d61c88b1e813b21d443e809d014a244a649c30306e915ee225806e81fb16342bd80fc992318d42b04c8f8c6a16446074c5598aa0592646c1ff0425322e222854a99132b341094c87959a17d2642c391059d2f060618bc0913f161c44f4c838afa081c5608c4295bb2b741084c1f8702307a640c05300ae05e263fc1f70231317e27d80d918bd138e180850709c6132a075c209074603ac5e64c7985c60afa62ec07518f125861c38c5c91a703c4444489f8c56092a43ec87d11a602ac4b0487590fa21d4050889e97832b442c38bc098fb164431a8bbe98f70e841048b0901c203aa55fc205157d31e62b88bf4885f096c2174c778416046a55fc48318862afc5e645fb87d200bc2fd4c75860e29a2639c0db035931c61d18b2c98df0e0c15a855698db07e40e1821098cf02fc6334bbb87222eea2cdc59b09bd31ae2d6858e98d303640884c6780ea0402097c12f08ea05aa632cc5302d12fe60268bf898c704ec0db4c618896152a62fc0eb177d31762ab8c5b8c1e2fd2621c3a318852b1e1d08ac698b3162c1bf86230aad315e1c381030c1e17d262ac5ad0b052f9e1198be698a72b741094c5183fa07345ff8c0e892b0eec24a4c4f846a30ea626c37f0aad312e1c88233185a0c62624cc3b000a00dc57f82a0988f017c14f4c31831630c2622c445097d310e0488112988325f42998980987f2b0c106403d807a091261ec3f518770a8c14c805915fd30e60508916824f12640934b2b830a2caa612c467184930de2fa80bf099a0c7a61ac57f02d130ce06d810c98630d8c5ad862b03be15cc1094c2f81c20e840884c2d86e60b3a5e5c45f17952f761c38bdc985717cc1c3860f17b930a6284851307ad309603d8164982f122424683d68bf70b942fd49b9880e26e25acc26116b126f61f489bc85b309cc16c4395872a305a087c3a1021d254e017895296f301245bc42a7843e0a9a5dfc3a31849) (ReplayFast.packedGroup 6 0x3460946f5801a305a378c00d18511bae0068be288db003423640cb801a032a371c00d16850f5e00683d68043003401043c596260f141564563875214342b146df806e08fa36dc1c319411b0e1c38adc8d7301645c246a9806e2cda26cc4d917261f821e0c1c707811a7617d83188cdb2cac56182068cd300245b146498316084a259c1910965190e1d3856282eb258c0ba8a5e812b0e6c04a45a18412303a2c2c4450a9113be5728362801b0adc00686de896330fc674449382be241a130c069115e098445c447783fa33da130c26111850f3e0c784b0879307f456b41f9838e07e21e0cce915862fc21d5c1d517a50ade2d083ab1629095e224806e844b08146214223838e08420d2cacd17e1061e22284c0812b0b841d6400d8dfa0adc27781a50d7200341c683b304ae0e941e783c90036124c386822504460a6c04a8115089605140bf83c10dea1a7437586db0cd2061c2c243c18e2e1c1c354866d0e2206142c24095801a007e0f5811680370e3400ac3a70765003600a8095003e13bc1d383b307160f3c1e084770de2003400d80870c861b0c22f807905c624ca00fc015012a0694389801f0c9102561c7890c802b069435c86e30e1a13bc112822305360f3c1e48493028a005400d809502fe1bd455f86688e1b088c11286fd09de0a6237ec1a50d711be61d2833a8dab13dc2a546c7874a0cf2342ca531402058c4884679871a183e1d283b28bdb057c59c441582be011a12bc015003602520d2c1a504ad0f4e136828304f229f21ccc3a906e90c8612f826b11550b7e017841484af088c1128256845309c412f88b0834b096c0d242278c1e11c20d2c015001a01ba00fc22711ba003407f801b0d7206940438229003e1b1c16f807905e224da16fcc2f0df90ade112822305e2112414c42298452254c36f4229803e0e1c11482b70d86089c11185ef0afe188c4b08ad117ea17d460080bf00ea133422c83210da90ade11382df0bde15fc3118bf5056e300216fc01f070e08a61d689b9072e0e62113c2df003e0f4c1c38223044e08a44b485ef0e1a1b7a2b8c07915f908a61148679044e0b7c00f83d3070e1be4363839912160eb2114c679044e0b7c00f83d30d720e1c11486850bea18a42b885ed15a202fc64d86f90e1b0e641d646858cf2133436a8391195119e611382df003e0f4c1c38cbf0d0a0e641d68ced0bdd089e00f838706d20e5c33c83ad0bde15fc610822704460e5c00f838706d219e41d685ef0c46300422c857f17ea01d416b896900f21b1a33cc01f07a6088c1148685197e1be44ad8ca887330894114839907361b6c5fe86f485bf1bac00f83d306b60b7a1e9c3d309df0ec446843d384462a1216fc70d070e15441e083d304461a1464b8cbf0be213c437c8629063e15c405f8ad0834b0bac484401f8d720b6c11182250532112416f82db0446089414c829b01fe15441e0801f001a0f4c4f9814b0292069464b868509e2033c65f831f0df1069616d80ff0aa20f0400f800d07a6254c06884ef034a242444486c7197e19e24f9c2db04460894225829892130e2c4844889985e1b8a342cc970d090b7e16d8223044a0a641a886d511120b7c22289b986b61baa16fc6c305be1b8a4b4c57f0c4630dc56849618afe188c568830d0be9254e11182290712254c4adc31b099a02fc62b4953844608a4681490d874e2b62485cc350bdd2426113822317ca0b4422c88ff80ea258246ec3070612315a468c3af15b12226113822304520e4418c8c8505a2133422c8075113d21e629f84f08c4b0c6c5db831c8b970e9c17a45c7805e08ba24cc28917690d0e1a18aed093112de0258b4088d3113c24f8468893314cc045426f87be09ec5c0405b964e016a04dc0491371013e1fe82eb1421011e2088b7909322ce2022c2ef0972022449c804505de022443c82ef011212dc178849d174a09bc02380531712013c2e3892b121a248c20283df0135171e044804f07b624c44878405013710b42ff80530136001c037404f80a62e242e3404784de0bc45d282ef0112245c25b8047009d171e13582771239011e5d28046809f0bbc04482f1093a013c1f086250b8e172c46e4625921a172e0af8782809f0bbc178849d009e243446e89030b8e2c641ef8922809f12741ed804f1216235c2e3c0490b8d013e1ed82f1093a10142e588d1006a10b42ff85cd166e013c46745cb87b61274025890f0b8f05bc2e3426f85e22e941778089122e12dc0a08047120e02243c1815f1275011e1358930808b0bbc044891704de0bbc25b82f1093a011413685cb0112011c5ac878303021894486890902be2c6447f46258b8e0f6c49d45cb85de12e40448938808b0bbc04484b905e201142e5841b174609440078005074a2c941418279124208fc12083110ba70fe467d45cb850624a2022c26f05de022425c84b705e2127405180451256285446e40458146011450a88de808b028c485892911ae01141ed8bfb0b8d09be177808905e22c2c49882ef096e12e4044849d127224ec1378405008e0f6c4f945c7880e2e7220ac3e91675095e12b8415117115b615782f2866b0cd45aa41a7834e2d7a29cc0fb01f2222220ac27915010f9607a888e84af097c13688ae8243048412d82570a7a0f9401f8037134622941368a6d171a03b44eb43e584b61054452826d14da))) (q (q (ReplayFast.packedGroup 6 0x197a1bbc66f06ee1bbc31d838907660e9c379463b8c8e1b642a68221043e0e8406e83490e0619141c3834f0bca19ac37f857d0402143c31d46478a9a0e3c08a83b3072e0e9c381870b0d660dfc06e81fd0cd50dde337837701ba1b621bbc3a304121bbc2a6866b070e19041d1866f0dde1534104866b070e0e0c1bb83b306de0dc43388647022a039433e86968c8f191c07286c88cfb0f040f786768ce31bbc2a683a3041219ac1bf86d28cdf0e941d9838f06ee0dac280866f0da60d54374466f874a1bbc2a68221043e2f5432d85e506ce15f42c98b2d0c76145419f80d9194a1c0c610864e8c7718ec61086908cd7088410f83670b260442331c0cd19f5171e0c885c68cbf1b64597868e8cbb0e2c45346558a9a086c110821f070617942eb82b908be1a9c08a86548cb70e8c37946558caa195e1c383830c7d19562a68221043e0d9c2c386c102d21902329c4cd163d10ce04887c686f3087c11085d481a30e4462b85f5017e18a462e8432807300e466180d0812b0de404a45c788be171a2cdc59b018203143a3459b8e66030c3ee442b833610aa281c4c50a5e140a215c59b02550bf61f0842a8017002c17e4505801614121e8c00b07a10036005800c8ca3002c37e464b80161bd231ec00b0de111b6005846c8197002c0654491801612422acc00b0ab10f5e00583d68043002c0104639809a2df230dc32714ad183e1d28afe8bf707cc08b4215965a2b0c10a45c787062ef22bdc3a51835159e1c4887e89cb12fc22984c0886b0dc41b78b3118ce326a17ec4e5197611bc2358541086a0bf41eb40e985d63212004c009000a03a22b2c1fd19ee197c67a45058a0a13942b24469851a1ae21edc3db08d1145e1f688788a030e2430744f1872621c226ec3890d3912de13384b689af0a345d2419f833e04240694493831a334a1eac20118bd0f461d485170acd0f2e0fe864887870bfc18d400b8016079c1e1417382e625fc0b78a3e8787002c34c832383e6185210cc0910cb9004e2668012834b2f3c1d94125874e306a091c3a7091d042e0e481a50be103864e681ab14c5033e6438210802702fc67d400b8026086400581d901c2046a042c0770201007617784c080330a6c0a582988017002c10c81ef022d002e005801304320772005c013039e042c00582190caa19c435583c307aa07dc35784f109aa2fb4331818114c1002e10c86710caa002c00e8019010a18f40678077018223ba085c013039e1b9c0858bed0ca1042e32b8219022e07dc1e183d509e2042c33e81fd02461bb426a83d1159d004e10c86990646004c0e686e680270c8c2498cdf197a0864092800b0026048c03784dd08920a5414782970e1e0f2c26b44dd99be32f410c81250016004c091806f08920a5414783cb1482290c4fe8a2b07d210440288355069e186c2e344d79482290c4fe8a2b0bf62912249ccdf0016004c5c543cb87961a940c7865482e712040ba817302e2257210cc1eb0cae07a410c84d702461374249891709bb048c0b1816114110f461e8816302c2281226bc00b003202121e8c90502be245212bc273137d086626b8257043232f212bc14b09ba095c0f481e502460f440568a2502ba0f0c005801d07aa0c8c067863909e2192c32989ac87a3052c0058019010a0f441e18013003a048c03780cf04b6112414a84791246240c48c898b11d513760058013043232f414b806e84af297412b84d78432337a12bc21907a20f0c23c800b0026095c65e43cb8316064432d40e181c2076c191c1250016004c091857b197906fe1788c4481c30c8c07083a5079606fc34043cb8d32071c07083a5064621dc1e18013003a0f5400183cb09ee0ecc26b87010a1e14340718541162e0d0226bc1250cda2fc433584d70b710f2e07083a5037f000c08b83cb07660bec0df810906350f2e1d28013003a2e5426e8706837f0f2c0098b1a81cb326c0838b3081c3007400980e501c219c43418ce9158216442dc8635037e14045df86888a0319c42878c6d0cdd06fe33884fb037e285c34441bf824a14045f8866f037e06d2070c01d0026039409286d70d42037407086b1041232942c685910b6a18d40d6868d177e13ec0ea81ba835b14040d640e18dae1a841d3850f0d1a1bac0c980e109f6159a191c90d0016007418280d507860f5443b84f7002619f44ad86af09b624cc191898701ca14541a9869312c3075422585468647049406c80dd0d42075419149338026007407189330d19256e4a986ec8e5307fc394495383fa1ca6394898c9267036c4c3490d818a19f246cc38907651b5e1e086d6914f0bac1d9487f85e20eca43bc1f7003d21c62728aca8e5318ac2b982228dd707040e186708cbf16e41b08b688ca7194c26a865e8c73194c06086388cbb2b1410b464b8c9601dc32e41ad832606b2282c50b0a0a1bac65d43d3882e187204ec09d10ee21c443f80a911b10c8603d80790e5108a61e982290642229a043c00f000a021a485cbff022124262a6837f0ba9241e4c18329132514760fe86310c6a18dc2bf85910ae60414601809f0425145e28e851707ad23760ff822291a30c745fb83189113062c64647178afe188c5688ad50aa91c4e13382e9167a2d02287c50f142d1c4622285408acb32ec591856509161baa386cb21159a31b2383c3a5175d00360068caa8dfb) (ReplayFast.packedGroup 6 0x1d4c42a8c2b0f25040e42b85f10fd5035e10387c48193142c32140958a86092a040c95f165901fe0e7813a80db032464d400b8422002c2a680d68017002c040821f0442086c1be839d0bce18a40368095099a17d4377406d84360e7403f800b017e01b41a5835b05ce1c6204ac0950102087c110821b06fa0e742f3862908b2300406bc00b0ddd0256040821b06fa0e7410f822106ce161c082807519ca0de42f783ad05b6179c314800b0f16025460086ee812b020410d837d073a087c11083670b0e04141bc85ef075a002c15a86cf012a1a5c0f28beb0ced0256040821f0442086c1be839d06f217bc1b385730b260ae203fc00b04360e7403f808106fa088410f871d0a9a01b41b385e706f202fc2c386290bde04142fa8557075a01d463784cd01ae116416d86d117761c0a005c09504220bec1c9800b03c22fbc1d4810283c30ea417d83930ab613b4081c3d108aa15a2005c21103e20e4c04a821b073a01fc040868b00161c6c1ab86bf020602fc5f386d103d61acc0fa81c909c21982081c08100fe07c4345821b06fa088410f81030afa15fc2f285bb03c2327c0f586b28017020403f8211060a02542a8821b03d613c400586b3017e07d40fe8c53031a198210ec3f90479084603f821b06f60ec204ac21b06961b6203fc21b06b61ba4104821b01020df4110821f0a9e0e6c1ac807f17d217bc1d685e70c5218c42af8211012a1aec0f584a118021af204ac211012a088410f821b01022fa4318839b0abe0df42a7835108d6161c5a285ef069601fc1d685e70c5208742508c0105c207ac38442e18102086c1be846b0b0e2d141a8809506b20cbc36984eb0cfd087638286870d961bec2758b1e8423088410f821b01022fa4318839b0abe12042ae84fb06fa153c1ac807f041617bc1d682db0bce18a410884cd0bea311410e40958442087c10d808117d217bc04a4211843602041be835908d6161c5a2807f0a8a15040eb84450ce901fe10d839b01020df4110821f17d217bc1d6846b0b0e084403f834b06b62d141ac86a30d5a19cc34a84eb163e0b8434b421184360204110821f17d211ac2c385bb03fe084407c8abc88df10ec260446b8102086c1be8221043e153c1cd836680171c0c38e87151976002c237846b0a22141c1eb406d8102088410f806c89c30e1403e81fd15b9093e0fd8cc08103086c127864080ff0d4434f402180fe0204010424f849e07dc377436d86da0b421d8c35106b61bfa1bdc35106961c0c5ea86f6849f093c1ad86f30dd20d2c32c42b9873a0dec0fe83ad0426029c089424f86961b641ac835106b60e6c1bd854d0442087c12789410759093e36982fb05b60ae437486b705c21b04197823301ca1384273824f0ae10cbe36086d3163e1ada173cbd50e110aee245856285730b9c370421b84361b7210ec63f0d29086e15d869b0572045437981eb0dde086c36c8a1709f60e842a68221043a087c06e832f0bc217541c386408573086c15d82b907621a541a686a28763175c1d881eb0bba0e1c37745dd8a9e086c110821f074617542c58209181e1b62097c075025d0ec615d869a84370aec34d81150762177410d86408c7f07ac35e45dd87620ae416e86b68ae30aa41eb43b1874a0ae408a85dd128a0ae42b883b1074a0bec31f80bf1606193616183748c7f197c1ae8115074a1ba417d8221043e2f540f5863f0e3a193c2a6865b00db2b441c3806c8c7f309c377857d15a219022eec6b50c7e0d741a986cd0d8a2f5417d81eb0da21b3c2ee854f07460824613866b0afa03c456845dd8cae19341c286ce8027188c2bf8ad1002617d215dc2b90d6e0d7415d4505874a2db215dc50505721adc15d86c118360e941a686d88a0b1b8437485050d1e0ae435b834d0bba1bcc32ccbd50db117760c883a30429141628786f303fe2afc333850508ee088c32c81ed0cfd14162dc8ac10c5a32945df80d909f60eaa15dc2b9055e0aec28285dd05e60e3c00a465584a2094c1dd80050481141615d8505165e0e9c15782b90bba0e3c32a82fb06ea0b042458b25001e005c0718b13067919c612084dc8bbb0ae42ee466f80c62c4a282c2b90a0a1adc1a9834d0ded177635b86710c81141636c85050dde15341c181fd074203743354505857614142ee42bb8cde0ae435b8671057519be10581170de61bbc0f7854d0cfe0e8c0e3866e8cfb08fc11e8005137519c616e821a8cdf088410f838317a22fc232fc2b90d6d195615c85718d6e0d4c369437783223192068c23301a21334625836d08b223fc59842b985720ddc00d82db05d61b0415d821b8436087c0b483850ae10dde1bb86f28c2303fc08b437786ee184417586c08c23184415c838d07660e941a486d88c230ae41c683b306e20dbc1bb86c10da607d40f88c9b0c222cc2323cbbf0c8b036431dc4fb19710dde15c838d06ee0bc41d983a50db20e8c104854f01ba19ac1c282ba8bbb0d3c37443778dc20ae41bb81eb0d35175e08a864086ef08240c88c65057707dc32042b98436088410f86ef0a9a0ddc16d82eb05e20ae432d86f304121b041c186550bca0d9c2dc85d70b26084c66482ba85730ddc17586c106ee0bc417582db0dde086c10f83830c760e84370865f08be0ae42ee85730b0e05a4320811518da1a6a31dc3830a9a088410f865506ce07f42c98c0f165a)) (q (ReplayFast.packedGroup 6 0xe8c00986310b162efc08884fb08551a660298c468d2f079c08b46958e920b743a245fb83ce17ea349c1ff0d851a462c883a319211a3e07989cc8d1b09445aa84170a910dfe1bf8cf48d1701ec23181668d131454631468795821682305c19103161e72065c05900422cc40658cb289bf25e41938970890b2ee43ff446f88de1212246c239187508160fe820487cf0dfc26f402b80560f9a242c48d0e751146230884a854f114424282a70c15081610482050f651a0e3bb845f0efd187620f861c8cff271c1948a4e8c37278c1948a9288770eec21d46078c0e1e3a275c9e506562aaa237c07909d5008e011812a88db27941948a9486f30bb421b846d08de0de2294c9e519b229c2271c61b14c50efe1df83bb0a5110e633f875485630ac4484433b95f60cea15dc4e30a1a0aec2b1848709d20f5c21c85408d0314545eb453980f201dc3b641758a7205d221dc43b189d11be176846e8cff21744268bc110bd15c612c85488a3f08442a045098a1232da258c1fd0961146628f851908da15c233bc57f195d195e0fe838719e915c6169878b047615c22a7c6770a9e195a33bc27104fa09fc4554675917609ac4584673807e0902335cc4919d5042e1c1810a8ccf0fcc5ed847c883310641eb4009801213ca1accac10c5a0d62331c2fb11a116be0888ac10b7233da106c1c70b5e0832330c45f127513be2778b988cbf0e2418e465b85e2133a32cccd7173d032624580c882af081c63581568caf2a0c13c88ba8ca3106c585817e839329a448d82b314e1033e26a81c9019d193e26686628857036428243e787ce10aa325c6470e6a03143a546478182030c3f244eb80ee1dd2106c1c704190636275854a80fb118c0c68cdd03be01f2246c07b0e4110de24684368c27036c10086128703119c437407d88e201f462a41b98a2a074c0dc433d90620e043f0417582ea229219dc33d067510de21b84be8c8301e403d871e8bef01e403d872482cb063c0b2435187060d422eec5dd0bed03a611980e8835b080c0d6463f85122dc212bc3df04ad18a60fe890a830709dc0c141ad81be06b21a1c2770685184e0608b7e8c231d8c3e582270e59181e3d1845f0f4917de2fb87af031e1d7a2fbc18903021df2274c4e309d20f5a2eec191030a062c3b34245806e091228dc51b036d0f4624383d086f712ac552417586f6275a0b9c17302e905c652c8aa713ca24dc5518a3b144a009c200817117f1119604887c8849b104412643b99996119405780a71109086e1dc85dd0436258a2f8c3eb196914961df85248bc30bec2f785e100dd17be01b80330635178602a805917290cf609f833c810f2d9404385e08bd702443e545e981221f322f3c593067d179666883d68bc3330c07145dd877225ea2ebc2990542175601b8cea8b27280c19d456b85260ede29c83b68ab712fc272849a833b2b4c36a40c78f521f3c06387308327064c060819c8a9f0a0c13b88a88a9b0bec4ab4543853200dc150450b86d630b2278c4e90872152a276c2fb0676018c5b644e7830a1f32270c1850e5d137e2698c88897b02443d6446b89ee1502232ca5912c60294450445d83fa327a22ac0910f85054e0a98a11053d0aae0c881850fa5032e15580ca87730ee4053809f126d0ee661c8a58876322fc07b89ae875b275c07988a4873b0c0419f439b93ca03cc45f4393878a0dd200bc01706062b7a18ac05906290046008800501a90df60f081eb05fd0dee07689a286f3192c25e430d926a247c18688e886b70bac119829a86b3191c65242ff822e07dc0f04219830a0862036c2ff00d9059603d846302c90d5e1df8bb28573320c0b4408581820212086cc3f021907860f0885884270e8c0fe85c707062ef4644821308ca11742dc862d17862f3420484c506ad07861ac81e1012a333c15c81fd0f26062c109835b0b710ae63c9818b19c216ec2bf82b917ba1d4a15cc12310aa1e4c0c58ce10b76188c15c81ef10ae31cc3f542b98316048c287885508c20ae21b3c44f081213142328357890a181c1ab43598646025215ac4df0c260ad215cc1fd177a0d8410a87fa83c3078404a8ccf0f8a0ae4336885a85730ae41ac882506ba215a1accb2b0b722b041ac41e1812a078441d8c310f25002e00583b886af002c2f442e7801617da15ac00b0bd50886005856a83c3082c30881f30ea5040e0e18c3e81af0bc400a4095856a0b9c3a981e7012a0e1c06b85870c56079408140d783ca0d9a04acccf01ae078411082ef03ce048c3a9838703ca0d9c2be8587158218ac1ab81d3088e130422c865101290d9e1c38b4517ba1dc2110c0d7199e07843a9812503ce08821a5cce717090886110834b0b1615fc5ee879283c3079c0f0434b9806216a06bc75301ae0d2c1bd884686970d2c667875306ce0de441d437b961207943f3437982d2160c2d687c502ae079c3c940d790760d2c667875301ae0d9e09181690afa0d6e560835702f6216a1abc85b18e21fea06bc83b02d215f42c18ac10b5a0d640f3835702ae035c3e84359874e2f2411087c50ff6081461943578eca081c3cf435188be31e21a5c753107630bc42a432f85e2061a0abc18102ae3092173c2b5022d0b8610080db01862dfa15cc38b05d6005215acccf022a203a110c0910f89087e6018a1f0165086e05688de84230a6420f8c3a83c3) (ReplayFast.packedGroup 6 0xe9428282fb19f6107c18d8b13000a1562099c133128d09c613880168327064c35842f796da0bec2c942a786a6005a151c50707390a761948327139509864e2832b14a906362708740817702ec2b8829d0a9502ee02a80bb01c62d440ea8cb0801302ec225800903b60454656818d180900260048261053b0a7c0a882eb07c5098605d825900c615240e980e28013152c0e981d7022a034c00483890cc501a60348016845319042fb876080cb108c032860e843311443c741fb8a720e320fcc4830eb507463e4848310c9064e07d8192839729bc07c89aa8387153c1518016832703d44454095963202541fe40c38182030c3b741618d0a0584480815f125505860ae8161143905461508675002d04c634f82428223018c27a410b853a08a400b410384c2005a030c519142d005e00b8060811f11d41778b74802f07ac0f287db002e023c3a28caf105902561618874802f005c0f287da802f15f4560869b002e04c40f581e1177216843fb850f105d005e04787450b0216c400b87f7012a20ac0c984d5022102565ea801702061fda00bc69b074a02540ca81c303a614542a2854907da005c1c5810b06e60bec0f584c8802f074c0ca808f0e8a030400b81d30a2a1524047814503ce086404481cb01a6054447241cb96161c1a00bc5150a9215141f6851b002e0bcc2804017802e143427b41c3832a023c0e180d30d36121c41581cb03a2268a0e1c2fb165e1a6c1d2857d184e20ba085c1d30a2a179c2a440958222005c0e1810b10560d3c04a410b8386042c34d850f105e04442a881e10d0e15f20e1c10b0262074c340415181f621ca098c08f0e8a04442c3862b15c220aa088c1eb1059042e3fb869b0afa16cc0818a1709f60f52081c57d158231c441740cf998a3332047c061022a1a6a030c807002f023c4178615002e127463b8657105607340a880cf0f6d005e0678c7700c207e400b81250f75005e105801703f220ac0e6813080c3005c415820b00c21d140818c5105fd040e0fe882b039a033c047810b02221efc4108185020607dc41b4103905631dc2a883830206193c56d4111839a033c63b81f7165e16643fb87bd01b61c34350864f0f71042e047882f019e07dc2cc87b50f7a042c3d34061819e018440f40178c2a07e40678111002e1eea088c1f90ba631da00bc01718ed040e067808f0f7e20dc41981fb07cd033e63b81f90246033c0ad81110aa2040c3028744820731dc0fc8123019e056c3c281fd0416070c17f82a702061fda153c1f918ee143c628882a838707f4067811103f231dc5ea882b0c9216ec31185510246056c41481ef0d4d04460e18614819f1e0c06781f30e89033e63b81f903ea048c10581fd054e0bfc0f681110b722b045dc87f70a1e20ac1ed8835019e1f7a153c1f503da31dc5ea882b024604442dd857f0c460a9c26c85f506790a9e63b8123054e04461e481110fd90a9e63b85bb002620b20fcc08f105d044663b81f908ba20ac28787f6811f023c2b18bbf0c6e15cc1e58782811f31dc27d8629022207fc1d1866d0c8a30c444485b90b762b0431685e50db6300c652855f074a1fdc04780d9081206f415385051616208c1a282f7121119162b187828c5321dc416456383da18a40ad8562803b11d400e462990ee20b44a98c771046166e0ff82230b7218b40e3820b07460f045df859b0c51044636d87f7032232342dc862d158207fc1d1866d02222efc32287b68a5f14bc5598531157514be299852f156911ae43b846a81c3038451745e58b4220922aec3a304122b043168ca50aba33c42cdc0d909f6141417f43cf88c60b8c1e745638bf61daa286c1eb100d121e08a859a87f70dac67f41a5874a06921c6c5f70e690d062fb874b00ee1e22180c38d18fd0aee46b8329119d093e3358c3a84331ad4391411d83ee07ac30f811c838707dc4164151841604c610c859907420bfa030c24f0f6d005e09280c9074e143c1c780150386123c286856305760c0425c848700c22d942a08017166e038c0a8806317b204c42f243018a1a158c1a0833f0972121c5858bab060215041eb83fb02a1070e1d3848f0a1e1fdc0e1837d096206143db46578a1e1fdc0e18bd506fa07cc3c284b08c0b20b441486570f05166659785988ba7143c2ccc10d0fed0f6e10582ff03fa0ea66748ac10b722b5a185c30b00550cee2578aae817b09042e9823e80c30ea4030833b017a038a0b1c12902c6166430283da8ab316fc1fc8559061e0aa412046bf948e29c42578a7280bf017c27a46bd909e1fbc26d88628ca319445d546bb98fa1682228c15b08a11ad60ad85f700ee1d0a338c6b50ce11ae62068b968d6f238c07888f28d6b137401f8cfa86071fb406083028d672734078899c8d63274c07988a28ceb19d413f827d04ca22ca33ac675050609b454746af8d5e20f225bc5cd096d1abe42184830f810c0e3f680c50eb9035617d830301a91a865f886290d4216ea356ca5d19b6296a355c1d90a911a9e3c1882d18e61f6a352c1fd158d040e0818bb88c83190403b872a8d470eec43e460783e21fb2228c32100ee1d3a1c0c6070702118c228438187022122350c36117611a7e1f783f509811a7614a803704850ade15b871286bf0adc1af42e9856e0ba234dc2b7104d18c60ea8548821b070c06d81fd030a0244086442b8412)))) (q (q (q (ReplayFast.packedGroup 6 0xd341be416d822e333c0b08bd505de0b0408c81e7008a0d74393416186fa04641a64135853a0982095c1610f39020e161803f0622338a016c02d0c0217142cb8c09045d00c60348224801700c400583ef0886333c04181451616098a041c00b046200c421e844308820fc451283ef07da0eec1ec8a85147633f4017812b0b2a125c04182c1092a05b40bb8a951756153a041c49707da2aa41f58aa507e2289408f83bb07b218bc553840d089e0124110897b098a2d5c5558a95034e1492005c3ef0886002c0418135161605ba09ac89b002e28d2041c44300160fbc1dd8145175628d412f8a3880170eec221800b16ae020c1f7812794ae097c526400b8882110c21e8127010618bc1f583ed07e20fbc1ec8a09026a05fc4b18a5d149a29840b98a5f005e002c3e4416f8a3609b400b8a80824f049c21e84430b9605bc24a856882df04d40bc414d9482097c5214127887a110c17a81350b960fac179838b04620fc41f78569092a0534640816e810704d421e844305ea08c41f883ef07d60fb4220814d0106049c16084950cb205e2093c135029a18bc09382f505e60e2c0c4805302dd062629a817f0555049e0f386590a6a05fc093416f96922bcc16b412783121f4c0c087a0810704d4220808d010605e42324083826a049c0cc808d0776110c11883f1029a2eac21e82f305ea0fac1f6861f010605e424a408382de023409a83f107de05fc16987670faa17c40f681e701061fb4584818c85a7128c54e8a8d082a28a20ccc08d087a0662093c08d0776110c09a823107e205345d5843d05e60abc1f783eb07da0f64093819982f2063c219412782de049c544825f1531049e1698a7f14ce284c0bb8199024d0b4e12f8307143a29ac0cc82de84630fac0a582d30ac608c405188c6883b103c24142318ae6160420e82d302960fc41f683d9112e232401785ed060e16742e4856d046115ce2c08443002d158e2c08443002e160420e857313ea0b4c0a583f107d60fb41ec887b1102158c4414581883a0b4c2b989f507de052c45780a312dd15ce2b9814b07de22bc540844304d915ce221801705a6052c1f883eb07da0f642b98893116e22d42b1c02f0bda16742e483070ac608c22b9c44304bd15b621e84430ad9158e157843d083a110c179424d80a2093220ec14b07de110c2a7426384c622a41368a7a85a7052c221841c82bf0cc45aa40318ac610f4221803105ba20f2018c03107de293401884430ac610f41f583ef05b60b4c1f880a7015e2a2c2b9879502be22444ac89548ae7158c21e844107d60fbc16d8ccf08862174169807507da020c0fa875510be2fd42c3862b1642213426e81b5869a0782018c44107d60fbc16d843d0ac6110c42e82d307e20eec1ec827504ba00c40538581036a15cc5d58a9a8b03288c5d58b5710f506d603a82af005e057c2f687950b3a020c0fa85c90eaa217c1188c5b161d00c6221825d04ea0fac1f782db087a158c16983bb006209d45d588a0806322740a5814500622cdc5218a2d138a06a40da87fc8ae709d4463456388860b922acc45f1082118c3cc42ad8ce60c44007c3bb055a003c58944ff984e210a246c81306aa20320cdc9a703362a42242c4a101d510fe1dd843f0919119e242885684d3119c12e8269115d119e45c82751501117e230845f0f0d083e41e885f08ce1e520e2c1c509fe083a156c3bd04760ab2061c0c30e49153e2a78a8504fe22ba2a7c271002e22fa256c11918890f6e283826d07b5098e45f82631529032e175823300da0a6406581c2867712b419d43e385860c421edc8b905062a5a190c32115450e461f1827707b50db64e6832914ad0bc61c8836c82370f7c014822e823304640f4811a82330bc408c411b85e2046a274c3a519dd122624480a70973186c195832713b51226244832b064e2522244c9770652253a197c9f5097205fa0dfc877024606fc2228c8b086e0cbc2448bad15a613a40068cd48a7325c4194894a8a3722bc12f88b88a33230c13b88ae8a1b14344b5827712e5143612f826b12d9141e461826b11711386270892904be2482270c26b04ee24720c4c18f03121da2155c2ab0f62062440e441d883a280c34788a0883b295c13688a08017047c2068049089e168c2d4800b083913661d2887489ab00dc12083bb1755131e1fd86c6819f041c06744878802095a241c6390356186223ac005048511763f680bf182911462a58549083212fa21dc1bf19160cbc22984190b0910b61758b308833131c20c4429930a0ca44d34427924e0ca447b4425865623d2211c3890c491026479832912210cf61d2833d17290f8e525825f14a10f6e1358a4884b7096c21443b584b610b2117c25b045d08b612d822c86bf096c1af413784b604da124c25b04910ba612d83b484f3096c174401784f2005a13dc27b002d09de13b801685bb0b7400b435d86ba005a172c2e5002d09d613a801684e709cc00b427f84fe005a1a6c34d002d09b6136801684d709ac00b426984d2005a133c267002d0996132801684c7098c00b425f84be005a12ec25d002d0a0e141801685030a0400b427d84fa005a1eac425002d0c86213801684330c8410c42ed85da10ea1e4c18f0d15012602486b8873b0fbc34e438d870e1c5a109c66d04250dce5da8cf303850d4e1f78672868b19a4279433d8712) (ReplayFast.packedGroup 6 0x15f4560818703c20d242d0884d10c20e2400a41878026217c20e875502d215f456082db083e21842158c71194a061c3fe80d90a2a069220fcbd510ba0bd41aa884c883b0b6c1bd8387083a0b6c08a854703fa0dec6748ac1002a16e443082230cda1b6c3f687c700fe1ff220ec2e30025061e00982e30871004e0098547030e20fc16d841d05ea0d5441c441d830e20fc209c34f03c1061e42082db022a0fec3a4841310720e2417a801503c2210c0c385a08827307c2be841306920782209c3a517aa13fa009c83d05b60644009837b03fa33842dc8ac1181e0e1e0d581e0802720f442081910e920e1c0fe8ce10b7615fc5fa80a10d4a07845ea80130aba0f9c41c438785c606440fe87491082210c1c383a3177a1474250855e881f2a3c19489de87df051432c817e87af037406d8804878b279413989e886a70b744214335902220542308778861f104c586423d8ada277210ec46503a225fa0d5c3a5071900ae01588c704da2a6a0afc38b0107020c1a9402b8056005c463402b847a00ac19a8a8b043a2c2c51e835b04fe2a84161815f157206ac510837d0656279a0d5c40f074a0dd419989e7035618e42d285f901da140c4d88a0f15590876545821d0479094e1d282a3055211041eb423d9516001e32a83a504a602f4003800516260f141dd823d061e11ba19ac02b115a23041f78417043a302c120421d86b60fbc679859f074a001412184d905860e32015c069115a09f445e802b118a283c443821d06b60b0c0af8ab9083a0e941ba833301e2223210ec3f9043a090400380050caa0f1428d402b84fa22f40158ab9055b0cd40af841f16aa094c58980050179057e1ad82c302bd00ae13e88bd098a00ac1ad82c31616226420e8325074a0dd419982ad111910761be8a2106562232015c5331632225433e83050056221c32a83a504a50ab6296841c84a70ab4594425184a609441dd84748aef076c2a445758aea09fc1368a948aeb22e413288be883b131420e44ab994e331a251c66901ed127e255849f094512ae24f8aae89472adc2538a5c893f128c24f84ab14bd128e55884a314b50c4e18983da8ae7104c005456d93b209744f245638d3e09021c9c0030719003e11f865505f60e941c48375001e09043398005072508fe189823d0dbe08fc1dd8c0b02a109a61d283890bc1098e13482628847268c07889d684e309c413e842284e3158c132827114f9158e2b18a828ad309dc54b456784d62a1a048c0910f81158e12f8a8e884709ac13b8a7a87270e2421180070725157641f886310ba30bc3ab454790120b8c408453587e62bda292c2fb02710ace52682b3122d146e1d2830e8677099419d407180e2333a0d3c1a7199d01860308cce8a33340466744c7898e333a065c0cb199d023e0478cce887710ec667450f8d8e333a216c42d199d108e2118cce827304e466744d989b2333a274c4e9199d06fe0df8cce80cb019466740098012333a19ec33d199d14162ae8cce8a03166c66744f18af6333a05dc0bb199d137657a8cce8907197c66744798cba333a00ec01d199d0fee1fd8cce817b02f4667446f8ce2333a0d2c1a5199d114646c8cce889f19e4667442b8856333a226c65b199d03260648cce81af035c66744438c86333a009c013199d005600a8cce887b141466740e981d2333a20ac567199d04960928cce881b143c66743f1942e333a1f6c707199d0fae26e8cce8037006c66743e599f6333a1eccb75199d013e0278cce8767306c66743af969a333a1d6cb5d199d0b061608cce874f2be466743a5874a333a1c4c389199d0e3e1d38cce85df0bbc66742eb85d6333a1c6c3b3199d0e2e1d78cce86f70e3c667435b8716333a19dc27114c90c46356833b06f62a8a17ac501199d0b7e37c8cce82fb05e40be8ae70dc50b5e23c83eb07e6151a169cb7702e90a7e1d680fb07c903de07b88d3111d03de07b80f313110a7634c8b4884c3016427a4245869a0bfa081c29f020508c601789f684530d6c667422193ae0ca4536421f894a297a005c00b0899061e1c6858a80e704640c3407180e601c457c421987ea0912100c069182107460e8885c83f711944c041d78a320a0c00b8a868383002c57441a783ae13c421d419983fa16ba0b6c9dd06562a7a07ec0fd00d222e207eca6d01f203d44d48ba113b902ce2728450810317dc3c380770e9101160b08ccf05de0454040808d016603f40f381e502fa01140f582190bee11bc0fd83a31082184c3a440fd812217a439687c10f5631c403c858b0afe11c45fa876303ea17aa059c0810122045466782ef01661f040f381eb0c2102ce0bd8ccf010204541778161108617a43ad81e700f203f2040c1e7199e058408c8069022a0b6c040821f016615d456080bf1006066407ec045178d02fe1008c328103066408a8119199e0bbc034816103ce08642fb83a310ee05ec23781e503f60704040863301fa13ec0f080bf0c960bec0b68504833307ac08a811900d2058416d8199043e02cc2bb857f0eb62fd44334199999e079408a811905de058416d81e7043217dc11481fb0746300c01881810b161c9433b878c831b079c2fb418980ee01e40f38786822b0454667416d96ca108a0b0c1610247048c6674161999e05b408a811902c22f54597818906ba204a0c4c35d0f9205de08687fe82e7)) (q (ReplayFast.packedGroup 6 0x1d5a030c06100fe162c060857f0fde05a40f8883f10c62f745fa812f0f2d01fe018881300c2162c2bf8ad103d6218a030c00700c20bd442b85a1021e2194091846480c3213c60f857d158201fc058806110c902c64278c1f0afa2b0403f8c0302f6119203fc7ff08ce31c405f83a510ca123c232403180fe219409187c90062213c0bb8061965e0d2442b403180fe219409187c90006001c17a885719d20e842c7857908ca01a40c28031021a02c416e87ff00ea018441f407f8416045c0ff807f0fde1ca4280884e80ff1b6c3ff866d00fe1f2205bc29f016e0d3406b803700de015c0a780c907f9035e1ce80c984d20df205bc0b704ee097c06480f101d609544e840c9816e097c13b8a6d00b22e1c12a89a0816f0d344e780f1133e00cc5c38b9f00b2015c4b28a65146210440a68b79008b169c2e8824c800f011400380c9016e046406b81d702322c2c19740d7823205ba05ec37b06e9001e003803f0179001e1778119000e1954064861707b502f600380c90945001e177811901ae02f408b80c903de07dc003831305f60f9419e83ed16ca13a45a940d78212045a064c0c9023202dc1778bf307dd032608c82ef01ae032412240d7816e046432c8651072214340928b8501ad049609e817881af027c27040c7819205ca05bc161018e17a4022811900d20b6c06b80b7102e1f342bc85bd1655035e0b080c7008a139c40b40c7818e07cc1d18161008a0814177811900d20b6c06b82250402199425e87c1042621dc2f540d781ae1de40c2876281af062c0c087ac819309a436f40c7808a045a007c1c3001e0542061c3a503c1025e1e3866f05450106679816e800704641c7838d0082000a039c533136d01060f2838f082a045406480d30246025c226800d07e207ac29a82c1096a122c08c8125071a192c02080730d3e11cc14c8089018617dc12c86b70302031c6208455014e0c32064c38f082a04540698123012e113400683f103d614d416084b5136e1af462085eb09a61152039c3d10581003608c8445001a0e3c5ea80c901ae1144039804198920b2c61d400d801a01040e9807319160fcc21d40418082046417a843f001a111408c81d5016502764a180f912cd017610486910b410106006844503aa32c42a485131916046402082ed016501062228119000606ac127401d80ca2bfc03181bc801b04640ab800d037e076c08c8188801b06e40ab800d077e04d41d98371088a04640068211046e08cc1ad887703c201cc25680b306f20074166849109860764020805d013a04cc144812d084e029c15d412d813e02b429c405d895a111408c821110ee0784295849d164e187402e874d0446092c19482b1015a103c512819b146e057409642b1925a240418588e6849714ac12580ad11f223c418588e0849714ac2148a2506162782111c52b1412241c078830b139104ce04e82890cfe10240508132826b055c0dc800d077e111408c887700e613942fd847c801b111408c871104460ac4624813519d61394006413590ee078408c8073059a12b4125805f097204d405682b9064e109215cc8fb065224ba125c09d0512092a158c119086d088e2228119086e30ea0dcc0e7088a04640d581b904b2150c14c869f075d06e608c81ab088a15dc0014157888a04640ab8223056206e40a842b182320fec43b828905be078407380970497122409a4223888a046414c81b98372106c256412d87c204b458e825a8373111408c855a8313000c0d54157888a04640ab85110ab5055e5b984ac81d703c44ea40c5818a15a454040c584be159a00fc353003e045c0f580c501d60b744208157107e2c240f287e282af21040ab858b0afe06245fa4157994a168463880d903c206e43fc40eb818a07ac00d820907460b6c0ab81e103560dac11184ad01d612042be8ac10c5a32942b080d909f60692111c2db05ea069c43181ad86aa21420d3c3a5034e2f0461388390afa05a20d3c3a3107e213c0b482b905c215f43e483590ffd055e1048c0f0b1616442bf863501d605a45cc883e81d7069c0c480ea818b07ac00f801b05b61a540f387490eb2082404480810e4a055c3968437035a0bd43a880c506aa1d5a062c7510eb2069c03987370cce034c26d80c511d906b639287490eb21d4c2778757095a01cc2228c3d084103ae0b4810101821f8a00fc01f06f60e9416d838c803f04541be839f05b60dec00d801f10120b740758877088a0fec40a83830b4208242c5858d0b22188c2da863504460e543eb81ad0fea0ac42b084810976116412584cd02120c72158c2dd088a13ec318422386922032075cc1d1025007e1be839f0036127400f80dd19d2162c2c886230c6a2f1441f86e501d607fe0fb8862803f006c1be82db0b422b042dc83fb03fe007c1ca82b104461f8a158c5a10b2218d456085b90b16188c06e887703fe0e7c24e82230cf61fc4075c3830cda155c2aa80eb06ce2f0a00fc5a10b1621dc00f82b10692214441c8c3103da1e42158c623073e1f8c3f887e90706155c17c82b0803f168456085b911b9006e009801f003607dc3aa41878692213200dc01f05b6004c180801b0356215200dc01f107a0e1416d8013003621841048cf90c0d007e171801305b600543a481e90a8e07c422787e3078220ea00ac0ff003d004e00982e3083a004c16d875502d2) (ReplayFast.packedGroup 6 0x9fc4614025850609f445f4005800a075c003801701ee283c01f834d054e0d74079837d1186141c46483a5012a0ab43c083dd112e232c2a0833f16da00ac08e811f08061314434886d01aa116c0ca82b4800b0014123816f01ee00fc671800b8a3205ca002c017007a002c0028b168017001c012816f001601041d280f7053e14f419f81d901a9009600b8025007b03cc45c40258c2e338c16184d919e5005e01289e5000e00f4175804913d201444ee8417162e002c12a8cf3000a223c1d2825310ea005c67189d880a300944f2803d05d60144136888e80a301244f4802513ca00f417589cd04be2764148803711fa2e7c04f8950809300944f2803d05d609dc135828313b2277431f888e807b00944f28071007a223c14989d9009227a414689dd080a026c4c485c10b8a1804045803d111e01244f4802513ca01c414989d901f2275c2e085c30b9a0a344ee8405069e04dc02881431385026e01e888f0066026c4e08071004a279414689dd0526276402489e9014614dc1aa89d70286270c4e680510305028e017840507be022c4de8601032a171406b822f01430d241be409b809227a4038802513ca00f4447828d13ba101414989d9013627bc0a389d70a6e03e44c481a30282022c4e180cf0c0217fc02888fd0b8a173408d8349026d026e01e888f009227a4038802513ca0a344ee840505262764299809b1736262204dc04913d214cc038802513ca00f4447828d13ba101414989d902820d0c4e189cd0052026c082403d80ce03dc01e89cc80e301244f4827704d60a0c4ec89dd09aa223a024c02513ca001c024829705e501264e6888f01ee00f605180a902090096001801b007a009413289dc804b012401e802513b20b6c025c59f19e6001417a8ce2809300f401289d913d20a04133888f16e2277201ec2af004a27640558233009227a416d807113da00f4447810902a100f601289d90932277405289510142012c47e82b7007a0402052cc95021a2732038c9e900e225444e680af015a223c64a88fc80e3129401289d9014a223c13c84990bbe12dc4ee4049804a2764119839d111e02bc4e640258092009411582db04ea08f412a888e80930124447810f0156009411582db00fe0f4c07d4049821e0abc012822b05b60a3c23c83d913ba0e3c1878071029227b44a889c10816012c4ff85cf0491009608782db078a08ac01284dd06e211e2012c9e9004a12bc4e6402585b60f144f4822b021e0abc0558049111e042c01280a512a2017c24389ec80930b6c1e2810f015627a41ef822b08f20a641088c3b00ca09844f883ff053a270c4f6853112a2012459f825a821f000c00d410d815a23f2084c0a500be2542082c8fd16ce2542080c4a913d503ee052895081db0cc458040eb80c62d42059c453016502fe083834a808b01145af40ab85d602aa05ac46509fa17a2055c35b035501c60388ac880ff0a6c131403b807602ac1dc81151692079c673403b8076086c029807f15e602fa03fca59007624dc0c78311052a052405a8a8480770454075803b07b201fa01dc0eb150a29640c781e500762894118830501a60c244d740eb94b2127414a8aa30622129c16683f501d502fe08a821b01da0a5401b80bf03562c9c02d81e513ca32b407889ae81db296449b818f150a137405a83f714b212740a48aa3094e03ae55381eb0b6d02d60148115144a2ce41f4859d0b920634116408d822a0794069407d80fa02240038341011a20f43c4818f122d0236003808d0f3a089c0f5886a811b1e441c282db08e202d42c1808d0ade0f3c588845480fb20341a0800705b6182c03e82170b7616f42bf857902d2041408080b9107a1e241b080ed033101f6003860b068203ec0b4810101d61f940cb807c81f70b6c2c1857901f602e2075c16917ea07c4422407d8682001c03e80eb02d2191c08040eb800e160c2d681c71032202c1e4877a80fb1fb43ec87e50e7201f43b7402387c2008a06bc0d50a1d030e0e384b0817f0e24165831081670fcc20c40b194b2087c52d408f838215cc221400b882e002a03fc1e7011101862ac820e80631d540fc872c801f307417f4003800e023c003800f00fe0bd4001801f86aa1d42001c00f000e01fc17a844f0a5602c44288b090fd2000c0f2848c8007003c003801f0006018403f82f5089e00c2058c355001d01fe0588301001e0d3c03f40b18826003a030c061003e000c003800f06b608cc0d5811703d6078460e834710a501860038061011f0dec08a81ab05fe0d3c0074061803e000c00383fb001e14ac0308355069e01fc180838903c221443a881a710a501fe00381ab06f90186003835b0766023c0d58371074e339c5f084490532098425f4031839a0d543a888531072214403c8692803f0d74007c0070062003403080ff001e007c6798b7b097d007e018806101fe003c0588447000e054405f838901ae08ec08b81db0165003e0068007074a0bd45ea84f1047e007c03f80970186003c5d58af107761aac23540c3800e167c12a8a03095501fe006800700fd01860188877000e01841bd838d018600c4006834c81af001c1fd800d0bde158a064c325001a02c41288447017f001c0068151006e04c2058c00d000e0dcc03fc44704e1018608b800d10ee04540da800d000e0bd41538750806300c44098061022a))) (q (q (ReplayFast.packedGroup 6 0x13a012c025008d009e1c783a5007e1302012c38b074a19a402d802701ce06c40268025035e004c03f8617074a0bfc1c78449003600cc26f817f016a2aaa012c3a501ce06c40138025009b0e9420b801c804b08a41c58024804f0e94013805104662884026402780a20e941b7802709062d44031804c80a30e941b4836f063603ac0814027862e009c026c38b02a1009e1d2866907f209040888285076212fc00d4013874a0144013804d074a004c5da8499051a08442a44013804e004c02685710a9605d418b838b0385009e009804d074a0dc41b4836f082e0954679828715fe0034145831900c614fc16981931662006a009c04d074a004c0138053082e095429f828715fe018c02b4053809a004c1b8836900a603b412c853b00b20a7a029c549074a01460288047874a00f601b82fe804f0e94017868c802701341d2801319e6011a009c04d00a60e9417f80c90716004c20b828715fe018c02b853d007a0e9417f837106d20b440134057874a0bfc064838b06e20da4169819305a2006a009c04d074a0bfc2a58541002600da029c38b074a2ed412a84990a3d01361c5804d074a0bfc027804d074a0bfc0298017065205b2029c04d002e03d4090404d822e0e2c0268053074a112c334829900ba015c675405d809a014c1d2844b01ce07542a54057874a0134029844b053208d407381d515a607bc0fb84f680a70e943348ba900a60e2c03f405399c616fc023404d871601340fb83a501ce0bfc1b7800d00a6149c22581d5193604e414982390a9213ec31e801b071e0dc40f9847b08ae120402e83810395014e1d280e70a1207dc1b7839506d2014c18e838b0542145c1db4053874a039c0ea844b017501460ea80e6809f0544005846c809b0e94025cba90049012622580ca808f00bc2a5404581ba039c00b403f96d607dc0f983cc807b2ddc07b402f805e00f401f8041818a1aa4002403f807a00bc1ed403d807a2884002403d874a076c1c9800705e60d6c0ea83a5007e00f417d8041087a13b40718b6f07860b0c05e4041807a14ec15683ea807b00fc1d2800705e60d6c0ea81d9005e07dc01e8af11756328c2a08bdf0776132201fc3a5012e07540ec81db005e00f4134814715e22eac2348541077613dc0fa800500b22e1c26b8269000e0bcc1ad82af074a0ccc2fe83750ca20b142ee849f14120c0c4cd899711c6058c4cc403d805e001c17983a506b60e3400281d706661932017c02f074a076c0ea853f072600f404183e519c62d94002403d829600e2017c1d5005d00e60028a0302dd00ce0bc8098805f039c002402980062042009c3391705002e00b80f5002e0004263800b0002004c110837c80270004002801702860df41b6832901be0d3c2578a3908622d82005ca9706520df2000c00100260014146805905120a3c00b80f50d7e084427a8b8f037612fc1eb4001802600141468289051e0004002801706fa08440054001828e050c0028289051a005c0098001150a28ec52c8a25009a00ca000c14702860014144828d00260a3c0178001005228bc056890e8053005c02680390566245c0148407002e0d0c5308b3304ae170c18880b1092e02cc0708b60807302b416c860911be017c49e402f800a005c5268a35143212bc026840707c20ed42ff8497140e2cd4546805f12dd00060a38143002e03c40098001132228bc4fd8107095e00bc01c80a712b900e602f8b4b147e0abc2434001828e00141468013002e013401c8a090002182402f8a288073101c00b804d000a00bc1a180330d66298408381a101a62e9c182815b046100ce05081828027005c002828d051e0a2417a80ab03560dec01980130a560c040d280f501e20d54299803d007226bc039801b0a6a113201cc039033e072201ec74b18ae2112019caa3008a00e401e4013800a0a3417a828f002e004c02280f5033e29ca009c005051a06ac1bd8301034a02ac17a83250512001400b80f501e2004c21189af134a050c0a3801b089a26444c7800d0a6a101c0178343136d004e01c8013033e29a2009c3df006610bc1748407093a004c5388143147500ce30086030b8a178c1af830700662aa4538853b172100ce00d8a0b001a246c5c8893e804f006c275400b86562ad2002c041006a002c0028017007e051c01986b3018a135c02c8b85008a009c07888ee808b03c44d94027808a009c2cb8601008e09dc54640478802129c1ae82fc808b09dc50c403380660c540624043802e03d42114041800a052c01fc01701ea02da01ac00b000a005c01a8149028a052c01f8b8700b2010c020833a80872e1c0298059152a2a145128a59147625ec023815b02ba02fc49b404180822a0451a81a901ba0112020c25d01f900fe00280350296002c00b852904aa0cec07789a904ba269201ac005001609c402c806f170e2e1401a803f0a522e940a18170807f002c002827100b22e1401f8273124a02b4526403f801600141388059170a00f649c80ad14b5002e002863f0016005c26380dd06f900de06e8016801700140638005006e01bc02b8043173e18fc16382af0592002c0b98519009e090c00382a702d600fc135803d025500fe49c897d013e296a01ec26b07aa24c451c8a23153604a40b18595153a125c60384948017001431f800b0739001600280258aea153c02580251546) (ReplayFast.packedGroup 6 0xdc021803902be0eda021cba904d20e74093403f940600da00bc37b0552005a01ec615000d00de0178037171a1522000c0010725000e001808e8067000423c402b80062c12013c00319310076001847a802f00041ba4013800620f2008c0010719002600380090646000c0fe80170032004c1e583a30cda1b6c2dc80110ffa2b045138112802f000c5ea840d01ce0f5c00b4007803a009c0038008804f045c00e81150051007601e8115007e00740238115157e1eb200ec03f007a0454019801d05fe31ec3fa803d007e00cc00e81f3007a045417f803f03ee205401385a1069a162c2c886230c6a154c5df84cd09f6258200ec1f3008a07dc08a801d00860bec01583ab0fea2054013880d18b231c2021c001067e00ae27d8515177e18d42c88042803b07dc08a80d9194a162c2c886230c6a2efc27d801d16ca012c015806d009100ae000800303ee04541bd802f166e324c154802705ae00aa025c00101c613b4024c815004e31344064033807a00fc022811500660074206811505fe0d341a480491035011608a8045008f011c019c033102d011e2068816808b07cc02281d50275011608a81f710122054022877318e216245e5404586c61884560804398e21fd2020c4630d0500ce5ea8032807f00f408a8812807b00f408b4005802e001406e8856807b001c0f581e710c61d5c6158796807700dc005825900c62e8c221403780820f6a005c001001500160558004805b0fa4016403584060712018c2eb01a1009e0018334804b000c030401d83aa1a2200dc0031099006600187948023000c3e3400f80061d52006c00310bd0026001885c800f076c00081150022003400780e716ca001c23c8ca3000211441c483b707c6153427940078002003422880070022003c073800905e5003e000800d08a2001400c8519051a0a7a004c0090ad61492006c0110036003400e854915a6009400781e503d6067427c85fd077a05f2007c001004a004400d8479001a045401380870122003c01881eb086617ac23d86608063000400e8549004a006c013800d09f2026421984790a9607d40f68c8f093d003e000801b004a009c23c8115012200742a4800d09f2026404680790062003a013c001003a1524012813f011a152c00d8479001a004408a825902a6175412c852b09f2021c0498099013a00c4357807911ae233446d8a1b11a900960468042803b112c00dc1150036329c0088b070009006e008800519460eda008c001002214542a48aef05ee000400885150a922bbc0f284410a8a07ac27b809719a10046008801983d600dc0f040118032007400d829715de31840d98010803b000400d847908a2006402a8aef0896318458085d680372ea400cc3b7022a07941a2401183ce07940aa400f936a03e453b400b88f20012000c3a506fa000c1c5800f0032000408a801d0076002a007c01b0032000408a801d05ca00442d0858b0c46003c01283490ea10096000837106de07ac07489130eb2008622c84cd0aa5003e00885a10b16188c2bf80dd05ca00940078020804b12146004021802216842c5857f069221440fa81f10f2202143f4401d80221d5406e85a10b1615fc0c38011041200041cb836906de07ac42f8caf08ba2dfa00cc001022a00441a787570b42162c2bf834d0692213c0b4800f107d0046008838f0027000c430401180020e3c008818f03ce1e6a008c38f00020e9442d81150eb60e2c06e80130032004433481e50fe613cc060899480330e3c00081150eb612741b8836906de006c172842d193608cc074807506321164266889f10ce07d40f88ba680270e3c1d2885b0692214a008c38b138d003e17584348003000c00780010022004c1d282ff18f61ffa000c011074a0bfc00086ba801f00441d2800e8003000427d801900ca06da00cc01901b200441d282ff09fa004c1cb881310ba06640c880c30f2e07b43f7401980220e9417f84fd09f600640008013071e2f4c04c81d108ca00741968974803b0e3c04c81d108ca253200cc3a500b600f2008c38f00260e9417f834f10c9000608b80010716002e1d2804b006900061c78025002607dc1c5800b00420e9400e801900ca303401f81cf08fe000402d81b102fe01340134001874a00045f0801101ed00fe1d28033808a0bfa00ec3a505fe00740e78044803b004c0ee838f074a0bfc0f986a306ae2d3c2918bc7003a177427140278a5e0872012c1f700160094224838b074a0e3c27284bf004e0544032805f083605e424d40278716112425f83a505fe0984027402588920e2c0108013074a0dbc073805b0362073c23f84cb0a5e1af425f833702a2006410c837903f5002e005838b03ee133c1c583a501ce06c402d80210026073c23f83b902960c44297885c80170094175836906e20b541678021074a0bfc5bb80f7008e0e7400540258716133c1d282ff0036011c1cd402180660e2c01f8449098200cc012803f08920e2c1d2836906de2fbc01085271936045c25f81f703e61082010c033004a01ac1b88117004e01b4010842c804f009401f803308920e2c0058025007e00cc1c58013074a0bfc08b806b08920e9425f84f5004e12e2023c00108d900fe08b837106de00cc1c580e50036004c0128143074a0bfc52c834f0556037400b805b02f100ce1c58025074a2ed417f814b1752)) (q (ReplayFast.packedGroup 5 0x240008115001d00060048007000600540004003800e17ec00481150e4a063c002800b0eb60b04240860d00061d22005c001000a001c2fd8009022a1c942308551183a002c0f0862106ba0d8c2a986530e91002e000862d158230746528bbf03c2036427d843c801317ec0028009003200a4618801b0026004417f40098002045c2fd80050016117c00481fd0322171c56781ef0fc5002608b800b021e17ec00285510ef220240c7836300f62d6c00486210c4e077c0838ac10af2176c05c835100ce0d9463480f68017000408b85fb000a1544005800d05f6005c1ae400d801a0002005c00b101a0044050400b8002045c2fd800503fa064467083e70b76188c0058791092607bc3f4400b80020d74005855105d608cc00e8b77019a0bc401583ac803b08cc1758c9b063e00842854011800202ac1ae400d869e0df2002c00d000e1d6400281f30f310036002800703ee07d4392400580220014006401b98a20002002c005000e07dc39f400583ee062c0ad800700361d6c00280890102245a00dc001000e0f2c2dc862d1582062c1d18035194a081c5e1873d01b218ec396400d800200440ad8007102a1d64006819108ee0dec2dc85bb0bb2314417f801b003a141417d886707320a9400f8005165e0094420880100f60afc1b08214803f0bec087801784662c7c64e801716ee009c1d6401d835a000200ac1e9003d0046003811503d61d62003c0ff000e0054008879900ee006c01980890039006e1ae800080230004008800700460064113801b0025008e0008007002230ac6178787003700c41ae40118002001c07f801b0112020400e830100220d5403e401d804a007449d401b8002001c1ad8015003600b460c802305d60d3c1c3402d80022f043cc401b80361e446158850804700042c185870af218ac0118b21003617cc3c84023801a1e6403482e500ee063c05c400781fe1a5a002c00b00660012001c00b000200cc003800305ca0c82005c52b0001002600e80411275001e17580048003001c1058001022d0016001803a800307dc0058001000e00240c8802303fa338443280050b720e8c6114023800e082c01182ff000200240fe886303e61e5c2b2837f01b2036c42787ff0a4210f2011c00703fa0ea4004400b800220fc00381fd00120ddc000875703e6000441f800703fa002c0008796801700241718007032233dc231807b0b7616f42d585d90af215bc0b38165057a02e41e784b3023e078c0ac83df04f610042178601005a17142cb82e704de008c268820c8003001c004803d000206440fb81f3003a009452e40018012001c005820b000200cc01f802f0322) (ReplayFast.packedGroup 0 0xe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17512 : (runProg 6 (evenMask 217) (s17512,get4 s17512 0) p17512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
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
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h15 h39 h44 h64 h72 h76 h79 h80 h84 h88 h94 h103 h108 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s17512 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5685 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z7503 u88 88),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,(R u49 Z2576 49),Z3794⟩,⟨⟨Z291,Z6743,Z291,Z291⟩,⟨Z1837,(R (R Z7740 u64 64) u128 128),Z1837,Z1837⟩,Z2787,Z4442⟩,⟨⟨(R (R (R Z692 u13 13) u16 16) u30 30),Z6950,(R (R (R Z692 u13 13) u16 16) u30 30),(R (R (R Z692 u13 13) u16 16) u30 30)⟩,(R u109 Z2121 109),Z3018,Z4670⟩,⟨⟨(R u8 Z1204 8),(R (R Z7171 u64 64) u128 128),(R u8 Z1204 8),(R u8 Z1204 8)⟩,(R u45 Z2336 45),Z3454,Z5464⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5760,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7537,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2616 113),Z3873⟩,⟨⟨(R u8 Z357 8),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R Z1869 u108 108),Z7803,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2843,Z4530⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6995,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2187,Z3044,Z5090⟩,⟨⟨Z1349,Z7242,Z1349,Z1349⟩,(R u45 (R u15 Z2395 15) 45),Z3498,Z5503⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5794 u39 39) u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1761,(R Z7633 u88 88),Z1761,Z1761⟩,(R u84 Z2669 84),(R (R Z4159 u39 39) u103 103)⟩,⟨⟨(R u12 Z471 12),Z6869,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1950,(R (R Z2892 u88 88) u128 128),(R (R Z4591 u39 39) u103 103)⟩,⟨⟨(R u84 Z1018 84),Z7039,(R u84 Z1018 84),(R u84 Z1018 84)⟩,(R Z2239 u108 108),(R (R Z3099 u108 108) u128 128),Z5144⟩,⟨⟨(R u12 Z1416 12),(R (R Z7319 u64 64) u128 128),(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R u113 Z2509 113),Z3620,(R (R Z5551 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5834 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1821,(R (R (R Z7686 u64 64) u88 88) u128 128),Z1821,Z1821⟩,Z2749,Z4367⟩,⟨⟨(R u15 Z531 15),Z6901,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u8 Z2045 8),Z2975,(R (R Z4635 u39 39) u103 103)⟩,⟨⟨Z1111,(R Z7110 u88 88),Z1111,Z1111⟩,(R u45 Z2297 45),Z3237,Z5422⟩,⟨⟨(R u29 Z1476 29),Z7374,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2526 49),Z3718,Z5615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5717 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,(R u49 Z2586 49),Z3823⟩,⟨⟨(R Z297 u72 72),(R (R Z6763 u64 64) u128 128),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1848,Z7760,Z1848,Z1848⟩,Z2817,Z4466⟩,⟨⟨(R u94 (R u80 Z709 80) 94),Z6961,(R u94 (R u80 Z709 80) 94),(R u94 (R u80 Z709 80) 94)⟩,(R u44 Z2151 44),Z3029,Z4687⟩,⟨⟨(R u8 Z1211 8),(R (R Z7187 u64 64) u128 128),(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R u109 Z2356 109),Z3460,Z5474⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5764 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7563 u64 64) u128 128),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2649,Z3878⟩,⟨⟨(R u8 Z365 8),Z6840,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u109 Z1905 109),(R (R Z7816 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2852,Z4540⟩,⟨⟨(R Z906 u20 20),Z7003,(R Z906 u20 20),(R Z906 u20 20)⟩,(R u44 Z2198 44),Z3051,Z5101⟩,⟨⟨Z1368,(R (R Z7264 u64 64) u128 128),Z1368,Z1368⟩,(R u109 Z2420 109),Z3506,Z5518⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5813,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1788 u39 39),(R Z7643 u88 88),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u84 Z2673 84),Z4176⟩,⟨⟨Z492,(R (R Z6882 u64 64) u128 128),Z492,Z492⟩,Z1963,(R u113 Z2927 113),Z4599⟩,⟨⟨(R u84 Z1031 84),Z7059,(R u84 Z1031 84),(R u84 Z1031 84)⟩,(R u44 (R u12 Z2246 12) 44),(R (R Z3103 u108 108) u128 128),(R (R Z5157 u39 39) u103 103)⟩,⟨⟨Z1426,(R Z7340 u88 88),Z1426,Z1426⟩,(R u113 Z2513 113),Z3639,(R (R Z5563 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z5847,(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1825,(R (R Z7696 u64 64) u128 128),Z1825,Z1825⟩,Z2757,(R (R Z4392 u39 39) u103 103)⟩,⟨⟨(R Z562 u76 76),Z6909,(R Z562 u76 76),(R Z562 u76 76)⟩,(R Z2051 u39 39),Z2987,(R (R Z4639 u39 39) u103 103)⟩,⟨⟨Z1140,(R (R Z7127 u64 64) u128 128),Z1140,Z1140⟩,(R u109 Z2313 109),(R (R (R Z3261 u95 95) u125 125) u128 128),Z5428⟩,⟨⟨(R u94 (R u93 Z1529 93) 94),(R (R Z7387 u64 64) u128 128),(R u94 (R u93 Z1529 93) 94),(R u94 (R u93 Z1529 93) 94)⟩,(R u49 Z2532 49),Z3739,(R (R Z5625 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5728 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1629 u16 16) u30 30) u64 64),Z7525,(R (R (R Z1629 u16 16) u30 30) u64 64),(R (R (R Z1629 u16 16) u30 30) u64 64)⟩,(R u49 Z2591 49),Z3830⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z6796,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1856,Z7773,Z1856,Z1856⟩,Z2828,Z4487⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R Z6973 u88 88),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,Z2171,Z3033,Z4712⟩,⟨⟨(R u8 Z1221 8),(R (R Z7226 u64 64) u128 128),(R u8 Z1221 8),(R u8 Z1221 8)⟩,(R u109 Z2360 109),Z3465,(R (R Z5481 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5772,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1737,Z7578,Z1737,Z1737⟩,(R Z2653 u20 20),Z3882⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z6848,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1927,(R (R Z7839 u64 64) u128 128),Z1927,Z1927⟩,(R Z2864 u64 64),Z4550⟩,⟨⟨(R u84 Z922 84),(R (R Z7008 u64 64) u128 128),(R u84 Z922 84),(R u84 Z922 84)⟩,Z2229,(R u44 Z3060 44),Z5112⟩,⟨⟨Z1396,Z7278,Z1396,Z1396⟩,(R u80 Z2476 80),Z3566,Z5539⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5821 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1812 u103 103),(R Z7654 u88 88),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u49 Z2693 49),Z4314⟩,⟨⟨(R Z507 u76 76),Z6887,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1972,Z2956,Z4619⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R (R Z7067 u64 64) u128 128),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,(R u44 (R u12 Z2255 12) 44),Z3158,(R (R Z5165 u39 39) u103 103)⟩,⟨⟨(R u84 Z1444 84),Z7344,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u113 Z2517 113),Z3649,Z5576⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6713,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u44 Z1829 44),(R (R Z7711 u64 64) u128 128),(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2772,Z4426⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z6918,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,Z2073,Z2994,(R (R Z4644 u39 39) u103 103)⟩,⟨⟨Z1155,Z7137,Z1155,Z1155⟩,(R u109 Z2319 109),Z3337,Z5437⟩,⟨⟨(R u94 (R u93 Z1533 93) 94),(R (R Z7397 u64 64) u128 128),(R u94 (R u93 Z1533 93) 94),(R u94 (R u93 Z1533 93) 94)⟩,(R u113 Z2552 113),Z3762,(R (R Z5630 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5734,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u94 (R u80 Z1644 80) 94),(R (R Z7530 u64 64) u128 128),(R u94 (R u80 Z1644 80) 94),(R u94 (R u80 Z1644 80) 94)⟩,(R u113 Z2612 113),Z3857⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z6813,(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R Z1865 u108 108),Z7788,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2838 u103 103),(R (R Z4522 u39 39) u103 103)⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z6987,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,(R Z2183 u108 108),Z3038,Z4723⟩,⟨⟨Z1322,(R Z7233 u88 88),Z1322,Z1322⟩,(R u45 Z2383 45),Z3491,(R (R Z5486 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5789 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1752,(R (R Z7604 u64 64) u128 128),Z1752,Z1752⟩,Z2665,Z4130⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R (R Z6855 u64 64) u128 128),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1945,(R (R Z7848 u64 64) u128 128),Z1945,Z1945⟩,Z2872,(R (R Z4560 u39 39) u103 103)⟩,⟨⟨(R Z960 u20 20),(R (R Z7026 u64 64) u128 128),(R Z960 u20 20),(R Z960 u20 20)⟩,Z2235,Z3080,Z5120⟩,⟨⟨(R (R Z1409 u89 89) u95 95),Z7307,(R (R Z1409 u89 89) u95 95),(R (R Z1409 u89 89) u95 95)⟩,(R u49 Z2505 49),Z3614,Z5544⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5826 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1817 u103 103),(R (R (R Z7666 u64 64) u88 88) u128 128),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2734,(R (R Z4339 u39 39) u103 103)⟩,⟨⟨Z512,Z6893,Z512,Z512⟩,Z1976,Z2962,(R (R Z4627 u39 39) u103 103)⟩,⟨⟨(R u29 Z1051 29),Z7093,(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R u44 (R u12 Z2260 12) 44),(R Z3183 u30 30),(R (R Z5170 u39 39) u103 103)⟩,⟨⟨(R u84 Z1454 84),(R (R Z7361 u64 64) u128 128),(R u84 Z1454 84),(R u84 Z1454 84)⟩,Z2522,Z3672,Z5601⟩⟩,⟨⟨⟨(R u8 Z262 8),(R (R Z6730 u64 64) u128 128),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u44 Z1833 44),(R (R Z7731 u64 64) u128 128),(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2782,Z4436⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z6929,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,(R u45 Z2084 45),Z2998,Z4656⟩,⟨⟨(R (R (R Z1195 u85 85) u88 88) u95 95),Z7150,(R (R (R Z1195 u85 85) u88 88) u95 95),(R (R (R Z1195 u85 85) u88 88) u95 95)⟩,(R u45 Z2331 45),Z3395,(R (R Z5456 u39 39) u103 103)⟩,⟨⟨(R u29 Z1554 29),Z7499,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2556 113),Z3769,(R (R Z5672 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5686 u39 39) u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1566 29),(R Z7506 u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2577 49),Z3797⟩,⟨⟨Z293,Z6745,Z293,Z293⟩,⟨(R u44 Z1838 44),Z7742,(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2796,Z4446⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u30 30),Z6954,(R (R (R Z694 u13 13) u16 16) u30 30),(R (R (R Z694 u13 13) u16 16) u30 30)⟩,(R u109 Z2122 109),Z3023,Z4671⟩,⟨⟨Z1205,(R Z7176 u88 88),Z1205,Z1205⟩,(R u45 Z2337 45),Z3455,(R (R Z5465 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5761 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7538 u64 64) u128 128),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2617 113),Z3874⟩,⟨⟨(R u8 Z359 8),Z6831,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1870 u108 108),(R (R Z7807 u64 64) u128 128),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2844,Z4531⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6996,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R Z2188 u108 108),Z3046,Z5092⟩,⟨⟨Z1353,(R (R Z7247 u64 64) u128 128),Z1353,Z1353⟩,(R u45 (R u15 Z2398 15) 45),Z3500,Z5505⟩⟩,⟨⟨⟨Z88,(R (R Z5795 u39 39) u103 103),Z88,Z88⟩,⟨Z1762,(R Z7634 u88 88),Z1762,Z1762⟩,(R u84 Z2670 84),(R (R Z4160 u39 39) u103 103)⟩,⟨⟨(R u12 Z472 12),(R (R Z6873 u64 64) u128 128),(R u12 Z472 12),(R u12 Z472 12)⟩,Z1951,Z2893,(R (R Z4592 u39 39) u103 103)⟩,⟨⟨(R u84 Z1023 84),Z7049,(R u84 Z1023 84),(R u84 Z1023 84)⟩,(R Z2240 u108 108),(R Z3100 u128 128),Z5148⟩,⟨⟨(R u12 Z1419 12),(R (R Z7331 u64 64) u128 128),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u113 Z2510 113),Z3632,(R (R Z5559 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5835 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1822,(R (R (R Z7687 u64 64) u88 88) u128 128),Z1822,Z1822⟩,Z2750,Z4378⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z6905 u88 88),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,(R u8 Z2046 8),Z2976,(R (R Z4636 u39 39) u103 103)⟩,⟨⟨Z1114,(R (R (R Z7117 u64 64) u88 88) u128 128),Z1114,Z1114⟩,(R u45 Z2299 45),(R (R Z3258 u125 125) u128 128),(R (R Z5423 u39 39) u103 103)⟩,⟨⟨(R u29 Z1477 29),Z7375,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2529 49),Z3729,(R (R Z5617 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1606,Z7513,Z1606,Z1606⟩,(R u49 Z2587 49),Z3824⟩,⟨⟨(R Z299 u72 72),Z6771,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1850,(R (R Z7762 u64 64) u128 128),Z1850,Z1850⟩,Z2818,Z4467⟩,⟨⟨(R u94 (R u80 Z711 80) 94),Z6962,(R u94 (R u80 Z711 80) 94),(R u94 (R u80 Z711 80) 94)⟩,(R u44 Z2152 44),Z3030,Z4691⟩,⟨⟨(R u8 Z1215 8),(R Z7203 u88 88),(R u8 Z1215 8),(R u8 Z1215 8)⟩,(R u109 Z2357 109),Z3462,Z5478⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5765 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1712,(R Z7567 u88 88),Z1712,Z1712⟩,(R Z2650 u20 20),Z3879⟩,⟨⟨(R u8 Z366 8),Z6842,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u109 Z1906 109),(R (R Z7817 u64 64) u128 128),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2853,Z4542⟩,⟨⟨(R Z907 u20 20),Z7004,(R Z907 u20 20),(R Z907 u20 20)⟩,(R u44 Z2199 44),Z3052,Z5106⟩,⟨⟨Z1380,Z7267,Z1380,Z1380⟩,Z2435,Z3528,(R (R Z5524 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5816,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1789,(R Z7646 u88 88),Z1789,Z1789⟩,(R u84 Z2674 84),Z4178⟩,⟨⟨Z503,(R (R Z6883 u64 64) u128 128),Z503,Z503⟩,Z1967,(R (R Z2942 u89 89) u125 125),Z4607⟩,⟨⟨(R u84 Z1035 84),Z7060,(R u84 Z1035 84),(R u84 Z1035 84)⟩,(R u44 (R u12 Z2249 12) 44),(R (R Z3104 u108 108) u128 128),Z5158⟩,⟨⟨(R u12 Z1429 12),(R Z7341 u88 88),(R u12 Z1429 12),(R u12 Z1429 12)⟩,(R u113 Z2514 113),Z3641,(R (R Z5564 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z5848,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u44 Z1826 44),Z7700,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2762,Z4394⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z6912,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,Z2067,Z2988,(R (R Z4640 u39 39) u103 103)⟩,⟨⟨(R (R Z1144 u85 85) u88 88),Z7128,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,(R u109 Z2314 109),Z3318,Z5433⟩,⟨⟨(R u94 (R u93 Z1530 93) 94),(R (R Z7391 u64 64) u128 128),(R u94 (R u93 Z1530 93) 94),(R u94 (R u93 Z1530 93) 94)⟩,(R u113 Z2549 113),Z3741,(R (R Z5626 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5729 u39 39) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z7526,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,(R u113 Z2602 113),Z3847⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z6797,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1857,Z7774,Z1857,Z1857⟩,(R Z2834 u103 103),Z4514⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R Z6974 u88 88),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,Z2179,Z3034,Z4716⟩,⟨⟨(R u29 Z1255 29),(R Z7229 u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u109 Z2361 109),Z3467,(R (R Z5482 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5773,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1749,(R (R Z7587 u64 64) u128 128),Z1749,Z1749⟩,(R Z2654 u20 20),Z3883⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z6850,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1937,(R (R Z7841 u64 64) u128 128),Z1937,Z1937⟩,(R Z2866 u64 64),Z4551⟩,⟨⟨Z934,Z7011,Z934,Z934⟩,Z2230,(R u44 Z3066 44),Z5117⟩,⟨⟨Z1406,(R (R Z7282 u64 64) u128 128),Z1406,Z1406⟩,(R (R Z2482 u108 108) u128 128),Z3572,Z5541⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5822 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1813 u103 103),(R Z7655 u88 88),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u113 Z2708 113),Z4318⟩,⟨⟨(R Z508 u76 76),(R Z6889 u88 88),(R Z508 u76 76),(R Z508 u76 76)⟩,Z1973,Z2958,(R (R Z4623 u39 39) u103 103)⟩,⟨⟨(R u84 Z1039 84),Z7082,(R u84 Z1039 84),(R u84 Z1039 84)⟩,(R u44 (R u12 Z2257 12) 44),(R (R Z3180 u30 30) u64 64),(R (R Z5166 u39 39) u103 103)⟩,⟨⟨Z1446,Z7345,Z1446,Z1446⟩,(R u113 Z2518 113),Z3651,Z5581⟩⟩,⟨⟨⟨(R u65 Z233 65),Z6714,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1830,(R (R Z7722 u64 64) u128 128),Z1830,Z1830⟩,Z2773,Z4427⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z6920 u88 88),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,(R (R Z2079 u72 72) u103 103),Z2995,(R (R Z4647 u39 39) u103 103)⟩,⟨⟨Z1158,Z7139,Z1158,Z1158⟩,(R u109 Z2322 109),Z3339,Z5443⟩,⟨⟨(R u94 (R u93 Z1534 93) 94),(R Z7489 u88 88),(R u94 (R u93 Z1534 93) 94),(R u94 (R u93 Z1534 93) 94)⟩,(R u113 Z2553 113),Z3763,(R (R Z5631 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7533,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2613 113),Z3861⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z6817 u64 64) u128 128),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R Z1866 u108 108),(R (R Z7790 u64 64) u128 128),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2839 u103 103),(R (R Z4523 u39 39) u103 103)⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R (R Z6991 u64 64) u128 128),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,(R Z2184 u108 108),Z3041,Z4727⟩,⟨⟨Z1327,(R Z7234 u88 88),Z1327,Z1327⟩,(R u45 Z2385 45),Z3493,(R (R Z5487 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5790 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1755,(R (R Z7611 u64 64) u128 128),Z1755,Z1755⟩,Z2666,Z4143⟩,⟨⟨(R u65 Z434 65),Z6857,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1946,(R (R Z7852 u64 64) u128 128),Z1946,Z1946⟩,(R Z2887 u128 128),Z4575⟩,⟨⟨(R u84 Z967 84),(R (R Z7030 u64 64) u128 128),(R u84 Z967 84),(R u84 Z967 84)⟩,(R Z2236 u108 108),Z3082,Z5129⟩,⟨⟨(R Z1410 u89 89),(R Z7308 u88 88),(R Z1410 u89 89),(R Z1410 u89 89)⟩,(R u113 Z2506 113),Z3615,Z5547⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5827 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1818,(R (R (R Z7677 u64 64) u88 88) u128 128),Z1818,Z1818⟩,Z2736,Z4354⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z6895,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,Z2030,Z2965,(R (R Z4628 u39 39) u103 103)⟩,⟨⟨Z1095,(R (R Z7094 u64 64) u128 128),Z1095,Z1095⟩,(R u44 (R u12 Z2261 12) 44),(R (R Z3205 u125 125) u128 128),(R (R Z5171 u39 39) u103 103)⟩,⟨⟨(R u84 Z1457 84),Z7362,(R u84 Z1457 84),(R u84 Z1457 84)⟩,(R u49 Z2523 49),Z3675,(R (R Z5609 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u8 Z263 8),Z6734,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1834,Z7733,Z1834,Z1834⟩,Z2784,(R (R Z4437 u39 39) u103 103)⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z6930,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,(R u109 Z2110 109),Z2999,Z4659⟩,⟨⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R Z7151 u64 64) u128 128),(R (R (R Z1196 u85 85) u88 88) u95 95),(R (R (R Z1196 u85 85) u88 88) u95 95)⟩,(R u45 Z2332 45),Z3434,Z5457⟩,⟨⟨(R u29 Z1555 29),(R (R Z7500 u64 64) u128 128),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2557 113),Z3771,(R (R Z5681 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5694,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z7509 u88 88),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,(R u49 Z2578 49),Z3813⟩,⟨⟨(R Z294 u72 72),(R (R Z6747 u64 64) u128 128),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1845,(R (R Z7747 u64 64) u128 128),Z1845,Z1845⟩,(R Z2810 u39 39),Z4452⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u30 30),Z6956,(R (R (R Z695 u13 13) u16 16) u30 30),(R (R (R Z695 u13 13) u16 16) u30 30)⟩,Z2136,Z3026,Z4679⟩,⟨⟨(R u8 Z1209 8),Z7180,(R u8 Z1209 8),(R u8 Z1209 8)⟩,(R u45 Z2338 45),Z3456,Z5469⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5762 u39 39) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7545 u64 64) u128 128),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2634,Z3875⟩,⟨⟨(R u8 Z360 8),(R (R Z6838 u64 64) u128 128),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1871,(R (R Z7811 u64 64) u128 128),Z1871,Z1871⟩,Z2846,Z4538⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7000 u64 64) u128 128),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2189,Z3047,(R (R Z5094 u39 39) u103 103)⟩,⟨⟨(R Z1357 u89 89),(R (R Z7256 u64 64) u128 128),(R Z1357 u89 89),(R Z1357 u89 89)⟩,(R u109 Z2409 109),Z3503,Z5508⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5800,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1763,(R Z7635 u88 88),Z1763,Z1763⟩,Z2671,Z4163⟩,⟨⟨(R u12 Z475 12),Z6875,(R u12 Z475 12),(R u12 Z475 12)⟩,Z1953,(R u49 Z2895 49),Z4595⟩,⟨⟨(R u84 Z1025 84),Z7054,(R u84 Z1025 84),(R u84 Z1025 84)⟩,Z2241,(R (R Z3101 u108 108) u128 128),(R (R Z5149 u39 39) u103 103)⟩,⟨⟨Z1420,(R Z7334 u88 88),Z1420,Z1420⟩,(R u113 Z2511 113),Z3633,(R (R Z5560 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5836 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u44 Z1823 44),Z7688,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2751,(R (R Z4389 u39 39) u103 103)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z6906,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,(R u8 Z2049 8),Z2984,(R (R Z4637 u39 39) u103 103)⟩,⟨⟨(R Z1119 u30 30),Z7118,(R Z1119 u30 30),(R Z1119 u30 30)⟩,(R u45 Z2303 45),(R (R (R Z3259 u95 95) u125 125) u128 128),Z5425⟩,⟨⟨(R u94 (R u93 Z1527 93) 94),(R (R Z7376 u64 64) u128 128),(R u94 (R u93 Z1527 93) 94),(R u94 (R u93 Z1527 93) 94)⟩,(R u49 Z2530 49),Z3733,Z5618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5725 u39 39) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1627 u16 16) u30 30),(R (R Z7521 u64 64) u128 128),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,(R u49 Z2588 49),Z3827⟩,⟨⟨Z300,Z6774,Z300,Z300⟩,⟨Z1851,(R (R Z7765 u64 64) u128 128),Z1851,Z1851⟩,Z2820,Z4470⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z6966,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,Z2156,Z3031,Z4700⟩,⟨⟨Z1216,Z7206,Z1216,Z1216⟩,(R u109 Z2358 109),Z3463,Z5479⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5766 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1735,(R Z7569 u88 88),Z1735,Z1735⟩,(R Z2651 u20 20),Z3880⟩,⟨⟨(R u8 Z369 8),Z6843,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R Z1920 u103 103),Z7834,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2856,Z4543⟩,⟨⟨Z908,Z7006,Z908,Z908⟩,Z2209,Z3054,(R (R Z5107 u39 39) u103 103)⟩,⟨⟨Z1383,Z7269,Z1383,Z1383⟩,(R (R Z2459 u16 16) u64 64),Z3531,(R (R Z5534 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5819 u39 39) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1791 u39 39),(R (R (R Z7651 u64 64) u88 88) u128 128),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2675,Z4183⟩,⟨⟨Z504,Z6884,Z504,Z504⟩,Z1969,Z2946,Z4611⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z7064,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,(R u44 (R u12 Z2251 12) 44),(R u45 (R u29 Z3115 29) 45),Z5162⟩,⟨⟨(R u12 Z1432 12),(R (R (R Z7342 u64 64) u88 88) u128 128),(R u12 Z1432 12),(R u12 Z1432 12)⟩,(R u113 Z2515 113),Z3642,(R (R Z5565 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5850,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u44 Z1827 44),(R (R Z7704 u64 64) u128 128),(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2763,Z4408⟩,⟨⟨(R u12 Z567 12),Z6914,(R u12 Z567 12),(R u12 Z567 12)⟩,Z2068,Z2989,(R (R Z4642 u39 39) u103 103)⟩,⟨⟨Z1148,Z7131,Z1148,Z1148⟩,(R u109 Z2315 109),Z3328,Z5434⟩,⟨⟨(R u94 (R u93 Z1531 93) 94),(R (R Z7394 u64 64) u128 128),(R u94 (R u93 Z1531 93) 94),(R u94 (R u93 Z1531 93) 94)⟩,(R u113 Z2550 113),Z3756,(R (R Z5628 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5730 u39 39) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1631 u16 16) u64 64),Z7528,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u113 Z2603 113),Z3854⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z6801,(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1860,(R (R Z7775 u64 64) u128 128),Z1860,Z1860⟩,(R Z2836 u103 103),Z4515⟩,⟨⟨(R u80 Z819 80),(R Z6979 u88 88),(R u80 Z819 80),(R u80 Z819 80)⟩,Z2180,Z3035,Z4719⟩,⟨⟨Z1307,(R Z7230 u88 88),Z1307,Z1307⟩,(R u109 Z2362 109),Z3488,(R (R Z5484 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5784,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1750,(R (R Z7596 u64 64) u128 128),Z1750,Z1750⟩,Z2659,Z3885⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z6851,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1940,(R (R Z7842 u64 64) u128 128),Z1940,Z1940⟩,Z2867,Z4555⟩,⟨⟨Z936,Z7013,Z936,Z936⟩,Z2232,(R u44 Z3068 44),Z5118⟩,⟨⟨(R (R Z1407 u89 89) u95 95),(R (R Z7289 u64 64) u128 128),(R (R Z1407 u89 89) u95 95),(R (R Z1407 u89 89) u95 95)⟩,(R u49 Z2490 49),Z3575,Z5542⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5824 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1814 u103 103),(R Z7658 u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2719 113),Z4326⟩,⟨⟨(R Z509 u76 76),Z6891,(R Z509 u76 76),(R Z509 u76 76)⟩,Z1974,Z2959,(R (R Z4624 u39 39) u103 103)⟩,⟨⟨(R (R u84 Z1040 84) u88 88),Z7085,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,(R u44 (R u12 Z2258 12) 44),(R (R Z3181 u30 30) u64 64),(R (R Z5168 u39 39) u103 103)⟩,⟨⟨(R u84 Z1448 84),Z7347,(R u84 Z1448 84),(R u84 Z1448 84)⟩,(R u113 Z2519 113),Z3668,Z5582⟩⟩,⟨⟨⟨Z247,(R Z6719 u88 88),Z247,Z247⟩,⟨Z1831,(R (R Z7726 u64 64) u128 128),Z1831,Z1831⟩,Z2776,Z4431⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z6923,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,(R (R Z2081 u72 72) u103 103),Z2996,(R (R Z4648 u39 39) u103 103)⟩,⟨⟨Z1167,Z7141,Z1167,Z1167⟩,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3392,Z5445⟩,⟨⟨(R u94 (R u93 Z1535 93) 94),Z7492,(R u94 (R u93 Z1535 93) 94),(R u94 (R u93 Z1535 93) 94)⟩,(R u113 Z2554 113),Z3765,(R (R Z5655 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5747,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7534,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2614 113),Z3866⟩,⟨⟨(R u8 Z354 8),(R Z6820 u88 88),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1867,(R (R Z7793 u64 64) u128 128),Z1867,Z1867⟩,Z2840,(R (R Z4524 u39 39) u103 103)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z6992,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,(R Z2185 u108 108),Z3042,Z4731⟩,⟨⟨(R Z1330 u30 30),(R (R (R Z7237 u64 64) u88 88) u128 128),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u45 (R u15 Z2386 15) 45),Z3495,Z5490⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5792 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1759,Z7618,Z1759,Z1759⟩,(R u84 Z2667 84),Z4146⟩,⟨⟨(R u65 Z447 65),Z6858,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1947,(R (R Z2890 u88 88) u128 128),Z4583⟩,⟨⟨(R u84 Z968 84),(R (R Z7033 u64 64) u128 128),(R u84 Z968 84),(R u84 Z968 84)⟩,(R Z2237 u108 108),Z3087,(R (R Z5130 u39 39) u103 103)⟩,⟨⟨(R (R Z1412 u89 89) u95 95),Z7310,(R (R Z1412 u89 89) u95 95),(R (R Z1412 u89 89) u95 95)⟩,(R u113 Z2507 113),Z3617,Z5549⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5832 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1819,(R (R (R Z7681 u64 64) u88 88) u128 128),Z1819,Z1819⟩,Z2742,Z4358⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z6896,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,(R u8 Z2043 8),Z2967,(R (R Z4631 u39 39) u103 103)⟩,⟨⟨Z1107,(R (R Z7106 u64 64) u128 128),Z1107,Z1107⟩,(R u44 (R u12 Z2262 12) 44),(R Z3234 u64 64),Z5174⟩,⟨⟨(R Z1462 u76 76),(R (R Z7369 u64 64) u128 128),(R Z1462 u76 76),(R Z1462 u76 76)⟩,(R u49 Z2524 49),Z3679,Z5610⟩⟩,⟨⟨⟨Z267,(R Z6736 u88 88),Z267,Z267⟩,⟨(R u44 Z1835 44),Z7735,(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2785,(R (R Z4438 u39 39) u103 103)⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z6931 u64 64) u128 128),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,(R u109 Z2115 109),Z3005,Z4660⟩,⟨⟨(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R Z7162 u64 64) u128 128),(R (R (R Z1198 u85 85) u88 88) u95 95),(R (R (R Z1198 u85 85) u88 88) u95 95)⟩,(R u45 Z2333 45),Z3451,Z5460⟩,⟨⟨(R u29 (R u15 Z1556 15) 29),(R Z7501 u88 88),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,(R u113 Z2558 113),Z3774,(R (R Z5683 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5709 u39 39) u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1568 29),(R Z7510 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2579 49),Z3821⟩,⟨⟨(R Z295 u72 72),Z6759,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1847,(R (R Z7758 u64 64) u128 128),Z1847,Z1847⟩,Z2815,Z4455⟩,⟨⟨(R u80 Z708 80),(R (R Z6958 u64 64) u128 128),(R u80 Z708 80),(R u80 Z708 80)⟩,(R u44 Z2150 44),Z3028,Z4680⟩,⟨⟨Z1210,Z7185,Z1210,Z1210⟩,(R u45 Z2339 45),Z3458,(R (R Z5473 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5763 u39 39) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7556 u64 64) u128 128),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2645,Z3877⟩,⟨⟨(R u8 Z363 8),Z6839,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1894 u39 39),(R (R Z7814 u64 64) u128 128),(R Z1894 u39 39),(R Z1894 u39 39)⟩,Z2847,Z4539⟩,⟨⟨(R Z905 u20 20),Z7001,(R Z905 u20 20),(R Z905 u20 20)⟩,(R u44 Z2197 44),Z3049,Z5099⟩,⟨⟨Z1360,Z7257,Z1360,Z1360⟩,(R u109 Z2411 109),Z3505,Z5511⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5804,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1765,(R (R (R Z7642 u64 64) u88 88) u128 128),Z1765,Z1765⟩,(R u84 Z2672 84),Z4167⟩,⟨⟨Z478,(R (R Z6877 u64 64) u128 128),Z478,Z478⟩,Z1962,(R u113 Z2921 113),Z4596⟩,⟨⟨(R u84 Z1029 84),(R Z7056 u88 88),(R u84 Z1029 84),(R u84 Z1029 84)⟩,(R u44 Z2245 44),(R Z3102 u108 108),Z5150⟩,⟨⟨(R u12 Z1425 12),(R Z7335 u88 88),(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R u113 Z2512 113),Z3637,(R (R Z5562 u39 39) u103 103)⟩⟩,⟨⟨⟨Z141,(R (R Z5837 u39 39) u103 103),Z141,Z141⟩,⟨Z1824,Z7692,Z1824,Z1824⟩,Z2754,(R (R Z4391 u39 39) u103 103)⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z6908,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,(R u8 Z2050 8),Z2986,(R (R Z4638 u39 39) u103 103)⟩,⟨⟨(R Z1121 u30 30),Z7124,(R Z1121 u30 30),(R Z1121 u30 30)⟩,(R u45 (R Z2312 u13 13) 45),(R (R (R Z3260 u95 95) u125 125) u128 128),Z5427⟩,⟨⟨(R u94 (R u93 Z1528 93) 94),Z7383,(R u94 (R u93 Z1528 93) 94),(R u94 (R u93 Z1528 93) 94)⟩,(R u49 Z2531 49),Z3735,Z5619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5726 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1628 u30 30) u64 64),Z7522,(R (R Z1628 u30 30) u64 64),(R (R Z1628 u30 30) u64 64)⟩,(R u49 Z2590 49),Z3829⟩,⟨⟨(R u15 (R u8 Z302 8) 15),(R (R Z6778 u64 64) u128 128),(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1854,Z7770,Z1854,Z1854⟩,Z2822,(R (R Z4483 u39 39) u103 103)⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R Z6970 u64 64) u128 128),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,Z2170,Z3032,Z4710⟩,⟨⟨(R u8 Z1217 8),(R (R Z7214 u64 64) u128 128),(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R u109 Z2359 109),Z3464,Z5480⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5767 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1736,(R (R (R Z7577 u64 64) u88 88) u128 128),Z1736,Z1736⟩,(R Z2652 u20 20),Z3881⟩,⟨⟨(R u8 Z372 8),(R (R Z6847 u64 64) u128 128),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1924,(R (R Z7836 u64 64) u128 128),Z1924,Z1924⟩,Z2859,Z4546⟩,⟨⟨(R u84 Z920 84),Z7007,(R u84 Z920 84),(R u84 Z920 84)⟩,Z2215,(R u44 Z3055 44),Z5111⟩,⟨⟨Z1394,(R (R Z7271 u64 64) u128 128),Z1394,Z1394⟩,(R u80 Z2470 80),Z3564,Z5538⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5820 u39 39) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1799,(R Z7652 u88 88),Z1799,Z1799⟩,(R u49 Z2682 49),Z4187⟩,⟨⟨(R Z506 u76 76),Z6885,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1971,Z2950,Z4615⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z7066,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,(R u44 (R u12 Z2252 12) 44),(R u45 (R u29 Z3121 29) 45),Z5164⟩,⟨⟨(R u84 Z1441 84),Z7343,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u113 Z2516 113),Z3644,Z5569⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5871,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1828,Z7707,Z1828,Z1828⟩,Z2771,Z4422⟩,⟨⟨(R u12 Z568 12),(R (R Z6916 u64 64) u128 128),(R u12 Z568 12),(R u12 Z568 12)⟩,Z2070,Z2993,(R (R Z4643 u39 39) u103 103)⟩,⟨⟨Z1154,(R (R Z7136 u64 64) u128 128),Z1154,Z1154⟩,(R u109 Z2318 109),Z3335,Z5436⟩,⟨⟨(R u94 (R u93 Z1532 93) 94),(R (R Z7396 u64 64) u128 128),(R u94 (R u93 Z1532 93) 94),(R u94 (R u93 Z1532 93) 94)⟩,(R u113 Z2551 113),Z3759,(R (R Z5629 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5731 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1632 u16 16) u30 30) u64 64),Z7529,(R (R (R Z1632 u16 16) u30 30) u64 64),(R (R (R Z1632 u16 16) u30 30) u64 64)⟩,(R u113 Z2604 113),Z3855⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z6805 u64 64) u128 128),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1863,(R (R Z7786 u64 64) u128 128),Z1863,Z1863⟩,(R Z2837 u103 103),Z4519⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,Z2182,Z3037,Z4720⟩,⟨⟨Z1321,(R Z7232 u88 88),Z1321,Z1321⟩,Z2382,Z3489,(R (R Z5485 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5788,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1751,Z7597,Z1751,Z1751⟩,Z2660,Z3886⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z6853,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1943,(R (R Z7845 u64 64) u128 128),Z1943,Z1943⟩,Z2869,(R (R Z4559 u39 39) u103 103)⟩,⟨⟨(R Z959 u20 20),(R (R Z7015 u64 64) u128 128),(R Z959 u20 20),(R Z959 u20 20)⟩,Z2233,(R u44 Z3072 44),(R (R Z5119 u39 39) u103 103)⟩,⟨⟨(R (R Z1408 u89 89) u95 95),(R (R Z7291 u64 64) u128 128),(R (R Z1408 u89 89) u95 95),(R (R Z1408 u89 89) u95 95)⟩,(R u49 Z2496 49),Z3613,(R (R Z5543 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5825 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1815,(R (R (R Z7659 u64 64) u88 88) u128 128),Z1815,Z1815⟩,(R (R Z2731 u85 85) u125 125),(R (R Z4338 u39 39) u103 103)⟩,⟨⟨(R Z511 u76 76),Z6892,(R Z511 u76 76),(R Z511 u76 76)⟩,Z1975,Z2961,(R (R Z4626 u39 39) u103 103)⟩,⟨⟨(R u29 Z1044 29),Z7092,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u44 Z2259 44),(R (R Z3182 u30 30) u64 64),(R (R Z5169 u39 39) u103 103)⟩,⟨⟨Z1452,(R (R Z7352 u64 64) u128 128),Z1452,Z1452⟩,(R u113 Z2521 113),Z3671,(R (R Z5600 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u8 Z261 8),Z6723,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u44 Z1832 44),(R (R Z7729 u64 64) u128 128),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2781,Z4435⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z6924,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,Z2083,Z2997,Z4651⟩,⟨⟨Z1193,Z7143,Z1193,Z1193⟩,Z2329,Z3393,Z5455⟩,⟨⟨(R u94 (R u93 Z1536 93) 94),Z7498,(R u94 (R u93 Z1536 93) 94),(R u94 (R u93 Z1536 93) 94)⟩,(R u113 Z2555 113),Z3767,(R (R Z5664 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5753 u39 39) u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7536,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2615 113),Z3868⟩,⟨⟨(R u8 Z356 8),(R Z6821 u88 88),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1868 u108 108),(R (R Z7796 u64 64) u128 128),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2841,Z4527⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6993,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z2186 u108 108),Z3043,Z5088⟩,⟨⟨(R u94 Z1345 94),Z7238,(R u94 Z1345 94),(R u94 Z1345 94)⟩,(R u45 Z2394 45),Z3496,Z5498⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5793 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1760,(R (R Z7629 u64 64) u128 128),Z1760,Z1760⟩,Z2668,Z4155⟩,⟨⟨Z459,(R (R Z6862 u64 64) u128 128),Z459,Z459⟩,Z1948,(R (R Z2891 u88 88) u128 128),Z4587⟩,⟨⟨Z988,(R (R Z7035 u64 64) u128 128),Z988,Z988⟩,(R Z2238 u108 108),Z3093,(R (R Z5140 u39 39) u103 103)⟩,⟨⟨Z1413,Z7311,Z1413,Z1413⟩,(R u113 Z2508 113),Z3619,Z5550⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5833 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u44 Z1820 44),(R (R (R Z7684 u64 64) u88 88) u128 128),(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2748,Z4362⟩,⟨⟨(R u12 Z522 12),(R (R Z6900 u64 64) u128 128),(R u12 Z522 12),(R u12 Z522 12)⟩,Z2044,Z2970,(R (R Z4632 u39 39) u103 103)⟩,⟨⟨Z1108,(R Z7109 u88 88),Z1108,Z1108⟩,(R u44 Z2263 44),(R Z3235 u64 64),Z5420⟩,⟨⟨(R u29 Z1474 29),Z7371,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2525 49),Z3689,Z5613⟩⟩,⟨⟨⟨Z282,Z6740,Z282,Z282⟩,⟨(R u44 Z1836 44),Z7736,(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2786,(R (R Z4439 u39 39) u103 103)⟩,⟨⟨Z671,Z6946,Z671,Z671⟩,(R u109 Z2116 109),Z3006,Z4663⟩,⟨⟨(R (R Z1199 u88 88) u95 95),(R (R Z7169 u64 64) u128 128),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,(R u45 Z2335 45),Z3452,Z5462⟩,⟨⟨(R u29 Z1557 29),(R Z7502 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2575,Z3793,(R (R Z5684 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17512 ok17512)
