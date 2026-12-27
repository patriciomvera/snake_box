import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s27106 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080959578549895196) (lf 57349) (lf 57349)) (node (lf 134702591025317) (lf 963875879145504832) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510321745) (lf 1071947981182058534) (lf 6510321745) (lf 6510321745)) (node (lf 3408193) (lf 882795693897973796) (lf 3408193) (lf 3408193))) (node (node (lf 2885804043) (lf 1008901985317683246) (lf 2885804043) (lf 2885804043)) (node (lf 12953575599) (lf 1008918473160163404) (lf 12953575599) (lf 12953575599)) (node (lf 1621353597059760200) (lf 1062963871671484496) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3506557) (lf 9076861041537218084932) (lf 3506557) (lf 3506557))) (node (node (lf 117657878806662) (lf 1080969475228434476) (lf 117657878806662) (lf 117657878806662)) (node (lf 100344827939109294114947084) (lf 891797947497889800) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13724936101522781798484) (lf 118756383457288) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 1008913530458210348)) (node (node (lf 101166412513444) (lf 963865983540903982) (lf 101166412513444) (lf 101166412513444)) (node (lf 135804653068487) (lf 738675560972320788) (lf 135804653068487) (lf 135804653068487)) (node (lf 3318163) (lf 891795199524126740) (lf 3318163) (lf 3318163)) (lf 131955087138892))) (node (node (node (lf 7158066364012550996100) (lf 8265006121918684200988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362543157) (lf 1135012667535769664) (lf 4362543157) (lf 4362543157)) (node (lf 1876163) (lf 129752774836272) (lf 1876163) (lf 1876163)) (node (lf 3408207) (lf 91266444820518) (lf 3408207) (lf 3408207))) (node (node (lf 13758472325) (lf 1135012670488936512) (lf 13758472325) (lf 13758472325)) (node (lf 1613893) (lf 139646433132622) (lf 1613893) (lf 1613893)) (node (lf 139104127639757) (lf 138005084799080) (lf 139104127639757) (lf 139104127639757)) (node (lf 107212853280796) (lf 1071971067906293840) (lf 107212853280796) (lf 107212853280796))) (node (node (lf 10537312397) (lf 131952938696748) (lf 10537312397) (lf 10537312397)) (node (lf 44535523139655) (lf 698139315498287116) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577781975) (lf 936825693676109836) (lf 16577781975) (lf 16577781975)) (lf 107214463893556)) (node (node (lf 59926672416805) (lf 864790089333997620) (lf 59926672416805) (lf 59926672416805)) (node (lf 1827037) (lf 1130534358286712852) (lf 1827037) (lf 1827037)) (node (lf 3293455) (lf 972891878654083092) (lf 3293455) (lf 3293455)) (lf 139648916504660))) (node (node (node (lf 11074117765) (lf 1080976071224557596) (lf 11074117765) (lf 11074117765)) (node (lf 1564851) (lf 9372081002112122585152) (lf 1564851) (lf 1564851)) (node (lf 7047258149) (lf 1062950677531951160) (lf 7047258149) (lf 7047258149)) (node (lf 3473755) (lf 118760543928368) (lf 3473755) (lf 3473755))) (node (node (lf 1171593) (lf 139649252048974) (lf 1171593) (lf 1171593)) (node (lf 98531217821735768159698950) (lf 138554572243028) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9298240007367613317292) (lf 7674512142180183867400) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 94569275613228)) (node (node (lf 1400995) (lf 9372080991117006307372) (lf 1400995) (lf 1400995)) (node (lf 1513254010252525640) (lf 85221547245580) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1007731) (lf 675621317495652366) (lf 1007731) (lf 1007731)) (lf 107215269249088)) (node (node (lf 61026184060943) (lf 1144013269854912564) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510321749) (lf 16846094486) (lf 6510321749) (lf 6510321749)) (node (lf 3178789) (lf 114359276273712) (lf 3178789) (lf 3178789)) (lf 139654084452478))) (node (node (node (lf 13355786375) (lf 9371909845535072895004) (lf 13355786375) (lf 13355786375)) (node (lf 4094074925) (lf 138546787287112) (lf 4094074925) (lf 4094074925)) (node (lf 7047274567) (lf 936857584546742342) (lf 7047274567) (lf 7047274567)) (node (lf 3162479) (lf 9076861034940148318264) (lf 3162479) (lf 3162479))) (node (node (lf 5704491029) (lf 1080959579623637036) (lf 5704491029) (lf 5704491029)) (node (lf 57729796874249) (lf 129752774959212) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507192107217) (lf 7305739390291907379208) (lf 132507192107217) (lf 132507192107217)) (lf 138549740724348)) (node (node (lf 8412526037914533249156) (lf 1080969475362652206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 51132995510293) (lf 882790748645785614) (lf 51132995510293) (lf 51132995510293)) (node (lf 14093884496544902529118) (lf 936826793187737614) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 10939383880)) (node (node (lf 1466419) (lf 131953475616820) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 1062939682415673380) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 118760544583750) (lf 3244337) (lf 3244337)) (lf 7084324429206577840156)))) (node (node (node (node (lf 1204357) (lf 810733699665920028) (lf 1204357) (lf 1204357)) (node (lf 9002857885867424759972) (lf 1144019866924679232) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101305049) (lf 101165472088112) (lf 15101305049) (lf 15101305049)) (node (lf 3195205) (lf 8707755005684329529380) (lf 3195205) (lf 3195205))) (node (node (lf 1155085) (lf 98967321378868) (lf 1155085) (lf 1155085)) (node (lf 1581121) (lf 1080981572004003916) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 14496784488) (lf 7315742795) (lf 7315742795)) (node (lf 3506559) (lf 8781587036667273412678) (lf 3506559) (lf 3506559))) (node (node (lf 18790940692) (lf 94563637723180) (lf 18790940692) (lf 18790940692)) (node (lf 130305886871693) (lf 118757658787848) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980549861) (lf 1071931485487693832) (lf 16980549861) (lf 16980549861)) (lf 1144021519279570988)) (node (node (lf 101166412497032) (lf 131953072963630) (lf 101166412497032) (lf 101166412497032)) (node (lf 9076798002144061571222) (lf 1130511268542185492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3514795) (lf 1098960782383546388) (lf 3514795) (lf 3514795)) (lf 13086916686))) (node (node (node (lf 2483101701) (lf 918820090991411228) (lf 2483101701) (lf 2483101701)) (node (lf 106115288703145) (lf 131954280923200) (lf 106115288703145) (lf 106115288703145)) (node (lf 1892547) (lf 134150821412912) (lf 1892547) (lf 1892547)) (node (lf 3244369) (lf 891803992664358950) (lf 3244369) (lf 3244369))) (node (node (lf 112710479093893) (lf 11274977352) (lf 112710479093893) (lf 112710479093893)) (node (lf 97926681079912863791333380) (lf 131956428505166) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507057823917) (lf 1099008061853302892) (lf 132507057823917) (lf 132507057823917)) (node (lf 107212853329948) (lf 129756868477032) (lf 107212853329948) (lf 107212853329948))) (node (node (lf 19193905166) (lf 1008900880974118956) (lf 19193905166) (lf 19193905166)) (node (lf 43435743043599) (lf 738675560435449868) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896665) (lf 972885281047347212) (lf 16577896665) (lf 16577896665)) (lf 98966985932852)) (node (node (lf 130303739076749) (lf 7896071253637961613364) (lf 130303739076749) (lf 130303739076749)) (node (lf 1810587) (lf 10403102768) (lf 1810587) (lf 1810587)) (node (lf 3375389) (lf 747687708163620900) (lf 3375389) (lf 3375389)) (lf 1135024764781297750))) (node (node (node (lf 13221798021) (lf 963856087936253980) (lf 13221798021) (lf 13221798021)) (node (lf 1466539) (lf 1008918473160097864) (lf 1466539) (lf 1466539)) (node (lf 7852564517) (lf 1130517868833275972) (lf 7852564517) (lf 7852564517)) (node (lf 3408225) (lf 114356189265968) (lf 3408225) (lf 3408225))) (node (node (lf 14026907785) (lf 131955758006358) (lf 14026907785) (lf 14026907785)) (node (lf 126457193447558) (lf 9298167937122211463254) (lf 126457193447558) (lf 126457193447558)) (node (lf 140203907735787) (lf 891795198718820360) (lf 140203907735787) (lf 140203907735787)) (lf 107214464679988)) (node (node (lf 10773348923200854310916) (lf 810743595673223214) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15101206733) (lf 1130534357749841932) (lf 15101206733) (lf 15101206733)) (node (lf 2056435) (lf 82472901935118) (lf 2056435) (lf 2056435)) (lf 963877535526600768)) (node (node (lf 11142328842320922066958) (lf 8265060178308352278580) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 6241820749) (lf 138004548206700) (lf 6241820749) (lf 6241820749)) (node (lf 3309861) (lf 891813891356016696) (lf 3309861) (lf 3309861)) (lf 810740302372831260))) (node (node (node (lf 11208417415) (lf 1135039057962696732) (lf 11208417415) (lf 11208417415)) (node (lf 8389107757) (lf 1135024762163740744) (lf 8389107757) (lf 8389107757)) (node (lf 7986798631) (lf 108862053875782) (lf 7986798631) (lf 7986798631)) (node (lf 3195253) (lf 8707755023276515573828) (lf 3195253) (lf 3195253))) (node (node (lf 99516339626117) (lf 7527082324569524437036) (lf 99516339626117) (lf 99516339626117)) (node (lf 15772262603) (lf 1130481580922486792) (lf 15772262603) (lf 15772262603)) (node (lf 132507124990160) (lf 7674728314962298044424) (lf 132507124990160) (lf 132507124990160)) (lf 783720904101576748)) (node (node (lf 96218610196615) (lf 95662746697774) (lf 96218610196615) (lf 96218610196615)) (node (lf 12544308438262509879316) (lf 936833944174329870) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1148555359906676926) (lf 972886380693209102) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 117658683621448)) (node (node (lf 1089970077883973778) (lf 1080981570393391156) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 794719) (lf 882796796832153638) (lf 794719) (lf 794719)) (node (lf 3391797) (lf 1062963871335940176) (lf 3391797) (lf 3391797)) (lf 774704903452196892)))) (node (node (node (node (lf 1204359) (lf 7896017197248293535772) (lf 1204359) (lf 1204359)) (node (lf 9002857885867424645268) (lf 8265060184905422045248) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 843877) (lf 138001863180336) (lf 843877) (lf 843877)) (node (lf 3162439) (lf 9002947946860493013028) (lf 3162439) (lf 3162439))) (node (node (lf 9887652997285959254020) (lf 1008905283852566580) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12953559225) (lf 9298167931624653324364) (lf 12953559225) (lf 12953559225)) (node (lf 16040943819) (lf 130856380489838) (lf 16040943819) (lf 16040943819)) (node (lf 92369916755996) (lf 1071975471858434118) (lf 92369916755996) (lf 92369916755996))) (node (node (lf 1269907) (lf 1144008871808401452) (lf 1269907) (lf 1269907)) (node (lf 130306960629957) (lf 1062934733338279944) (lf 130306960629957) (lf 130306960629957)) (node (lf 2023543) (lf 675621317361434636) (lf 2023543) (lf 2023543)) (lf 107214061289518)) (node (node (lf 11611234443) (lf 1080981569990737966) (lf 11611234443) (lf 11611234443)) (node (lf 15101272279) (lf 1130517865612050452) (lf 15101272279) (lf 15101272279)) (node (lf 3227913) (lf 7674674278363839266836) (lf 3227913) (lf 3227913)) (lf 138551552344142))) (node (node (node (lf 2483200005) (lf 1008892084880998428) (lf 2483200005) (lf 2483200005)) (node (lf 105565532881064) (lf 1080981571198697536) (lf 105565532881064) (lf 105565532881064)) (node (lf 1925283) (lf 882806692436803640) (lf 1925283) (lf 1925283)) (node (lf 3539285) (lf 1071975469710950438) (lf 3539285) (lf 3539285))) (node (node (lf 5301985295) (lf 138549740404808) (lf 5301985295) (lf 5301985295)) (node (lf 112163408068740) (lf 139654083887182) (lf 112163408068740) (lf 112163408068740)) (node (lf 139104127590605) (lf 1108016360619688046) (lf 139104127590605) (lf 139104127590605)) (node (lf 1008895937198424092) (lf 9076870070726705397868) (lf 1008895937198424092) (lf 1008895937198424092))) (node (node (lf 1581213) (lf 1080981569856520236) (lf 1581213) (lf 1581213)) (node (lf 100949364644900102929465358) (lf 137998104920076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16510779608) (lf 8707754992490189996044) (lf 16510779608) (lf 16510779608)) (lf 131954483036212)) (node (node (lf 1062952877763674252) (lf 9371810779537410097204) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1826971) (lf 107762542624836) (lf 1826971) (lf 1826971)) (node (lf 3490077) (lf 936838892513525796) (lf 3490077) (lf 3490077)) (lf 131956429054048))) (node (node (node (lf 2617319431) (lf 1144000075715428380) (lf 2617319431) (lf 2617319431)) (node (lf 2056363) (lf 5637783624) (lf 2056363) (lf 2056363)) (node (lf 15906676901) (lf 138001863475268) (lf 15906676901) (lf 15906676901)) (node (lf 3178857) (lf 129756868476976) (lf 3178857) (lf 3178857))) (node (node (lf 10134659219) (lf 1144037461929738336) (lf 10134659219) (lf 10134659219)) (node (lf 57729259987013) (lf 9372081014206750490710) (lf 57729259987013) (lf 57729259987013)) (node (lf 140203907735727) (lf 7305649318299359805448) (lf 140203907735727) (lf 140203907735727)) (lf 11275624526)) (node (node (lf 125905692598437) (lf 9297969756748374245422) (lf 125905692598437) (lf 125905692598437)) (node (lf 5839167571) (lf 698139315632504846) (lf 5839167571) (lf 5839167571)) (node (lf 114852565098911132447113276) (lf 6125057700878335901710) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 131954483134528)) (node (node (lf 1071952929991475342) (lf 98961684283444) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6241755165) (lf 138005219295350) (lf 6241755165) (lf 6241755165)) (node (lf 3227943) (lf 1062950677196406840) (lf 3227943) (lf 3227943)) (lf 92369446404124))) (node (node (node (lf 1122313) (lf 94569274867756) (lf 1122313) (lf 1122313)) (node (lf 12953559197) (lf 138554572243016) (lf 12953559197) (lf 12953559197)) (node (lf 16040911015) (lf 1071965573368102982) (lf 16040911015) (lf 16040911015)) (node (lf 3449251) (lf 8707800059272789360708) (lf 3449251) (lf 3449251))) (node (node (lf 98966046916740) (lf 1080962878158569516) (lf 98966046916740) (lf 98966046916740)) (node (lf 1679437) (lf 137998776729608) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 7674737322161552801800) (lf 16577896691) (lf 16577896691)) (lf 94568939323436)) (node (node (lf 8486285992611741450374) (lf 1135002771931070510) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1540282755446358086) (lf 137998239596558) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 8523620417) (lf 118756786110478) (lf 8523620417) (lf 8523620417)) (lf 138551552344136)) (node (node (lf 64325255864341) (lf 9298167918430513791028) (lf 64325255864341) (lf 64325255864341)) (node (lf 8523604047) (lf 936839992360697894) (lf 8523604047) (lf 8523604047)) (node (lf 3408183) (lf 7674593222366639472676) (lf 3408183) (lf 3408183)) (lf 9297933718055750565916)))) (node (node (node (node (lf 1335435) (lf 9371756723147742019612) (lf 1335435) (lf 1335435)) (node (lf 170428060811302) (lf 105558754050112) (lf 170428060811302) (lf 170428060811302)) (node (lf 106994141370981130044981282) (lf 138002668585008) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162443) (lf 9076861023945032040484) (lf 3162443) (lf 3162443))) (node (node (lf 11610988683) (lf 105564391194688) (lf 11610988683) (lf 11610988683)) (node (lf 1614019) (lf 9372081008709192351820) (lf 1614019) (lf 1614019)) (node (lf 13429720636300764741676) (lf 138004547862632) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 810737553593761820) (lf 118761215295568) (lf 810737553593761820) (lf 810737553593761820))) (node (node (lf 1279055281468375052) (lf 8265060173910305767468) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 8707800064226900869260) (lf 1130537656016338952) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114783987) (lf 7305649320498383061004) (lf 17114783987) (lf 17114783987)) (lf 1135014320159031342)) (node (node (lf 8633859947400709554314) (lf 9371954891426951331886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1007709) (lf 137998642249748) (lf 1007709) (lf 1007709)) (node (lf 3195149) (lf 972885281584218132) (lf 3195149) (lf 3195149)) (lf 16107462740))) (node (node (node (lf 10000343173) (lf 918820091125661724) (lf 10000343173) (lf 10000343173)) (node (lf 1548467) (lf 9298167925027583557696) (lf 1548467) (lf 1548467)) (node (lf 1876069) (lf 936849887965347896) (lf 1876069) (lf 1876069)) (node (lf 3539287) (lf 101162049536048) (lf 3539287) (lf 3539287))) (node (node (lf 95667109314694) (lf 1135019267558703180) (lf 95667109314694) (lf 95667109314694)) (node (lf 1630279) (lf 1144031961552699476) (lf 1630279) (lf 1630279)) (node (lf 9298240007368016167084) (lf 972855593964519432) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 1134996726765027356)) (node (node (lf 303139) (lf 9298167914032467279916) (lf 303139) (lf 303139)) (node (lf 44535523156041) (lf 891797947766325260) (lf 44535523156041) (lf 44535523156041)) (node (lf 16376332472) (lf 9002947933666353479692) (lf 16376332472) (lf 16376332472)) (lf 1144021519816441908)) (node (node (lf 26941189349415) (lf 963869282075738164) (lf 26941189349415) (lf 26941189349415)) (node (lf 2056395) (lf 114359612391504) (lf 2056395) (lf 2056395)) (node (lf 3440927) (lf 1071947980846514214) (lf 3440927) (lf 3440927)) (lf 1144037461594194016))) (node (node (node (lf 4765048839) (lf 1134992876326518812) (lf 4765048839) (lf 4765048839)) (node (lf 4362575925) (lf 139646433083464) (lf 4362575925) (lf 4362575925)) (node (lf 1099008066820014244) (lf 1130534361507938372) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3342697) (lf 882806689014251576) (lf 3342697) (lf 3342697))) (node (node (lf 1220629) (lf 783720897994670124) (lf 1220629) (lf 1220629)) (node (lf 57729259986953) (lf 1144052859924365436) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080995317913796782) (lf 891787497708060680) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 123156577935456)) (node (node (lf 99517413499013) (lf 864786791201767470) (lf 99517413499013) (lf 99517413499013)) (node (lf 1089988771729391762) (lf 1130494775464869902) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1139548160517701820) (lf 738668411193950222) (lf 1139548160517701820) (lf 1139548160517701820)) (lf 1144021520621748288)) (node (node (lf 1369129474381430828) (lf 1135006070466002996) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15101304989) (lf 891802896575283236) (lf 15101304989) (lf 15101304989)) (node (lf 3457327) (lf 936856484699570244) (lf 3457327) (lf 3457327)) (lf 1134999475544096796))) (node (node (node (lf 11342520455) (lf 131952939434028) (lf 11342520455) (lf 11342520455)) (node (lf 16980091061) (lf 131955086180428) (lf 16980091061) (lf 16980091061)) (node (lf 1108016365720617126) (lf 118761215713360) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391869) (lf 1062968272469459012) (lf 3391869) (lf 3391869))) (node (node (lf 117657878806662) (lf 7527136367765052981292) (lf 117657878806662) (lf 117657878806662)) (node (lf 59928820162573) (lf 85221278351368) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880243) (lf 972891877848776712) (lf 16577880243) (lf 16577880243)) (lf 918841537910636588)) (node (node (lf 92919941079177) (lf 8265060175009817395246) (lf 92919941079177) (lf 92919941079177)) (node (lf 122610110881991) (lf 1130538755930636302) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162371) (lf 747680011448008724) (lf 3162371) (lf 3162371)) (lf 112163272949836)) (node (node (lf 93091568025198314593337364) (lf 9372080995515052818484) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 17114603743) (lf 91269867831334) (lf 17114603743) (lf 17114603743)) (node (lf 3391803) (lf 7674674287159932289060) (lf 3391803) (lf 3391803)) (lf 783712102304301084))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9297942725255005323292) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 134702591025301) (lf 1008911876090298432) (lf 134702591025301) (lf 134702591025301)) (node (lf 1585320401457348688) (lf 1130534359494672422) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440961) (lf 7674737337554715590692) (lf 3440961) (lf 3440961))) (node (node (lf 9597722763) (lf 131953073651758) (lf 9597722763) (lf 9597722763)) (node (lf 17114341567) (lf 131955086229580) (lf 17114341567) (lf 17114341567)) (node (lf 197919140266056) (lf 1071971070926241872) (lf 197919140266056) (lf 197919140266056)) (node (lf 3539325) (lf 972891882009526342) (lf 3539325) (lf 3539325))) (node (node (lf 3825377289) (lf 9298023798844391161900) (lf 3825377289) (lf 3825377289)) (node (lf 100344827939107644646129676) (lf 1130512367248523272) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13724904574675183108148) (lf 1062968268442927112) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 131954482970668)) (node (node (lf 92919873962120) (lf 1008901980485697582) (lf 92919873962120) (lf 92919873962120)) (node (lf 135804116066455) (lf 1130494775867523092) (lf 135804116066455) (lf 135804116066455)) (node (lf 3350935) (lf 936831195797913620) (lf 3350935) (lf 3350935)) (lf 1135019267223158860))) (node (node (node (lf 1089541) (lf 1080969474154692636) (lf 1089541) (lf 1089541)) (node (lf 466997) (lf 1144019866924728384) (lf 466997) (lf 466997)) (node (lf 1876131) (lf 138004547862576) (lf 1876131) (lf 1876131)) (node (lf 3457359) (lf 7674728331454972461094) (lf 3457359) (lf 3457359))) (node (node (lf 11611119757) (lf 1144019869743693888) (lf 11611119757) (lf 11611119757)) (node (lf 46734412161093) (lf 1008923970718318670) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104127639725) (lf 138005219033192) (lf 139104127639725) (lf 139104127639725)) (node (lf 918823944650850332) (lf 1098992666073170000) (lf 918823944650850332) (lf 918823944650850332))) (node (node (lf 14832345229) (lf 1135001672419491884) (lf 14832345229) (lf 14832345229)) (node (lf 61028331806791) (lf 1130484879725854732) (lf 61028331806791) (lf 61028331806791)) (node (lf 140204310421719) (lf 118756651433996) (lf 140204310421719) (lf 140204310421719)) (lf 918833290969448500)) (node (node (lf 59926672416781) (lf 7527136372163099492404) (lf 59926672416781) (lf 59926672416781)) (node (lf 1810643) (lf 90170356580388) (lf 1810643) (lf 1810643)) (node (lf 3375385) (lf 936830093333495828) (lf 3375385) (lf 3375385)) (lf 139651063988308))) (node (node (node (lf 13221601413) (lf 9298077833243826683932) (lf 13221601413) (lf 13221601413)) (node (lf 1564843) (lf 112155421147208) (lf 1564843) (lf 1564843)) (node (lf 7315693637) (lf 891820488761327684) (lf 7315693637) (lf 7315693637)) (node (lf 3539291) (lf 108858631045168) (lf 3539291) (lf 3539291))) (node (node (lf 14026924169) (lf 123156577386580) (lf 14026924169) (lf 14026924169)) (node (lf 127008023044231) (lf 139654083887188) (lf 127008023044231) (lf 127008023044231)) (node (lf 1957999) (lf 972858892499451912) (lf 1957999) (lf 1957999)) (lf 95668787241006)) (node (node (lf 1466531) (lf 7084360467899201519662) (lf 1466531) (lf 1466531)) (node (lf 1513262256791076936) (lf 137998105378828) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1007723) (lf 6789068429939049660430) (lf 1007723) (lf 1007723)) (lf 105564055699520)) (node (node (lf 25841409253391) (lf 918833285265195060) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510321741) (lf 10403102824) (lf 6510321741) (lf 6510321741)) (node (lf 3195173) (lf 14496743472) (lf 3195173) (lf 3195173)) (lf 1144052856904466556))) (node (node (node (lf 10134610055) (lf 1080987066340999196) (lf 10134610055) (lf 10134610055)) (node (lf 4094074909) (lf 139646433132616) (lf 4094074909) (lf 4094074909)) (node (lf 7047274535) (lf 1130517868967493702) (lf 7047274535) (lf 7047274535)) (node (lf 3244399) (lf 7674737355146901635140) (lf 3244399) (lf 3244399))) (node (node (lf 5704687637) (lf 9297942734051098345516) (lf 5704687637) (lf 5704687637)) (node (lf 1663051) (lf 698134917183275016) (lf 1663051) (lf 1663051)) (node (lf 132507124990160) (lf 7674674271766769500168) (lf 132507124990160) (lf 132507124990160)) (lf 138551552704636)) (node (node (lf 8412526040113556504708) (lf 9298023799943902789678) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 64327135043605) (lf 1130511268139532302) (lf 64327135043605) (lf 64327135043605)) (node (lf 1148555360443678942) (lf 118756785651726) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 13086867528)) (node (node (lf 434227) (lf 1135006070466052148) (lf 434227) (lf 434227)) (node (lf 6510338135) (lf 1071946881670430756) (lf 6510338135) (lf 6510338135)) (node (lf 3309873) (lf 108861718331462) (lf 3309873) (lf 3309873)) (lf 774704902646890524)))) (node (node (node (node (lf 1335429) (lf 7527082315773431414812) (lf 1335429) (lf 1335429)) (node (lf 9002857885867424759956) (lf 918839882334961728) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101305041) (lf 101163324604464) (lf 15101305041) (lf 15101305041)) (node (lf 3227973) (lf 972891879727824932) (lf 3227973) (lf 3227973))) (node (node (lf 24740957888523) (lf 98967321428020) (lf 24740957888523) (lf 24740957888523)) (node (lf 4362543153) (lf 9298122895628379537484) (lf 4362543153) (lf 4362543153)) (node (lf 16040960235) (lf 16846094440) (lf 16040960235) (lf 16040960235)) (node (lf 3178881) (lf 9002947965552190685254) (lf 3178881) (lf 3178881))) (node (node (lf 18790940680) (lf 1008900880974020652) (lf 18790940680) (lf 18790940680)) (node (lf 130306155323589) (lf 138003205914632) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980549813) (lf 1098953083654569992) (lf 16980549813) (lf 16980549813)) (lf 864786796906020910)) (node (node (lf 1400875) (lf 1135002771931168814) (lf 1400875) (lf 1400875)) (node (lf 9076770979996205891734) (lf 891797948303196180) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3547567) (lf 7674584206371291693076) (lf 3547567) (lf 3547567)) (lf 117660831105102))) (node (node (node (lf 4630585349) (lf 85767142047772) (lf 4630585349) (lf 4630585349)) (node (lf 12953526453) (lf 1135012667535818816) (lf 12953526453) (lf 12953526453)) (node (lf 1892515) (lf 138005084799024) (lf 1892515) (lf 1892515)) (node (lf 3391829) (lf 972891879862042662) (lf 3391829) (lf 3391829))) (node (node (lf 112711552966797) (lf 117659019165768) (lf 112711552966797) (lf 112711552966797)) (node (lf 97926681115941660810297348) (lf 1135030259721961550) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104396091597) (lf 1130537662727225452) (lf 139104396091597) (lf 139104396091597)) (node (lf 89620667334684) (lf 130856380121192) (lf 89620667334684) (lf 89620667334684))) (node (node (lf 2343006) (lf 131952938745900) (lf 2343006) (lf 2343006)) (node (lf 61028197523471) (lf 747682759690207244) (lf 61028197523471) (lf 61028197523471)) (node (lf 16577896633) (lf 882782499758440460) (lf 16577896633) (lf 16577896633)) (lf 963869287243235380)) (node (node (lf 846771849111306380) (lf 8265006135112823734324) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1827027) (lf 16845553712) (lf 1827027) (lf 1827027)) (node (lf 3391773) (lf 90170020200484) (lf 3391773) (lf 3391773)) (lf 1135024766928781398))) (node (node (node (lf 7231862348606289805445) (lf 1008892084881047580) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1466523) (lf 131955086164040) (lf 1466523) (lf 1466523)) (node (lf 6778560549) (lf 118760410406980) (lf 6778560549) (lf 6778560549)) (node (lf 3514795) (lf 1062963868517138480) (lf 3514795) (lf 3514795))) (node (node (lf 1712269) (lf 1135024765116842070) (lf 1712269) (lf 1712269)) (node (lf 1035945575395639430) (lf 9371954913417183887446) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507192090799) (lf 936831194992607240) (lf 132507192090799) (lf 132507192090799)) (lf 105564391891008)) (node (node (lf 10773348927598900822020) (lf 7896017207143898185774) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16174948557) (lf 1098963530625744908) (lf 16174948557) (lf 16174948557)) (node (lf 2056427) (lf 828744804338171918) (lf 2056427) (lf 2056427)) (lf 1008911880586788928)) (node (node (lf 131403384938639) (lf 1080976072835170356) (lf 131403384938639) (lf 131403384938639)) (node (lf 8389369941) (lf 130852286808174) (lf 8389369941) (lf 8389369941)) (node (lf 3326245) (lf 936849887629803576) (lf 3326245) (lf 3326245)) (lf 864783497901375516))) (node (node (node (lf 13355901063) (lf 1144046257217454108) (lf 13355901063) (lf 13355901063)) (node (lf 8389107741) (lf 1144031961552699464) (lf 8389107741) (lf 8389107741)) (node (lf 6912794663) (lf 138001997692998) (lf 6912794663) (lf 6912794663)) (node (lf 3277173) (lf 9002902928456405270596) (lf 3277173) (lf 3277173))) (node (node (lf 810733704834072708) (lf 810742496564248620) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 13758980235) (lf 698139315229851656) (lf 13758980235) (lf 13758980235)) (node (lf 16175186128) (lf 972885280778911752) (lf 16175186128) (lf 16175186128)) (lf 878297596391964716)) (node (node (lf 127005338443943) (lf 95663149350958) (lf 127005338443943) (lf 127005338443943)) (node (lf 12544308434414017740820) (lf 1130517865209397262) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9408965512754617893054) (lf 972891878251429902) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 117660831105096)) (node (node (lf 1482805) (lf 9298122882434240004148) (lf 1482805) (lf 1482805)) (node (lf 6376054863) (lf 1130511269750145062) (lf 6376054863) (lf 6376054863)) (node (lf 3424565) (lf 14496743528) (lf 3424565) (lf 3424565)) (lf 7895981168451274506268)))) (node (node (node (node (lf 1335431) (lf 8264952078723155656732) (lf 1335431) (lf 1335431)) (node (lf 7986421811) (lf 1080976073640476736) (lf 7986421811) (lf 7986421811)) (node (lf 876645) (lf 108862053597232) (lf 876645) (lf 876645)) (node (lf 3227975) (lf 9076734923155465437220) (lf 3227975) (lf 3227975))) (node (node (lf 9887797112474035109892) (lf 1135006073419169844) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 106115624304824) (lf 9371954907919625748556) (lf 106115624304824) (lf 106115624304824)) (node (lf 9224444023324234301610) (lf 138004682965102) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 107213659275292) (lf 1062958370959196230) (lf 107213659275292) (lf 107213659275292))) (node (node (lf 1269899) (lf 918828887218683948) (lf 1269899) (lf 1269899)) (node (lf 130305886822541) (lf 1130533257969762312) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986896983) (lf 7231790286609372577804) (lf 7986896983) (lf 7986896983)) (lf 1008901984982138926)) (node (node (lf 15772000427) (lf 9298122879135705120814) (lf 15772000427) (lf 15772000427)) (node (lf 15034163414) (lf 118757658886164) (lf 15034163414) (lf 15034163414)) (node (lf 3293449) (lf 828743702276407316) (lf 3293449) (lf 3293449)) (lf 139651063988302))) (node (node (node (lf 4630683653) (lf 131951864905756) (lf 4630683653) (lf 4630683653)) (node (lf 417835) (lf 9298122889031309770816) (lf 417835) (lf 417835)) (node (lf 1990851) (lf 1130511270958104632) (lf 1990851) (lf 1990851)) (node (lf 3359063) (lf 9076861025044543668262) (lf 3359063) (lf 3359063))) (node (node (lf 9961593105863866925062) (lf 139649252048968) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1026932878448541828) (lf 1144052852273938510) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139104127590573) (lf 972854494452875272) (lf 139104127590573) (lf 139104127590573)) (node (lf 1008913529384468508) (lf 9076897092324469669996) (lf 1008913529384468508) (lf 1008913529384468508))) (node (node (lf 1843357) (lf 9298122878036193493036) (lf 1843357) (lf 1843357)) (node (lf 100949364644900102929432590) (lf 828747552983023628) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16510779576) (lf 972891878117212172) (lf 16510779576) (lf 16510779576)) (lf 1135006073083625524)) (node (node (lf 8707709974640019669132) (lf 918833285130944564) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728715) (lf 138001863852100) (lf 1728715) (lf 1728715)) (node (lf 3522845) (lf 90170020659236) (lf 3522845) (lf 3522845)) (lf 131956429316192))) (node (node (node (lf 4764803079) (lf 963856087936303132) (lf 4764803079) (lf 4764803079)) (node (lf 2056347) (lf 123151745400904) (lf 2056347) (lf 2056347)) (node (lf 16443547845) (lf 1062957274601717828) (lf 16443547845) (lf 16443547845)) (node (lf 3211625) (lf 130856380121136) (lf 3211625) (lf 3211625))) (node (node (lf 12013707411) (lf 138554572603516) (lf 12013707411) (lf 12013707411)) (node (lf 40136939708425) (lf 1135039062526099552) (lf 40136939708425) (lf 40136939708425)) (node (lf 140203773485231) (lf 7674584199774221926408) (lf 140203773485231) (lf 140203773485231)) (lf 13087604814)) (node (node (lf 99517145063557) (lf 9371756733043346669614) (lf 99517145063557) (lf 99517145063557)) (node (lf 5704933395) (lf 85222218645518) (lf 5704933395) (lf 5704933395)) (node (lf 1139548161054703836) (lf 7231862345302922264590) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 1135012670153392192)) (node (node (lf 1071961176664260750) (lf 963869282075787316) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8389369885) (lf 747687708499165220) (lf 8389369885) (lf 8389369885)) (node (lf 3309863) (lf 1098979474215436344) (lf 3309863) (lf 3309863)) (lf 963862689703706652))) (node (node (node (lf 4899020807) (lf 918828893258481708) (lf 4899020807) (lf 4899020807)) (node (lf 16980123837) (lf 139654083887176) (lf 16980123837) (lf 16980123837)) (node (lf 16577781959) (lf 1130534361642156102) (lf 16577781959) (lf 16577781959)) (node (lf 3187075) (lf 8781587035567761784900) (lf 3187075) (lf 3187075))) (node (node (lf 810733704834072708) (lf 9297969755648862617644) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 42336231399437) (lf 738675560167014408) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662547) (lf 972886380290555912) (lf 16443662547) (lf 16443662547)) (lf 107213927022636)) (node (node (lf 1035920284480454790) (lf 1144009971320029230) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1540295950055694418) (lf 1062934733740933134) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 8389402689) (lf 1071975468100337678) (lf 8389402689) (lf 8389402689)) (lf 139651063988296)) (node (node (lf 64324987297813) (lf 9371954894725486215220) (lf 64324987297813) (lf 64324987297813)) (node (lf 778319) (lf 1130517866820010022) (lf 778319) (lf 778319)) (node (lf 3424567) (lf 891802890870849572) (lf 3424567) (lf 3424567)) (lf 9371720694350722990108)))) (node (node (node (node (lf 1597579) (lf 864776895194464284) (lf 1597579) (lf 1597579)) (node (lf 170432221610034) (lf 963875879145553984) (lf 170432221610034) (lf 170432221610034)) (node (lf 1892581) (lf 14496784432) (lf 1892581) (lf 1892581)) (node (lf 3375437) (lf 882796790993518630) (lf 3375437) (lf 3375437))) (node (node (lf 13758472331) (lf 105564391243840) (lf 13758472331) (lf 13758472331)) (node (lf 1630403) (lf 117653516222542) (lf 1630403) (lf 1630403)) (node (lf 139104396091627) (lf 130852286480488) (lf 139104396091627) (lf 139104396091627)) (node (lf 864780749122306076) (lf 1062968273274765392) (lf 864780749122306076) (lf 864780749122306076))) (node (node (lf 1279072873654419468) (lf 1080976072298299436) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8707854109071898132620) (lf 1107970729612066824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880279) (lf 7674584201973245181964) (lf 16577880279) (lf 16577880279)) (lf 864790095440904244)) (node (node (lf 1417261) (lf 1135039059170656302) (lf 1417261) (lf 1417261)) (node (lf 1007711) (lf 1062934734143586324) (lf 1007711) (lf 1007711)) (node (lf 3244301) (lf 882786897804951572) (lf 3244301) (lf 3244301)) (lf 16107724884))) (node (node (node (lf 11074084997) (lf 918820091528314908) (lf 11074084997) (lf 11074084997)) (node (lf 1548459) (lf 9371954901322555981888) (lf 1548459) (lf 1548459)) (node (lf 7315726437) (lf 138003206307896) (lf 7315726437) (lf 7315726437)) (node (lf 3359067) (lf 936856480001851440) (lf 3359067) (lf 3359067))) (node (node (lf 9597722761) (lf 123156577386574) (lf 9597722761) (lf 9597722761)) (node (lf 47834058006599) (lf 131956428505172) (lf 47834058006599) (lf 47834058006599)) (node (lf 8855504637150434525356) (lf 675621317092999176) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1135014318951071772)) (node (node (lf 319523) (lf 9371954890327439704108) (lf 319523) (lf 319523)) (node (lf 53331750412365) (lf 1130512367516958732) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056315) (lf 118756651892748) (lf 2056315) (lf 2056315)) (lf 105564055601216)) (node (node (lf 26941189349391) (lf 1008905279020531764) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663131) (lf 138002669158480) (lf 1663131) (lf 1663131)) (node (lf 3473695) (lf 101165136543792) (lf 3473695) (lf 3473695)) (lf 1144037463741677664))) (node (node (node (lf 9597689991) (lf 1144000075715477532) (lf 9597689991) (lf 9597689991)) (node (lf 4362575917) (lf 117653516222536) (lf 4362575917) (lf 4362575917)) (node (lf 1892455) (lf 1098986071620747332) (lf 1892455) (lf 1892455)) (node (lf 3195245) (lf 7674737348549831868472) (lf 3195245) (lf 3195245))) (node (node (lf 1946329107) (lf 7527055302971760164908) (lf 1946329107) (lf 1946329107)) (node (lf 57729796874309) (lf 85221278965768) (lf 57729796874309) (lf 57729796874309)) (node (lf 1144046262788374702) (lf 936823494652854280) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 123158389915744)) (node (node (lf 125906229502117) (lf 864786791604420654) (lf 125906229502117) (lf 125906229502117)) (node (lf 64327135158341) (lf 85221681004558) (lf 64327135158341) (lf 64327135158341)) (node (lf 9335178535360133824700) (lf 7674593210272011567118) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 112155286896675)) (node (node (lf 167129056133164) (lf 1144013269854961716) (lf 167129056133164) (lf 167129056133164)) (node (lf 16980353229) (lf 1130512369127571492) (lf 16980353229) (lf 16980353229)) (node (lf 3506479) (lf 118760410366020) (lf 3506479) (lf 3506479)) (lf 1144006674798854172))) (node (node (node (lf 11342520453) (lf 95668786495534) (lf 11342520453) (lf 11342520453)) (node (lf 12684992669) (lf 1135019264605536332) (lf 12684992669) (lf 12684992669)) (node (lf 1621353597059760200) (lf 138003206504528) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3416479) (lf 1071975471724216388) (lf 3416479) (lf 3416479))) (node (node (lf 14362534034) (lf 864785692092792876) (lf 14362534034) (lf 14362534034)) (node (lf 59928551661581) (lf 137997836484616) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 936823496263729160) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 94568939372588)) (node (node (lf 101716168335497) (lf 1080976072432517166) (lf 101716168335497) (lf 101716168335497)) (node (lf 135804250415303) (lf 85222218694676) (lf 135804250415303) (lf 135804250415303)) (node (lf 3187075) (lf 82473304588308) (lf 3187075) (lf 3187075)) (lf 963882483530252364)) (node (node (lf 93091568007182266614972436) (lf 918839882200711232) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 17114587351) (lf 137999850209318) (lf 17114587351) (lf 17114587351)) (node (lf 3506491) (lf 7305793448880598712356) (lf 3506491) (lf 3506491)) (lf 783712102706954268))))) (node (node (node (node (node (lf 1106053) (lf 9371729701549977747484) (lf 1106053) (lf 1106053)) (node (lf 134702322458773) (lf 131954280824896) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101321433) (lf 1130537658029604902) (lf 15101321433) (lf 15101321433)) (node (lf 3522881) (lf 972886382169604132) (lf 3522881) (lf 3522881))) (node (node (lf 13624254603) (lf 1135002774884286510) (lf 13624254603) (lf 13624254603)) (node (lf 17114325167) (lf 1135019264605585484) (lf 17114325167) (lf 17114325167)) (node (lf 197919140249672) (lf 1130534362313244752) (lf 197919140249672) (lf 197919140249672)) (node (lf 3383707) (lf 936857581124190278) (lf 3383707) (lf 3383707))) (node (node (lf 153935386148872) (lf 9371810775139363586092) (lf 153935386148872) (lf 153935386148872)) (node (lf 130306155323595) (lf 936833943771676680) (lf 130306155323595) (lf 130306155323595)) (node (lf 16980549875) (lf 1071975467697684488) (lf 16980549875) (lf 16980549875)) (lf 1135001675037114412)) (node (node (lf 828755251310133384) (lf 131953072914478) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 9076798002144061571270) (lf 85222083657748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3449251) (lf 118757323341844) (lf 3449251) (lf 3449251)) (lf 1135019269370642508))) (node (node (node (lf 872488965) (lf 9298023790048298139676) (lf 872488965) (lf 872488965)) (node (lf 532537) (lf 963875879145603136) (lf 532537) (lf 532537)) (node (lf 1925351) (lf 130852286480432) (lf 1925351) (lf 1925351)) (node (lf 3178833) (lf 972885282792177702) (lf 3178833) (lf 3178833))) (node (node (lf 13758603405) (lf 112161460944968) (lf 13758603405) (lf 13758603405)) (node (lf 46734143692805) (lf 131955757334606) (lf 46734143692805) (lf 46734143692805)) (node (lf 139104396091621) (lf 1071986464089030764) (lf 139104396091621) (lf 139104396091621)) (node (lf 918841536836894748) (lf 1107999865462128720) (lf 918841536836894748) (lf 918841536836894748))) (node (node (lf 8117414155484147122316) (lf 1144008871808450604) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535523106831) (lf 85222218629132) (lf 44535523106831) (lf 44535523106831)) (node (lf 140204310323415) (lf 8707691942095406694412) (lf 140204310323415) (lf 140204310323415)) (lf 918841538447507508)) (node (node (lf 59926403915789) (lf 864790089736650804) (lf 59926403915789) (lf 59926403915789)) (node (lf 1810635) (lf 91269868208166) (lf 1810635) (lf 1810635)) (node (lf 3408153) (lf 118757188763668) (lf 3408153) (lf 3408153)) (lf 1008923977362178134))) (node (node (node (lf 11074183301) (lf 9371864809538799108124) (lf 11074183301) (lf 11074183301)) (node (lf 1564827) (lf 112155823800392) (lf 1564827) (lf 1564827)) (node (lf 7315693605) (lf 1130512371275055172) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 1062958370958917680) (lf 3318163) (lf 3318163))) (node (node (lf 1712271) (lf 16107503700) (lf 1712271) (lf 1712271)) (node (lf 126458200121538) (lf 1144052852273938516) (lf 126458200121538) (lf 126458200121538)) (node (lf 69826438094895) (lf 666607518621007880) (lf 69826438094895) (lf 69826438094895)) (lf 107214062026798)) (node (node (lf 1351717) (lf 810743595270570030) (lf 1351717) (lf 1351717)) (node (lf 1513262256791060552) (lf 1062934733606715404) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2072827) (lf 738672811790598158) (lf 2072827) (lf 2072827)) (lf 107215269298240)) (node (node (lf 61026049777679) (lf 918833285667848244) (lf 61026049777679) (lf 61026049777679)) (node (lf 8389402717) (lf 16845553768) (lf 8389402717) (lf 8389402717)) (node (lf 3227941) (lf 10067181616) (lf 3227941) (lf 3227941)) (lf 774711505353801756))) (node (node (node (lf 11208351879) (lf 9298167905236374257692) (lf 11208351879) (lf 11208351879)) (node (lf 8389107765) (lf 1008923970718318664) (lf 8389107765) (lf 8389107765)) (node (lf 7449927751) (lf 118760544624710) (lf 7449927751) (lf 7449927751)) (node (lf 3285391) (lf 972886384317087812) (lf 3285391) (lf 3285391))) (node (node (lf 46732801187861) (lf 7084360466799689891884) (lf 46732801187861) (lf 46732801187861)) (node (lf 5302231115) (lf 1130480481410842632) (lf 5302231115) (lf 5302231115)) (node (lf 16175186156) (lf 828737105206640648) (lf 16175186156) (lf 16175186156)) (lf 139649252352126)) (node (node (lf 1368103) (lf 9371810776238875213870) (lf 1368103) (lf 1368103)) (node (lf 12544308438262509879364) (lf 891797947900542990) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1148555360443678910) (lf 972885281181564942) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 10939433032)) (node (node (lf 12148170899) (lf 1144013269855010868) (lf 12148170899) (lf 12148170899)) (node (lf 6510338127) (lf 91269867372582) (lf 6510338127) (lf 6510338127)) (node (lf 3326257) (lf 118761215672400) (lf 3326257) (lf 3326257)) (lf 7527046286976412385308)))) (node (node (node (node (lf 1597573) (lf 810733700068573212) (lf 1597573) (lf 1597573)) (node (lf 9002839869819446395028) (lf 918839882737614912) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272273) (lf 138001057775664) (lf 15101272273) (lf 15101272273)) (node (lf 3293509) (lf 936838889426518052) (lf 3293509) (lf 3293509))) (node (node (lf 42333143932933) (lf 98967321477172) (lf 42333143932933) (lf 42333143932933)) (node (lf 1441187618913452080) (lf 9371909871923351961676) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 15906726091) (lf 129756868862060) (lf 15906726091) (lf 15906726091)) (node (lf 3211649) (lf 118760544206918) (lf 3211649) (lf 3211649))) (node (node (lf 153935386148872) (lf 131952938647596) (lf 153935386148872) (lf 153935386148872)) (node (lf 114912724033677) (lf 85221278810120) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443547829) (lf 9076861008551869251592) (lf 16443547829) (lf 16443547829)) (lf 918841538044854318)) (node (node (lf 3154485291) (lf 1144009971320127534) (lf 3154485291) (lf 3154485291)) (node (lf 9076798002144061472918) (lf 1130512368053829652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3178761) (lf 1071938082557001748) (lf 3178761) (lf 3178761)) (lf 123158389325902))) (node (node (node (lf 2483134469) (lf 85767544700956) (lf 2483134469) (lf 2483134469)) (node (lf 12416622761) (lf 1144019866924777536) (lf 12416622761) (lf 12416622761)) (node (lf 1990891) (lf 135250333057072) (lf 1990891) (lf 1990891)) (node (lf 3424597) (lf 8781587019075087368230) (lf 3424597) (lf 3424597))) (node (node (lf 7527046286980775231620) (lf 123156577386568) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97926681115943859833552900) (lf 1144037459110920270) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104396091565) (lf 1108015258960576620) (lf 139104396091565) (lf 139104396091565)) (node (lf 107212853379100) (lf 1108015265201700972) (lf 107212853379100) (lf 107212853379100))) (node (node (lf 19193905166) (lf 1135001672419541036) (lf 19193905166) (lf 19193905166)) (node (lf 100949364644900102929465414) (lf 1130494775330652172) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16577667257) (lf 7674737324360576057356) (lf 16577667257) (lf 16577667257)) (lf 1008905283517022260)) (node (node (lf 1062952877763674276) (lf 1080969475765305396) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1827019) (lf 101165137092664) (lf 1827019) (lf 1827019)) (node (lf 3440925) (lf 882795696984981540) (lf 3440925) (lf 3440925)) (lf 1144031964036055126))) (node (node (node (lf 1105927) (lf 131951864954908) (lf 1105927) (lf 1105927)) (node (lf 2056371) (lf 1135019264605519944) (lf 2056371) (lf 2056371)) (node (lf 16443613413) (lf 138003206406212) (lf 16443613413) (lf 16443613413)) (node (lf 3539297) (lf 1071971067906097200) (lf 3539297) (lf 3539297))) (node (node (lf 1712265) (lf 131956429095008) (lf 1712265) (lf 1712265)) (node (lf 1035945575395639430) (lf 1135039061855010902) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 140203907735783) (lf 118757323243528) (lf 140203907735783) (lf 140203907735783)) (lf 11275624520)) (node (node (lf 99517413531813) (lf 8264952088618760306734) (lf 99517413531813) (lf 99517413531813)) (node (lf 16175079633) (lf 1130537656284774412) (lf 16175079633) (lf 16175079633)) (node (lf 2072701) (lf 891795199121473550) (lf 2072701) (lf 2072701)) (lf 1008913531800387648)) (node (node (lf 855780147877691534) (lf 9298077846437966217268) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6241820701) (lf 138004682424430) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 118759605059640) (lf 3162407) (lf 3162407)) (lf 92369446305820))) (node (node (node (lf 13356032135) (lf 9372080982320913285148) (lf 13356032135) (lf 13356032135)) (node (lf 12953559221) (lf 1135030259721961544) (lf 12953559221) (lf 12953559221)) (node (lf 16577847527) (lf 1062958374113345606) (lf 16577847527) (lf 16577847527)) (node (lf 3309941) (lf 972891881875308612) (lf 3309941) (lf 3309941))) (node (node (lf 85771907383428) (lf 7896017206044386557996) (lf 85771907383428) (lf 85771907383428)) (node (lf 15772246155) (lf 1130484879457419272) (lf 15772246155) (lf 15772246155)) (node (lf 16175169744) (lf 882780300735184904) (lf 16175169744) (lf 16175169744)) (lf 864785697394393132)) (node (node (lf 127004935774343) (lf 1008901980485648430) (lf 127004935774343) (lf 127004935774343)) (node (lf 12544308438262509764628) (lf 118757658837006) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8523849825) (lf 936826794798612494) (lf 8523849825) (lf 8523849825)) (lf 123158389325896)) (node (node (lf 31339638464533) (lf 9371909858729212428340) (lf 31339638464533) (lf 31339638464533)) (node (lf 8523604055) (lf 891803996086911014) (lf 8523604055) (lf 8523604055)) (node (lf 3506485) (lf 129752439292008) (lf 3506485) (lf 3506485)) (lf 8264916049926136627228)))) (node (node (node (node (lf 1597575) (lf 1080962877084827676) (lf 1597575) (lf 1597575)) (node (lf 7986421799) (lf 9298077853035035983936) (lf 7986421799) (lf 7986421799)) (node (lf 876647) (lf 138001997414448) (lf 876647) (lf 876647)) (node (lf 3293511) (lf 118758262505508) (lf 3293511) (lf 3293511))) (node (node (lf 9887797121270128132100) (lf 1144013272673927220) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 565315) (lf 1135039061183922252) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 138005219836022) (lf 1941613) (lf 1941613)) (node (lf 783715955829489692) (lf 1098987168515031110) (lf 783715955829489692) (lf 783715955829489692))) (node (node (lf 1286173) (lf 918828887621337132) (lf 1286173) (lf 1286173)) (node (lf 8707854109071898132676) (lf 1071941932593037320) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523800679) (lf 7674512144379207122956) (lf 8523800679) (lf 8523800679)) (lf 1008913530592428078)) (node (node (lf 11745452171) (lf 1080987067548958766) (lf 11745452171) (lf 11745452171)) (node (lf 778333) (lf 138003206012948) (lf 778333) (lf 778333)) (node (lf 3326217) (lf 7305793440084505690132) (lf 3326217) (lf 3326217)) (lf 117658683621460))) (node (node (node (lf 4630814725) (lf 1134992876326420508) (lf 4630814725) (lf 4630814725)) (node (lf 1414197357230571562) (lf 9371909865326282195008) (lf 1414197357230571562) (lf 1414197357230571562)) (node (lf 1990819) (lf 891813891691561016) (lf 1990819) (lf 1990819)) (node (lf 3424599) (lf 882806686598234160) (lf 3424599) (lf 3424599))) (node (node (lf 11745222795) (lf 1008918477992099916) (lf 11745222795) (lf 11745222795)) (node (lf 125357547602052) (lf 131955757334612) (lf 125357547602052) (lf 125357547602052)) (node (lf 139104127393965) (lf 630578721601978376) (lf 139104127393965) (lf 139104127393965)) (lf 131952335355932)) (node (node (lf 1843393) (lf 9371909854331165917228) (lf 1843393) (lf 1843393)) (node (lf 100949364644899552838074382) (lf 882790748511567884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 135256306548920) (lf 936825695286984716) (lf 135256306548920) (lf 135256306548920)) (lf 1135014320561684532)) (node (node (lf 1062952877763625100) (lf 98961281581108) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 2056403) (lf 108862054252614) (lf 2056403) (lf 2056403)) (node (lf 3359007) (lf 91269531828262) (lf 3359007) (lf 3359007)) (lf 1135030262339436640))) (node (node (node (lf 2617368583) (lf 1008892084881096732) (lf 2617368583) (lf 2617368583)) (node (lf 9224227824150015983770) (lf 16106766408) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443547813) (lf 1130533261996294212) (lf 16443547813) (lf 16443547813)) (node (lf 3228009) (lf 1108015258624950320) (lf 3228009) (lf 3228009))) (node (node (lf 14161191059) (lf 139654084231294) (lf 14161191059) (lf 14161191059)) (node (lf 57729796874311) (lf 1144046261780856928) (lf 57729796874311) (lf 57729796874311)) (node (lf 140203773452463) (lf 972867688592605192) (lf 140203773452463) (lf 140203773452463)) (lf 11275624532)) (node (node (lf 125906229469349) (lf 864786790799114286) (lf 125906229469349) (lf 125906229469349)) (node (lf 16309215443) (lf 738675560569667598) (lf 16309215443) (lf 16309215443)) (node (lf 1139548161054703804) (lf 7674584203072756809742) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 1135014321366990912)) (node (node (lf 1071961176664227982) (lf 1008905279020580916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101305037) (lf 90170355744804) (lf 15101305037) (lf 15101305037)) (node (lf 3326247) (lf 1107986673470193720) (lf 3326247) (lf 3326247)) (lf 1008898685977493532))) (node (node (node (lf 4899020805) (lf 94569274916908) (lf 4899020805) (lf 4899020805)) (node (lf 12685058221) (lf 1144052852273938504) (lf 12685058221) (lf 12685058221)) (node (lf 16577781927) (lf 1098987171132375110) (lf 16577781927) (lf 16577781927)) (node (lf 3219847) (lf 9002947964452679057476) (lf 3219847) (lf 3219847))) (node (node (lf 98966516703364) (lf 9371756731943835041836) (lf 98966516703364) (lf 98966516703364)) (node (lf 59928820162629) (lf 747682759421771784) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443662515) (lf 891787499989942280) (lf 16443662515) (lf 16443662515)) (lf 918828887084204067)) (node (node (lf 1035923583015338118) (lf 918829986730311726) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1540295950055694406) (lf 1071941932995690510) (lf 1540295950055694406) (lf 1540295950055694406)) (node (lf 211114689265760) (lf 9076861011850404134926) (lf 211114689265760) (lf 211114689265760)) (lf 112163272900684)) (node (node (lf 93089501971846011145191444) (lf 1135039059573309492) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1040479) (lf 118758397141030) (lf 1040479) (lf 1040479)) (node (lf 3506487) (lf 936838887815643172) (lf 3506487) (lf 3506487)) (lf 7084333436405832597532)))) (node (node (node (node (lf 1335443) (lf 7527136358968959959068) (lf 1335443) (lf 1335443)) (node (lf 170432221610022) (lf 1008911876090347584) (lf 170432221610022) (lf 170432221610022)) (node (lf 1925349) (lf 10402725936) (lf 1925349) (lf 1925349)) (node (lf 3391821) (lf 936839987327270950) (lf 3391821) (lf 3391821))) (node (node (lf 10537246853) (lf 963875884648546368) (lf 10537246853) (lf 10537246853)) (node (lf 1663171) (lf 16106815566) (lf 1663171) (lf 1663171)) (node (lf 132507057873101) (lf 138004682096744) (lf 132507057873101) (lf 132507057873101)) (node (lf 878307490923020316) (lf 1071975472529522768) (lf 878307490923020316) (lf 878307490923020316))) (node (node (lf 1279072875734867988) (lf 9371864818334892130348) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 8707854107422429315212) (lf 698136016963354636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114783975) (lf 972867688861040652) (lf 17114783975) (lf 17114783975)) (lf 878307492533633076)) (node (node (lf 26941055131685) (lf 1144046258425413678) (lf 26941055131685) (lf 26941055131685)) (node (lf 680011) (lf 1130533258775068692) (lf 680011) (lf 680011)) (node (lf 3162383) (lf 7674737328758622568468) (lf 3162383) (lf 3162383)) (lf 138549404860500))) (node (node (node (lf 13221568645) (lf 7896125283639350624284) (lf 13221568645) (lf 13221568645)) (node (lf 1548443) (lf 1135039060378615872) (lf 1548443) (lf 1548443)) (node (lf 7852597349) (lf 101165472481336) (lf 7852597349) (lf 7852597349)) (node (lf 3391835) (lf 118760409694256) (lf 3391835) (lf 3391835))) (node (node (lf 1171597) (lf 16107503694) (lf 1171597) (lf 1171597)) (node (lf 98531217785703672605851654) (lf 1135030259721961556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9298240007368015970476) (lf 7231790284410349322248) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 1144003926019784732)) (node (node (lf 1351843) (lf 1135039059036438572) (lf 1351843) (lf 1351843)) (node (lf 53331750412361) (lf 936833944040112140) (lf 53331750412361) (lf 53331750412361)) (node (lf 1024123) (lf 1062968268711362572) (lf 1024123) (lf 1024123)) (lf 107215269199936)) (node (node (lf 26941189316623) (lf 131953475518516) (lf 26941189316623) (lf 26941189316623)) (node (lf 9224371956932425629850) (lf 14496784534) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490079) (lf 107762206408752) (lf 3490079) (lf 3490079)) (lf 138554572562556))) (node (node (node (lf 10134560903) (lf 1080981568782778396) (lf 10134560903) (lf 10134560903)) (node (lf 4362575901) (lf 123151745450056) (lf 4362575901) (lf 4362575901)) (node (lf 7449944167) (lf 1130537660042870852) (lf 7449944167) (lf 7449944167)) (node (lf 3244397) (lf 891813888269008952) (lf 3244397) (lf 3244397))) (node (node (lf 46731190509587) (lf 783720898397323308) (lf 46731190509587) (lf 46731190509587)) (node (lf 44535120437257) (lf 90170356359204) (lf 44535120437257) (lf 44535120437257)) (node (lf 1144046262788341934) (lf 118756382998536) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 16107503779)) (node (node (lf 8412526040113757855906) (lf 7896071250339426730030) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 46734814781461) (lf 137998239137806) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089087) (lf 972868788506902542) (lf 2089087) (lf 2089087)) (lf 112161125400648)) (node (node (lf 167130062790702) (lf 963869282075836468) (lf 167130062790702) (lf 167130062790702)) (node (lf 14832738461) (lf 118758262923300) (lf 14832738461) (lf 14832738461)) (node (lf 3178801) (lf 107762206703684) (lf 3178801) (lf 3178801)) (lf 6420241642551826022428))) (node (node (node (lf 92368171745412) (lf 918829992770109486) (lf 92368171745412) (lf 92368171745412)) (node (lf 16980091053) (lf 1144026463994495052) (lf 16980091053) (lf 16980091053)) (node (lf 197919140266084) (lf 114359612014672) (lf 197919140266084) (lf 197919140266084)) (node (lf 3441021) (lf 1062957271447568452) (lf 3441021) (lf 3441021))) (node (node (lf 117657878806662) (lf 7896071249239915102252) (lf 117657878806662) (lf 117657878806662)) (node (lf 100344827939109294114947140) (lf 882790748243132424) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007157) (lf 8707800026287440527368) (lf 2007157) (lf 2007157)) (lf 107213927071788)) (node (node (lf 101716168319113) (lf 9298077843139431333934) (lf 101716168319113) (lf 101716168319113)) (node (lf 119311441649815) (lf 82473305202708) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195139) (lf 828744804740825108) (lf 3195139) (lf 3195139)) (lf 1008918477656555596)) (node (node (lf 134702322573461) (lf 105558351347776) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843297) (lf 1062940781927301158) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 7674728330355460833316) (lf 3350935) (lf 3350935)) (lf 7895990175650529263644))))) (node (node (node (node (node (lf 1138821) (lf 7084360458003596869660) (lf 1138821) (lf 1138821)) (node (lf 6936804533563976614036) (lf 1135012667535720512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101321425) (lf 1130538757541249062) (lf 15101321425) (lf 15101321425)) (node (lf 3547567) (lf 891802893152731172) (lf 3547567) (lf 3547567))) (node (node (lf 7453250302387237781643) (lf 1144009974139043886) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 139650863194286) (lf 1144026463994544204) (lf 139650863194286) (lf 139650863194286)) (node (lf 7449976939) (lf 1130537660848177232) (lf 7449976939) (lf 7449976939)) (node (lf 3441023) (lf 8707800060372300988486) (lf 3441023) (lf 3441023))) (node (node (lf 18790645768) (lf 918828887084433452) (lf 18790645768) (lf 18790645768)) (node (lf 130305886871749) (lf 1130517864806744072) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662517) (lf 1062924286098735112) (lf 16443662517) (lf 16443662517)) (lf 1135014320024813612)) (node (node (lf 101166412513416) (lf 1008901980485746734) (lf 101166412513416) (lf 101166412513416)) (node (lf 8191327264458147414166) (lf 882790749048438804) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3482023) (lf 82473305047060) (lf 3482023) (lf 3482023)) (lf 1144026468625399884))) (node (node (node (lf 1409359877) (lf 9371810766343270563868) (lf 1409359877) (lf 1409359877)) (node (lf 4362543157) (lf 1008911876090396736) (lf 4362543157) (lf 4362543157)) (node (lf 1990887) (lf 138004682096688) (lf 1990887) (lf 1990887)) (node (lf 3211601) (lf 7674737338654227218470) (lf 3211601) (lf 3211601))) (node (node (lf 13758734477) (lf 11274928200) (lf 13758734477) (lf 13758734477)) (node (lf 97926090784102505085681668) (lf 1135024762163740750) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132507057823949) (lf 1130534364192292972) (lf 132507057823949) (lf 132507057823949)) (node (lf 89620667285532) (lf 9076861048134287851600) (lf 89620667285532) (lf 89620667285532))) (node (node (lf 2342926) (lf 963864884029325356) (lf 2342926) (lf 2342926)) (node (lf 61028331806735) (lf 137998776762380) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144050111280365782) (lf 7674728317161321299980) (lf 1144050111280365782) (lf 1144050111280365782)) (lf 98966985883700)) (node (node (lf 90673421238059478307651596) (lf 864790090139303988) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 2056413) (lf 137999850586150) (lf 2056413) (lf 2056413)) (node (lf 3424537) (lf 9076861015148939018260) (lf 3424537) (lf 3424537)) (lf 131955757965398))) (node (node (node (lf 13221666949) (lf 85767544750108) (lf 13221666949) (lf 13221666949)) (node (lf 2056383) (lf 963882476215304264) (lf 2056383) (lf 2056383)) (node (lf 7852564549) (lf 936856485035114564) (lf 7852564549) (lf 7852564549)) (node (lf 3375457) (lf 118761215098928) (lf 3375457) (lf 3375457))) (node (node (lf 1155209) (lf 1008923975550238806) (lf 1155209) (lf 1155209)) (node (lf 117661100425350) (lf 1080987070233313366) (lf 117661100425350) (lf 117661100425350)) (node (lf 13503516619794991923246) (lf 882787999464062984) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 98967322124340)) (node (node (lf 10773132750418740527108) (lf 7527082325669036064814) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 132506252353741) (lf 1071941932861472780) (lf 132506252353741) (lf 132506252353741)) (node (lf 2089211) (lf 747680011045355534) (lf 2089211) (lf 2089211)) (lf 963875884313002048)) (node (node (lf 11142328842871013457934) (lf 7896125296833490157620) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 6510321693) (lf 129752775180396) (lf 6510321693) (lf 6510321693)) (node (lf 3260709) (lf 130851950936112) (lf 3260709) (lf 3260709)) (lf 783718704608559132))) (node (node (node (lf 13355835527) (lf 9371954881531346681884) (lf 13355835527) (lf 13355835527)) (node (lf 4094009373) (lf 131955757334600) (lf 4094009373) (lf 4094009373)) (node (lf 7449927719) (lf 138003206422598) (lf 7449927719) (lf 7449927719)) (node (lf 3482023) (lf 891820485338775620) (lf 3482023) (lf 3482023))) (node (node (lf 99516339626131) (lf 810742495758942252) (lf 99516339626131) (lf 99516339626131)) (node (lf 99740291179273090748661770) (lf 698136016694919176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507124990160) (lf 7305793433487435923464) (lf 132507124990160) (lf 132507124990160)) (lf 139651064332414)) (node (node (lf 10847144907794593103878) (lf 918829986596061230) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12544200348022960848916) (lf 1130512367651176462) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1148555360443547838) (lf 7674737325460087685134) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 13086916680)) (node (node (lf 16308936883) (lf 8265105214304626065460) (lf 16308936883) (lf 16308936883)) (node (lf 8523620447) (lf 137999849750566) (lf 8523620447) (lf 8523620447)) (node (lf 3375413) (lf 114359276470352) (lf 3375413) (lf 3375413)) (lf 774704903049543708)))) (node (node (node (node (lf 1138823) (lf 810733700471226396) (lf 1138823) (lf 1138823)) (node (lf 9002857884217955877012) (lf 7896125303430559924288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1013431976714764496) (lf 107762541953072) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3342661) (lf 8781587017975575740452) (lf 3342661) (lf 3342661))) (node (node (lf 42334217805837) (lf 963869287578779700) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953575609) (lf 1080987069562224716) (lf 12953575609) (lf 12953575609)) (node (lf 15906726059) (lf 138004548747372) (lf 15906726059) (lf 15906726059)) (node (lf 3342721) (lf 1062968272603676742) (lf 3342721) (lf 3342721))) (node (node (lf 1286299) (lf 1135001672419442732) (lf 1286299) (lf 1286299)) (node (lf 130306155323533) (lf 137997836943368) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135041812513980596) (lf 6051171644292049518604) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 95668451000366)) (node (node (lf 11745468587) (lf 8265105211006091182126) (lf 11745468587) (lf 11745468587)) (node (lf 9076798001593970114710) (lf 936833944576983060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211529) (lf 7305739396888977145876) (lf 3211529) (lf 3211529)) (lf 16107724878))) (node (node (node (lf 4630618117) (lf 963856087936204828) (lf 4630618117) (lf 4630618117)) (node (lf 12953526441) (lf 8265105220901695832128) (lf 12953526441) (lf 12953526441)) (node (lf 1925315) (lf 138005219033136) (lf 1925315) (lf 1925315)) (node (lf 3490133) (lf 118758396723238) (lf 3490133) (lf 3490133))) (node (node (lf 1171471) (lf 16107503688) (lf 1171471) (lf 1171471)) (node (lf 125358017388738) (lf 138554572243022) (lf 125358017388738) (lf 125358017388738)) (node (lf 132507057627309) (lf 1130537662861443182) (lf 132507057627309) (lf 132507057627309)) (node (lf 963859940924637212) (lf 1108015258624950376) (lf 963859940924637212) (lf 963859940924637212))) (node (node (lf 19193905166) (lf 8265105209906579554348) (lf 19193905166) (lf 19193905166)) (node (lf 100948774286038799349235726) (lf 85221546786828) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443449529) (lf 972886380558991372) (lf 16443449529) (lf 16443449529)) (lf 1008913530995081268)) (node (node (lf 1062944631225090188) (lf 9298023803242437673012) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 2056415) (lf 138001058545720) (lf 2056415) (lf 2056415)) (node (lf 3473693) (lf 891802896239738916) (lf 3473693) (lf 3473693)) (lf 1144031966183538774))) (node (node (node (lf 1006706695) (lf 1134992876326469660) (lf 1006706695) (lf 1006706695)) (node (lf 1400987) (lf 1144026463994478664) (lf 1400987) (lf 1400987)) (node (lf 15906676933) (lf 107762542248004) (lf 15906676933) (lf 15906676933)) (node (lf 3162467) (lf 14496366640) (lf 3162467) (lf 3162467))) (node (node (lf 114358739894408) (lf 1135030262674980960) (lf 114358739894408) (lf 114358739894408)) (node (lf 44535120453701) (lf 1144046261109768278) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192058031) (lf 82472499740680) (lf 132507192058031) (lf 132507192058031)) (lf 13087604808)) (node (node (lf 95119098552453) (lf 1080962878292787246) (lf 95119098552453) (lf 95119098552453)) (node (lf 1728595) (lf 1107970729880502284) (lf 1728595) (lf 1728595)) (node (lf 8389566573) (lf 1071939184216621070) (lf 8389566573) (lf 8389566573)) (lf 131954281570368)) (node (node (lf 1071961176664260774) (lf 9371864822732938641460) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8389369933) (lf 138005085077620) (lf 8389369933) (lf 8389369933)) (node (lf 3211559) (lf 101165136937016) (lf 3211559) (lf 3211559)) (lf 92369446354972))) (node (node (node (lf 7305658333200028598407) (lf 783720904437121068) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953559213) (lf 1144037459110920264) (lf 12953559213) (lf 12953559213)) (node (lf 16040911047) (lf 1130533262130511942) (lf 16040911047) (lf 16040911047)) (node (lf 3252619) (lf 936856481612562500) (lf 3252619) (lf 3252619))) (node (node (lf 98966516703378) (lf 8264952087519248678956) (lf 98966516703378) (lf 98966516703378)) (node (lf 1053954476615417994) (lf 85222218596360) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986913395) (lf 8707745983091911983112) (lf 7986913395) (lf 7986913395)) (lf 878307491996762156)) (node (node (lf 1035923583082487970) (lf 131953072865326) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 1761367) (lf 85221681463310) (lf 1761367) (lf 1761367)) (node (lf 8523849793) (lf 8781587005880947834894) (lf 8523849793) (lf 8523849793)) (lf 16107724872)) (node (node (lf 64325255864357) (lf 1080987067951611956) (lf 64325255864357) (lf 64325255864357)) (node (lf 778327) (lf 1130512369261789222) (lf 778327) (lf 778327)) (node (lf 3359031) (lf 1108015260772515948) (lf 3359031) (lf 3359031)) (lf 1080958479038251036)))) (node (node (node (node (lf 1204363) (lf 9297969746852769595420) (lf 1204363) (lf 1204363)) (node (lf 7986372647) (lf 9371864829330008408128) (lf 7986372647) (lf 7986372647)) (node (lf 942183) (lf 114359611818032) (lf 942183) (lf 942183)) (node (lf 3342663) (lf 1062968270321975332) (lf 3342663) (lf 3342663))) (node (node (lf 10537246859) (lf 105564391145536) (lf 10537246859) (lf 10537246859)) (node (lf 581699) (lf 1144046260438679628) (lf 581699) (lf 581699)) (node (lf 68726792233005) (lf 129752774836328) (lf 68726792233005) (lf 68726792233005)) (node (lf 878297595318222876) (lf 9076861042636729712710) (lf 878297595318222876) (lf 878297595318222876))) (node (node (lf 51129237020685) (lf 7896125292435443646508) (lf 51129237020685) (lf 51129237020685)) (node (lf 8117504253868195217548) (lf 1130534357481406472) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523800663) (lf 6789140486433576091660) (lf 8523800663) (lf 8523800663)) (lf 1135002774548742190)) (node (node (lf 15772016811) (lf 9298167915131978907694) (lf 15772016811) (lf 15772016811)) (node (lf 761939) (lf 85222084116500) (lf 761939) (lf 761939)) (node (lf 3178765) (lf 7674728321559367811092) (lf 3178765) (lf 3178765)) (lf 123158389325908))) (node (node (node (lf 9463472261) (lf 1144000075715379228) (lf 9463472261) (lf 9463472261)) (node (lf 1564861) (lf 1080987068756918336) (lf 1564861) (lf 1564861)) (node (lf 8929278100447367282850) (lf 1130512370469748792) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490135) (lf 936849882931986480) (lf 3490135) (lf 3490135))) (node (node (lf 11745222791) (lf 131955086917708) (lf 11745222791) (lf 11745222791)) (node (lf 1026932878448541828) (lf 1135024762163740756) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9298240007368016167116) (lf 7674485120582419595272) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 131954482839580)) (node (node (lf 15033958556) (lf 1080987067414741036) (lf 15033958556) (lf 15033958556)) (node (lf 1712209) (lf 1130511268005314572) (lf 1712209) (lf 1712209)) (node (lf 16510550200) (lf 8707800028486463782924) (lf 16510550200) (lf 16510550200)) (lf 1144013272338382900)) (node (node (lf 1433647) (lf 98961684234292) (lf 1433647) (lf 1433647)) (node (lf 1728667) (lf 138001998069830) (lf 1728667) (lf 1728667)) (node (lf 3408159) (lf 118758397100070) (lf 3408159) (lf 3408159)) (lf 1135030264486920288))) (node (node (node (lf 4764852231) (lf 131951865004060) (lf 4764852231) (lf 4764852231)) (node (lf 1548349) (lf 138546787237960) (lf 1548349) (lf 1548349)) (node (lf 15369543845) (lf 1071964473856475204) (lf 15369543845) (lf 15369543845)) (node (lf 3309929) (lf 7305793459875714990136) (lf 3309929) (lf 3309929))) (node (node (lf 7748434236364146507923) (lf 1144052855092527228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 44535120453641) (lf 9372081019704308629600) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144046262788374758) (lf 972868788104249352) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 117660831776854)) (node (node (lf 125905424130181) (lf 7527136368864564609070) (lf 125905424130181) (lf 125905424130181)) (node (lf 14430134419) (lf 747682759824424974) (lf 14430134419) (lf 14430134419)) (node (lf 1139548161054572732) (lf 972867688995258382) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 1144019869408149568)) (node (node (lf 35737416622125) (lf 131953475567668) (lf 35737416622125) (lf 35737416622125)) (node (lf 16980386013) (lf 882795697320525860) (lf 16980386013) (lf 16980386013)) (node (lf 3375405) (lf 891820488425783364) (lf 3375405) (lf 3375405)) (lf 131952670900252))) (node (node (node (lf 1188989884648439812) (lf 1008900885806055468) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12685058205) (lf 112155823816780) (lf 12685058205) (lf 12685058205)) (node (lf 15503777959) (lf 1130537660177088582) (lf 15503777959) (lf 15503777959)) (node (lf 3375485) (lf 118760409989188) (lf 3375485) (lf 3375485))) (node (node (lf 10134634630) (lf 864785691287486508) (lf 10134634630) (lf 10134634630)) (node (lf 44535388872717) (lf 1130494775062216712) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577880275) (lf 8707754990291166740488) (lf 16577880275) (lf 16577880275)) (lf 918828892922937388)) (node (node (lf 101716168335525) (lf 918829987132964910) (lf 101716168335525) (lf 101716168335525)) (node (lf 119311441748167) (lf 1130534357884059662) (lf 119311441748167) (lf 119311441748167)) (node (lf 211114554818624) (lf 738672812193251348) (lf 211114554818624) (lf 211114554818624)) (lf 112161125466188)) (node (node (lf 93091568025198314593337380) (lf 1144046258828066868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101321431) (lf 138003206160422) (lf 15101321431) (lf 15101321431)) (node (lf 3359035) (lf 118758262046756) (lf 3359035) (lf 3359035)) (lf 783712101901647900)))) (node (node (node (node (lf 1597587) (lf 864776895999770652) (lf 1597587) (lf 1597587)) (node (lf 1515577) (lf 131954280874048) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 16845176880) (lf 1990885) (lf 1990885)) (node (lf 3457357) (lf 118758396264486) (lf 3457357) (lf 3457357))) (node (node (lf 11610988677) (lf 1008911880922333248) (lf 11610988677) (lf 11610988677)) (node (lf 1728707) (lf 138546787287118) (lf 1728707) (lf 1728707)) (node (lf 132507057873069) (lf 134150821412968) (lf 132507057873069) (lf 132507057873069)) (node (lf 89620667236380) (lf 1062963868517335120) (lf 89620667236380) (lf 89620667236380))) (node (node (lf 1279072875734867980) (lf 1008900880974069804) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 8707854109071898083468) (lf 1130481581190922252) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114783959) (lf 891789696731316236) (lf 17114783959) (lf 17114783959)) (lf 98966985834548)) (node (node (lf 26941055082509) (lf 9372080992216517935150) (lf 26941055082509) (lf 26941055082509)) (node (lf 12765696389844770111562) (lf 1071941933398343700) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 3244303) (lf 891794097059708948) (lf 3244303) (lf 3244303)) (lf 138551552344148))) (node (node (node (lf 10000375941) (lf 8265060165114212745244) (lf 10000375941) (lf 10000375941)) (node (lf 2056381) (lf 1144046259633373248) (lf 2056381) (lf 2056381)) (node (lf 7047258181) (lf 138001058168888) (lf 7047258181) (lf 7047258181)) (node (lf 3440987) (lf 936857579513495600) (lf 3440987) (lf 3440987))) (node (node (lf 14026924173) (lf 138549740404814) (lf 14026924173) (lf 14026924173)) (node (lf 98531217821732469624815622) (lf 1144037459110920276) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9298226494919463764140) (lf 7305577260705321746440) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 1144021518205829148)) (node (node (lf 1368227) (lf 1144046258291195948) (lf 1368227) (lf 1368227)) (node (lf 53331750395977) (lf 118757658820620) (lf 53331750395977) (lf 53331750395977)) (node (lf 1040507) (lf 9076861010750892507148) (lf 1040507) (lf 1040507)) (lf 918841539252813888)) (node (node (lf 61026184060967) (lf 1135006070465953844) (lf 61026184060967) (lf 61026184060967)) (node (lf 1810525) (lf 14496743547) (lf 1810525) (lf 1810525)) (node (lf 3522847) (lf 108861718052912) (lf 3522847) (lf 3522847)) (lf 138554572824700))) (node (node (node (lf 11208302727) (lf 9298122869240100470812) (lf 11208302727) (lf 11208302727)) (node (lf 8389140541) (lf 16106815560) (lf 8389140541) (lf 8389140541)) (node (lf 7986815079) (lf 1130538759554515012) (lf 7986815079) (lf 7986815079)) (node (lf 3309933) (lf 936849884542795832) (lf 3309933) (lf 3309933))) (node (node (lf 3557007381) (lf 8264925065921484406828) (lf 3557007381) (lf 3557007381)) (node (lf 57729259970569) (lf 107762542403652) (lf 57729259970569) (lf 57729259970569)) (node (lf 1144045712696983726) (lf 7231952413996934955016) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 16107724968)) (node (node (lf 8412490009117514285188) (lf 8265006131814288850990) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 64327135158293) (lf 1130504671069667342) (lf 64327135158293) (lf 64327135158293)) (node (lf 8523800687) (lf 828740400520232974) (lf 8523800687) (lf 8523800687)) (lf 112163272884296)) (node (node (lf 167130062790700) (lf 1008905279020630068) (lf 167130062790700) (lf 167130062790700)) (node (lf 16980353181) (lf 90170356203556) (lf 16980353181) (lf 16980353181)) (node (lf 3211569) (lf 936857584211198022) (lf 3211569) (lf 3211569)) (lf 6641602571436743295004))) (node (node (node (lf 1006739467) (lf 95668786544686) (lf 1006739467) (lf 1006739467)) (node (lf 16980091037) (lf 963882476215369804) (lf 16980091037) (lf 16980091037)) (node (lf 1621353597059760200) (lf 138002668781648) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3473789) (lf 1098986069003403332) (lf 3473789) (lf 3473789))) (node (node (lf 14362534022) (lf 8265006130714777223212) (lf 14362534022) (lf 14362534022)) (node (lf 100344237589254090412032012) (lf 1130511267736879112) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727329169461) (lf 8781587002582412951560) (lf 68727329169461) (lf 68727329169461)) (lf 1008900885470511148)) (node (node (lf 828755251310133384) (lf 9371864819434403758126) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 135804250415255) (lf 137998776827924) (lf 135804250415255) (lf 135804250415255)) (node (lf 3219847) (lf 882788000269369364) (lf 3219847) (lf 3219847)) (lf 1008918479804039244)) (node (node (lf 101716973625493) (lf 105558754000960) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510338129) (lf 1130533259983028262) (lf 6510338129) (lf 6510338129)) (node (lf 3375425) (lf 972885282657959972) (lf 3375425) (lf 3375425)) (lf 8264925057125391384604))))))
set_option maxRecDepth 524288 in
private def p27106 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3041654173827e05ca46bc47311ad18ae33d862a9c233b4c14642cb859637d26c5c2950555334e09d8fc7038a3e622c9c06902e90b2e6698e0d1c163f8c2c9829b1b1614b42978ee91c26384422f843d08fa194433985cd1fbe3f9c7f082ca9fcf11dc2378df11c1e3e2e09d8f8a9b17164c7058d8b1fc30df46d84d8b9bf2164c66981031b62362c0358f229fbf383403680671be2346c6aa4ee980a23ba409f8df08c6b18d4338863e9dd301447748df09a37118c7d04659887e117423f45939c16334c7068e0305b219642978e111fca195c32285931fbe014c14b852d1c26383416c852f1c223f9432886730c2236c423082bf06de195c32285930b9a03447f080fd1be2018c7d08d548cb3334c6fc810319a6380c6d880531c1a0b642308d8b1f3a346c03b85950bfa19642414fe5887a3dca0b9c47502e53f8e6698e0d03060624296852f1c26384422f843d08fa194432b86730c8a18442c98fe11f12380a7f0ce0d08be0a5c16c8053057e0dbc6d8806901fa03447efcfdf1b153c4614d84771e213f7e0298e0d05b23f7601380769fb7195c7ecc6450b2601da7ebc06d1de53dbe2ca8f6f08fd3f567b7859485930a6c03682c88cb719d432d4fd3888e0d8c281459d8ce61672331c66f0cc53f460d1844305f63eda7e7cf5703b53f3605c81b703b53f2e00b80b89f7704ec7dd4fa5807201f22eec5dd1f4917de34285f704693f267a68dfc9f4304ec7d04fc788ca0cac3354fc584f2081a7e1c1b71f493f0614c82b49f7f19ac2cfc0b30b3e184a7dec41d09b13eee0b381dd1eaf3d5c2e64fb9847607327d9c2991f653ede24384989f6b10a421580209f67010c18982b29f63146421b460d827e05ca2c0c5810c193ebe24584ba9f5b0a5401582aa9f57122c26c4fa9833612ea7d3c5ab0b6d3e9614581dc9f470dbc07d4fa1837a059a7cfc1b701713e6630a8f9902cd3e76090803f1e7d3e167c285d49f37001400880ec9f3319142e94f938c2a3e4c23d4f97887612027cac46d0a4e10b426f4f938c8a195a7c8c4811f1f19ac7c6cf470ca13e2e0df8166871b3d740ee438b87160eac1c64f8980da3bfa7c3c4531e99181614c86049f0b17f432c847c9a3700a40128d1a9f0719142c94f8180ba01f27bfc47300c20b2a7a0c1391e813df60db84da9ef73d642414f798ba2167e337859e9eef002400280f69eeb001407c42c585360b12108c06705910836108823904193ba60368ee891af0dec16244c184be096412d88f281ff03fc2b9857111ad03fe467856f11a103ee07f801101f512f6260841d097915a611f82370ad13dce23084809ee3115c0b14f6f8bfa1962713c46108c6389a0a4c139005a06940a44f6d81a203c20bac13f08ea05d27b5c2811ded0ade14c83d5056d1a1e10d86870be719c42f946698cea19a27b4c141032200827a9c0531ea53d9e235866b852e0af2332c29700b20afa2e3c5c70cca19aa7b2c23d049e06aa7b1c13f08e210da714c05100a638a27b0c4dd0b193d7e03b85c38b8619d42c74f5d8caa178633785e09eb711fc0b38f5989ba19427abc6730bb93d567a386249ea70a5c15e80770c2219cc2c64f5185c20b545814f4f831e0732316c6710c593d3614c803d056913de21b854909ee0ef27a5c29505513d2601680351a253d1e33986109e8b04e40a44f43852a10fc16d82a89e8307b4220803102953cfe06880ec9e7b02c409645598a8e0a0c1fc856708da09cc1eb8559091603d279dc3f90a8e0a0c2b44f3986e63cde2c285b89e6b28dc56a856f15a53cce1ed855881eb15142ab855909e2113421b40ef81de002407a4f31827a00ec22a820102fa05822bfc047056115f6001857f0af9124624882ee859b01ac1664f2f8a8e14642b383ab09f5169e33885a6859b0a6c1c1847305993cb6142856a9e5711040a44f2985363c42793c45d09053c9633986509e47034407e456b8a8e15aa789c29b1e253c8614c813d0092008278fc18f035519b632886618ce619822c0c5810cd93c765bb8b7507793c6e78a86529e33115c02482b29e2f19143064f158cea170a789c37d058d3c461be82ca9e1f03442e5c045040a03c22c1c5830b95021e08980869e1b0a6c1634f0b85360b22784c46f1e0f11dc0e74eff85363bfa77cc281052516d677c85b49e0b161c2dd4f038a8e15a2780c48b09ad3bfe23b82c89dfb04fc0ba4efb81a203da77cc6850c8d3bde0c781d29deb0a6c1664ef3853611dc1664ef1827e11dc0ba4eef8c16166e337859a8cbb19bc32e4eed8a8a1562775c6750c113ba623b81728c671a1431946238b5619222c3c5870c4518de32586368b0b161431a4ee78c1a19142e44ee587b60c72771c26f1da93b862f586710b5915962a385649dbf182433a86529dbb122c25c4edb831e073a76cc41b083a135a76bc1410286095276ac18f03613b4e30085ab8cf616aa768c14d04ea06aa767c1f90c0217a633d85e89d9b0a7414f83bc9d970d441b94ec9853611bc03582c89d8f097c12e88349d8b063c13a82549d870f4c08e4ec1869e0ef2327c1e30435181622982b48b17170426ec6730b99136e26d842509b915ee2c58604883315ec32784188bb3199c2ec46798cf619e275fc5ff1d7b1a142da4ebb8d1216f632585bc9d7309d40d645898b1216c275bc3c704ba047275ac3e90255) (q (ReplayFast.packedGroup 6 0x362c7a583c906a21866180861f0c313e2e2338f8a9fbf119c3174f8d88ce00947c64f6788ca00947b342e985d2124a7d2c60f0b2a01da7c6c1c51ef701dc7b0813a9ecf0c8c7a94e6188ee05c2064c0c7019237ba15ec2d508fd032669f80c9057a3a0472a8f81007638640d7819f1ece0cdc17b831910e503260648e611d5a39540be817b1c323abc7198441033e118c78d85c10b8a3c5426e85e10ca619ec6ba80c31d4e11fc0ed82d5037e3a5c7588f7186fa384a76fcedf1e9503260648eae9e3700b40cf8f4481933ab40648e971bde0aa61be8f1881933f7c1548e811f0e3acc21e80c91c66118c72a8f8d09010aa60648e3300b2118c656843f05a23dcc6f782a900ba0e340688da68c7718b431d40c99e3605e470c80c903de3acc7c38e811d5e033475382db090a194c775866f1ee103267578f1b02f23864220805f01913c6e7bd805f1f4a369c78d81f103da3acc70c803b1f8f11540b04f1b80be3abc03e803d00763a0478d8e189ef73abc7f08f871d0207ac02f8f1b1f8e386278dc43f00be3c6c7bd4fe183d6017c7598fc91c321124064cf7b1c323abc0648fdf85aa3d9a064c4611ee6194c3288f151e8e052c000802d0cd634fc05d80c91aea0c947534f1b806a0b440a58f1b1ee53f2602f8fc7807605e403e4f5d83b63d742424fb387420e227ccc03b00f93e3632884dd0cf63e32669c62919a635427c6c0c11ae93dfe78a8f3a9ef73bfc74b4f798cae12121a1c32506853dc60638d3e9ecf03347534f5b861a3a9a7acc45702c13d5612181b09aa7115c0af431f88c6354a18cc319074a0c7a7a4c1cb1da711c477e464183961902705ce0b0cdd189e28284368c4b00bc17b83410c4e18947758f471da5167e02b8e0f0382167a79ec197086d3cee329847a9e6707042634f2588c210fc7c84eef884a12da76fcedf08f537ee792866e9b67110c03f802f034602547778f4a9b530ff409b4d5985ea3d0a6abc3d70aa5191602a86449aa737ec33d4121824203ba687c3d5062917560da8db30baa356424286530caa3bac3148d57018e343c3378d53007a0e4c15883fd05e20d122eac5d51b6603ec6d481b49de710f42404daf87fa0e4a337c02f0cdd36a602f8ef31b5e015c1928da89a8b111c6c545d581f6351478c8db301f606d46d783250ba93ba621f835c9b673c640da80fb1dd136ae0de86429b5336cc230866b1f1a12122eacda900aa36bc2ea8daa9e5b0eac2074f2b88223d2a792c6290c151216242841109053c660308f0c9de30fe42074bdb97b22f6c1de4ee99b660b546d74ed39e9610443354e0b9dbe19ca6fdcf590ce5193e3278e0705b637ea700c4631ef619ea68dc673087e00cc3298eeb1b15334e17883408d0b1184335467b80aa346a33ac463027519ce21f847e8ce311bc77a434388c219ac7aa83428cdf0bdc7a146678a7213c429b464f85aa0b3c70045d588d606f42ea8e0a8c97113c1594097812e0082322ced308d606f42ea464381663de409d45d58c2e175409d464188e205c21aec46306b918fe2328cd2856b0a6415a463d809e346a317c0511f41181e09c8f2a8ab3156479d45518a7a15420a3c139028d052e09c814a854f0a5415342ad852a0ab215fc2210c9d059e14b82be827704ec0b345618a7e1582160c297058116fe30385be8b67181c2d945fd8c9618ba2f2c5fd0bc916562fe85948c2b191430a45a18c8a168230fc6670c3d17ae33885ea8bf319ec2fc45798cf615e230ec67b0c3917ee34285fa8bdf1a142f746298cde18a22ccc6750b310b9e33982e6800719cc001439f8c860e7a31dc63f073d1866320839e8bf718ec1cf45f98c7a0e7a173c61905cd08d62fd82348af317e411a40038af2000a769c46b00b20c943354e1388de0b12707c0571f8d084614d82109c1b04f47b84149888a0522705c0591ecd15a61fc8568806300c47a44491853a1242701c5451e6537f61f98f3c8aff0a642bf4df980d63c4a6d8c06b1e51035e08880d689f7152427d4199828206622b1c5470ac5159e2a3856682e304fc0b8416f827e05ba177c29d05dd0496087812482c704f40b14161827a05820aec13d02b9057e09e815e85630a6415844938a96124a2abc5450aad15562a285548aa715142a941e9828607a21acc29f06b1156e2a2855a85670a6415942af85320aba6aac06d1de1354614c8f18858f015c02c8d50856b0c3415941b5858e380c15a805703690b1e14d82cb1b620174163837d1c1506d67098d54835f06bc11d81b49beb11cc7854df180c23c2a31ac0610c1311bc78545cd85360dec7bf441d891612da1c6c4610c123c947b94361889e3eca15ac38d1c1a37d41658e030c6a0b446fe803d05320d8409d8461056a106c20e844f08fa194433985cd02ce06dc0df8e0f09da13621c6ce0d1c0611841658df100be18d41688dfd06c200f47c3807d02f637d46d88df91c1a14cc145859308fa06dc1c645b18b6208d432585fa8c6b383470184610c6a185432286571c1a0d8423d46359c1a380c2308297057e0dbc07d8db08c23017c0bd81728bab17f42ea4609852e184415f836f01f90dce175831a86c30b2c7068439087e3f221aec13b037e3d6a15ec03d1f010aae1fd8f2c855300cc14b86530ca219d433986090c220aa415582bf057a0d841ae83eb05ca0e7c31a83729c27) (ReplayFast.packedGroup 6 0x4ec7cf8b7286632ff414d8c6d00b211ac14c8c53005e2b84127810f048a0b4421f906f20e63c5c30a8d8b1e9619bc335816707920bcc1a883eb0bf2188419880af037a073434b808f0dd541ce23585d30cae19ec15e8b7301863202837c29918a60a6c63682d117fa01640178b11030e07fc1008077173632a42c78eeb1a7d41b60888113027e008414c829b084241b45a28c5318da00bc8378be102be05e45888c9705be41c602984611fe141be0cf86f3992e0a6c636829918a60b44379506d87520eec14c831d053641a40d084450df241b459a8b39006a2d0423082d11efe181a836c299005a0bec62781a105360a64621844508c2181c835cf150ca611f2834c42105360a6483481a30df20bec5eb8c4302be05e457e8c4f05b21bca834c111021e2ca40af817702f22ccc571810301da2c82833cb47168a10ec11e824f03622cbc088824502262cac0e781bf20ca0684594813d1e42008459a829b16720164168835ca0cb044408986eb0dd20082831c1a116513f6608981111e422cd422e813f02ba008414d84211672057c168817908fe2b8c32b802b00a63f620aec11302223c8459a803b008a2b8c59082df1a360d8c5a5845502062ccc0bb820102b94186047811e893b127425384369feb0cec1e1808f023e3fd4180505f84fe0f7c8288eed0a0a415282ec5f30c05416e0a0813f039941661e39000a0970f9c29f83c70bf10816102904aa0af0a6414e831486030f0c1805055894a126c21b40a988a63f8c7e080a90249414e1d983ad07113ebe7378cfb05a63a121adc4e11f5d0c0e1ad8302a0a309fc2ab504f86a20da2119c3df04654136316836c885b10b4287504b88aa058a824c28503ab147c1fd856683a3075412181d0a08f147c1c4504589560c52821c4d1207d18661e48618a0830fe481fc2851e0540f630f85baa07708642f785e682df11d40b7503989fe07e281bc2731dd93aee1d18388825f0fd428b812e8bb711440af44f9833a07d20f4c4f903d104be2b08ebb025d071e2ed81c6a06b11440ae50338af217c410c45db8b7a176a818c45508a2156a817c1f90bee179a119c27f1dd907de119819d03ed0c061728300a05b142c2ab502b889a3eba814c4a9093e10da807c27d201d409604f9024a04f0534103502581320082811c14d02fd40861d6831aa03f0a8418b501d831e02e280dc3172033113c7e0501784fa40561eb8556a0270b9417e50118be616e2807c3d7200d4036238816ea017134414281cf00ca074a318c5b30c6140260a68208a00f12b47765005895e029c0d84f059e0a0cc2801c4730589400606f811c9fff125c434435f86be15427fec1e30bed3ace75981049feb187c2d746378c6e1a227e5c4731be13d6e17783bc9d6716ac2d24eaf8356064c25b4e9791c2131449f4e81924229e4047884c9c6722f405888829c3301ac7864def88963c6a686c0d11e41120e235813a861b3d7c78d40c986de0402049c093061a0324686848300a6351474b4483890637bc74b41e981a607a2241ce331c3203246868483004600ac7fa8e808cab01947a4410180c63f2c08044838192343475782d90caa3e0c32b8eaf0192343416c846109053ab60148f5f1fe538ce0648d0d1bde3a5c0298fe71d5d37be186846f0422024a6d3c463088211fa44bc897026a22b26bac3f90acd351603386089a7f0d8c6a24cad80a219067ec85d28baf019432042c98bce07e2049c2c91c663ab42eb80c91a1a35d402780931d0200ac03b858d09ba0b246f78e328baf024c74080c91a1a0b7c75740939b4e0b2471980c91a1a35d40278cad012634fc7578eb31c3200a40d3807705c23d6c2bf41a7888200a4027858f0b1a3c5426e8607029618f433a81e304c2070c2fb85d7034d3ace6d38e55808e3fd2049ceaf1b4e011c3028eb3087a0b247198463019234346ba807f1f820ac422b82f11c32024c2e78e548127032468680250b323c54049814b022a3dc60f580ee9cab18bc72a4ead88c63aba6f7cfa11ca9369e6d38eaf1caa0b2471980c91a1a009c6ba804f061a19ec2e98f8300ee0b646f78ead1ee23a5a27ac4f503d105860228455040a05827fdc04305613fe60158ff180ee3e0c32b8672859303246868d75009e3abc7f882c91d2e0324686804f1fce38647fbc0491feb115c7e042c9861a11c41644ff388823c6a7f8c0c91a1a3a0416f802b1fdf01dc7bccf831ef13fae2f081da9fcf118416c80290882104a799c19904a93a9e220845d1efe3c6a1bcc025009e01da186cea71bde0324686830d009a01440298e331d2e3c44756430d86f20324686830d1fcd3ac601280769d4f3e0c32b83791d623c9c75744139ede01da1bccdef1d5e032468682d91d2e37e4756437786f20ddc1de430d9d5e0324686841305c20b7c7538e8100860c34158466185e23d2a32ac0c900ee3432209c6550192343405e8d75009e01dc05e8d751d623abc22e858d1f06198432b8e550ce611fc740841308723ccc15a83271d4d334e0e286748cab3ac40648d0d00563a040148e1908ae0ad47538655064e02f46ba46559d5e008c0648d0d005238640158e81004e369c7f58eb3087a3ac422e847f19a619527f6c1ff01d53fae22b82050566029c0b14fe988ae0ad27c8c45d06463e427f3c077004a34fa7f1c0470c090ad602182b49fc3))) (q (q (ReplayFast.packedGroup 6 0x3dea652c2e11a8a31a2618cfa51e95244e08986eb839602e234bc2fb1b65197e32f8f171e95126606081d28187093c06181b7066208f40d8849900461a5c4898ae3007a00ec59a90631652110c375491d9e2a177a489c1a303b6177c32d8f151fa2052437ec6fd009200f457946fd95fa00ec5eb469787760ea45a38b15034600f418e869718ad126606181b70662008c24c906302ba1114375cf450ad73fac2e24499849e091406181cf03a60cc411e81b10226044479081b7004612642b586fd0dd6068c0ed85df0cb63f4446dcf7717611bae59a82d30dd51bf608981111e4201dc2c885e103b6068c59a84431fb22d022b5c1b7168e315c0d18c9b05be3d7224cc11302223c8402986eb0ad6126463846eb89322ce22b5c1a303b6177c32d8fd11886126623b821082bb044407b8ba281870574831856b0186126457986eb0dee2f4a375c15d01861264579833100463bf422d847717b22f7c029843b05b2104a32ec0c515cd1266375815d0ad6121c83184450292171432e849905f2178437981df05e2418c08986fd01722da237ec23d049e06c437e8289021e21ce1a681368dfb043c1d882451d023c0c74b46eb81860cc40ae856b20c6008c5948ae3088a3d142e084dd0dd62cac0288f8a8dd72ca422280231e8a3c543298b4108ba11fc16c8b39167e3c4459240c3866205742b590630dd62ca4222803d090e008c7a285c50cba178424c8f9f01861bcc58e46eb87520eec198803d063a08f412781b102ba15ac24390630dd611140a485c50cba17847e884991f3e1bcc0618b608de707040ed46eb807a2f5c34bc2fb0cc701ec439456b822203dc5e5415d866208f412781b10776044408783a902263c84022831d02ba315c5a38b9f05f6068c3f2887302a6037c474415d87520eec08981111e420c74198803b047a093c0d884870d2e15ac5718663165605c422d815d168115ae08981a30dd60bec46d856b017241d22b5c8db076209140b884750ad6247426289128dd7068c57e86eb17d205c423b8c43189e0b6443846eb837e21ba34bc0450076044c0888f210046054c34b81a30dd62bf45c386f317d21bde0df846700a2076c7ab813a8de7044c0888f2102ee040c61846eb8346043c17d84431fa21f94474865f1e2e3d2c15680e515d60b7c5cb4697890e00ec571866316562d0422e815c8cc7044c0df846700a204ec2e88663098e2cfc05c8b1d06562ce46fc8b24866308f412781b1077604441d4811306621bac09e81451e4210548368021063a1bcc34b81a320d2419c5a0469785360ea41dd831d049e043c1228b45194a314c63686f7039e2ff40df870d011e1a5a37bc465005e05e45888c9705a6014c7f846f3847a093c0d886eb022604441d483bb1e420c748368331048a1bdc3798b45194a314c17b8c810dfa419406281d28dfb070437dc0c516e51bce11e824f03620ea41dd811302221bac790831d027a008483681450662091483481cf0df91bae198823d049e06c4088824502261bec37590630dee41dc0e981cf027e008414c906f20c61bca83bd0630222044c83286fd194a06fc5fe813f0de6008237ed065022602e4088811320ea04fc01082990df9418e83b906316891bae37d8331047a093c0d883bb022209141d48113063a0a64010813f039e41cc83a906520ee1bac5a25077833e068c5f05075a0ea07040de8c00a0eb0eec1d883a9076e2d5c0df8f1ca0e7044c05c46fb866208f412781b10776044412283a9022630845978c2517aa41cc0d2831d0532008409f81cf17ca41940e280b916b50cc611e824f03620eec08883a902260cc46108b2f20da2f540d29073063a0a64010813f08562f94785814918261704235805909ba04ec0db80b90df602c45ad507397aa069408881130dee0bec60782990042108c159506d965e30841dd81110752044c09e8f2100420c74607829b05f6304c3af82d118391c665f481bd16c11bae5958b1d165206f40d09064882b044408986ea86630cc411e824f036241b41dd81110752044c20a81a103462ca409e8f2100420c7459a829b16721c647cf8b3d059e1d7a38cc1a305362ce4089811103422ca47908b3507520eec18e8b2b049e091483981cd163a1c640de84970e1941ce02c846b01862b8c01582d31ef51c66595824f047a09141d481cd163a06f477687189ef7044c05c81b71ef51bae0af813d0842008220ac23d049e06c48368331082a0ea41dd831d0dd61bdc837c0c51f3d1bde08881130dee1be40104f9f9f3e0be417a8b349f3f2cf417d8c468dd7093c08882450226073483286fd00421bec37586f68dfb1bf437c86eb81622d8417d8b1c882b08f412781b10226044414c802108463c84198906d077609141d482b306363e7c36084151656060c061905b0dd62c727cfc11302223c845e980c50226044414c80211e42091482d8b550dd706f483244158226044414c80210d82108c15982f10df63c8412284450292171478a865d0ca6060c061905b20ca02c424c8b6f082a11f2198c23d049e06c4836811102262d145fe8331004204f42158be11e1631b437585cf1e2a3fcc64b46eb822611ac02c86ea866308f412781b120da2ff45a284c302260a6414d8c5318da00bc235805906622f840cf844b1e8a3e7c2e043318842057c0b18331192d3e7e26e86eb9f42) (ReplayFast.packedGroup 6 0x3d4c75681b51ece30a237ac0c308f6044c37a88d9004a2e943758bdd08c2014c4b38f53036a0c8c614c32517c62d547bd80b903962f4a5eec3bb07620ea41db8bdb1d5a3a9c028804f18e22fb47a48b64914b310c4b38bd68dd700941dd81110752044c7908317114a310c62384611ea63d9c1928c5716c21bac6d948a5804a22948388c60914b04f4088810f02260bdc705875f114a20a4230802102a601144d980df17152e9623d80c30dea23641dd8111021e0ea4089829b174a31e45fa8bdd027a3c840108c4b062e011417b8b93105203845224bf59d5a3a9c028804f19222fd44898b6c974b11ec37a88d9174a13aa60dc6531dd6170460d46fd8dfa194c775866f0b822ee237ec6590ce6116c22f86fd19612e967bc8ba4983704440898ba317723c843378bb0974b00941bc807700a217045d2891316a530260cf8ff31d5a171402785e103b606dc2e0907316a5236659f88d9170b170459248d98222044c59c8adb08c2014c7908ff916691bd623d86f50006138406183bb07620ea41db88d915b62e145ed8ea718e12e16012805312ce01dc5f18f830cae3c9a56dcb291672259e0298fe691b3000c27080c30222044c79088d9166a2d1c59c802b0cb2014c7ed48d98226044479088d918ae31c423088d691b3044c0888f2108ba235c621859f018a2d8246bc0250ce6195c7c1837900ee014c0628b648deb000c27080c3092a093c087824502260d341a58f0b05ce11dc0e780b920ea1fdc43d896d12ce25a40c18153029e251446c82631fe911ee061824f076209145848adb162a2e1414d847b018a2b9c0e98f03038225cc2af88d7163511ee23d8adb09d511ee56d80c30dea2bf45848ae3181211ec5824c09818a2c54127824515ce074c0e0896e970b030c56d8b150dea2b8c580859f15ce03145808b1515fa2b8c1dd83a9160a0c5c17b83231485167e03f832b0b3d2b6e001848b15c61bd457e802f087e2c24061823d075211ec582860909c22c0423086730ca619447758f1509ba3d2c7f982f115e6114425b85570a5211841d882450ace135c26d8471036e2bd402c813a88f710fc3378eeb0ca611ec22d845f08c22c6c58086fd86f63bd237acae3018604440898f2115e63fcc7538f15162a194c08981111e422bcc2208f730c122c0234bc30b06b50cc602981668653122c7b14117862e0ca2061cc1d022e030c00183310d2e2be416f82e1181e305c366c30b055d1a5e01e8c0f05b6033460b45c182220df407c4331983a045c3668023165e0eec08783a9066200f401d8039019a303c5ea8b85182e0c5c33782f70c1e160c0a580df10510cc660e81170d9a008c60d8af9066201dc2e0869718111b3621f8441181e01245ea46978d2e14b461646979f06195c331c45f090119760ac81aa8b833e0c32b858f1e2a1704607843f090211742308c250c12304a2e0c049008e2f547a08b848663014c0288c1317ca2ea423b8db08187045c0118c1b000610e420d844f08a2113460783310096307457c82df17aa043c06185c91ee2052a061cf8300ee014c0618c12866330a45ea8c0f047a092c01c8b85041e0d8c0f9807b1119045e60d8331183a000c2cb8c0f0226044432e8021165e1704614829b18260b4460d80cd15f200bc19b810f081a198c5c283631a7e1ab43cb860f022e0fa420185950c8e0de475e81288cc7044408780ec8cbb000c1988597181e307432e82df019a2be232ec13d027e03340c186cc8b830444087852f1812033457c810301da2e122cbc44f09130c2c1594331983a000c08881130662008409f8be508c6406460b8b2f181e0d4e16d8e0a8663305c60e8b2f07760ea414c8c0f062e0b6c194c2f70ebd0b9e08881131f690ab621284be8293155c25e40db822203e2061cdb11751000e00183311eee2ea204ac0cd1901000e00183311eee2f1a001c331047a093c0d880c301b6000c04a83a9007a00e41dd831d0b82068c0a482fb122a2e4c08780e10fc9052601e8c4a812b000c06d8b08812301fc04a4003847a093c0d883310186036c2e081a307760ea4331800306362c1417c80cf120e351458082d51619000e06d823d049e06c419880c30cc62b6c2e081a300460eec08783a9066e0244150829508860bec18e86f50fca1034062891915ce0fa41e3840300fe191c04a85970b3618243058b01055a197400183530bf6122419482e6812308f412781b10662030c06d86630b82068c01186fd15fa04e402381490c122c0414b865d018a2b9c03f80908cbb015c32e409181222baa331c5c107760ea401e831d019a00f40d18f9f0cc5173e08787e501c224522e0c02315c600f401d8b3520c62ca45a084430c0e3c54329860916720b447b940db8186036c2e086091671170606d83310046104c5a040db81860cc40118f6100a6036c2098b6f20e606dc0e58bf908d604ec7bd85cf05a63c54627814900922f7a209c05308760b64230841281b7014c14b81a3004601fc7b78697189e01240238bdf172e04e40a480918b821714001859b01b6024234bc2d30d2d3dbe21d82d908c23dbc1bc4f61804618240d18c691ec2173c2ef81db036e41cc5b2867b1da62fb27b0c43b077604441d883a9076e044c7758f1502922f6c7908c431eaf0bec16f8f4a9b67313c6d98be89d2f3d841bc4e819ef20de26d9c05108c6)) (q (ReplayFast.packedGroup 6 0x2d9401e870e8e1b2dbc0de8bf88dd32f4c0de8b548873030c43e8245049e0734163823d0e2206ac21c842b0dd2067c7858bd888730a9c122824f039a0b1c04583bb02220ea408988d9062e10e4386802091b304440898299007a008243ec245049e073416382a70116030c59c8b2b163a06f4386870f85ce3c2a386c3bb075200f418b807b10fe21ec19c887c858f0a9c04580c3049e044412281130e1a1d6c0e682c716562c7419281bd10fe1c3c378c07b00410b1e122824f0eb607341dd870d047a1c440d582a70116030c00183a918361bc418b8bdd05ee23645e982c716aa11ac192807f037a3efa378c245049e073460d8111022600f401086f10ec2067c614c32516a9306e1678bdd17eb00f480c4bdd97ae2d845f4819f064a06f446e470d8eb61c325c2c19f17ad1c3612783bb07520a6418b82a7018609143864711854e022c06183bb049e044412283a9022604f4790803b062e008421c875b0e1b07345c2870d0e222fe45ab8be905aa0c9402b86248e2311ac0de8b61059e382c5b7470d8e1a1c4417b832516c12e165958b1d11af0c940de87108eb7030404544398536022c0618b3918860bdc060829b17da093c12281cd16ca06f438642a78116044408982a718c20a6c21c8599827a00ec010443997e22cf404580c3049e08f412281ab036a067c06081cd16d206f4437807b20c90a9e5f8808b054e10e22bec0c116d110e659e808b018611ac02c811301722da40de8fa10ba20c362f081db03ba066c0cf828b036a30e401d817d08290a9e12782450182073206dc2a71671022e061843901b6235c04542a786462d1a14bcc5716c2175c5f440dd86460d02045c3bb0222043c1d4811316822c3463e8c69004a0b5c14b8053170a0c340cf8bdf027a3c8418b8c4f10521d6c3af808b004201145cb80dd0b1e01da06eceeb0afa0374153430d96822c3463e8c69170a0b5c1dd8111021e0ea4089830d17be04f479083171052241c3af8021008a05645cb80df13650c365c2805305ae00940898f6700ee0c3464d858f082216640488b6f1ef602e40e58bf8970b014c16b80250222044c17b8c4f1e422f7c0cf8077061a164420885e11ea60c947e68b6e91af10e446b8bc31e22322248ec5050aad23660cf890691af0ae406d8439018604440898b41161a31f45fc802500a2235c64d88d9189e3c845ef80cf194a0c342088f7a91b3014401282f705ba01dc2c7858d1dd613747a584110c5e04ec5fa8b6e91af01440128111022606fc7c585d10ba617847c181db00ee067c16e8bdf1e42313a06dc43901b632246fc8bc281b710e46348439161a036c64d8b410186235c62782d30b3e03145b748d78d9a000a379c02500562cd223dc029004a2ca206dc00301b61a5c21c80c316822c34627802508f62f7c6f7844b0b923e0c379830d06f201445b7891317f11bce169860918d111ee586847b0de6116c23784711c522fe403b858d1ef60762379c6f311ae013c4898b6e91af114424584e10d2e313c1d882451912135c46b85668de72fe4028860900ee31a42c680c508d6076626e862f16dd036e00184390186093c11e81ab0de62d040cd847b191200943048c6900a6076422d80771786163406d8f4706de0cc20ecc60918d22474029802500ee23642c881b70bc2076248ec10f0512103409b48d989c23eaa46bc23d075214a464f8557088e12dc1788c308de710e4586447b822604447908609161a313c1698c688873000c1278111047a044c21c847b0de6235c79081ab0d2d235e30486fd05be0b645d246fd96020b4457e46f388f610e43798b0505aa30a458046f3887211ec17082d91852318223dc4390222044c23d86f31e421bd637a82df05c2311a37acb0505b62bf2379c47b0872030c37a82e105b231e459e8c83036a31840cf8ff30b8a17840ed81bf17e23c445dc447b8872030c001847b0dfa0b7c16c86f3167e2e1459c46f38dd61bcc3668c568de708443668bd70de62d82366c44f0d991bce0cf8ff3123a1bca375c3bb07620ea41db8bdb0dd631c237ec47b01861bd65718b1515e61bae22e844120d63fca23dc4390222044c790847b15fa0b445808b091bf22bba23dc11302223c8416f82d91896310c6fc8bb08423093c122811301723c1c10844398222044c23d86eb08723c8446c80250dfa1bd446b846100a601dc2c68f831e8e195c0628bdd0cb2383c5b04bdd8ce6315a37ac6fd0dea030c127824502263c2c23b81cf017241d44b74b6d809e2db46d88b5291af044407b8bb48dfb1bac21c86fd08f6030c46c80030dea044c0888f21174a10fc245802508a2182446b845b08c613645f681b703962d941bc858f0b223bac2f08f4b03b60bc47d44ba58c12310a37ec47b11b200940298fee8d2f113c34b44398dd61bd4061847b00061bf4012843917ba22bc77f818288731184029896700ee3e0c32b847f0ce610e43668bd68dfb2cfc5c28ada8dd711ec46c847b174a1bac1dd83a9022604445d28f21062e000c228813d0dea0a6c01086fd091612ec0a788ae97eb06dc83946fd87760ea40898111174a3c8418b86f517ea1bf462582f714951bf65d2811302223c840a286fd18ae306c7934c098b822ec25fac11302223c8463c86fd188d2e96061847b174a2f740ae8c0917e930a66a280ce974b0094089846100a6) (ReplayFast.packedGroup 6 0x2d1474b862e812b000c04a40378006320401ac0cb0071000e01a8003018e2d1201acb110c86044c0018b45006a010c087824f017608f40d680ad05e22f84610831b16e6013c014829915c2091403b858f0b1a164478a84dd0bc218a401b8c6d068a0c545fe81cd1f4206f420881dd03b6052c0f1825b033a1fdc2fb83c70b52047a18ac111022604fc0368020806f02ec5f0802906362dcc02780770b2218a40898003168a00d4021810f049e08f40d680ad05e20c941a0403581762f846298035066e0ea41dd831506362dcc0018b45021e044c01b8b1105ba013c03b81ed0b1e066c77580ad007e2e6c0818d3f188232342978ca8806f093c11e810f022600dc0d680ac83db112c01a8f5f1e8902ee0018b450222044c09e804103da2ff42cc866f1e420084629829b18da016423586f101762c440158f7a8de3000c5a28113008204443378c21027a008414d8c6d03da2ff4127824516e6073446b466f8cde31b42cc81ed17fa0c6c5b98c21049e09140578325037a07344b4466f80d62f1a2ccc66f0b32018463682d5192d16660018b45008204f408881131e421c3c01041ed8222044c0f686f11622017c2cc8f210e1f0a6c62982cf18d91bc60f6811102260b5c16e8c6d18a601b479041ed83da1b4e0348bc683db000c5a28041027a04440898021053631b418d81ed16e50c6e00180bd1689000e18d8b730112000c0318bc68cdf190c58845998222044c2cc431b811219bc588831b064a31b4030800286371b4c5fe80af066e0eec1d480890636093c11e810f048a06c461081cd037a1fe44ba808f11b91b4e3378b110112017c001466f815e0cdc0448071019d190e1708c968c1f071423383270c85182e03390728bb71bd47f88c468baf091478145d1983a0b6460945cf85be312a2cfc8a7016221ea2c1cb6f05aa2d922bec48909330c9c1928c7089130eec1d883a9076e2da478e832316c90d0e16a8342882b14bc2ab4413847a093c0d884ad048a00e40368067039a0ec427090751e062214443834d0ada2202173cadb16810b1e0128412852f06fc7e78f8a829300e40a48ae700c62bba0a4cae315f200e400282c7160201b457a81bd02922c3433d85d10bc21054588829703b5052601c82c716022be40368af5037a2b8c0268005047a043c1d48b0d0306061c231867b0ba217841738415162211447dd81db0512066c09b816306920d341008148882b068c0ed430d816221d214bc19b052d0b9e05780ce858f00e4163806915dd0b1e58480af15f200e4026810f15ea11ac0de80cf081a04dc1448fba852f067c2ed8af28497147c1c241718222043c013847b1fda2c8206dc28b0e79030e02a8daa8117113c01e8488807300b4066808a805b00e463e808b005a04fc46c8039188e0444089824b018600ec010829b18c20b4436740c380722cf4061802d01b6092c2388171036e022c0da8ff3061a1712125c08b005a04fc46c8039188e10fc59e80c30222044c0bc81b51e363c54329807b00420a6c63080f385a211843394039811600b409f88d90186044408980f3007205e4125829b0de1092e1258c4f17be31a417b802f033e112c7a282cf1dce3d2a125c3bb07620ea41db817b049619bc705860f08c2160c7f98bda8497310c5eb8461022f3fcc2208f7e8073022c016813f11b200e4125811702f70b5416d8c42822f092c01c802d01b611c40b881b701e6130c045813f11b2059408b8c43052e118402b807f064a3efa08bc113022200b409f817b004203cc1dd83a90116236408b417b8496030c01c802d011604fc46c80db0bae03cc127823d007606ac0bd82f70cde182c30786290b060d047f98b55064a2f62125c02d01b611c4785417b80760a9c4384039805a0eec1d4808b027e236418b80db0bae030c079824f022208f40898c4f05ee05ec14d8021007600e40d58bdf172e067c2e7417b96de23646278c69059e0c9452140f3968200b406d80f30bae2c74045813f11b22cd4088811305b605ec01d802105362ce40f6c3250ec505ee09f88d9166a0b6c58e8111022605ec010829b16720c94369417b827e236459a8039164205ec0b98b4f08be346c1b18b4b0a5e2cfa0bdc03916422ca411e824b1666081c0f6888881e7022c016813f11b22cd40bd817916822ccc594807b006a10fc088810f0226008414d8b3908c20af43298f1502963d040f580f31641036e1dd808b005a0ea409f88d9062e036c11e824f02f206ac001807b0829036e045802d027e030c0888113058e036c59e8c7d05ce0a6c7308021036e00ec0da84398ad63fca173c0db18fa320c045802d027e23646238b3d01863184168859f0af9036e045802d049e091406d803b05ce10e206dc0c3011600b4163813f11b2093c11e81ab1dfe0eec1d4831710ea036c24c82f7120e0b3c16d8c688933310c1918c56882b04440898021084210bc27584ba858f066c20a8499058d105601d8414893304fc46c82a709320b6c2cdcb41033e2f7a24cc13f09323bfc048449991b20a9c15c849901b6229a24cc19f05ee2f7c5f18dfb01b910e624c8170858f2cf40cf81b4854f2e1459a402d8eb600b2048c3bb07620ea41db8b39033e2f6a016c2c70e220a9c04580c3000621f421c86e9005a067c3868ff30b8a17242cd8f17012219bc38c4091889e00f415982f10122)))) (q (q (ReplayFast.packedGroup 6 0x57609c8091087e0a541dd858f1dd63c546c5806d05360c54020843f02b90eee14d8315007e010421f831b08ee01b403b804f16da244c32c82a787760ec41d483b71e3a02fc6414295827202441538295008600fc02088db087e121418dc0050ca63bac78a8d8b02ba2dec2e08b9282bb0574189c0e302950b9e231847e852b0a9c09c829b0122000c0888113062a0a54178831305ce104c03b858f0b1a3bac26e847b1e862f5c5f4813d0c7a0084033831a88270444089804d00a2008409e8bd285cf0244153829502720a6c18a82e700060c4c178858f1f063bac32b8f431b4e2fa214ac13905360c541538091021e044c056819b052a181c2e48f8305cf01dc028804f017a2d5a14ac0030226043c05681a905360c545ea8bd300a2118c03b858d1f06137432b863d0cea19cc14a42a782720a6c04880710006043c0898023005600a401382e7062a081418980ad033606a45e98e011eba0a5618d81b70c1508165eb8b8708a202ec0d4816303fe061a09cc091000604e40008023005600a401382a708c20a542098313114a2e1c0d4820518b602f45b08ef3064a3e3a209c10f022602b40d4836117ad0a560388003021e044c1bc80ad03521504165413988260a54001849900a601dc2c78eeb02720bc418683788273014c03b858f1e2a3bac0018089021e044c056819b0352181c09c81b50a83165c5eb44998006043c0898c61061e02fc0568b65033606a40278bd900ee170c3034413852a104c2c7807700a6013c05e8b648827022400183bb021e0ec41d483b702263bac78a841908263d0c17880ad033606a4303813917b510661b080028827000c4528c43028a11847a980bd064a0c6a14ac041007e010c04482950b1e01dc0298f7717690a564528eeb02722e2c0818d3f186a31d42978c64827310fc14a805308c201dc7a9858d1f063d1c32b8167082615042a18add0272106223dc2f1061e0c4c60b8f43181d0b9e087811305cd104e1f58461087e0af47a582e51fc10de61878313188d0a9e1dd810f07620ea41db811317b60a9c621431b821e044c5b082a716a90b9e011802b0052303c5ea82a7862606a4056417180a200140118f7a812305c4048803900c62ed401c809100c60134592802517860b647f7409182e200e40268071000602441738c6918262d9459c807f06360de42c684dd0b3a19ec5f68413016606dc0e08c7108e20a9a209cb6518262ce4001831b06f2163426e867b17da16442f0845100720014038847b091611c420980ce86370b8418d8c6088f72ce45b2800309323184740831b85be0c2c62142e7812205c401c804d05ce0b64230831b00d22c9401280771ea616442f0847b00d22d4a23dc03900d2000c2288005064a0cac5d48bb91796122c238841389c213640db816902be066c0ed431b85b200e4002800306361bcc0128b2f163a2cac322859716790d167d1816686370b642308039009a01dc2c68f4702ce0dbc03880fb00dd0c3621f8f4a85cf00e40268005000630745a08b6f004a0c3403b858d09ba2f0c0348bf908d618ba153c31b1f5502460b88039009a000c127824508f60b9c03b858f1e2a024415381cd00d22f0c4b38ba2812331a460980910c0e2f62153c039054e01c40c1816d009a11ec001817105ce01dc2c68f47068a11847a9858112ce104a2c0c0710006122c26c84e112ce30a41654345807201c40c1806917850b9e7b28039000a174417382d9061b160416b8c7c85cf31a459c82e105be318462186970dd50a9e23d8f6502e200e400280710006033c153834505ce16040488b65061a21ba2c0c2d905a6165c62742e782e211ec15383bb076200e402683a9076e01dc2c68f4710f60b9c2098bda85cf11ec1a28f65007201341738ead033e0c345b7441396aa383c5f143458ba2304c5ad8c1d184a11741958f52854f01c40b880cf08f63d9401c804d0006122c2708697054e174460e8c0f00ee10fc2c78eeb1e961364178841b06b50a9e0388171019e000c2708f6505ce21e40cf8e3316a905c601c807100ce033c038803900da05c40c1824500ce093c0e6804d000a000c2cc8597054e2fe45e98be516560d145f442a7807201341538c2519362f8c5a38c57068b0b7c75642a788f63d9401c804d068a174c7c18077082607144378467054e0b7c2cd4467983a0b7c607434588ce3e2c09d8341838a2d6a0b8c2450072019c127806d039a01ac026800500e2000c1a08187068a16641858171184a303c5f28b5b183a2cbc16f8f8c82e316040b88b7516de2d5c7748b6082e305c42c68f8309ba195c321863d1fbe326a321cbf9180219645f44599891611bc27084d88b03000c1858bc305be2ec2209cb6f05be2d821a2c0710072019c067417180ee0de40b843418072019c0388345183a033c597803900ce2d6c0368be5009a01c400184131f1a0d04612441385be0c2c607434580720014001845102be0914033824f00da0734038834120ea033c209888286170c2c6a84341848a00e4033824f00da0734001848b08de136418dc4e1019d02ee02080ba83bb16047e940bb88a206a40af409581da083a01bc23d075212f425d844d0aad00b606680c70059000e0018037178e01740358c6d16220b6464b4003806e1b4c0018c810df62ff404a8b11006e2f1c0358c6d08d6000c64080cb1842) (q (ReplayFast.packedGroup 6 0x1c3e13c86f08e1b12b416546fd829a06ba37dc50b08311bd6286815504191bce25682328de312ac70146eb8286181a374c18f050a1344102806508ea3b6a369c3a120411b1613a815b0a1a082233acebd024d176e05585da8ce7056c286820c8cdf05340c046638222079476240e981ce03a4010466187e604aa321c5ff1d7a37f4554464188363ef231fc2490476082231ec1e709f507760ee803282bf0824105804502bd189637f8701086d183e3d987b1086d18360f385071e5d182e1e783d3107d0aae28f82aa8c0f079401041c7838e37f22edc3dd0249174626884ea80cb073c03281d28b9f3b5c79e825480cb019430641b38366083a2e4cebf0519170e26a84368b8317fc146459f89a21392187c5bf061d16760aa81888b37132c27241b3849206ca2ccc14d0311132e26584cf086d162e16786248b070154307458188c63e5a2bec2671fe907de13081f68a870b547c842bd88c20af218fc2db063d15061688f248153114c05444f587c63b2a263c43d0cc5126619b857c86030cec180448784c64002241c275201111ee0288cd288cf01547d0437984ce0de2165c27905950a56135829488bb01642414033806634fa0fec32b08ca070424384c6834f11440d3415d83fa057202ec45300b9112e0248d5288330f7c8284413809238321ddc28509aa05ac76d437987a241821aec3d11c2241821a0cd5106c206aa18dc3cb01c209ac08e431587aa0d1c20740a9855e0f7405443139e7204aa188c3ef02550c3e17283c9073d0b2e2858554854f092411c814d03590a561e9811e842312d47014205850a13442b2412d87e6158c2618f05025907b628e8fb083b3028c13d814d045a3b440c4824900f201ec10380e71ed1069e02081a902c505ee1838311077905ce0bb817282bb034c27a414980a219d202ec047056500fe02e8f228053001478540238052008c01f8b088047008c01fc03f00c200b2011c029161a00a40a4800306c2008c06586f4804700a45868029000605241b08afd15f200fc14d8023062a2bd405e831f15cd008e21f80050046194c32c847f162a117c338837b163500fe014817b0292032c0bd8029034e000c0a483610dfa2bf421f8b0108c22c1415e86530ca23d1c0ae80239e2a3bac21f8023007e01046c58aeb06262bca0aec02902920764026815d0cd507660ec815d864a05720bdc17b0059076608881130ec21d8c010417b819a069c001824f048a017c02d81cd03da31845b281d917ea05ea0f6c05b00ba2d4c0d380cd048a017c127805b039a076400182d105aa2fd462341d980f2167a0d3c029161a03346348029161a3074127824518fa00b402f805b034e160c0e6870d064a01e443f41a780be016c5fc864516dd05c602c863e82bb02f457341398222044c36186c5004102ee1958c60812302f401c403781ee0e22014c0710006024401b836108ce02ec16c82e105be1bd42e78379188600a40028c0880530a6c001810f02260c540568be9017e066c0d4846316c22f5c31780290b16181a05dc0370122000c1b08c4f05ba032c63e4037812200dc60e8419189e00ac0ae8bf9034e31a405d846b00a201dc0b881d90b1902ee01b815d17f201440488419189e00ac0388003027201dc5ef858f08a202ec0d481631dd6061c0ff8201172e34fc64f41a7806e05745fc80510122307420c8c4f0056000c0878113034e0014033813916de01dc5ef858f0b1a06a477584dd015a3e841788f2a834f0a6c01b80910222044c0d38bdf027a010401041a78122057401b8bf900a21064627802b00ee163c78a8eeb089604e46c5814b007e038c5cb415d806e02440ae829b062a3ddc5e1415d8832313c0158003021e044c634805302ba2f7c0d48041015a0bc4187807718fa163c7758f4b017a10445b783251ea505760298419189e04e401f8b9700a600ac03b81030b1e30f47758d3f193e14bc64441398832313c225802b021e044c03b81ed0b1e066c7758661015900de04880710006043c089813905360a5401b8023005600a4013831506f20814056834103520b2a01bc295027202440018037034e057415381a705360ae418a8043174905760488139006e0a6c0ae83150086236a0aec09102720a5401b81a700060444089815d1e420d040da8c83182e2fc4220831a82bb2fa40ae8051042201da1a0c44f05690846607907506b9069e00183790112043c0898005009a01b403380ad068206a42cb8bd700ee2b7c5f481a716c100de14a81390122000c127810f048a044c1508037042200140268067039a0d041878599015a066c0d4807703da2f54374835c8683305c1dd8bf0842300dc14a81390122000c10882a786822fc402882a68683093c1228599017e0732153c34108c60a9c7bd83bb96d2190431e42a78006093c12282a68683000c127824517ca305c0288463054f16647bd81cc842300dc21f82a1052a04e414d809100e2093c12281cf054e2f9460b8c2500a20eec020818304220d0443d43bb80060c3c088810f02260084056813d033607b45ea42a782ba41d4153804f00ee0d762c68f8309ba195c33a8642854f2d5c153831b80a20d720aec071015e0a9c05f845d17e201442ed4037812204e414d8315008200fc036843f052a000c18d815d17022e3c32c830f173e122c48984e116a2013c0f6819b006d) (ReplayFast.packedGroup 6 0x3e545e6434582f22e9c154c179090a194c77582a908b6118c5f38daa855305e40be848102e213742a4854705520d1433d8b5f16f211cc1c1852696f33d1c26e8f8b0cf60ee42a483af074e151c1da8b790a4e11b40608f1c96f30dbc0b380c116cd2d7e0be8b7901822d7a5bcc21501822de21a2c2a902f212047a38c0d068a2fba606c1791c320df45fb4be782f20a6c01d854b0a9204f46fd843717d611540aa8c0500663db45c142a985520b340bc817d090205c426e8c0d01822f9a606c17917de015c0608b58855305e40be848102e2137415480c117ce2fbc02b8b5897cf19ec02c8b668bbb11bc26f42a982fa0aa429b417197ce30340b88215185d05c626e8bab1e8e05c41668c1482e3151c22e865f036e0dbc7ca8c2702e203045ae448182f219442ee8c1f17ce118c7798c2b090210fc7c38c108bbb19440be8179090a30fc5fd82150bb9382e7d1865e9c03033463f45dd82fa19442428e010bba30fa700cca302f22fec2a58547036e06fc64e846d09bd37ee2a58549027a0a6422b84369bef37dc65185cd191537de0bc817d17f6085461f4def842a2fea6d9cf971de632aa6d5c46108c62fba045cc8f011631ea6d3cc6b18a20b4c5874d8b887e10f462e4d7383423d1268ec1a11a39358e1158ef89abb11c40c14443859e0bd4221866b00023d2a6a9c25903c60a345d885fe873b0fd46fe84c50b7a0e7269fc0e115b6229269bc27907ae40b2691c2830acd346e095822315b90e061c0900299d71b2c11086c68ccb014403b465f88d61992017c2fb005e197c7e84cdf9f120732669c56f14e532c62b889f6995324ac24b8a82994b029c0d74c9f850609b41494c9b8236325e3118402992309b41048292991b09cc2aa4c8990ea32067d3812a98fb2f4c2434c7984e61bc2250c2850ac90ba625082e898eb02c47824c7184c60472337c22d0cdd0d0e02b8342988f09746234b9b84fa2e6a305c3c50c1531b6131905898d3093c0118495047a06c21c6c05907190d76133835c98cb30c45f68bdd99d60b6c6804bdb97b635746b981bf1ac52f6e5ee8bdb1c3d311e1338c4698c3114c1594c5b88ee10da62bccdf05a2338222cce5905a639720adc50d02b506ce0d982b082b7056c22c4c53986230d66758c351a01082612082370411313e06a80ec987b04f461e4c4b87be156a623c26b1205310e16f8e6c9883097408f4c31986239dc1698e8c987b05040d64c3585a233ca618c2d905be3992616c3c307822832614c3c3078225da612c495004530860d0819f1a6d30766a882af0afe114c1064c1b878a0f045154c13878e0f0c1e0883a836701240d94c0f87860f043bc4c09878a0f1c3ec4c01884610c425f42ad88360ab25fec3c5078e0f0c4214bf9878a0f1c1e0885897e30c445194bed9d063a6416c8cf897d3113c1574be584ba096c12f87f097c716d409541b384ea010c02381b297c33bd4213835897bf3af409546079dae181c12a4bdd838206f47184bdb838a394a5eccd23034a37da5ebc3c507860f045424bd5960a2f4e7d3831097970c444f34bc7852236ea5e1c419205608ca5dcc44d09752ed60f1826301be171c57c81f497633af42f785f7024e070c10c4ba983c62d6a5d2c44d0a652e8e22881628deb08b437a4b9b896614242aa4b9783c62bf22edc27b0bb52bd627e8af490ab037c42a4b938832218a483c90702552e160f18af4970309640fc4b7b81c62d4a5bac22112992da628d8b6896e7146c1aa838496df146c290902896db038c0fc4b698a4212720dcc1b9043113de23984f696cb038c8274b618b7217cc10d4b5b831a09842bc421b83c6086a5abc2650aa12d5620d845111b92d4e2db85e903f12d3e11181f8923b09f448e4b4b84421722586c22116192d1e0d5848b08a212da57ac26315ea2c1210dc22304352d1604481aa8733098c2f385ed0bee16241cc84868b63078c2d84b4185062c92588c263160a3b845884af3895a2bcc2aa468795c2145c3434b3f844607d2570c3ed15c12cf624a8b3989fa154259ac2a306d921560718854842309f41084b33827a04fc0c04af581ca2bd2597c4ab0aa512c61ed84b096570fbc5654b2985022c961178292963b09cc2ab44b189622c6e28485528c4f0f6c7018557094212c43134b158bde3af410c812702ca02bc0e64adb95b616b2586cb0d057d2c460729038961b41741464b0584c60f34072811c960301247ac4afd87de086c808812a95f317ac2dc4af59dc207e23fcc3d304d61fe414a4af3836206b40208fc68b87134c2e14aef844a227a575c74d0ade1eea573d01104312b8e0b581d095c3145c2b04adf84f240b256ec5b915b7169c084477d8efa1dfc0104a43821e3b341ee877e92eb01ac07e4969927215bc49d49138b7a08d2483c5b90b4e04121cec6890ac10d961518365073a0bf246ec1810312017c77e47f98b661fe246dc28305252366266856491af0d44189c3ef062522961e688a4914f0f3412e88a581c20472443c05b00be0732442c2b31aa2010c0d544d7885210bc26b487d801a007c076487b895a1392437c86f0b7121d61358ec28c7b0d5428d85070c7921c61688cf090df169c08547f98d0615423d8c24903551d6e1358eb31d851c6631585a482eb06240c0805f02e91c4602f8ed28b4717bc2d145c787ea04aa281c5c70a05))) (q (q (ReplayFast.packedGroup 6 0x11843288f4706620dbc32b8f83004e0b6423080530ca23d1c335833106de0c8c1928b7702022f32013c05300ee009401380c901fa022c0688fe9172103265938fe91775022e5918f23164d014616c846100a601240bb80511ff230ca028c05105b21184029853b011600ac08180f30a82194c3288eeb1e8e11ac186833107920d441b482e507d618ea045c05118ba040c5c48f0f1765018e2a4854708ea149a028c2d908c201240bb80511de619447a3833106de30cc0818b89176601a4791405185b2014c0158fdb1fc9012601f83b50276014457b804917d60b7c5fb852f180a14b460384c70ca63bac0198b83008a07fc07880d1174d012601f805115ee0ed409d8251047e115c0248bef00c62fcc18582b50b2d018e1d78299027a115c1d3854b0772094c27b8c0705c22fdc2978e55180a2e0c26380270cae3e0c03b8ba7009a3c4a024c03f00a22bdc1da813b17ee115c0248bf3056a0c2c59682c717fd01262978c05087a0b640298049057a195c7c18077174e009c5c181ff1ed9014609d83b5007e0144116846700c62bfc0458f5105ce2c1a045c051007e04ec045865109ba2bec2338b0308ba06dc578867b15d23d1c064865e80c7014401f83b515f604ec045865109ba19ec574846716062bc403186531dd610fc168838d161603442978aed02922c62233c051007e2bec09d808b0ca2137433d8ae900ce2bc47898b0a82930b44019408b80a200fc1da813b08c611f421e8b190a5e2c2a041c463087e11f2028c13b01061374328805105b21202028c08309ba194409d83b500a2052423382a118f6022c1708f2682930524233c47b08cd11ae21f82df1f5905260a4843b0616323a0a4c46308f9014604184dd0ca2174c7c1813b08c60ed4297846b08fa014421d843d029232ac1708eb106c22d32235c3b50a5e020c26e86510276119e231847288270bc422882a9835212fa041c05102760ed404182e105be0b6411682a918220b9c60c42a98cf63e2c15482e7188a119c62c42e782a2104a154cc8518c635145b541518092094411f8150829310ec21e8cab0616321a041c3b508f604ec04182e70cae3e0c23580510276020c2c086571f0619447a38f8b0cf605240db8c5916c62ecc03182a9188a197c1b78f2300ee009c5c442e79b160b9a2c0c46300a23fe4608447b8a92151410084550a1d020e09d83b51bf6020c23d858108de3c9c613458188f630547f28c2b08ae15242a282010a1d11ee6fd865108f6309c2378c150c2a2eaa23dc47b16ba195c7c1805100ee009405e8b308107014409d8463076a3e2c2c78083040207fc6578ba1087a009c23fc47f1faa1992041c0511f1619ec5bb8f791d622d245e6806300a2069c0418ca71e421604068865717423e0c7ee458f8276121409d83b500a219ec2c785cd029206dc7bc8eb10a8e19447a3865f06de136c11686450202177458f4645964e17760d384ec8b9b37ec237867b16ce2edc7bc806300a23ac403b8b3b004e020c6868b8c8b1f04ec33d80511f16120432b8f831d62163c0a481b7076a094411f854709b613847f48597836208b4209458f96ee02fc5a44481890a04ea235c02b0cc9119e2a58251048e151c2378d45039a137a09dc13b178905467f48597036104ee1da822d007e2c3c09d846702a2322c1be8db112ea106c004816282a300fc1da8b0f045a04ec233829b17f6014460f854b0a9204f40cd81510bba10da233cb0f18a200ac5fd8c1f18d6369c235848116e232b423344818056018c332858f0b1a3bac7a3865f06de3c8c5cc8033191614bc650413b97f6014460f8dfb0826066c09d846d0b9904ee5fd848118d637ec024805104a208fc23c813b168606c42cb8c7f05ae3ac42c686159e8e382a09dc48118d637ec22d8049053204f40d480cb00a2307c2a38c7f05ae19145b88063010600840688b99004e01dc2c684dd09da3df409d45dd88de173614b8c9c890337ec2378c9d0336014414b8c1e876b00fc0c342cd807e01dc160cff71b4d093611f824701b70a4c06d41f182062e520b8c02508763d5a045cc67189a324c2378dfa807f05e40b8803f059a09347e584810a920ebc2a383b51b560e1c0f8852708da319c16a8bf701160b042ee44818b9a3fdc24045dd80b22eac7c58bcc89032edc1688bb288e7362c23e424d859a00fc0b883af076a09341c784731fee0d14206839288e73fdc0f8424d859a00fc0b88179019a018414d803b0a9609441dc82470a8e09341da813d018e03040e680870042035c72a84810bba11ca240c2db177511ce5f58b3718922d8c62c807f0b050b362398df902f205f423982cd17ee30ec10a8c9488e700fc0b88ff7019a0d161a282d505b631121a2cc6305a23122160c43b1f0907c663382d1189900fe0be817904a208fc123824d187e2fec60f8df718d601642358bc5042a328c1a2846d039e32740df8f8b0ba61854160803f1732322c29482931942082c14581f112850b061b782c1064638021a2c5490a8e149c1bf8c8a8553152c2a385dc82e305f40bc8171187e0d1463582a90b9a37bc651434582e2120426e817917f6307c7a3854700b211ac22e865f1f16119c0db8b5f06de3e5464e42a9991605c62408f4709ba05f40bc817105520d145e08baf08e608545e844738a8e17345db805908ba197c7c581b706de) (ReplayFast.packedGroup 6 0xf6417287710d421d9c29e80db0ed60fac1a885fb0b520c6a17dc3d71de10bd63c084970e050b9e7228df3034a347a166c56d0ea90aa61408f4e849711146b9416785320aa40b3824a858f0fdc20742c1818235aa15ec73f05461d1215ac5a10bc5059e066816685530a6c14c8e6502ce0aa4746425384a63902154c2db019a3a0a129ce4f05a238f2126c19f1a79092e1258e6d05a23a62125c2d5059e39da123c65b0bbd059e14d82991862059a0ffc7390d7e039463841f18ea215c43e04059837e01647dd41dd8ada1b9a0d4c2bb0e8105de1378ef882e308a464f416d884200340798b4104da058a0b5c7c10ada1efa0b3c299053630d20abc42f08521084219860e82a309cc5a040db87f6036a09dc29d053e04ea0a4c3d520ad04ee20584070779048616f8870820310bc21484210866189437e872e81ff007c00a800d00360ce419e877c81e709bc5a040dd84da358a06dc29b053e092a068c5ad019318b41b340bf8f1e0cec3c040938812022e2a383f91d9901de1fc831480db122c24781d280d3106c21284ba80c7038c06f87d080bf223407087c880bb0d8402e812480b7068c14b40578892067c2b58f1a80ab0cfc19e8a7880a73bb411983d7026d01461eb8b1c809f0c941918b768093118c23f403f864e2d9a019c43f0066077477584171e75009602b83250b15000601280010a8a151c45888b30ada15bc44b402781fe228c44f856d11410096013803f004a0b02013c025007e3d4401382d905a2012457f4027804a00fc7a88b0318c60b7c0138c44807f0094066803f068a31ac01280cd007e0d14027403f819a00fc0128001089635440cd824704a2016c02f81cd047e151c80284db00a2318c5b38bef182a31cc193805480a3091c12881cd0a8e136c028805280ab06f44c24053848e09440e68c1f0a8e136c0298bf316b2300c19281c11309014e2a384db00a62dac5bb81bf06462612029c54709b632740de832b10fd014616a8c1916d62fcc0178c84809f31441678c7e804b00947fb8c4d1bf22eca024cb07004f00040a8844a804b009416f8027004a0b7c01f8b0b1bf22bc201fc0011f3100be02a8296804f01ac0308af0804b322c6fc8bc4800301247c48025000200fc5818c6b05be3fdc622402580020094028805318d6009c228845502ae05546378c7700d212143298eeb00663db45c6402780a20124000805318d610fc0138c63182a05dc012802b1fee018c036802f011631cc32c86571f0601dc02780bf16cd022e2a585491ec630541268c36805f31bc2a583b90a920e9c59d831d005e068c17d8c730df23d8a036c0490002014c0bb8c37004a094411f81b102062edc7ce8b8c80c70124000805318d605dc61b802500a200ac01f854b0a8a018c3298eeb061a0bc40818bb7097e2e342cc814f1ed9018e0008053090a31aa029c13d0092014c0aa815708aa114423b8051004a05dc031806d009205dc012813d00a611dc0ab815500c62f12036cbc9179e01a624286531dd600cc0b88b7f02422c9a031cdb118763db40f840519fee00040248c4508ee2ecc6d88c4c804f00940248001027a009c22a805302ee30dc5db81031e1e2e32013c0491f12014424a8027004a00040248177186e31ac6d986531dd6040c5c68e55188a00ac6ac4051804a00040248177027a014422b8dfb00a605b461b8bb702063bec5c6405180a2009c031845102ae055462a8cab1b66194c7758033173a3db45e4406380a2009c01280010092152c2a2813d00a631dc6228ef300560d4c3298b3b1dd63d0c17882a918dd014e2a585490536316a028c0010092152c2a4813d18d6326414d847700a5009e01280010092152c2a4813d08b637ec013805118d6326414d805388a210da028c04902ee0004012845b1bf604f4013854b0a9208fc123845f00a2014c22884370536036c61b40538126323c0298bc880a300042a583b904a60ebc1d3813d182a30bc611829b08a213da013c02718a2311422f8c5f17660e0c031402788b6104401582f51e963bac329848518d601b46458f29178900960008049007e3e245814001804e00fc0128b0f08c23fdc57f843f1f2604f42a4854b00a200fc0248025161e009c7fb8aff00022c1c57880c9011610dc00f806901f9022e2388b171c1e022a064c46106de059c02b808b818a2ba2029c37f00c5014601f8025161e3fdc57f802708c2114422a815702aa2c646d9865315e23bac0198f6d15d90006024803f004a2c3c21f802708c20af41a986530ca22b947758f4700a62c5c028844300021144589405188e2152c2a3832509be072c574400188c2152c2a286850886000458980510619014e01f8025161e10fc15e86511e8e194c775846106a62b94013854b0a8a0c8c2a1844300022c4c209830c80a306a40284027807e009458782d11fee2bfa012c2b9007e009c1608049004e014c15c854b0a92022c14c84571ec6327406486130c2e18a42ca82cd004a2d0c7f48c7f1aa20bc406e40c9804e01240458dfb0a96152414c84571ec632740b5845b0662383c1b78b7102022f12045c049004e307c0bb8c3f00a60ae4628802b059a16342c88f470bc2022c64e84651c1e19ac5b88323018a31fa045c54b0a8e11c47e184de80a30bc425f402785b2121402480511bf605b40b5854b0a92115c14c8f6305b2)) (q (ReplayFast.packedGroup 6 0x31c24086ce82e705cc3e185730eb105ce2b882cc8277000c0b3813b0ada1dcc19e879282770cdc1858771067a1e42001c4d70b9a000c19b84d7027609140b986b6848b0f540a48c25011505ce2ef84d70f021dbc09d82990f3621f407082a3170e024a001c24502e6135c2ef800d053a0a6400d85dd027612e400180ad0692343a25cc3d709b208f477642458bbe135c0b9842f084212e417a858b048a0fe407f431d826a173217ac42f0842174c25d40038a8e0fe4204842f084212e414e82991d9a0c7400182f50f7d186e09a80fe8c2f0fa42014615831e09bc06581b089b30f5c045417389ae173426b85df085e10a426c840d031e0a1430a80bd039a0fe400a8093047a008c60b8495026a06b42b3875102e60a2c61c461587f2151c00a803908123b32309c0d90112046a2f1c2730525177e06d85dd81fe162c26b45d387b612e22e6c58b01fd16860818d848b17162c0b383e90e62168468d45b5878e123a2d0c0e30f35165e29784188b23097469f458b8b16059c1fe85910b2b1bec09b45918ea215cc3df458b850611cc0b381310d6e0a0c2c8829302ce095c2c583c707d2100c32485ab114a1e6a2c8c28303aa04c4117858f8dae1a4c364858d878e31f20d4c1a90e9109162a38ecd048a08f42b385290aad162e0b3876f0b030cf43c741a983521cf22a5c3c707821ab2240c29b053212047d782d10a930b64674448185360a6473181211d09112e45280e11d65059e0b3844b08b30a246d4444b86be112c22c827f090111661af8459075e12060b383e9090215cc3c8445986be0f8422c87750f160f0c2a1833f0ec511661f0835f02ce116427e8419090313dc0b384810676059c2a185730f55150e242831088b30d7c22c877b062216dc31584810df61c943bc80e30782413a240c5730f0911661f083a107860cec201801f001a191c3248ebd0c3a15cc1c686fb046603c424a812501120c021c6c3110f550c36142838c82db097420186231149059e0b683fd061a11640b3430d8e7a033424086ce82db0c34141816d04e62c9446d85430a5e14b42a4855682db0c3414181d507fa05b411783930a87059c367416d861a0a0c0ea813111b609b40b685428a930e84691416d885205b411784eb09a223722a1cc090d261b5c63e86c8861b0c342258dae8a830f141e1875508be1cfa29dc4851bf913de1e283c30f09131e3c887350f3e0f9425ac0e31a35123e201862318d912162da8402890308bc0b6818888ff09b423dc28308d5119e2338775067a1d7a239c26d08d708ac1494467867e0cec3b14325864a1cfa1d8cdfd05ca02c419d8f0486a70f1c1e186a4824712ac11940ff82460ec4359800d003e006c00a87b306a6117c3be84630e0202b4047876d01fe007c00682990f2e03b41518d1288c709f4256855482470ec435981230e9a03fc12e800d003e006c00a87b306a6117c3be83d1023a16b431684fd0f2e2cd43b6446184fa401a1d8c4610e5e04c43a6822706a6106413f83df01fe0a6c2318433024a02f41d8852f1b22363c6a183431b25118e230800d003e03c2230c6fb06a5117e1a5830b87b60c2a1b4cb050c620da21a9c35307621edc1c9844b15d51166225839287730ee422c8ce488970a6c00f8015053e0fec28f80f7071d111656e8310882f075c0e3c18d0162071a1afc29d05320f741a580a5062d0d4e091841682af12b481b412386be11143db827302461cbc13180ff06a6055c2569037077e112c08e43538e02055c1a98715031a11143db827302461cbc1318c7911b61dfc3dd83790a7e16c2225c5a91d7a236c2e387ba888b1e341a9871501fe21d4208c5a9074f3af46fe438d89a2074a1a9c12306a61eec3c682810e5e03fc0ea87a507d6346a1a9c28107ea0d4c1afc22f0db50d4e07f829304e632243db412382461eec36d822904da045407f801f001a0a4c12083f519121edc0768410824705c436d41018506075207fc45f089611141ef87b704be1e3422283a70742290c17283dd0eda03fc3cb82a301c60f7c3db83bf06a6048c1f9838d03360d7c24a81010db50d7e29e82fd0c36187c2fd867f06bd0e36217842105360a641c684bf1cd239c416c80cd19dd111606c842f08420a643cb80e30e5e09dc22e812501961dfc051876d05461e3437d80ff071a12fc7384353888a0054006835300f90c3e1f98351061e0c421a9c3530e5e038c3cb435386a61d34098845e86a703641a986b304ee11743bf876d045a1e5c1518299044a3962222c44508bf0d4c359444581b21e5c071872f04ee11743bf876d0546111222ec3dd014a0492222c445053233b2225c1310e9911163cb86db01c61cbc081829b05321db4116845888870f7c065843d84fe0492219c3df0196049220bc1310d65104e1ed8ade8823142c13c820a8773315c16c82df1cad0ed614e8299096a029c77243b182ce1db21d7c545021e0f7c766438d8f6e125c3804383845a0534106435381c21e5a1a2c0e10ef10cc624b857c864f038464d432586761d02186c1670e790c2e14e8299208900d61d88035081d04ee08783d90115036e0b380db026a1cf206dc16701b6005401a840b0276022c2a287730ade1dc206dc1670ec61dbc0b380db0ee615bc3b883d71a6e103c390876707ee1dac5ea81330d41036e0b383f9062a103c3af83bf07ae) (ReplayFast.packedGroup 6 0x3fc0f8800102ce01643a085710f2500060f8801500020d2c07f83e5181e0cdc20186490c3a006c00185ab02ce003400f870d0ae204ea00fc01b000207c400a800d069603fc1f28c0f066e100c324861d0006059c2b8829e801b006c000801f001a09fc37d80f10865000e07f8c0f066e0f9402c82bd0e7e0b9417e8345092a08ca000c01501fe07c40b3805902e6005407f81f107ca016422f802503e2117c00083a1002a03fc6078167003e00342b88adf0f461e1c07887390676089c071829f1b22165c6d04001802a03fc1f281f102ce00041df80030036117c01985710d7e1e1c05f833b192e3ada019c1f10036117c00a80ff07ca0164012c32506a5006e00a805901fe07c40b381728007005407f81f102ce01641d78172800307c4001842f0842006c08783af06be3b3401280bd000200ca00dc01500b204da00ac1f1000610bc210829d0532036c204840d080a022c00a8ecd0a8a006c01280bd09d2091418b84be804b000c01f401b80b21d0417a8792802b036c20484050116103400f800d026603b40f8829b002a0a6400d82510122024c3c986a905ea1e24070845f201e2d445c58b87171e02b40128b2085eb15bc3c84251803e0034076805905361d1434e874101c209445c58323171d022e001808a83e3000c0f882f501b61024202808b8bae022a17ac5cd03e3007c00681f101b604cc204840d080a03b417a86b701c21e6a17ac29b04a20bdc7668b8b05ea2e3a17bc29b17222e3417ac3230f1d09460018b9f17423b320f8c05903e203fa05fc0e10f4501961fc856280b30164032813501fe0fa405f831d0f8205ae24285c6817f019409a80ff078e04c435b405980ca016409a80ff017e0ed40b541dd8506178a032c0650006016409a80ff02ce21ec0ee4179814606aa032c0150852019477e8003045e13ac066818680cb0164137800308520a040c78b2900c9016609a80ff00b209440b3817905120d2c17b82cd866e1002128c13501fe162c3cd813501fe04c42a58059066e05e420186490b561adc45282670e0506a613388a482d7162c0b541a584e62c9205dc2830ac9016605d876f017601640d2848080b3016405d80c7053a0a6418b82f50631069609a858101fd05e61f382cc80b304d407f8467085e108402c80bb0975016602c829b05323a1c7388e9f05a202ec3b7405984a2000c24a84e30ede12040d4813501fe0a2414d82990f02131c0d281b502f2389c3cd82a31ce6398c02c8e2284a3000c24a84e30dbd06a624a800309c60a6473787810ede0a8c3cd41a583421c0a0a4c1a5033e392a09dc6bf0f0e0de438440bb800613aa027c2d505c2339a01fc03f009e32141958b6a807f000c14d8c73007e318a049c0030536126424480bb190500ce25f84e8800700cc07f81330276000c049803301fe0d1c0a484af061606a462383d5092a008c04580db04a21e7c45285a91d7a0e441c6425185320a741ea83170112036c14a85a91d7a094418883910f5d094606d856f06220e443a441a98276000c049803301fe0d1c0a483d5092a008c045830b0d3a1aec2b786be8127024c09dc0330c35024e049873f02761d0419c873c827700cc07f8003069a036c14d8299072206a2049c03301fe036c049813b0722094429f856f0f0a1e7c3d5830f0f2109463c387af0f461f0c3c9853d061d091606d8409017a000600a80391d9a08fc1288001035504ee01980ff01b610142048003002a003400d8545201e3b3405680388127000c01980ff069a036c0498023092a13b2019c003027600cc1f382450ae20bdc200cbe308050d4e17b8167003e003414c81730e7e0d1437d871d0e8a03c407182bd1b2d0d1634e848f0e8a1c74193870d011e1bba17bc353026215020d4c2bd0352398a15ec2bd0e7909160198571027609140988324848b04ec14d801f002a0a6412286a510fa0d143af80f71afe0b3c6c0424586761aa443e833f006610041f3801f002a0a643b380e101ee04ac2db8d7f0b560bdc08d41ff8456142c648403383fe000c276800303fe00cc26b816702e60ff400f800d048a1204063813704fe1bec2c7c3df09b303c409243318b920c42019c00302ce04ec3c383310006059c09d81310d7e12543c383c303fe0a6c00f8015053213640478709095a1f0c1f4826b01ee04ac2db8ddf191237646f3867901be0b44019855089b3000c09d8167001a006c35f84d9015a12b43e183e909ef320414a44d9800607fc0b3829b053234b46938d3505a21dca26bc00302ce04ec1988786898f0a6c14c833f0973392471d82d11c7d0cc619d8792859b0f943c941ff8006138419b813b02ce07fc0b9823306a60b2c14f83e70ae21a74247871c853f1e4c35f873907ca123a122c73d0ae21dca0ffc00302ce10bc21484df03fe000c2709037074209cc646813105360a7c77c822f059614ac29783850b1d07fe001816709c20cdc09d842f0852137c098861503fe15b43c987870d7e0cc438441ff89ee1e143e186bb0e0e0f9c64b837883bb1b9c2b686e28277000c1a5813b00060c2c371800302ce077409dc2450006059c1858173027610bc214829d053208bc1668481018e0c5c1df84df07d23be4201826d0c92131c2d5856d03fe1e8a166c7710ada1dca122c00302ce0c2c0b9813b085e10a414e829907ba0c5c26f82711652))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c3d4856f0f590d1e1a3828f0dc90d1e28b8dd485231ae435a82910856004c00e8019069a0d1c1ea856f0d7a0fe423380f7081e1a541c886af0d3e3bd435380b901620aec6a64347869a1a8c1a3853d002600742b786bd01ee0fe420783a30d561a9c18790470d5d0d1e29e83910d561abc18786a6852315cc358428f884604fc21a813d16660d1c148822d0306031c287827f051d112e0eb828c85232ccc1168290887b0f6c597443783ae0d720e7c4d1039d10c60e281c11c390d1e599802d045a00d41a386ed0e36078c3a583e9026e04ac2db85b90be6086c28884190ea614f42b68b5b0e9e1d5c102870a868f00b4599822d006a04dc10f84310856108c09f8435027a106421b83470e5a1ed437f87b90a7a183c0c180cd09d61344389843383ae354a1a3c13f027a3ad42dc81830b4e01c4085432587be10f2148c02d006a04da147c00b003a163a138c22f166500b60168237051e04c4247412f898a02c4097423f87a6121a09cc1e30a7e2d6c2db85c68123131c582402d805a04e41178091006a15142a386e102ff1b942b686d8827300b411f8292812300b411f846a805b002c0a08013028600640168273091209540118039092a380c056402d827202440a0801302860a440164139812204e40a08013028600b6016825482732ccc138409182fe002c0a0801302860954149803901220224087800b002608bc11586910dc21b0409c86c704ce14f414a818d0b610c1616d8ede82ff04fc09e817f04e31b84138869107a609b436381350db2121c15fc3e9190105fe148817e83df145c57e40eb8856004c78540c38a2e086a040c1e3162100d6099803509ae00d409986ab01be1ca201bc34d081d00d6099813501021aac0998135010200d439487430f3a15bc1e98c7d006e0d343cc40378f2a004c00e83f70722103c1d187a10a3e00da040c035003a002c075842b0026020434c869b0d720f2c27f831d0ade1abc35e83910a3e03dc240408181021c6c45385a91d7a04ac1f98726810300d41318b050b5216ac2c48ebd0bde18040f784ff08661d4c1468263027e004c00e80f703c604ac15f8b7d1af2049c11a83f308d2020406141ef884610d401a850f0026007407b8d8881f3117c3704035806a0e441828493002610ac77a842300163f0400e80f101f201c4099840d09ae0c9207cc493002610ac77a842300163f0421a801d06b203c41eb8545027a04cc202840d026a03e426b8325018e03042ea8039077a0b8c1a383cd03de1cac38d8351114e0fbc2d48b7d0bf507be1e68263160a112c2d6822703de18b48278746868f1a6435783470d35135e07080e30d31124e38f876901c604d439d8347844e1112192c325068e367416e8d94868f0b4c16b8d96864b32fc65e82cf19810c1601a83910f2a1ca41f78133026a1aac3a180df075d00d609983050016007407584d704c600d406f8347011204642d48ebd01960c921a3c49307ae103c1fb879518fa1e641e883470eed124e09f813d019a060c36a432587ae103c072c3e1025500d61eb8013006a1514218801901ca0fdc2078493069213f41778ec1064903960728013003a03e46c244d7803a002c07583050d5604d434d822707ae10ac211800b0026038c26b840f06920334159869f1e1630c466144d787c20d7a1a3c3d7062a0d1c2559020893b3af418843058e521274395830505f61cdc25dc51711ad0c1624e872b07de007400980f907ae15140058435066e101c39480f106b20d445df8d85177a03841de869905c609fc1198125092a0c1404486190e4512761eb83f7081e04fc09e80cd03061b1a249c3d70862108c2a99017069a0d2425d448f891a123c2498b330d21124e06f801d0016123407584930939132e24384c7893216a224ec013003a03dc6be44999d7a171a249c223091a123e59986c6891b002c00e8143027a03b41034489821e151413f8ed689033c2c1c5446787f2410a22fc56f0dc910e61f483f507e62ab221bc5710ade1ed2219c733044e1d4a1d6c221172d0e9624d83a51e060e841d68eed0476124a1d2c23704863bb41d28492822708845c240918222044c010809120b510be6658dcb0206360a0e9c1d302e60732214cadb10e910861f485b4881314f41e585f886670aec19942e98b6e16ac4534197832e0ba2200c51d09aa12821b2c3c906c90ed6292852300bd0ebe113835e863b413c18e831087530fec2b1438d87be08cc20c82fd17710da629f830e86bf2b740954353857637821a2c3f907ae159c17b8f02865331d46fe4325879a03941b4431d8c5a16e2185c55707420ea42b38ed703b10bf613e891d17363bb4251805e85ef11b4776848b00c50bd60338f0c857b0d441f18370853f0fa4200429d88a6156a042c48d010a0bba000c0010dd50a6e000860681d30004074429980022da2128c00116dd0916000862683e300042e141ed8002173a0ecc00103d905ce000832882cf00040ec413b800240a208dc001099503fe000859a81eb000482f40db8002415205fc001093902760009024812f00047b4409380023d8a045c0010ab1018e00080f480bf000421b40218002008202cc3fb0a3e158a02ac03d056100fe070811a8067067c21c40258c9e06d200fc001013a025a00dc06300bd00560048f74801b01545254003867e0cec52a4001802a) (q (ReplayFast.packedGroup 6 0x19be503856d141119ae516856d14550c9e04783268ccb03844d3420984120d0631e850d003901060b1804500820c92159c03d056506b66a8834103590e2e226820e86af0e2c1c28f7706ad025e12480d7012d0d561aa817a8cbf064404345938b260e1a32dc1b10c5212da295c51b0a551966538856d14e51556557856d156114ae290852b0966155232bc41b1ddd193e75781ae8c97053431f8ed08c8b13ac0ac84de8c7725cc2b689708c63262c2b6898c8c5b22cc2b688b08c5306c422881aa8c4f099413188248c4b078c06f8b4e8c3728542b68a168c3326c42b689ae82eb08b40ba412d85ca02c409641b3836615c42b98ad8836728fc2b68a3c82b706cc0ad461589660b2a0d9c2af08a606ca307c8a513c90ea61d48ec9070913be7fb81ae888f00f432540818442020215bc547031e0ada1b1cf891c5505fe7528ea31b4639bc1b1844709de05fa303c3a31f6517ee29882030a6d1526043905305da123a26ccfaf02421524731435787460d5c26c450f8a1e14c22f7cf891a8a3b6a2f1c01706ae3d6a2efc4ad1da917761e083c3150d0aae26882aa8baf004400280f08bab03ac26680ba81a7005c0698f328ba7038c0e7451d895a118c5cd850501390e9626883a520860e84102851d0a3217340318b1a8b9f2e6c07545cd81d6128209ecb9b027a247407a851d0941172628c80f48b87038c08444b38966128c00e45c1946215c456743bb87761344142859f0aca146406d42ff85460bfa2d8cdfd1435166e2b78ace8b2f03040c3458f81be03844ee458b879613fc5ab458181c232222b5c5731461156e4f48c6d10b915662b688608a9715b42b98a348a8328cc2b88ad08a530fcc55145258ada2b32291c51d00c906e62db85b90af217cc0dc417582ea14da281c3e7067613ee17284e99bfa02c42628f0489c72d8409544d7866e13aa249c337080509e62a28adf059609e428583a30742129424d830b01d6090427d8563099a018a247c5210a360072246c4c90749122613d80a3024911ae0c981911eb510ee13f805901f2022c245813a815309fc21d80a908d60c9221dc0471fc6406421d4481819613aa23ec719021111ae1b0843a886b036422e43cd899a01621dac3d507ee0e361a4840e86db13a428280be80d701ac785436b855e2fa42298552868b144457e42fd84ba089c7088486823f0a1408f42f787ae103a068c3cd01c20344453429986d60e5c1b64037872200da0bac14d02e90a3e1378b2484e309ec0518ed484a30f5c297852d0aae08dc6ba414998420522122c25f044a19d42e041f1875203ea0ecc1d901be038c41641d9901203844db417f83e6140c0a54143888211f2005c00b0869050600583b4827f002c17b413d80160bf209dc00b0719047e0058344803f002c00f40e9801603a208dc00b053103fe005825081f3002c12240f5801607c2075c00b03b1036e005813a817f002c08d409d801603fa045c00b01e9018e00580da80bf002c05f403580160272016c00b011500860058062803b002c02f40138042002e009800b003a04da005c00b051e050409e8178803b00d4005828f027e19ba009c2710017002c00986cb005a047c36e401382fe00740bf86910db203ac36e800b023e1b0400986c303ae097414481430b6e3af42d585ff1d6e0a3406c821f01f1050e00981430d8505fe144800b028204f424481790d82096c09980eb050a1b0c37d81d719d60a342ff8ebd028737f4368400b8dc2050c365800b0ae604cc36c400b82861b2c370800b0ae61b620a1c6e1028204f4016826f035a12540118143026a05fa07cc0f919d5007600e800a8523096414840eb81d61b6222fc3f707220c520acc4eb091613b201bc3f7006d00060ac80008077061c01d81808497092c0d0856a873f0f3c172839e887709fc625443582220274634414982923482006c003001900fe1e6803e861310ec7db412185b60482042c309010906ce5f481b28857088c5da442384b22c321aec27708b90d1e1a585d0823f09f408f41438282050c2a3828304a90ade142825482f309ec0bc429196960c420e7c22103c62e0208fc4ad1879004e09f8141002503e60a1813d1f8903ae2b886e4815b0d647ad409589c2074200ecd370069006606f842880270a140e7400b812a0e44009809507ee0a44005813d003200d42468275003a1c143de83150f0602b4600808f044a34941ae81a11a2d007601a8013091a08dc04a856f03aa10d2009c0f9012a004c00e80f701d60e2a07ecebb081d03e604a8035045a147c07c409581fa0d1c1fc8291012a047c2b385110f4e235c3cc411f846e00d41e9800b003a050c09e80ed041e13f43d3879901c20c7204ac34707f200d407e853d0016007409e8095046e09d42b382b701da047a15bc34d00ee30042764095869a00d41fc842b0846002c009848d045a025403b840f056e3bd403e8c650ed21d843b2830f0eb90256246800b003a050c09e852f0129047e2968529041903f601a87a9052203f413a845f17a61e0c1e8825d028204f45a2811e88bf03f413a8141027a029c0d540fd868e1c142358013003a03f4112845e88d7075c3de84670e2d117e6dd822d0dc10d1e1a3821f08be2ccc370445f8ade0d1c10f843596661b921a3c42b086a149c01a8347045a03e21a3c01d002600d407e848d04ea) (ReplayFast.packedGroup 6 0x19266548ac08b1f163c40880e310a5184e32386491d7a16ac30946a386762132185c2750a8e142c1658b9b09460c2a34dc547050a198c0c78275061a402c05a800b006a197414d46139bfa16d6424848713a50f9e12d825911e90be617c8cb285e718ac2d583c306a2038401f904b05e60d9a147c14d0c96184c1064193929616d43fe40038326000c1f39049051e15c42b98a9907be2b7c543863b139d0a3e0018193051e41241f3861b0df6283431d89a287cf064c001904907ce185e2b88845150e147615f88a687cf000c8248193051e2074509861b142e0f1c28e83e711f228340d485ab0c921a6c201428f851e064c0808a970326000c140828f07ce11cc4e584b515050a3e09880030556064c1478617149e0cf453e428f87ce000c0c9856d051e000c06e8c13032607fc3118c810d25185e00181930c2e04c415580dd139e108442246178262000c0c980dd0ada304c1f3828f03fe185c311c6ad1075185e34986230c2d0a3e140851d051e22e2349c48703522712307c6a90fc9170e2e189050ae625022e1c5710ada240a290c2230b85054e0a98188896f12642b9886c8927133c5714193800641240c983c30d76124c1f4860f0ae21a8c20144938d761af40c9800307860fa425b85710ae6124c1e18520896f0fa400183c3096e124e04584cf092613aa25bc3e907861a4c201427b84f6028c76a84b704f6063c05186288d83074406284ea8d7f02d405b80128bbf028c2ef46bd832636a2307c3c30c1e100a24cc8250ada209a0c9c131000612640c9828108e61af41f48815096a215a35ec28108e61af41398293043e0fa435c86b513c11af614083e908e61adc4fa419380060a04239810109320fa40c986bd103212d442d46bd87d20a04239810107861af428e8c810a551af61f4828108e6040435b89f88327000c14084730786064c35e829f0676203235ec3c3070a18ec41646bb87d22f8a0c9c3e900060a04239819304e6147477c821f0d72171c2db85ab06f21ad447546b987d21ade6408c6c83270fa4001828108e612641e1819319021ada0c9c3c30932000c14083e917c60a3c0c988be8d6f121c1bc88f28a4314842014499800615b408083c309320e1441b44998ada1262295c48706f223d224cc3e901ba04041e18be3001a064e19d8402801b1a544ed4003801a0404001800d032625fc2b683e712fa25ec0318947096a25da0c9c003001a14ac0c9899d026220044c483e709322384193833b130912664c48499096a253a0c9c00d0a56000c031819312a6263431dc3e90969064e006852b00c6000c09883e70786064c201833f03b2346c4a24615933a15b44cd452b80060f0c1c2863a8007000c00681311825000e00681010c2a000c54b80030a56185400683e900c62a1c25a89ce8c2b003408086b6893308ac31e850b0932185235bc6b700061a8c14f46b7801a0404006852b00060fa40318385138212d453146b581c20d7a295c52b000600340808a99026221141f4812b0b6e16ac359c31b150d14ae006800307d20404295812b0b6e0e142d58379026220da29dc379106d14ae080852b070a29d2295c3e9020214ec137852b045611cc0988241048604ac2db83850b5619e441b86b184d6322414a80d90112082c59e81b08a770e14488452b820204c41c2883707d204ac2db85ab070a31b44e043b187d20ec2290c33b156507fe48a84b511d1000e00183e70ada00342908a9503fe246c54185c7096a16dc4e585ab0df606a442041ff950612d44e581ff029a22da290c003001a1484098815700c60f9c295853b0d5b12d4405453b82ae018c1f380e10b8e346c2db88e90b5606a2295c91502722712290c56d000614842b68a7b067a2932290c3e70a7629ea1c2c33f053d05ae2d48b0480070e141f3800302d50e160068131001a1ab41c280638a1618f4165822b00c612662908532870b0f9c1c2833f0676076468d89b4870b0f9c0b541938932191a0abc273095a055c12186a10361055e231850502ae0e841d18b9b0e1a09cc592829315e614ac2978193070a21ec237801c8d5f0cfc19d8a568d5b15b4281829f067e295a355c53f17511aa624388e88d4f04c441546a1819613b2218c6a1086235840df8d5a8d4b03145ed46a3867e29ca2c9c59307091a867268e2d037a35ba295c27d0a550e7e29e839e8c4b098c31245d5884a175234fc1b31e69189e12c86268bbf09f42ef469d8442354a182c43f060904ee045813a8af70fbc2a1404985c201221ffc1d705f9003634f857b001a1a741ff85710ae61a8419e8a7d14f609e453b84b513851a865278a4d04f2291425a89b28d3f15ec006869d067e0cec1ff85710ae6296452b827914a212d44da469d8af61a6e34c8a0b067a27ea34cc33f067627f234ac0df19111a4e19d86848d23284c307c33b143d15ee2bd8c29053d15ee307857b17ae0a7a326c341045a14ca2bdc5710d221a542ee83e90806191c324864d1d7a16ac2bd8dfd1542229c42886fb0de6276c34989248d2b19fc54b4693844e096422546918d220f340458c13053d1a4614f83c307822a0a342ca230ada288233fc3c3053d183e616829e864f0f0c193416d878605b4231870d09fa100c32485ab0c5619fc12e860e8cff216c40c883701c62cd2307c4870c1d05b6435816d158519d64b1856d12c9))) (q (q (ReplayFast.packedGroup 6 0x74a010c48d040a410c1d080208afb15f46fe413d850a04f41d0903f0ace134c2e742ff87920b9419c82fe8333001c0cc46178d920c42307c4a909d917e62df839e8ab7156c16241ef83c607ba291c4cd0a4510ce6058221086517760eb82908b6b0f44620455b88de3f5c0e880b71e1914ae2378f8903a1148600280b88717193c124838a8a2f147c03241ff80320e1413c816d00320bcc1c284f507d21bcc1d281ff134623a44a384d7825608942be41ff82da13d41798019070a0fa411183a50de604ac0ff863b1d7a28344bb85ff08950e165eb816d09ea148426b8003070a0f8c0958ebd0c8e16e42c285b701f6100c1f1851706a20af42958a1514f6089419085f9117208b45d6452b8ae610241908a0a8a4305b427a8003070a0f8c09585b90b4e148428bca0d0ae62a1227ac13105e70bcc6d444d7939a15cc4d14385951615cc50742f389ae00640b6800305e60f8c23f838485e720f41f482f309e90e1631181dd043e0e141af44f58d6a29fa26bc019050611cc0b68bfd09ae0a7c41c833d1051135e22c829f13860cf44d9445984461a64243438581be03844e2401982da00641c28a968787098c1118d3e870b00640b68003151212ec541433b86220c4e7d381a880330c4c2ee801906760f7c13f855709fa000c0b68313151a0c4456f85b7139e16d4543433b82da0c4c54c8573142e04c400c431380320cec37d816d06260c4406184bb1389030e2dc85f301850c4e2b8801902da000c189433b8ae200640b681310c350c4e0988a0e803300640b68616859b156c2d440199826006419d816d00060ff4166853b141a0d4450b851706250b3619d83e902da0b3454c812b0b6e16ac3598844859b0a7c18883370b7a1a2457084c309d500661f4816d0c4605b419d8019062216dc2d582cd0d26183a00cc019108a15b44214019870a2a6400c89ce870b15b463e89cc8677000c1f4816d151a20f42b68a8b14fe038475a8d1b0b6e271c2d5870d0352245a0b6c459000600340b6857309ae0e1420c86fb09fa0f0c2bd833b13ae13d454e44d7959a1bec4f4863b15690f86112835e867f089c071844482db000c1c2816d091a116411984a504f2022c07584cd0ac60f8419f84d70a551186113825905190cfe35d83c308060cec4e984b515350c9e246846108c62e6c2e783a10d7905b61c2800d0ae20f0c001816d08321bec193857b067613f418885b70c56276c5b28aa0864f1bec361416d801a05b419f833b0ae229620b6c003001a15c41e1816d0af60fa44308935064e2ae20b6c3e9070a00342b8816c8c2708942254385800600342b986af070915f675f844a870b0f0c2bd83848897096c225438587860e14534445988b200322b5c2251a7d156e3198eca851f15f4552400d801a0a3c09883c30d220a7a179c21f03b90a3e006828f05e636a2292c56b14650bce00182f308fe0f0c14f83e3025616dc2d5833b07861a8c24389d685e70a0c2398eb51f4e156a147c003001a149414782f3083213f41ef83c302620c4456f85b7145226b42dac62b16c913d6071831c85e704c42e0428f8006003414785b505e621ac49f8bd306f10bce18885b70b72161417984f510ad0bce2d5837905e624aa2dac3e912622ad442e86a9064d0a3e006867f00060f0c29285b506760fa4309886b15860c440708bd50b6e0d7c18e89f70b56087c27e828f11a91a6606f8ada8c27184c25d88568c270c442db82f3153916d61f4885d156a038475a84b506be16dc4f4821f0b56142c14788c88a8721ac2b688688a4b0f0c35885548a071494567419384de236a074c0e902490036006813107861a6414f400d801a0ff40c9847f026d064e00683fd026e000c1e1850303ba087c1d2819307c616d419d85428b6b0f8c1e185b5101a18ec42345b598fa0d7c07089d08327163c1f483c303260cec68d89d28a07000c28183c30a560cfc19d86a718fa26d2295c3e30786150a281c3c307d2140c10286bb0a2214ac19f84028a57138c4dc45038786140c19d83c30325140e55388490b6a274c4c0853d04d616a411181e31761064e1f481930c26100a15fc5171d9500360068131057e1bec36342bf801a04c40018503057e26c431d8a2c857f0f0c188829f0b720cec2f982be8a070fa44d484b514490afe06189a4801b00346d4800307d2140c15f83fd0a7614ac361c3e9157212d44f642bf80060ff429d86c3057d168e06185a30a411b0e18885b70b7216ac2f985850d860de4061880f09eb145c27a46c38d861f7c31d87e88d870c442db83c318fa0bcc475453b8a1608ac1c98538857f14ec15f8853096a204229dc8ed0c76249a281c0030a060fa41e1812b053e0e142db833b0b5614ec492452b87860a7c19d83110b6e16ac29588508a0715b41f486cb1266217c15fc2bf06f112b62a58a32801b00341e182cd87d20b3425684ec801b0f0c00681310d85003600680030a060fa4365c3c3093a191c35784028d9316f43448ae08a070fa41e18a3310be2b4409585b70b56121c4f580dd1326140c553400d801a04c4363c68507861ac2006c3e9001900661118018801b15b41e1800d0d871a14358c33b053d00361e1826f17c6100c19d8851001a04ac239822b0b6e090412185ab0cf21ac210ec22504391af628285630d5b133400e43bb87761ba2354c33b1549) (ReplayFast.packedGroup 6 0x15cc38783e908c62acc5628dfd07823af4323819c88c7147c1e680590986132432684631246243c4968479867a11d61e0829e88c7075c0e388be83771c3c0dd86851bfa3af43238c1b07d2100c19e866e837718f41e6805f0375110e121823720090d0628f83cd00b213241a0853087db066c1f68a310ae605ac56643ed8006104c1f68573086a21a428e8ac08877089435a443587d2089475a835f1d7a03642ff85db089624f21f6c41307da0a7c219ca1f067a28121f6c3c507822b02190c32105790f0e26483408337066c1e18951078a252414f833d12890f0e1f6819b078631e44a743ed87860a240cd800d128d0f0e0cd89430ae215cc4a7895312a207e606981fe8337066c0fc847f0ada0fa40b58131100a3224070863083f3066c0fc84f502d611fc4cf826d0b8e16dc2d5813108e6090c80283c283f305ac23f86148337066c00c841303f219d20cdc19b07fa04dc1f6822507d207fc13b842d886a0d7a1f6c27912c60f1414f8959067a25520cdc96102d6066a1e4c33d053d0f0e401898b0352238a1d2c16d13950e0e4fb856d13e90c9e15d8e828077060401d8ba2859b22542b68892857f20642b68816853323cc2b688f4850f0b3445241fb83660f6c0fd4261824627e20fdcadf036507e62b88573133d07960eb87ee83bb075c49e41bb869613b20cec403067a29d20cdc573133506662b8857313f105de2b989f482d7142c56f841907b60bca0aec1b9024e06f40dd903282af0d2c25784ec825f2e9476e40f1967214c2076cbdd19f10396003852080c7113421684be80bb0174108806281ab049431b8ae080c7018c02e80d50e1a233206ac06300ba142c11683830906192c0f280a3013e03b2048c46d0039018e031809105020694448809100c601740bb821f050206940c781310faa078c58a816b1185024602e806302620a240778091064e055c07d80d510aa163c4a689d5025e27ca06ac19b0a9a35ec2bb868f0bca077a048c0ef13de215406a84db15aa03943ff8091130d0396431826303c6088c29f83f50b8e138c0dc855f1b19035642a81dd0202087c07d886316fa35ec13181e301aa25e44c783d118f903560dc84e880c7017403180d513562844072882107a204f451d84cb1041039602e818f01460c940bc80d9028a088c0f1813d1476171c2db84190bd213f40fd40d580ba018c06a85df026d035609b8063044a27bc02e827d01463b54251818f02f2051419280d907be043c2a2825903c607d42f38ebd0832172c00b80d505de03941de406380ba03c44d58a110446078c0ae80631042098c06f8a2708c613f450181f9054617b42fe829882bb28dc078c05d01e227244f78063102609741e889df08c626ec07088a509fa0a8c82685ac82a3121c09cc5ad0bd61892078c13700ba028c19280d9083213f40788983039e0fcc5ef85e681e3089c12c81e3039e179c30d8bb080c71bcc02ec05d02a203c4031853a824b0fb415f40f18b2a0172075c4390255034e1ed84ab0aa6141437882370962123407588d90039017602e88ef125203c41e187ec80bb054402e8c7901e2034c0928813033227ca092c15100ba03c40698c79024a04e40ae8199898e10ea0aec2730ffe2ca43ea412590ce0f0c55f40d384e62d040ee8101043e0494409826701a504963ea88c317aa231a078c13100b9034e69f89de80bb017409b408b84c217a427c857880bb0544091808b083213f402e88ff11de24644948259044e078c07183c903f2179c2f68ebd0bfa2d9449783cd0b8e24ea02ec15101a6022c26784eb088603641d2805d1356089421c835e80bb0544069808b099e13ac22185d71df603641d2841909fa09fc09183df04660174020826101e2284451d8a271406088c0f1853f054640bc6d6819d1b7903c60a880d30116133c275841904fe048c1ef823300ba089c06680c5092614ac11883b91159034e0a8808b01a626ac4a68225089617fc75e8bcb0b8e0f344f940d382a2022c119849b0832010413f83df021e151423a828701a60494063848101e2357444f40f18116089c2198d5d0461034e0ae80d304aa0664078443388660624321818088eb106427e808b0466126c22680eb079a13340f884eb0726110c29b80d90bae087c786847902ca11d450e8a2f06a6280a23ac1e32076073a010c4d10042081423a86c08867227c27d84331101190e38880cd09d518ce41f884b067220c21b6c3db09560d2c258836d0aa513ee0eb888083ef0fd427d415182a22b5449b81f7146e04c443185c70b6e16ac0d48aba82a323340fb8151146d174e0f18890887706a41bc8a8088570e5c1b841f78ba610ec54783db126e2b541fa853f04b608940958adf0b6e3af44f785e90bfe078c2308579033a07dc21584fd1725174e21d8a8f032e24dc4ca843b151e0f6c2e9822115be27ba2e9c643089514a61fa8b2a89ab0fbc2944197850a12c426a80f90472173407a8197003917362828f2e89ab109426a85cc887710ec49b886306f216ac30085a91d7a0c4456385d30b8e2b522e9d0490c26265221dc3df08762b542e385b708322b7c2f484fd13de174c55d443b85e21bec119841913de2aec034843b09fa0f24071831d158d188e2ff861b87362f7a2e7c2271d9e1182274c3110cc22a8a020c27f07be40c402043a187e213a20e9c24903ce)) (q (ReplayFast.packedGroup 6 0x1f1c6fe8269031a078c29e891283bb237401d8b5502c6001477e419d8fb615b43ec419986960bca06bc2fd13c901be03786648187066430c406f81be038c40f406d86220964148822103c606e2010cda9003f04c40ee80c3083213f413f802107c602ac00f801908ba03641af806d1452089c130406d87820c7200fc0c304fe007c22e80d90042077410b827f08ba036405583e31a3626b200fc0c3004202ac0ee841909fa0f7c03683a5003e2f0c24480d90339007e05583a50466125420c84fd06de03ec11081e3033a0c441d680d90b72144419285f30b0a15942b18089017a031c10c82410756059406b801f00de0ae415e8a9d15060c044c4406d83ba1a44036802107c630b420186471d7a05b46fe895683bb030c09181fe833b073c57c8310818700841f180c301560e1409881e9133628f44fa819d044e096406c83310bb607720f4c0c3026215cc169419d947a0ebc4fa413d827a29043558962827b14f42b68ba912c9043e1f1833d072d030e061857303fe00840ab834b01560dbc1fe8393021e04f415b8a9f0c76276209ec90f137e17744b840c3804202ac09880c3134a04ee31d8a1881870dbc0ff802101560ff41c9810f069604c415b80c3140d043e1629003084e106c28740c386de0ff41c982b705d627fa036c16d14150086061819d032e00841198419089a09fc1428547021e1bec200813d0a0a04ec0f68bc3094207a419280bd00d9008613f8020833b0f8c199857303f62abc18885b90b0a067453883978af60aec2154333826207ec169ca1f08660b4c1e2829e85a70f8c1b78a0705760a7c1cb83710c7216fc5f841fb8186042e1a381fe8187042c0618019026206cc09181fb0ada02d44d841fb816a26ba0d9c1fb1359030e08581310366030c2b683c505a60a7a0d9c019014a0f8c19280d91a35030e08581311482030c188410b8032029409880b504c2089c08581b306cd09862b9857104c232c2085c019014a04c4113810b03670f8c19280d906bd042e11385730ae200641f181b306220d2c2dd85b90b0e169c0858071019e13ac53a80af09860cf4199432987e60ca218bc09f062d0f861f4852886eb0fa426a432788361752190c19b129902ae0f580aa801b07ac006416d85e205b2088c1110bc505260a481b4849b09345ec81a31a39093670b824d1ca10c2e24b8a3c86030c0481e8dfc85a7282419e8a22856f0cf41934213937a0cf44eb41f38b6225720f2cd1503e634e20d8c1e5100105ae142830a816f151c142866304ea029c05b8c69056d02de13a818f014e026c18b81b10c5202dc00940b582d602d40ff41d38cd615cc1ba40b582d61c3c0f580ab016a0d7406c834706420b4c2b98571158a084c0e942d383d602ac06e835d01b20d1c38783210cd60b4c256432187d218f41f083e901ba1c3c1fe866b1d6a11d41af85b9066e087c2d38027020e01c427584ed030e16740b941d38e1e0d1c568416b82d60e140b581eb015602d40ca81b306ba412406c81d30ae6149450f8a2905d70d441f48eb508ea16dc2dc84090b0a0c820e9ca3d042e2b320cac131016b07ac05580dd1b51026e0ca80b505d6026c04340b7816e074a1f6c0bf09d50f2625b857109310dd62b88ac486cf1a142b9857115650b8e16b8e8c82a701ec0a940a1819a031c80d80a1019a0b8a133c267078e047218bc18f04ea1972171c03d062d09e62fc8dfc8213107c20d8526815702ac0cd82e302d60e14098810908fe09e2171c47f02d604c42a18555078e0f2432c42358b423332084c26d08e6090c80240ab815600340cd810907fa04dc0ff835d01b2085e112844484270f0411a410987fa04dc0ff8157062216e42d381ff06ba036408381090e1e306c14f85850b6e0f8c10b853d05a623ec0c682690af2084c1ba82d713fd0b4e60d8235862216e42d385b70c56235c288836f07fa0424827821f09fa0e4c29a421784ee1c3c60d83110b7216142d385b70c5628ac1a882bd08ba03641b3810705a6281a055c00d033608d410b8385062216dc2d580ab0ae60fb443488a7158102ae18885b707fa0e1409b862b07c602ac1ee85db1836036414f8337147a28a41a8840906ce0b8c80f4235801a066c10b8da904ee0e1411a83ed8ae610d211ac385062216f41f1845d01b20d7c51e8a29120214f413488d7031a084c11a421787fa1652006c00d07da085c239844303fd085e1f68217001a118c23c83e908fe11ec240856d0b022ae2240c9331d6a16dc2d581a9156d11ee2ac885e88f304c4006446398f207fa1f6c00d042e05ac1368acd0ada11ec5674217801a04c40cd82170202000c0ab800318f209e21e4c3e91bfa0cf4242427997f209e42b683ed15420f2453143ed87d216044288479106d09e65fc827907da2a7c1e48a6087db0fb4491831386263ad21f6c3e91bfa16dc75e85ab0c8e06a4201833d121d09e6427885908f220d210bc19b000604c408082170a9a15b42aa8543158637f47d3831a842f0fa4209855517f237f475e86470806067619e8a70801b06740b683ed033a085c00682790ae62a2a13cc2790ae22a32006c00d141d085e0ce8002839335542c9419d87da066c0ce8413039215cc5538dfd1d7a17fc20981570c2624ca0e4c41314660f1450d829f067a28020cec3ed033a066a0ddc217039106760ab81bb0ae2) (ReplayFast.packedGroup 6 0x5de0018a6e82db000c52941478006292209ec003137504ee001896c8273000c4854123800604cc4f7410f87e6275a085c003026a27ba07cc22d0b3103b620283bc81af365c6d182d11b39030e5388cd3140902360c78b471da901160018a39011a01141c88a32811b00fc51980459442281c18885b90b0a0124515403f800628e41fb8a07026620940618a2b01c200fc06b8a15054634a46cc808f011a03bc7cd80451e7e313c1c38df5071101160f58a071456285415180451bfe051c2e285e103be38f206bc003076a28e2069c3d5071900fe0018a390266281c065803f07aa000c1638a38807f28ac4128089007e16bc30f8a1505fe2882061c003140e28e41fb80c3081e3fdc06586cd049a06bc48140c3800628e41ea8d5105420f644128a1505623fec5f4803d035e240c51e808f069a34ec65982e11cda3fec69940b58b022622055c25d1c22229a050c0a101530a146ba40a18b924102037c2371ea901261f5835105760dc2015c02b087e0122020c00300ba233a010c00312d1007e076801f1d320b7473b401f85c2310a00cc003113d00365568003801a000c05a80190262071a00cc00d000604c41f486b70c76215a001c01900420034001813118f202d40ab801f057e0a641898040803f003400c80030696007c276822f016a055c01d81651d6a088c0f18ae6803f00640068003016a008463c801f059901064f2856d13c5007e0068019000631e40988021033a18b4210833d118215b445f40198042003400f80410a0609cc05a89e9003204c41ed885d0aae31b427e813880830084006804118f20062020c00d0042007c098847b016a1ae44f6856d13d50086010800d0262040400f885d016a1ae44f44021801a008409882830202007c069834b068e11cc1f4815703ba223c3e986951195008627a800d804202ac0068041016a32c2020c00d015615c4010806f00822ac2037c021001a1ae40f6404187ca02ac113806f01ae09fc216400d8156030c0378021003e412402c800d0986069c03780c303aa08dc02c84c3209202ac01080d704220f6c2ab84fd0082044c0cc89888083008403780ab0186035c02c81d5046e03e4238846f1c060f6c10884c3003e4124006851f07f60654052804108ba08841ab85d71df610541c780a9076602840c283b9115d035e00180c28157008406b80ab0365035e05580c30042007c824800d1359030e0378021003e170406189e9001a1bec165841302d6217424a8a89051e24c2061c01f0042170403780c302da2a240cb821113222a9449881d7034a1182061c01f004228c2037c021003e0ff434f806f2092030c00681768187008405585730c762b02055c0210c7628a2037c5250ae62b32010c02100de02ac1b680188157008405a80c30c76074a037c0210156000c1a5806f0ae215cc06b810f133d035e010801f001a02ac001815700de15c41f38123021623d440c81d7078e035c4ed84111149042e091806f0156000c0ab834b0042043c2e1810b0791048e0378021003e0034055800302ae048c13085c303ae11842ff8ebd027501be0558003004201bc0cd8675024610f40f1822312b62bd43fa406f803e0034055800302ae04f40f4880711ca3ad40378fa704cd07a609e80210156000c0ab834b021e170c1e4862703c6063463685a90bee14fc29e8a40827b008400f800d0156000c0ab81230186170c75a813d0b6d04ee6fe836682170f1c1ff40ab803e042c1a580210156043e25584ec8217008400c40ab8a961502010c10b03f2007c00680ab033600841f4800302ae043c2b984d711e5043e4d289a708ea0cf44d040ab821e000c0ab80ab0ae60fa411381e9027618ec4c541e98c7624b209dc44b17be17fa055c13b03d207cc29e81fb015637f20fdc63b12b507ce31d8a2a83d318ec47d410f803e05b40878573044e264c5458157126615f455341a5874e17fa087c16d1466283c0ab88fd0a7a25740f980ab975216da010c9a90ae627aa00fc0ab00420a0423981a5021e007c0f48815074a0e0c10881fe83d3007c08781a503d106ce0d9801883db21ac2b88822834b02ac0d28285021e007c1f181ed08e620541d2819713ea16044f041ed834a02ac08780b502ee065c1d2417782ee26b20d2c58d0156043c00f884d05e6065c43483c5053e0cf441940ab834a02ac08781ed03f507fe4f0833b11e107ee4fb84bb13c107b60d2810f003e07a62c6886b0b46215a0d2c1a50156043c00f81c7902a0f1c109829e834b007c0d2858d0c761fea0d2c0210506007c0e381a50b1a18ec3e841c786de03ec010810f003e071c5a0858d03c6095c43482230a7a05745e341c78b1a1f5a0d3c3a50336275c108841711e1066654e841712550656400884d0762210410881b1038e1fba087c021032a008400f810f18f20bca087c01f03f6007c0cc8021003e0dbc1fe82f3021e08bc27684eb094e00ec0f48172821f043c0d3858d0599043e00f81a71d6a16e42c284eb0986185c428810f106d07a61c9866683bb08bc27684eb007611c40ee41a7834e007c0fd41a7803e07b40108327003e069c0f481ff078e31f4445833d111107fe1e3857a83d3007c0f681e903f7055c17941ed868e0bca0f4c021064e007c0f481a7845e2374179834b09da13ac01d81a70e22195406741e9803e1f243e787c50fb2)))) (q (q (q (ReplayFast.packedGroup 6 0xa3412e825b059600840b382d2813b017402281970b8e16e42c285b7044a051419381d707be009c05f809d071e04941d8409d845a373c02e863d07620274299853906f60b340d382d91b910276315861d00ba027205fc22d0c56187402e80fb0c7a05e41d8809d89fa143405f809d09d612540d3833706960d941ec41798a660dfc29c414580ba009c097c167026d041602e80450676028c097855d03360f1c34584dd0d1a19a402e833b04b2078c11281450b4a16dc2f88601020a049c10d821908d218bc146414580ba0cec12c81e3044a16ac2f481cf03ea051422481c7071e0aac0bc83df034a09820e3c225067e2e5c289850082f3017415581d507be090c1d8844b114e0c9c0bc83c8825f017419d8197025e066e02e80e3076104be1fa8d1a81eb0ffc19340a387b603d4051823307e61a541bb40f5814603d40f9837108c641241cb833f038d03d61b880a304b2088c0f1807702ba14f41ed40a38216028c139813103a609b41ed822905260a0c0cd83f50b02071a051c10b08d601741ed837108c20e5c34f822508ea078412081e7068a028c18080f50a1a03ec57e8dd30a22153c0978dd081eb089407a81f30afa08ca051c371044a11841cb805d0d3e11d40f08241068a092411c80a3054d0d161a28564854f092402e8273054e10740538ed081470f6c31486730146036421481d288eb017434f8475050a183423c80f50d8a11ea23cc05d08c20e5c34f8479094111ee02e83db06e2118434f8475050a183411280f50a1a11ec09780fb1ba2153c6e9447b88c20e5c23cc51111ae071a23ac461072e11d424e85fe88eb07cc230839707b60dc4112844b04e60c042418275029a13f410381c701b20f2c23e904e88c30dc4112805d08c61184824827303aa01640f982410486112c18086c5029a3b4475c80a7083911862ff8ebd08c204aa235c10b045a09ca231c05d0d3d11861f9823286ef04c40e942e397da0b8c1bb8cf288bb3c2478542ed85da0b6c16a8dd6889b0f5c02e444383be21e424b88d28843042c06f8420853b0abc5f4829c887f20cc50280ab14bd10ee0708366886b14fc29e81968867008418942cb85960f221c5c275035e0e2c0d542f787ee0e4417b442d86a203421bbc2d51a010b8e17082e286a7097414685ff0c023af42d588a7131206466fe8a9c824300547c0404f83221364090804e85db379c6f182cf1bb90ba665e8cc105b63312127c37717c1064626c819105ba0b3c67a419199da0b5c7334099849e11aa043c1910132021c176865a83bf077c174813514250ba61a981df085a077c1c88a8915060ba4188435386a62a5c53c83f1150610cc21d8840886704cc0ef43539506077c2168353209225ec45385a91d7a37f453c442d826621021a9ca8903be03ec525842b06a629e2215c2c5200611bc03244218216038c42b43db80ba0f6a20fc22d204d0206040880088272fa4277439b80ba0c9a131c9311256098c02481330601098e1f78301022a098c0858d370b0224f2131c0491256098c5ea893084c7098c58285a91d7a171c49f904911c2078c111812b07362ec2204c34d12010b361fa886f0255012602487ee80ef1184311869c809301dc16683910fd61f8c3f487e700920c4203bc7e900ee10243f082cd006e0f5c3f88be50a7a15bc3f982ab06821f743ef81e3044a10460ae869c80ef10243f082cd0fd60fbc1a8834d00ee1fcc2088d37067e1f7a208c56f0fe101de166846700ee0bec3ee87e50fce09e43f840499e6e0122204c135059908d611a8dcc861b1fbc7ff88408537078c06f8b3e83bb07740d94129843e04d446d826d0476095409480af061a088c0eec0b1064104a6111821f11b609b409a8255032604c415b836f07e604a417e85b70b560de41b6834b068e077212ac2230365012e22784ec800309d412a829b0002027c2044035806a004c0d786cd0095102611c87b08807029c18c8ff7194910067eb818687ff15f413042cb859615bc16341238a32141c299410f87de1602085c10b135a048c40a89e1114e16a475e810f0255000e001885487fb000c31943eb8006174a1f4c00309f50176001805c87cf000c5ba43e580062bba1a1c00306850f8e00188de87bf000c4cb43db80062b4a1ecc00315210f260018864878f000c2ba43c5800629721e0c00315010ee60018a26876b000c4c343b180062af21d7c003157d0e9e0018a64874b000c517439780062b1a1c7c00315910e360018aca870f000c51c4385800628421c1c00314050dc60018a3686df000c477436d800627221b3c00313bd0d5e00189e6867b000c4d5433b800627c2199c00313e50c9e0018938864b000c48f431d80062462189c00311fd0c06001893685ff000c46342fd80062242179c00311010bae001887685a7000c46742cd80061fb2165c00310410b1e0018866857f000c41842bd800620fa15bc00310250a7e00188d08533000c461428f80061f5213fc003116909ce00188cc84cf000c456426180062aaa119c00315510886001884a842f000c50e4213800622ea0ffc00312f107ee00187fe83f3000c4c741f3800626520f6c003130507a6001895e83bf000c54741d38006218a0e3c003157506ce00189d4834f000c536419d800628ea0cdc00315a906660018a92832f000c56b4195800626620c2c0031275) (ReplayFast.packedGroup 6 0x1ac0118a7480d702dc539806b00da02dc22f80ac80d702dc527800100d600dc1bc85af0c3e125c04787f90b6602dc1e98a6314b20fcc1728303073d01ae099806c800302dc000891100da02dc05683f7072229cc1a68057010e109c28d8b7300d60e22000c06d08ce2434142806d07f2159c2888467000241244de83ad14cd030e1e583cf148902de05b802307ea01b42b78a61026600dc7638c81114902de2ae80b701ae01b205bc289018501b602e81a704be14f405b81770146089403683a7055601640b683c50276130c6fe83f3082e160475e8139006e17fc146815d04ce078c0b3813c80db01740d380b702ee028c29e806d02760d1c0a3816d061e0f12036c05d034e097c112853d05120cc403681d7027a099c0978138816f017405b40d7826600dc06b84c7114d035e0118a5e81ab008c50240ad81aa02b401b40d581aa29d40118a7281ab29ac0878a62815b04cc0bb408787463cb203ec3f701f900461eb854500a2007c6298407058a109c212801080a30abc5f480de80630ba40188d9705c2366a018c2df05ba368a015cda519860b7c6cc40119e1a003c00880ac804b035406b402380ba0d34275802300b9000e001843b056d008e011802500a212942828173023200ac06084ab02660bdc69b8e13055e03bc07d803103b2094c0438db71d1a3a0c6b4831f1cc9014608c80230056030417d83d70aae14c429c8237047611b430881cd0c8900ae08c802302660bdc69b8e1301de0b8c0ec80fb1b09009608c84ec8047046417b900f1a6e0f5c011843d0832355c028855701de095c01290351c2600ac01b81d901f634dc03e83d1023a16b42d38d811b0e35dc4b3810680570094011843d1aae2fa408c82f7009e0484011843d1aae2fa408c80ec804b008c21e8d5717d2046417b8025005603ec08b40d581aa367c1678d9a822f156c07640d585aa0352076c2ed01d900ae0118d5702320bdc012855b07ae155c11d8237087a2fa469b841901de403c0ec8117039a030401541178caa03ec018cd831b0e36041a18d40804b008c6ab84a509360f5c2ab8237047210f45f48d37083203bc08c82f7201e0094018804f03b200ac23881730b9a137a015c1831746005465d8d831afe361c0158d7880633f5c3388183000a2e8a012d00f0046355c69b8711007609440be841901de046417b80c7004a0764322845b01f635ec6c38d11022e35da012c0c702320bdc7098023087a355c5f484a51a6e1064077900f00f603ec38881630076009429682510062191422d82ed097205fc0a184410ca63c540a58ff303c903b66f38dd905a2377a06ac2db1b2901f64fd8a4513660cfc523402382320bdc28285091c2614bc8078d3707ae130c2a2815909da0074049849509562fa401d852300460354027811f00fa003c00880ec823f0f5c2a28007001203b6177835901d9035645588a901aa22ca08cc34d00b9027e6ab805c8083352c6e48dcf0686372a016c1b707f200dc0168ec70082089408c81d714e222bc486853d02ba07840f1810b045a053413a86c5040e193c06c8a5f013e1d6c0878c4f00e2299c0e4902282330894144843e80830f541a48ef0805b00dc17d804102320d240168d37044a047c47384371365047e1eb81131aae155c11b85691aea0754270851104c6075c211411389fa054408983d11489046601b802d1a6e403c80b84fd0216044c52f402d805a046447b900f140904660168d371342078c1eb818d0732189427e8d570aae15a42708a04808300b4020895508ce2812020c0371a6e0bec1a680c512de0a1408f9049015208ec28881cd02ca08742fa85bd00820c444dc4037823220d415f8037106e0fe4016881b024a20cc80780492086075c3fb4125857e00dc41b8119106a00b440d8d37101201dc14887f7209220ba01bc119106a0afc69b8809024a206c11383d703de20bc01b8832824b04d415f4119857e046409a881a823304642b78836823320cc2a68ec70a7a0afc23387f707f2046441780370722147c1d183a90c0d04661128311066201b40dc81d7101211140f087e30f9a0364082c275083d03d6172832881bf14246ab40b78ade069a046c4e70145021e6f582d51bc9002e033867080031a6c05b816b050a0c5c2a386630d7e3bdc269827b031e073413a8087000205a43eb800b062e151c14286630d7e063c0e6816b016e09d434d8087000205a445f800b062e151c14286630d7e05ac05b82750d363bdc0468089052a16a475e904906222a92005c3170a8e0a1433186bf02d602dc13a869b1dee023404483f309ee0c5c2a382850cc61afc0c781cd02d602dc13a869b010e00040b488b902d6002c09a804507e60a1418b85470cc61afc05b82750d363bdc0468089190216d2005c69b014500060058000817f097c1348312813b0db40d9812d064102560c780c50196025403781cc80af183c1f6404184ba089406f81e3043217c42f985ab0bd2180c08c81cf0536015c14640218042010402e833b02620f2413080df07e6346a020c05d05a609b402e822902e20a4c098819704860f242e385b70b56017402083270b32031c768404180ba06a41d84021814601740228225020a0084020822d013a0f7c09780f4813b01741559043040a09841c780fb0702069c15d8dc8804301740228225032e171c75e85ff013a)) (q (ReplayFast.packedGroup 6 0x40406c80890356058429a80ff07c2322414740898196007a037c1350042064c0378089051e0a7c2638294820b09bc2398243200a04d401081310456064c06e81050d4201ba06dc5c701b5041624a860b072603fc29984fd01d60b1c11081fb098a0412075c26b0aa219dc75e80ea820b0af411081fb07fa03d2080c23501f603fc29b40f78572013a070c26b04d2012206dc311071902d61d7856f077101de1a88077042d0246278809080eb022c0428e74800301d400040ad85be0002055c2a50001027616e800081330b6c000407380e6000204bc2d70001022e16a8000810b0b440004081859e000203ec2e1000101ee204831280ef0fcc13c406b845a1672020cffb082500fe00b842a806334dc02e401b8b362b32008c01710ba00445184017803604cc00d839107f601ac080801b20920d340188349066e005c1fd851f007e042c0ef812d1312266c0408960807f040400d834d109a004450f40318036075411b851707220f5c17d8eed202a1424007834906b5006e82480210062097c00b801b064207b411383f3076a078c09584ff16f5006e00d80310a7a005c1fd851f0146055c020803f06da027402cc3390001010601681b2806304040f48101002e0cf41328217077213fc0f1822301c62d4c6fe401b80ba005c080801b070e07a4189833d0a7a02fc0c683b903c63ff427f80e304460b2200dc017003600c41cd836f007f14f40164031803600c40eb8017007e0774122403f83ae01da018c1d700ba005c03b833a8037005c02e84c107be0f8c190853d07ce07b41da83f309fe078c09580e30b6e022c2e7401787f6040431e80170036087c1168031079a410c010805903aa132411b8243003a010405f803f0031010680280db02b500fe01a828d0bfe3af401f866103d900fe6fe8212806b0fa41754031802e028a015cff7009d006e02c80170a3e14cc05183cd0785005e28f83910bf60e441fd80d30a3e04041c890490682075412185171a6e00ac29885370a1a006c20e8eb9002e04cc0d8882280570754121823704820e441a085171a6e00ac10782070a1a08b420e8eb908863942015c3910a3e14dc00dc2010a61005e28f83410a6214341008203209234dc11683fb003600ac207807d07aa3ddc630801f018e0e2c00b402b8692033400082af00560384462401b843e040401883910036017413583868063045408081371a6e08b4080803f0202226c2c083f31131006e1c88d3f07710046008801b002200c445388c4806316a475e8e33024d004600880a3044a412482082850152028407d85110062042c22c839509c500c611681550a1a16740c0863f0a72221c22e81cb081a0102008c22506a6097411280ad131200440078ac10a7a00b40ae810b03c208b413a814d040e036464483f31539006e12e80a3209202a428888bd119223141f98286802f00444cd80b507e62612008c2250022075c2c8892a80230974112828d015617fc75e8190801f00c4066844d04fa155c5cd805d0062101c226805d006209f41a4829d002201ec00085450132006c1de8eed0946021406282ef001e005c6298f0d01ee152200dc031019631a2008c44d04fa3bb41d9803100ba0eac226807b0196031432f834909e612cc25183b7000204cc2a28d3700a203bc0088c530056044416180350026053c00d407b80ba1034018c44d00ba09f45cd901704223bb4083805d04fa11340188415010e405c69b813301de0bdc00f80c71e6204140d5807b00f203ec04b401f803e0002082c05d1a6e00c409a82308063017469b81330422113413e8eed05ee405c5cd900f020a04cc018810798c20d841598885000e001480e80ce806303bc08380011e32006c018410781de0092082c05d089a0412012c0250001041617b8d3701de000414e80251e321002012c421004903f607d8dc481e30b6400040ed85760002074c3750d29037e17380df1a32068469840df833e068c704405f86aa017a06bc2e3000100ee01d84ec81ab012c7e040c380ba009a027c04f000102de6298000806f0a8c000402d83c6089c12c8410804709dc0744001800200b44ff8023006e02dc503858107e627f205bc02d00020352016c135004600dc016813d00ba069c11f85a91d7a02dc0808311074d02de02e81a702ee00b409e8023006e01b6263823e805b008c01b802108fe05dc1fa85810789008e098800102660e0a000c06d02660004016802314be00dc056c25d0ad5008e0368023069a04cc01b8ec7015a0894055833114b502b61fc839100d7021c06f402d800202dc0368a63026600dc11280aa800301ac0168001016e01b406b80ed015a25cc53a83f70722075c12f83150266298c48880c3006e229c27685b3092a03fc34180f081db01b40358001026600dc76380ed0ad625aa076c06d00d604cc7638037005a075c076856b121103b60368133006e3b1c11280ed072215ac53088a914b60fbc188853d0d2a10a40dc89b701b2078408240ed80da0fe40008ef1010e0efc06f856b14b622a463e8175136d037e28f83a90711035e035806d14e2097c0998a5f0ad600da035c00100da008c69b896f0216075c48681330422405c0898036805b01b41a680b714e604cc000896f00da0d34206802c800301b4099803700da01ac233800104b615ac52f406b80d602dc539406b816e) (ReplayFast.packedGroup 6 0x162411f802c800700d40988049004e0564275822f004202342368023003a11440c48071000621d42d485ad1d7a169c0868223005b171c19940238a36144401a80210262012401384eb09860f8434a80890c2e0d5a005c0210a7a009c19e80130216099400b85d103c613ac07d81e9042e02c46fe81b91a92370407e800b011636fa009c0a3001b009c06184eb09860034049819d07e2008409b85c70b6e16f433c86890ac2144401384ed092a0ee41e584b5067a08b40b38533017e2ce2006c0a3004e13b409b84950146009c010825f00760174016828b0ade003421984390b6e075c14f819502b2004c25f802300c61bd403580d900e2241a011c1450041004e33c8021092a025404d83dd014a0d74011822d01ce01e4009402d892a028c257804b0042017421a856f032a00b414f816700c5012e05180270042024c00685b70cf215bc02b819900960256070833280970174010856f086a18f41c6830f016900ee049803b0095024e05d82168097038c0498e371c7236ec7bb804b013238d2049c095033a0fc405180c309d6130c0ac84ed01c6042c0a985c70c2e16f41d286890c7a15842888515042a2e9402580930772386c70e8e21015600dc1824095844a0252071c21f018600841168063012a028c0ce84ed092a00842e385b70cf203862c580b48177043c01040958042097c14685ff1d7a0036010856f0cc20032009c18702a6004a046c02709d902262718332802705a40094077898a03ca025cfc12032012c046403b8146009e1a68035011201dc2b7834b069a009c01d805d066e10cc21c8199001a0f3c24b812b0b6e1874071901280ef0d2c01d8089069a009c19b821706260e141e7849707e604ac2db861d01c2404a01dc09500ee02241a6834b087204c401d8581025616dc2d583790781025603b8089069a0d2c0138337063a0c940c282e507e20e841f1813101ba00ec34a836e81130d340104077869a00d2013c08900ee0d3402e8035004d0226037808900ee0d3406580c50262025477184e11ed50256010900d02de02ec091408986960d3403b827f04260b9404a82f3066e041c1a5834d00ee09fc10982e5012a0bcc19b80c507e60ca40588dfd098616ec27280890b0e12a424f8141065e03b417f410787420a7a07cc18f0bde073203bc34d006a032c07c84e1027a09c4094834b0dfa0d3402e8337021210d40108077005a041a07cc0cd069a00d407c8129069a017409784e5092a00840318139028b078c05a84ff0b1619f42f58b6c827b04a4439412f82520d3410f8599021504a6117834d032601bc09880210247012421c8003191104260f4819d042e07dc1c240e3875e00dc0cc40778676018e199856f067900d60318019069600d460e8c9f002e0e4c07d8dc31b9a376c14580e0806b00641a58063004214f400b822d05fe051c14c401989da00d4031812300ee11fc00c40778ba213ac0ac8b550d59006600b80fb003100d6031801701f608b411580198ba201dc00b8019006a0e4c6e1406381c604c408580770042005c031812f02520424190412f87720cf41ba84b4821304a41b7857d0365018e03b80210a9a005c2cf834700c60e4c0848538825314f401681f9067e0ed2084c59f068e08142e88be90a5a400c09d40e3826e038c10f801700060dd41af40e381de000c00b80fb025235f203bc3bb002e04f403b810b07ca0e4c0ba4077802e008429e83bb02ae04f40a2812f01c60e9403b838481c71644024825f0a7a0dd4095835f1d7a038c2ff828d0212059c17f814784260c3c13f41098a7a04241ab830f06d904be09e83bb004214f41dc83b5053200b40978366828b07e41da81ff061e07b209ec021050604c423981290092000c214413b819a02da09cc25904ca0e1a096c3d506e5049e093812d1d26020474f412d8132021474341279cfa39a40458e7080cb01940548640824b33140458cbe8243379c04e8ddc823f3a7c04e8d06823b02640568cfc82333aa474780f11a05045e68181159cf202b4754411383be2abc24b892081ef240418581de81eb33e417c8d0281e7016407a40e1877200dc1c24049826e00ee02481fb0076037415b403b84420fcc0f181eb009207ec140805d079203cc070853d0146088c09585b70b7215e42f9818b043205940e6828f045e031401d404981ee0adc0f180f3009201741e4853d16b616dc08940f788e603cc024818d00ba0f24070853d05060b1c2e385b70b7615e42ec8221016213140dd839c81e703cc03780a281e701741e4853d056e078c132822301ee07ec07982c702ba171c14785b70b7208bc2bc85f3043205940e185971abd03de07b82c701e703cc14740f7856e088c0f1826f07ea171c27185bb0b72161c2f9821902ca0aa4051855f015e055c5948095044202f415e80c11e3e0b9458080f70669044e6fe8220822308dc7dc410f8ade0032085c22504460cf2084c53d036609540f1826502b900ae0c381891fae00aa083c56f0329021e04383f702f62fa2082c00f0cad04060028fc081ff33fc75080f11d110246299810902bd02260f88089012207040de8db88123351c0df8d4e811336d46e381c51a91006e00d8a308097012c76c406f84560374239813104de090c082817500de127c09a802104821b140c98089019a14e429b809109d5022680281ad02ea))) (q (q (ReplayFast.packedGroup 6 0x4540058e70805304946604021801600f47a69019083637c401040279f82008627680630001007e078808b198100060038021018e013c22b8021017a031c76c8007009e114c04f80270002025c0458d091a0e342c191801e8003001c0da80ff08ca000467d8cfd19b632dc0a1866d03f90006003800101e235b472480291d3d009e003802719e206d407f8e3f1d0e359c00080298382092a013c007009e000c7fd80a70112009c03e8e931c860684703402799b233dc0d08cd08043001c01083190542114c22b8403013e004c00b80030076022406f801b8036008e076884d153a10b450f40218006004c01d8021035e000c00381df0112052400e80591099008676c80071aa21154027812700ea027c0608fc903be0744049843100b2007e2a78aae803b001c06f8149011e02040458097196a01546954003800e007400180211aa2111c06384ed003d00860018007003a00f4063806520321b4a00fc0370006012400e806500a9000e00e80070006033c02180291f82106c06b82c500920192001c00701ae019c786801f19ba001c6a28d0500ce02f4659801d0042008c17880270006340c05c81a31a0206dc184824703b5009e00e80bd003e33747fb901901ca06dc019402396162c240ef805d01e900866a2801f017a00740038029009233740038d0516162c2400e84e700be11dc66b8ff7037e00ca00fc02100fa02f400f8d45003a3fdc7c48e4f1d5634ec7178e15033e1bda010c073017a007c6a280071c8e34cc74e8f891c56016c0038e9b18f602f40338039003a017417a401f800e035a00ec007003e00741608007003e00740608d710132359200ec021000e01a40308023003a009c035807f0b06182475580991cf5009e0638020804700740038e6d000e0594057806d09ba19440418e988043001c00f401d800e00741b1801d004202647c48e2e804300747c48e24803b001c034400f808a1f2c18d889a800f032c01a8027004200bc007801d054235440d7800b00460334009802d055e0ac41b5841b1db2001c0028f0b0a8e124401c8119077a0c34324834f01a100de0d7824d04c50076005813b0042009c00e803f09b500760138021006a004c31a8f891a8a0ae4007802f0986005c06583370222014c76a811703be0c3408982e507e60cb431085ab114e1922007c021006a009c00e8fab1e020a14025800f097a1a5c226813f0476002c09d8d4519bd003e01a8027004200747d58f01050a003c20e844f006e002c09d40379f1203e2017c04d002e009c50f803503be0b9401084c3066e0ca44b0800b006e01bc02b844f08a6027c017406f809a008401a80271db20aba026c0cd001602dc01bc017004e287c01a81df05ca00842618337065225840098823018a0fcc06582b91f1211bc01f832d02223c043108ed50b560de403d402f806a009c02080550d9a03dc08c4021805e00d401381df0196002c0668013018a01bc6a880b700423e2478581d1009a01dc01b80791cf638946948091100101de005806f006a354406680b7018a3e240e88027131200fc03b406f804e0314066800b00de02dc7c481d1012901be06280cd001600bc0658035013602840db806f006601cc0518d711d1a3aac69d8e15065601fc0cf80b3056a076a051c0f101463812019ccb319aa00cc68040a1806a00bc00580cd018a026c050806f014a02a40788d7103823aaa054ccb903823412052ce91038235a2050c027006a005c00580cd018a032c0178023013602541508013130a2584400825d1106062410f80a1132203b41988e051d1a028e0198d2e8143164c1a780d1131102560c1809481373c2c00282b0805f002c01a841b005e3e2406682af016d00be352802e80ef00d401381df00ee2a72017c0c503a2009c01a801d0836077c06582af131200dc6b28e791c4a39ec6948e3d034600ba04acbdb1105024e4ce898513220da44c4407780ee2b0a048c08f052d02366cd807d1979022601d826280eb01d4044809901023a52044ce6b011639fa043c08b1bb902166658cc70132333a03acea300ea3a2a03cc0371c4a06fc73d406f9c9e33740788e4080430084727406d9d32391c6b5867b1c5501ae69480991a7500a615780550562106c01480d680d301a47368e65011639da034c0691d06021474c4069810202647464003825a000a032c0d30005018e032800280bb021c001405180a2000a01fc03f0005015e0508002809702a4001404987ee000a01dc391000500d61a48002805b102c0014023880e000a010ce3d015a337200ec10500d100662028002802f04d400140138266000a006cdd91bbe02146f3400b881a000e051802700320034001800b002e04c41418021009211cc07482fc8017009c275800309860074005821f04560a7c1f5868705fd002e00e81310092004c037826d08e60904001802709da024424a800a803b023424a801d0262046c00980490456002c299401d811a122c02e801300de08ac23984bf055a11441044013826201240108003053e01b417e400380060a2401a80128007009c00180190025000e001822d0042023424a8027026205c413680dd08e601245aa81590482002c299820b091e036443a85ab0b6e036a005c02107a613f407540038042023424a800b045e04c4024826b07a600d4001853309fa154433b86811d7a) (ReplayFast.packedGroup 4 0x3fdc0168ffb00260104044830d003a077a014c03b1e3200bc0058df90071003607d800c800300046fc8028800300ec01480011e3200ce00580388053002c0258001001b003402680451bad008e018841901dd0006017800b000201542bf8056802301246644007806e378c03e8dde80030004005802f0076035401e8028800300bc7fb82a1002e001c7a6844f0026000465280c7001f0224008802301bd001e017800b006a3fdc1508017007600cc0148605041a03640038225001d00a60238015005100ce019802f0016015e025802880a732f404c8cc4809b02640408de2809700ec07d4045810e0032007c89b0006004c01d8031008a003c44e83cb0b5a0d4406440298052007a01ac0350096396c03e8e5c809703c404b8e5e805300a42178103012e3722024cccf0116332a014c42f199e022c664401f8052007c6cf80971b45007e014801f00fa367201fc30717d100e60428121015a01f46ec4037812e03c46f3403599c633840458ce48057384c2754007800e00aa019c01301dd00b6003802d006633dc67e808b1a0d00ce019807d012e3a4a019ce9f01e23a1a016c02d0542045c005802d023a047a016c02d000637e46f6402d805a33bc001802f807600ba016c02d000600bc03e837d001637a2017cf0d058a106c080402d80fa)) (q (ReplayFast.packedGroup 3 0x1a004c03b0029000600580010a5e003c2a2844d082a00c404f8023083208f40088051084240640028009089e3d3401f801f0032093c0bd4011800214bc0078419004600c4005803b0022004c78c80248027004c2108052802701c404e842101190046007804b000214bc20c80230062002c2108d82801f004401d8f19001e00440099019009600ca009c03b000a3c32008c00f0026002c0279019001600ec00a8007800e0042009c00f17ea0032007c0010a5a003c0108029001b002c01d800c801f00a4005804f003a3fdc150800b000214b400b80130806003c0218026801f022401d80df001e006a00ec00b009e) (ReplayFast.packedGroup 1 0x6002c01d8001005600340058001000a2fd427640058002002c276901900120014005803b1e1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27106 : (runProg 6 (evenMask 217) (s27106,get4 s27106 0) p27106).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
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
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h15 h20 h27 h44 h56 h64 h72 h79 h80 h88 h100 h103 h106 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u76 := (R u12 Z565 12)
  have u16 := (R u80 Z777 80)
  have u91 := (R u27 Z1360 27)
  have u29 := Z1466
  have u93 := Z1467
  have u31 := (R u29 (R u27 (R u15 Z1565 15) 27) 29)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s27106 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5111 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1348,(R Z5711 u100 100),Z1348,Z1348⟩,⟨(R u64 Z2449 64),Z6434,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3615,(R Z7525 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z206 1),(R Z5335 u20 20),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u93 Z1581 93),(R Z5797 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6610,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3878,Z7761,Z3878,Z3878⟩⟩,⟨⟨(R (R Z564 u79 79) u91 91),(R Z5460 u56 56),(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,⟨Z1948,Z5994,Z1948,Z1948⟩,⟨(R Z2967 u60 60),(R (R Z6863 u44 44) u116 116),(R Z2967 u60 60),(R Z2967 u60 60)⟩,Z4352⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R Z5560 u103 103),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z2232,Z6178,Z2232,Z2232⟩,⟨Z3326,(R Z7179 u11 11),Z3326,Z3326⟩,(R Z4608 u56 56)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5143,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u27 Z1414 27),(R Z5730 u103 103),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u113 Z2509 113),(R Z6474 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3682,(R (R Z7572 u88 88) u116 116),Z3682,Z3682⟩⟩,⟨⟨(R u72 Z286 72),(R Z5371 u20 20),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1712,(R (R Z5822 u103 103) u106 106),Z1712,Z1712⟩,⟨Z2768,(R Z6664 u116 116),Z2768,Z2768⟩,⟨(R Z4152 u100 100),(R Z7804 u116 116),(R Z4152 u100 100),(R Z4152 u100 100)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z5484 u56 56) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1978,Z6034,Z1978,Z1978⟩,⟨(R u124 Z3033 124),(R Z6974 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩,(R Z4432 u100 100)⟩,⟨⟨Z1108,(R Z5598 u100 100),Z1108,Z1108⟩,⟨(R u109 Z2313 109),Z6220,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3388,(R Z7265 u44 44),Z3388,Z3388⟩,(R Z4670 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5161 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1489 93),Z5752,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2526 49),Z6514,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3738,(R (R Z7653 u44 44) u88 88),Z3738,Z3738⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5396 u20 20) u103 103),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1791,(R (R Z5848 u56 56) u106 106),Z1791,Z1791⟩,⟨Z2786,Z6756,Z2786,Z2786⟩,(R Z4254 u20 20)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5508,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6078 u116 116),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7037 u11 11),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩,(R Z4524 u103 103)⟩,⟨⟨Z1158,(R Z5616 u100 100),Z1158,Z1158⟩,⟨(R u45 Z2330 45),(R (R Z6268 u11 11) u44 44),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3488,(R (R Z7335 u11 11) u88 88),Z3488,Z3488⟩,(R Z4720 u56 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5182,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1505 29),(R (R Z5772 u100 100) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2578 49),Z6570,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3818,Z7725,Z3818,Z3818⟩⟩,⟨⟨(R u12 Z472 12),(R Z5427 u56 56),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1837,Z5935,Z1837,Z1837⟩,⟨Z2869,Z6830,Z2869,Z2869⟩,(R Z4306 u20 20)⟩,⟨⟨Z933,(R Z5538 u56 56),Z933,Z933⟩,⟨Z2154,Z6130,Z2154,Z2154⟩,⟨(R Z3237 u31 31),(R Z7110 u88 88),(R Z3237 u31 31),(R Z3237 u31 31)⟩,(R (R Z4558 u100 100) u103 103)⟩,⟨⟨Z1254,(R (R Z5634 u56 56) u106 106),Z1254,Z1254⟩,⟨Z2382,Z6382,Z2382,Z2382⟩,⟨Z3547,(R (R Z7363 u11 11) u44 44),Z3547,Z3547⟩,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5117 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1355,(R Z5716 u100 100),Z1355,Z1355⟩,⟨(R u80 Z2474 80),(R Z6450 u88 88),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3633,Z7534,Z3633,Z3633⟩⟩,⟨⟨Z247,(R (R Z5342 u20 20) u100 100),Z247,Z247⟩,⟨Z1606,(R Z5803 u56 56),Z1606,Z1606⟩,⟨(R u49 Z2687 49),(R (R Z6630 u44 44) u116 116),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3885,Z7772,Z3885,Z3885⟩⟩,⟨⟨(R (R (R u12 (R Z588 u11 11) 12) u16 16) u44 44),(R (R Z5466 u100 100) u106 106),(R (R (R u12 (R Z588 u11 11) 12) u16 16) u44 44),(R (R (R u12 (R Z588 u11 11) 12) u16 16) u44 44)⟩,⟨Z1960,(R Z6002 u44 44),Z1960,Z1960⟩,⟨(R u124 Z2983 124),(R Z6870 u116 116),(R u124 Z2983 124),(R u124 Z2983 124)⟩,Z4368⟩,⟨⟨(R (R Z1041 u88 88) u116 116),(R (R Z5568 u56 56) u106 106),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z2238,Z6196,Z2238,Z2238⟩,⟨Z3337,(R Z7185 u11 11),Z3337,Z3337⟩,(R (R Z4624 u103 103) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5148 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1450,(R (R Z5734 u56 56) u106 106),Z1450,Z1450⟩,⟨(R u113 Z2513 113),(R Z6482 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3691,(R Z7599 u116 116),Z3691,Z3691⟩⟩,⟨⟨Z291,(R (R (R Z5375 u20 20) u100 100) u106 106),Z291,Z291⟩,⟨Z1735,(R (R Z5828 u56 56) u103 103),Z1735,Z1735⟩,⟨Z2773,Z6678,Z2773,Z2773⟩,⟨(R Z4160 u103 103),(R (R Z7818 u44 44) u116 116),(R Z4160 u103 103),(R Z4160 u103 103)⟩⟩,⟨⟨(R (R u15 (R (R Z746 u11 11) u13 13) 15) u16 16),(R Z5489 u106 106),(R (R u15 (R (R Z746 u11 11) u13 13) 15) u16 16),(R (R u15 (R (R Z746 u11 11) u13 13) 15) u16 16)⟩,⟨Z1990,Z6046,Z1990,Z1990⟩,⟨(R u124 Z3081 124),(R Z6994 u44 44),(R u124 Z3081 124),(R u124 Z3081 124)⟩,(R Z4442 u106 106)⟩,⟨⟨Z1140,Z5602,Z1140,Z1140⟩,⟨(R u109 Z2317 109),(R (R Z6246 u11 11) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3451,(R Z7307 u11 11),Z3451,Z3451⟩,Z4686⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5166 u103 103),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1493 93),(R Z5756 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2531 49),Z6540,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3759,(R (R Z7661 u88 88) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z5404 u20 20) u56 56),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5855,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2815,(R Z6770 u11 11),Z2815,Z2815⟩,(R Z4264 u20 20)⟩,⟨⟨(R Z906 u20 20),(R Z5513 u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u72 Z2071 72),Z6088,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7056 u11 11) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4532⟩,⟨⟨(R Z1174 u31 31),Z5620,(R Z1174 u31 31),(R Z1174 u31 31)⟩,⟨(R u45 Z2334 45),(R Z6276 u11 11),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3495,(R Z7344 u11 11),Z3495,Z3495⟩,(R Z5075 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5188 u56 56),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1509 29),(R Z5777 u100 100),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2590 49),(R Z6578 u116 116),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3843,Z7736,Z3843,Z3843⟩⟩,⟨⟨Z502,Z5434,Z502,Z502⟩,⟨(R u109 Z1905 109),Z5960,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2890 u88 88) u128 128),Z6840,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩,Z4314⟩,⟨⟨Z968,(R (R Z5543 u100 100) u103 103),Z968,Z968⟩,⟨(R Z2159 u44 44),Z6138,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3261 u128 128),(R Z7138 u44 44),(R Z3261 u128 128),(R Z3261 u128 128)⟩,(R Z4566 u100 100)⟩,⟨⟨(R Z1304 u91 91),(R Z5639 u56 56),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6410,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3564,(R Z7372 u11 11),Z3564,Z3564⟩,(R Z5095 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5121,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1359,Z5720,Z1359,Z1359⟩,⟨(R u49 Z2490 49),(R Z6456 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3642,Z7543,Z3642,Z3642⟩⟩,⟨⟨(R Z268 u8 8),(R Z5347 u20 20),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u80 Z1644 80),Z5809,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2719 113),(R Z6638 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨(R Z4126 u20 20),(R Z7778 u44 44),(R Z4126 u20 20),(R Z4126 u20 20)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5472 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1967,Z6010,Z1967,Z1967⟩,⟨Z2999,(R Z6901 u11 11),Z2999,Z2999⟩,(R Z4392 u103 103)⟩,⟨⟨(R u93 Z1076 93),(R Z5573 u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u124 Z2274 124),Z6204,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3353,Z7240,Z3353,Z3353⟩,(R Z4644 u103 103)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5152 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1460 u76 76) u91 91),(R Z5739 u56 56),(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u113 Z2517 113),Z6494,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3715,(R Z7614 u44 44),Z3715,Z3715⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5380 u20 20) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5834 u56 56) u103 103),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2777,Z6694,Z2777,Z2777⟩,⟨Z4170,Z7844,Z4170,Z4170⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5495 u56 56),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z2001,(R Z6056 u88 88),Z2001,Z2001⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),Z7004,(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩,(R Z4456 u56 56)⟩,⟨⟨(R Z1145 u88 88),Z5607,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2321 109),(R Z6254 u11 11),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3456,(R Z7312 u11 11),Z3456,Z3456⟩,(R Z4694 u56 56)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5171 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1497 93),(R (R (R Z5761 u100 100) u103 103) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2555 113),(R Z6548 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3793,(R (R Z7668 u44 44) u88 88),Z3793,Z3793⟩⟩,⟨⟨(R u65 Z434 65),(R Z5411 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1821,Z5862,Z1821,Z1821⟩,⟨Z2822,Z6797,Z2822,Z2822⟩,(R (R Z4282 u20 20) u103 103)⟩,⟨⟨Z922,Z5519,Z922,Z922⟩,⟨(R u45 Z2084 45),Z6102,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3183,Z7082,Z3183,Z3183⟩,(R Z4540 u56 56)⟩,⟨⟨(R Z1197 u88 88),(R (R Z5625 u103 103) u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2338 45),(R Z6288 u11 11),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3501,(R Z7348 u11 11),Z3501,Z3501⟩,(R (R Z5081 u20 20) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R Z5317 u20 20) u100 100),Z141,Z141⟩,⟨(R u93 Z1529 93),(R (R Z5784 u56 56) u100 100),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2614 113),Z6586,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3861,Z7743,Z3861,Z3861⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5439 u56 56),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1924,(R Z5968 u11 11),Z1924,Z1924⟩,⟨(R u113 Z2921 113),Z6848,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4330 u100 100)⟩,⟨⟨Z985,(R Z5549 u100 100),Z985,Z985⟩,⟨(R (R Z2211 u11 11) u44 44),(R Z6148 u116 116),(R (R Z2211 u11 11) u44 44),(R (R Z2211 u11 11) u44 44)⟩,⟨(R u64 Z3274 64),(R (R Z7152 u44 44) u116 116),(R u64 Z3274 64),(R u64 Z3274 64)⟩,(R Z4584 u100 100)⟩,⟨⟨Z1323,Z5645,Z1323,Z1323⟩,⟨(R u45 Z2396 45),Z6418,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3574,Z7493,Z3574,Z3574⟩,Z5100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5126,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u27 (R Z1381 u11 11) 27) u31 31),(R (R Z5725 u103 103) u106 106),(R (R u27 (R Z1381 u11 11) 27) u31 31),(R (R u27 (R Z1381 u11 11) 27) u31 31)⟩,⟨(R u49 Z2505 49),(R Z6464 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3661,Z7559,Z3661,Z3661⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z5365 u20 20) u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5816,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2757 u56 56),(R Z6656 u116 116),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z4138,(R (R Z7797 u44 44) u116 116),Z4138,Z4138⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z5476,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨Z1973,Z6020,Z1973,Z1973⟩,⟨(R u124 Z3026 124),Z6950,(R u124 Z3026 124),(R u124 Z3026 124)⟩,Z4416⟩,⟨⟨Z1091,Z5580,Z1091,Z1091⟩,⟨(R u45 Z2300 45),(R Z6212 u116 116),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3373,(R Z7250 u44 44),Z3373,Z3373⟩,(R (R Z4658 u56 56) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5157 u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1485 93),Z5745,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2522,Z6502,Z2522,Z2522⟩,⟨Z3724,(R (R Z7637 u88 88) u116 116),Z3724,Z3724⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z5388 u20 20),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1765,(R Z5842 u106 106),Z1765,Z1765⟩,⟨Z2782,(R Z6741 u44 44),Z2782,Z2782⟩,Z4182⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5501,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2031,Z6066,Z2031,Z2031⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),Z7013,(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩,Z4468⟩,⟨⟨Z1149,(R Z5611 u100 100),Z1149,Z1149⟩,⟨(R u109 Z2325 109),(R Z6262 u11 11),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3463,(R Z7328 u11 11),Z3463,Z3463⟩,Z4706⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5176 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1501 29),(R (R Z5767 u100 100) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2574 u116 116),Z6556,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3800,(R Z7691 u116 116),Z3800,Z3800⟩⟩,⟨⟨Z459,(R Z5421 u100 100),Z459,Z459⟩,⟨Z1828,(R Z5871 u56 56),Z1828,Z1828⟩,⟨(R Z2836 u103 103),(R Z6820 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R Z4294 u20 20)⟩,⟨⟨Z926,(R Z5534 u103 103),Z926,Z926⟩,⟨(R Z2133 u106 106),Z6120,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3208 u128 128),(R Z7089 u116 116),(R Z3208 u128 128),(R Z3208 u128 128)⟩,Z4552⟩,⟨⟨(R (R Z1222 u8 8) u20 20),(R Z5630 u103 103),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨(R u109 Z2359 109),Z6366,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3540,(R Z7354 u11 11),Z3540,Z3540⟩,(R Z5086 u20 20)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z5323 u20 20) u56 56),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u93 Z1533 93),(R (R Z5792 u56 56) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2626 u116 116),(R Z6602 u44 44),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3874,(R Z7749 u44 44),Z3874,Z3874⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z5455,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1940,(R Z5982 u88 88),Z1940,Z1940⟩,⟨(R u113 Z2934 113),(R Z6856 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4336⟩,⟨⟨Z1018,Z5554,Z1018,Z1018⟩,⟨Z2220,Z6164,Z2220,Z2220⟩,⟨Z3317,(R Z7175 u11 11),Z3317,Z3317⟩,(R Z4596 u106 106)⟩,⟨⟨Z1330,Z5652,Z1330,Z1330⟩,⟨(R u109 Z2411 109),(R Z6426 u116 116),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3591,Z7514,Z3591,Z3591⟩,(R Z5107 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5113,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1349,(R Z5712 u100 100),Z1349,Z1349⟩,⟨(R (R Z2457 u16 16) u44 44),Z6436,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3616,Z7531,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5336 u20 20) u56 56),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1583 93),(R (R Z5798 u56 56) u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6614,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3879,(R Z7769 u44 44),Z3879,Z3879⟩⟩,⟨⟨(R u12 Z579 12),Z5462,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1949,Z5996,Z1949,Z1949⟩,⟨(R Z2970 u60 60),(R Z6864 u44 44),(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R Z4356 u56 56)⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R Z5561 u103 103),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z2235,Z6184,Z2235,Z2235⟩,⟨Z3328,(R Z7180 u11 11),Z3328,Z3328⟩,Z4614⟩⟩,⟨⟨⟨Z35,(R Z5144 u56 56),Z35,Z35⟩,⟨(R u27 (R u12 Z1416 12) 27),(R Z5731 u103 103),(R u27 (R u12 Z1416 12) 27),(R u27 (R u12 Z1416 12) 27)⟩,⟨(R u113 Z2510 113),(R Z6476 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3684,Z7589,Z3684,Z3684⟩⟩,⟨⟨(R u72 Z287 72),(R Z5372 u20 20),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1723,(R Z5823 u103 103),Z1723,Z1723⟩,⟨Z2769,(R Z6668 u116 116),Z2769,Z2769⟩,⟨Z4154,(R Z7805 u116 116),Z4154,Z4154⟩⟩,⟨⟨(R u80 Z712 80),(R Z5486 u103 103),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1983,Z6036,Z1983,Z1983⟩,⟨Z3037,(R (R Z6975 u44 44) u88 88),Z3037,Z3037⟩,Z4434⟩,⟨⟨Z1111,Z5599,Z1111,Z1111⟩,⟨(R u109 Z2314 109),(R Z6238 u11 11),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3432,(R Z7266 u116 116),Z3432,Z3432⟩,(R Z4672 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5163,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1490 93),(R (R Z5753 u100 100) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2528 49),Z6534,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3741,(R (R Z7654 u88 88) u116 116),Z3741,Z3741⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z5398 u20 20) u106 106),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1811,(R (R Z5849 u56 56) u106 106),Z1811,Z1811⟩,⟨Z2787,(R Z6757 u44 44),Z2787,Z2787⟩,(R Z4258 u20 20)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5510,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6080 u116 116),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7042,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩,(R Z4526 u106 106)⟩,⟨⟨Z1160,(R Z5617 u103 103),Z1160,Z1160⟩,⟨(R u45 Z2331 45),(R (R Z6270 u11 11) u116 116),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3489,(R (R (R Z7336 u11 11) u44 44) u88 88),Z3489,Z3489⟩,Z4732⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5183 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1506 29),(R (R Z5773 u100 100) u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2579 49),Z6572,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3821,Z7733,Z3821,Z3821⟩⟩,⟨⟨(R u12 Z475 12),Z5429,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1871,Z5954,Z1871,Z1871⟩,⟨(R (R Z2887 u116 116) u128 128),Z6831,(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩,(R Z4308 u20 20)⟩,⟨⟨Z934,Z5540,Z934,Z934⟩,⟨Z2156,Z6132,Z2156,Z2156⟩,⟨(R Z3258 u128 128),(R (R Z7111 u44 44) u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩,(R (R Z4560 u100 100) u103 103)⟩,⟨⟨(R u29 (R u27 Z1255 27) 29),(R Z5636 u106 106),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R u45 Z2383 45),Z6386,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3550,(R (R Z7364 u11 11) u116 116),Z3550,Z3550⟩,(R Z5092 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5118,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1356,(R Z5717 u103 103),Z1356,Z1356⟩,⟨(R u80 Z2476 80),(R Z6451 u88 88),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3635,(R Z7539 u44 44),Z3635,Z3635⟩⟩,⟨⟨Z255,(R (R Z5344 u20 20) u103 103),Z255,Z255⟩,⟨(R u64 Z1624 64),Z5805,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2708 113),(R (R Z6632 u44 44) u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3887,Z7773,Z3887,Z3887⟩⟩,⟨⟨(R (R (R u12 (R Z590 u11 11) 12) u16 16) u44 44),(R Z5468 u100 100),(R (R (R u12 (R Z590 u11 11) 12) u16 16) u44 44),(R (R (R u12 (R Z590 u11 11) 12) u16 16) u44 44)⟩,⟨Z1962,(R Z6004 u44 44),Z1962,Z1962⟩,⟨(R u124 Z2985 124),(R Z6871 u116 116),(R u124 Z2985 124),(R u124 Z2985 124)⟩,Z4378⟩,⟨⟨Z1042,(R Z5570 u106 106),Z1042,Z1042⟩,⟨Z2239,Z6198,Z2239,Z2239⟩,⟨Z3339,Z7207,Z3339,Z3339⟩,(R Z4628 u103 103)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5149 u100 100) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u124 Z1452 124),(R Z5736 u106 106),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2514 113),(R Z6484 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3708,(R Z7605 u44 44),Z3708,Z3708⟩⟩,⟨⟨Z293,(R (R Z5376 u20 20) u100 100),Z293,Z293⟩,⟨Z1736,(R Z5830 u103 103),Z1736,Z1736⟩,⟨Z2774,Z6680,Z2774,Z2774⟩,⟨(R Z4162 u106 106),(R (R Z7819 u44 44) u116 116),(R Z4162 u106 106),(R Z4162 u106 106)⟩⟩,⟨⟨(R (R (R u15 (R (R Z747 u11 11) u13 13) 15) u16 16) u31 31),(R (R Z5490 u56 56) u106 106),(R (R (R u15 (R (R Z747 u11 11) u13 13) 15) u16 16) u31 31),(R (R (R u15 (R (R Z747 u11 11) u13 13) 15) u16 16) u31 31)⟩,⟨Z1996,Z6050,Z1996,Z1996⟩,⟨(R u124 Z3082 124),(R Z6995 u116 116),(R u124 Z3082 124),(R u124 Z3082 124)⟩,Z4446⟩,⟨⟨(R Z1142 u88 88),Z5603,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2318 109),(R (R Z6248 u11 11) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3452,(R (R Z7308 u11 11) u88 88),Z3452,Z3452⟩,Z4688⟩⟩,⟨⟨⟨Z87,(R Z5167 u103 103),Z87,Z87⟩,⟨(R u93 Z1494 93),(R (R Z5757 u56 56) u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2532 49),(R Z6542 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3763,(R Z7662 u88 88),Z3763,Z3763⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z5406 u20 20),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R Z1815 u100 100),Z5856,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2817,(R Z6771 u11 11),Z2817,Z2817⟩,(R Z4270 u20 20)⟩,⟨⟨(R Z907 u20 20),Z5515,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u72 Z2072 72),Z6090,(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7057 u11 11),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4534⟩,⟨⟨Z1193,(R Z5621 u56 56),Z1193,Z1193⟩,⟨(R u45 Z2335 45),(R Z6278 u11 11),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3496,(R Z7345 u11 11),Z3496,Z3496⟩,(R Z5077 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5189 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1510 29),(R Z5778 u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2591 49),(R Z6580 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3847,Z7738,Z3847,Z3847⟩⟩,⟨⟨(R Z506 u76 76),(R Z5436 u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u109 Z1906 109),Z5962,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R (R Z2891 u88 88) u116 116) u128 128),(R Z6841 u44 44),(R (R (R Z2891 u88 88) u116 116) u128 128),(R (R (R Z2891 u88 88) u116 116) u128 128)⟩,Z4316⟩,⟨⟨Z969,(R (R Z5544 u100 100) u106 106),Z969,Z969⟩,⟨(R Z2160 u44 44),Z6140,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3263,(R Z7145 u44 44),Z3263,Z3263⟩,(R Z4568 u100 100)⟩,⟨⟨Z1307,Z5641,Z1307,Z1307⟩,⟨(R u45 Z2393 45),Z6412,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3566,(R (R (R Z7377 u11 11) u44 44) u116 116),Z3566,Z3566⟩,Z5096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5122,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z1364 27),(R Z5721 u56 56),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u49 Z2491 49),(R Z6458 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3645,Z7544,Z3645,Z3645⟩⟩,⟨⟨(R Z269 u8 8),(R Z5350 u20 20),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5810,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2731,(R Z6640 u44 44),Z2731,Z2731⟩,⟨(R Z4128 u20 20),(R Z7782 u116 116),(R Z4128 u20 20),(R Z4128 u20 20)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5473 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1969,Z6012,Z1969,Z1969⟩,⟨(R u27 Z3015 27),Z6907,(R u27 Z3015 27),(R u27 Z3015 27)⟩,Z4402⟩,⟨⟨(R u93 Z1077 93),Z5575,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z6206 u44 44),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3357,(R Z7242 u116 116),Z3357,Z3357⟩,(R Z4648 u103 103)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5153 u56 56) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1477 29),Z5741,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2518 113),Z6496,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3716,Z7625,Z3716,Z3716⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z5381 u20 20) u100 100),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1761 u100 100),(R Z5837 u103 103),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2778,(R Z6724 u44 44),Z2778,Z2778⟩,⟨Z4172,Z7846,Z4172,Z4172⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5497,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z2002,Z6058,Z2002,Z2002⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),(R Z7009 u44 44),(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩,Z4462⟩,⟨⟨Z1146,(R Z5608 u100 100),Z1146,Z1146⟩,⟨(R u109 Z2322 109),(R Z6256 u11 11),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3458,(R (R Z7314 u11 11) u116 116),Z3458,Z3458⟩,(R Z4696 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5172 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1498 93),(R (R Z5763 u100 100) u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2556 113),Z6550,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3794,(R (R Z7669 u44 44) u88 88),Z3794,Z3794⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5413 u20 20) u56 56),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1822,(R Z5864 u56 56),Z1822,Z1822⟩,⟨Z2828,Z6798,Z2828,Z2828⟩,(R (R Z4284 u20 20) u103 103)⟩,⟨⟨Z923,Z5520,Z923,Z923⟩,⟨(R u45 Z2090 45),(R Z6106 u11 11),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z3205 u128 128),Z7085,(R Z3205 u128 128),(R Z3205 u128 128)⟩,Z4546⟩,⟨⟨(R Z1198 u88 88),(R Z5626 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2339 45),Z6350,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3505,(R Z7350 u11 11),Z3505,Z3505⟩,(R Z5082 u20 20)⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z5318 u20 20),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u93 Z1530 93),(R (R Z5785 u56 56) u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2615 113),Z6588,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3866,Z7744,Z3866,Z3866⟩⟩,⟨⟨(R Z510 u106 106),Z5441,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1931,Z5974,Z1931,Z1931⟩,⟨(R u113 Z2927 113),(R Z6849 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4332 u100 100)⟩,⟨⟨(R Z986 u91 91),(R Z5550 u100 100),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R (R Z2212 u11 11) u44 44),Z6150,(R (R Z2212 u11 11) u44 44),(R (R Z2212 u11 11) u44 44)⟩,⟨(R u64 Z3280 64),(R Z7154 u44 44),(R u64 Z3280 64),(R u64 Z3280 64)⟩,(R Z4588 u100 100)⟩,⟨⟨Z1327,Z5646,Z1327,Z1327⟩,⟨(R u45 (R u15 Z2397 15) 45),Z6420,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3575,(R Z7503 u88 88),Z3575,Z3575⟩,Z5101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5138 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u27 (R Z1383 u11 11) 27) u31 31),(R Z5726 u103 103),(R (R u27 (R Z1383 u11 11) 27) u31 31),(R (R u27 (R Z1383 u11 11) 27) u31 31)⟩,⟨(R u113 Z2506 113),(R (R Z6466 u44 44) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3671,(R Z7568 u88 88),Z3671,Z3671⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z5366 u20 20) u106 106),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5817 u103 103) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2762,(R Z6658 u116 116),Z2762,Z2762⟩,⟨Z4146,(R Z7798 u44 44),Z4146,Z4146⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),(R Z5477 u56 56),(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨Z1974,Z6022,Z1974,Z1974⟩,⟨(R u124 Z3028 124),Z6951,(R u124 Z3028 124),(R u124 Z3028 124)⟩,Z4426⟩,⟨⟨Z1095,(R Z5582 u56 56),Z1095,Z1095⟩,⟨(R u45 Z2304 45),Z6214,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3375,(R Z7251 u116 116),Z3375,Z3375⟩,(R (R Z4660 u56 56) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5158 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1486 93),Z5746,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2523 49),(R Z6508 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3733,(R Z7644 u88 88),Z3733,Z3733⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z5392 u20 20) u103 103),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1770,(R (R Z5843 u56 56) u106 106),Z1770,Z1770⟩,⟨Z2783,(R Z6748 u11 11),Z2783,Z2783⟩,Z4184⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5502,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2032,Z6068,Z2032,Z2032⟩,⟨Z3105,(R (R Z7016 u44 44) u116 116),Z3105,Z3105⟩,(R Z4514 u100 100)⟩,⟨⟨Z1151,(R Z5612 u100 100),Z1151,Z1151⟩,⟨(R u109 Z2326 109),(R Z6264 u11 11),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3464,(R (R Z7332 u11 11) u88 88),Z3464,Z3464⟩,Z4708⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5177 u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1502 29),(R (R Z5768 u100 100) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2575,Z6558,Z2575,Z2575⟩,⟨Z3811,Z7697,Z3811,Z3811⟩⟩,⟨⟨(R u12 Z460 12),Z5422,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1830,Z5875,Z1830,Z1830⟩,⟨(R Z2837 u103 103),(R Z6821 u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩,(R Z4296 u20 20)⟩,⟨⟨Z927,(R Z5535 u106 106),Z927,Z927⟩,⟨Z2144,(R Z6122 u88 88),Z2144,Z2144⟩,⟨Z3209,Z7099,Z3209,Z3209⟩,(R Z4553 u100 100)⟩,⟨⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5631 u103 103),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2363 109),Z6368,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3542,(R (R Z7355 u11 11) u44 44),Z3542,Z3542⟩,(R Z5087 u20 20)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z5330 u20 20) u100 100),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u93 Z1534 93),(R Z5794 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6604 u44 44),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3875,(R Z7750 u44 44),Z3875,Z3875⟩⟩,⟨⟨(R (R (R Z561 u76 76) u79 79) u91 91),(R Z5457 u106 106),(R (R (R Z561 u76 76) u79 79) u91 91),(R (R (R Z561 u76 76) u79 79) u91 91)⟩,⟨Z1943,(R Z5984 u88 88),Z1943,Z1943⟩,⟨Z2942,(R Z6857 u116 116),Z2942,Z2942⟩,(R Z4338 u103 103)⟩,⟨⟨Z1023,(R Z5555 u56 56),Z1023,Z1023⟩,⟨Z2223,(R Z6170 u11 11),Z2223,Z2223⟩,⟨Z3318,(R (R Z7176 u11 11) u88 88),Z3318,Z3318⟩,Z4600⟩,⟨⟨Z1331,(R Z5708 u100 100),Z1331,Z1331⟩,⟨(R u109 Z2420 109),(R Z6428 u116 116),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3595,Z7522,Z3595,Z3595⟩,(R Z5108 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5114,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1353,(R (R Z5713 u56 56) u100 100),Z1353,Z1353⟩,⟨(R u80 Z2468 80),Z6440,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3619,(R Z7532 u44 44),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z227 65),(R Z5338 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1594 93),(R Z5800 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6616,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3881,(R Z7770 u116 116),Z3881,Z3881⟩⟩,⟨⟨(R (R u12 (R Z586 u11 11) 12) u16 16),Z5463,(R (R u12 (R Z586 u11 11) 12) u16 16),(R (R u12 (R Z586 u11 11) 12) u16 16)⟩,⟨Z1953,Z5998,Z1953,Z1953⟩,⟨(R u124 Z2973 124),(R Z6865 u44 44),(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4362⟩,⟨⟨(R Z1039 u116 116),(R (R Z5562 u56 56) u103 103),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2236,(R Z6186 u88 88),Z2236,Z2236⟩,⟨Z3333,(R (R Z7181 u11 11) u44 44),Z3333,Z3333⟩,Z4616⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5146,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 (R u12 Z1419 12) 27),(R Z5732 u106 106),(R u27 (R u12 Z1419 12) 27),(R u27 (R u12 Z1419 12) 27)⟩,⟨(R u113 Z2511 113),(R Z6478 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3689,(R Z7590 u44 44),Z3689,Z3689⟩⟩,⟨⟨(R u72 Z288 72),(R (R Z5373 u20 20) u100 100),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1727,(R (R Z5824 u56 56) u103 103),Z1727,Z1727⟩,⟨Z2771,Z6674,Z2771,Z2771⟩,⟨Z4156,(R Z7806 u116 116),Z4156,Z4156⟩⟩,⟨⟨Z722,(R Z5487 u103 103),Z722,Z722⟩,⟨Z1984,(R Z6038 u11 11),Z1984,Z1984⟩,⟨Z3042,Z6987,Z3042,Z3042⟩,Z4436⟩,⟨⟨Z1114,(R Z5600 u103 103),Z1114,Z1114⟩,⟨(R u109 Z2315 109),(R Z6242 u11 11),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3433,(R (R Z7272 u44 44) u116 116),Z3433,Z3433⟩,Z4676⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5164,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1491 93),(R (R Z5754 u100 100) u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2529 49),Z6536,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3756,(R Z7655 u88 88),Z3756,Z3756⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R (R Z5399 u20 20) u56 56) u106 106),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R (R Z1812 u100 100) u103 103),(R Z5852 u106 106),(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2807,(R Z6758 u116 116),Z2807,Z2807⟩,(R Z4260 u20 20)⟩,⟨⟨Z883,(R Z5511 u100 100),Z883,Z883⟩,⟨(R (R Z2056 u8 8) u56 56),Z6082,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7054 u11 11),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R Z4528 u106 106)⟩,⟨⟨Z1167,(R Z5618 u106 106),Z1167,Z1167⟩,⟨(R u45 Z2332 45),(R (R Z6272 u11 11) u116 116),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3491,(R (R (R Z7337 u11 11) u88 88) u116 116),Z3491,Z3491⟩,(R Z5073 u20 20)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5185,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1507 29),(R Z5774 u100 100),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2587 49),(R Z6574 u44 44),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3823,(R Z7734 u44 44),Z3823,Z3823⟩⟩,⟨⟨Z478,Z5432,Z478,Z478⟩,⟨(R u45 Z1873 45),Z5956,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R (R Z2888 u88 88) u116 116) u128 128),(R Z6833 u116 116),(R (R (R Z2888 u88 88) u116 116) u128 128),(R (R (R Z2888 u88 88) u116 116) u128 128)⟩,(R Z4310 u20 20)⟩,⟨⟨Z936,Z5541,Z936,Z936⟩,⟨(R Z2157 u44 44),Z6134,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3259 u128 128),(R Z7130 u44 44),(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R (R Z4562 u100 100) u106 106)⟩,⟨⟨(R u93 Z1286 93),(R Z5637 u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2384 45),(R Z6402 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3551,(R (R Z7370 u11 11) u44 44),Z3551,Z3551⟩,Z5093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5119 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1357,(R Z5718 u106 106),Z1357,Z1357⟩,⟨(R u80 Z2479 80),(R Z6452 u88 88),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3639,(R Z7540 u116 116),Z3639,Z3639⟩⟩,⟨⟨Z265,(R (R Z5345 u20 20) u106 106),Z265,Z265⟩,⟨(R (R Z1627 u16 16) u31 31),Z5806,(R (R Z1627 u16 16) u31 31),(R (R Z1627 u16 16) u31 31)⟩,⟨(R u113 Z2713 113),(R Z6634 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3888,(R (R Z7776 u44 44) u116 116),Z3888,Z3888⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z5469 u56 56) u100 100),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1963,(R Z6006 u116 116),Z1963,Z1963⟩,⟨(R u124 Z2987 124),Z6876,(R u124 Z2987 124),(R u124 Z2987 124)⟩,Z4388⟩,⟨⟨(R u29 Z1044 29),(R Z5571 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2240,Z6200,Z2240,Z2240⟩,⟨Z3351,(R Z7234 u88 88),Z3351,Z3351⟩,(R Z4632 u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5150 u100 100) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u124 Z1454 124),(R Z5737 u106 106),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2515 113),(R Z6486 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3710,Z7608,Z3710,Z3710⟩⟩,⟨⟨Z298,(R (R Z5377 u20 20) u100 100),Z298,Z298⟩,⟨Z1737,(R Z5831 u103 103),Z1737,Z1737⟩,⟨Z2775,Z6683,Z2775,Z2775⟩,⟨(R Z4164 u106 106),(R Z7825 u44 44),(R Z4164 u106 106),(R Z4164 u106 106)⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31),(R Z5492 u106 106),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u31 31)⟩,⟨Z1998,Z6052,Z1998,Z1998⟩,⟨(R u124 Z3088 124),Z7001,(R u124 Z3088 124),(R u124 Z3088 124)⟩,Z4450⟩,⟨⟨(R Z1143 u88 88),(R Z5604 u56 56),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2319 109),(R Z6251 u11 11),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3454,(R Z7310 u11 11),Z3454,Z3454⟩,Z4690⟩⟩,⟨⟨⟨Z88,(R (R Z5168 u56 56) u103 103),Z88,Z88⟩,⟨(R u93 Z1495 93),(R Z5759 u100 100),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2553 113),(R Z6544 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3764,(R Z7663 u88 88),Z3764,Z3764⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z5408 u20 20) u56 56),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1817 u103 103),(R Z5858 u56 56),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2818,(R (R Z6772 u11 11) u44 44),Z2818,Z2818⟩,(R (R Z4274 u20 20) u100 100)⟩,⟨⟨Z920,Z5516,Z920,Z920⟩,⟨(R u72 Z2076 72),Z6092,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z3158,(R Z7059 u11 11),Z3158,Z3158⟩,Z4536⟩,⟨⟨(R Z1195 u88 88),Z5623,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2336 45),(R Z6280 u11 11),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3498,(R (R Z7346 u11 11) u44 44),Z3498,Z3498⟩,(R (R Z5078 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5192,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1527 93),(R Z5781 u100 100),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2612 113),Z6582,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3848,(R Z7741 u44 44),Z3848,Z3848⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5437,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u109 Z1917 109),Z5964,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R (R Z2892 u88 88) u116 116) u128 128),(R Z6842 u116 116),(R (R (R Z2892 u88 88) u116 116) u128 128),(R (R (R Z2892 u88 88) u116 116) u128 128)⟩,Z4326⟩,⟨⟨Z972,(R Z5546 u100 100),Z972,Z972⟩,⟨(R Z2162 u44 44),(R Z6142 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u64 Z3267 64),(R Z7146 u116 116),(R u64 Z3267 64),(R u64 Z3267 64)⟩,(R Z4572 u100 100)⟩,⟨⟨Z1321,Z5642,Z1321,Z1321⟩,⟨(R u45 Z2394 45),Z6414,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3569,(R (R Z7383 u11 11) u116 116),Z3569,Z3569⟩,Z5097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5123 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1369 27),Z5723,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u49 Z2495 49),(R Z6460 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3649,(R (R Z7546 u44 44) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R Z270 u8 8),(R Z5351 u20 20),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5812 u56 56),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2734,(R Z6648 u44 44),Z2734,Z2734⟩,⟨Z4134,(R Z7784 u116 116),Z4134,Z4134⟩⟩,⟨⟨Z671,(R Z5474 u106 106),Z671,Z671⟩,⟨Z1971,Z6014,Z1971,Z1971⟩,⟨(R u27 Z3017 27),Z6909,(R u27 Z3017 27),(R u27 Z3017 27)⟩,Z4404⟩,⟨⟨(R u93 Z1082 93),(R Z5577 u56 56),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z2297 45),(R Z6208 u44 44),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3359,Z7248,Z3359,Z3359⟩,(R Z4650 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5155 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u31 31),Z5742,(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R u29 (R Z1483 u13 13) 29) u31 31)⟩,⟨(R u113 Z2519 113),Z6498,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3719,(R Z7633 u88 88),Z3719,Z3719⟩⟩,⟨⟨(R u72 Z329 72),(R Z5385 u20 20),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5839 u56 56) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2780,(R Z6725 u116 116),Z2780,Z2780⟩,(R Z4174 u56 56)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5498,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z2003,Z6062,Z2003,Z2003⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z7010 u116 116),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩,Z4464⟩,⟨⟨(R Z1147 u88 88),(R (R Z5609 u100 100) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2323 109),(R Z6258 u11 11),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3460,(R (R Z7320 u11 11) u88 88),Z3460,Z3460⟩,Z4702⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5173 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1499 93),(R (R (R Z5764 u56 56) u100 100) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2557 113),Z6552,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3795,(R Z7680 u88 88),Z3795,Z3795⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5414 u20 20) u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1824,(R Z5865 u56 56),Z1824,Z1824⟩,⟨Z2831,(R Z6799 u44 44),Z2831,Z2831⟩,(R (R Z4286 u20 20) u106 106)⟩,⟨⟨Z924,(R Z5532 u100 100),Z924,Z924⟩,⟨(R u109 Z2121 109),Z6114,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3206 u128 128),Z7087,(R Z3206 u128 128),(R Z3206 u128 128)⟩,Z4548⟩,⟨⟨(R Z1199 u88 88),(R Z5627 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2357 109),(R Z6354 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3506,(R Z7351 u11 11),Z3506,Z3506⟩,(R Z5083 u20 20)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z5319 u20 20) u103 103),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u93 Z1531 93),(R Z5788 u100 100),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2616 113),Z6590,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3868,Z7745,Z3868,Z3868⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5442,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1936,Z5978,Z1936,Z1936⟩,⟨(R u113 Z2928 113),(R Z6850 u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4333⟩,⟨⟨(R Z988 u91 91),(R Z5551 u103 103),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R (R Z2214 u11 11) u44 44),Z6154,(R (R Z2214 u11 11) u44 44),(R (R Z2214 u11 11) u44 44)⟩,⟨(R u64 (R (R Z3285 u56 56) u60 60) 64),Z7165,(R u64 (R (R Z3285 u56 56) u60 60) 64),(R u64 (R (R Z3285 u56 56) u60 60) 64)⟩,(R Z4592 u103 103)⟩,⟨⟨Z1328,(R Z5648 u56 56),Z1328,Z1328⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z6422 u44 44),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3578,(R Z7504 u88 88),Z3578,Z3578⟩,Z5104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5139,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u27 (R Z1385 u11 11) 27) u31 31),(R Z5727 u103 103),(R (R u27 (R Z1385 u11 11) 27) u31 31),(R (R u27 (R Z1385 u11 11) 27) u31 31)⟩,⟨(R u113 Z2507 113),(R (R Z6470 u88 88) u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3672,(R Z7570 u88 88),Z3672,Z3672⟩⟩,⟨⟨(R u72 Z284 72),(R Z5367 u20 20),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5819 u56 56) u103 103) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2763,(R Z6660 u116 116),Z2763,Z2763⟩,⟨Z4148,(R Z7799 u44 44),Z4148,Z4148⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z5480,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨Z1975,Z6030,Z1975,Z1975⟩,⟨(R u124 Z3030 124),(R Z6952 u44 44),(R u124 Z3030 124),(R u124 Z3030 124)⟩,Z4428⟩,⟨⟨Z1096,(R Z5583 u56 56),Z1096,Z1096⟩,⟨(R u45 Z2306 45),Z6216,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3382,Z7257,Z3382,Z3382⟩,(R Z4666 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5159,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1487 93),(R Z5748 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2524 49),(R Z6510 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3735,(R (R Z7645 u44 44) u88 88),Z3735,Z3735⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R (R Z5393 u20 20) u56 56) u103 103),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1788,(R Z5845 u106 106),Z1788,Z1788⟩,⟨Z2784,Z6754,Z2784,Z2784⟩,Z4186⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5504 u56 56),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2035,Z6070,Z2035,Z2035⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7017 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,(R Z4516 u100 100)⟩,⟨⟨Z1154,(R (R Z5613 u56 56) u100 100),Z1154,Z1154⟩,⟨(R u109 Z2328 109),(R (R Z6266 u11 11) u44 44),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3465,(R (R Z7333 u11 11) u88 88),Z3465,Z3465⟩,(R Z4714 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5179 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1503 29),(R (R Z5769 u100 100) u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2576 49),Z6560,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3813,(R Z7699 u116 116),Z3813,Z3813⟩⟩,⟨⟨Z466,(R Z5423 u103 103),Z466,Z466⟩,⟨Z1831,Z5899,Z1831,Z1831⟩,⟨(R Z2838 u103 103),(R (R Z6822 u44 44) u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩,(R (R Z4298 u20 20) u56 56)⟩,⟨⟨Z931,Z5536,Z931,Z931⟩,⟨Z2145,(R Z6124 u88 88),Z2145,Z2145⟩,⟨Z3211,(R Z7100 u44 44),Z3211,Z3211⟩,(R Z4554 u100 100)⟩,⟨⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z5632 u106 106),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2364 109),(R Z6374 u44 44),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3545,(R (R Z7356 u11 11) u116 116),Z3545,Z3545⟩,Z5088⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5331 u20 20),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u93 Z1535 93),(R Z5795 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6606 u116 116),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3876,(R Z7754 u116 116),Z3876,Z3876⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),Z5458,(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z1945,Z5990,Z1945,Z1945⟩,⟨Z2946,Z6858,Z2946,Z2946⟩,(R Z4340 u103 103)⟩,⟨⟨Z1029,Z5557,Z1029,Z1029⟩,⟨Z2224,(R Z6171 u11 11),Z2224,Z2224⟩,⟨Z3319,(R Z7177 u11 11),Z3319,Z3319⟩,Z4602⟩,⟨⟨Z1343,(R (R Z5709 u100 100) u103 103),Z1343,Z1343⟩,⟨Z2435,Z6430,Z2435,Z2435⟩,⟨Z3613,Z7523,Z3613,Z3613⟩,Z5109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5116,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1354,(R Z5715 u100 100),Z1354,Z1354⟩,⟨(R u80 Z2470 80),Z6444,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3620,(R Z7533 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z244,(R Z5339 u20 20),Z244,Z244⟩,⟨(R (R Z1604 u79 79) u91 91),(R Z5801 u106 106),(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨(R u49 Z2682 49),Z6620,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3883,Z7771,Z3883,Z3883⟩⟩,⟨⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R Z5464 u100 100),(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44)⟩,⟨Z1956,Z6000,Z1956,Z1956⟩,⟨(R u124 Z2976 124),(R Z6869 u116 116),(R u124 Z2976 124),(R u124 Z2976 124)⟩,Z4364⟩,⟨⟨(R (R Z1040 u88 88) u116 116),(R Z5567 u106 106),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z2237,Z6194,Z2237,Z2237⟩,⟨Z3335,(R (R Z7182 u11 11) u116 116),Z3335,Z3335⟩,Z4620⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5147,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u12 Z1425 12),(R Z5733 u106 106),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u113 Z2512 113),(R Z6480 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3690,Z7597,Z3690,Z3690⟩⟩,⟨⟨(R u72 Z289 72),(R (R (R Z5374 u20 20) u100 100) u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1734,(R Z5826 u103 103),Z1734,Z1734⟩,⟨Z2772,Z6676,Z2772,Z2772⟩,⟨(R Z4158 u103 103),Z7810,(R Z4158 u103 103),(R Z4158 u103 103)⟩⟩,⟨⟨(R (R (R u15 (R (R Z745 u11 11) u13 13) 15) u16 16) u31 31),(R Z5488 u106 106),(R (R (R u15 (R (R Z745 u11 11) u13 13) 15) u16 16) u31 31),(R (R (R u15 (R (R Z745 u11 11) u13 13) 15) u16 16) u31 31)⟩,⟨Z1987,(R Z6040 u11 11),Z1987,Z1987⟩,⟨(R Z3051 u91 91),Z6993,(R Z3051 u91 91),(R Z3051 u91 91)⟩,(R Z4438 u103 103)⟩,⟨⟨Z1119,(R Z5601 u106 106),Z1119,Z1119⟩,⟨(R u109 Z2316 109),(R Z6244 u11 11),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3434,Z7285,Z3434,Z3434⟩,(R Z4678 u56 56)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5165 u103 103) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1492 93),(R Z5755 u100 100),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2530 49),Z6538,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3758,(R (R Z7660 u44 44) u88 88),Z3758,Z3758⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5403 u20 20),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5853 u56 56),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2810 u56 56),(R Z6769 u11 11),(R Z2810 u56 56),(R Z2810 u56 56)⟩,(R Z4262 u20 20)⟩,⟨⟨(R Z904 u20 20),Z5512,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z2070,Z6086,Z2070,Z2070⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7055 u11 11),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4530⟩,⟨⟨(R Z1172 u31 31),Z5619,(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨(R u45 Z2333 45),(R Z6274 u11 11),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3493,(R (R Z7339 u11 11) u88 88),Z3493,Z3493⟩,(R Z5074 u20 20)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5186,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1508 29),(R (R Z5775 u56 56) u100 100),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2588 49),(R Z6576 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3830,(R Z7735 u116 116),Z3830,Z3830⟩⟩,⟨⟨Z491,(R Z5433 u100 100),Z491,Z491⟩,⟨Z1894,Z5958,Z1894,Z1894⟩,⟨(R (R Z2889 u88 88) u116 116),Z6839,(R (R Z2889 u88 88) u116 116),(R (R Z2889 u88 88) u116 116)⟩,(R Z4312 u20 20)⟩,⟨⟨(R Z959 u20 20),(R Z5542 u100 100),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z2158 u44 44),Z6136,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3260 u128 128),Z7137,(R Z3260 u128 128),(R Z3260 u128 128)⟩,(R (R Z4564 u100 100) u106 106)⟩,⟨⟨(R u93 Z1287 93),Z5638,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2385 45),(R Z6404 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3563,(R (R Z7371 u11 11) u116 116),Z3563,Z3563⟩,(R Z5094 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5120 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1358,Z5719,Z1358,Z1358⟩,⟨(R Z2482 u128 128),(R Z6454 u88 88),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3641,Z7542,Z3641,Z3641⟩⟩,⟨⟨Z267,(R Z5346 u20 20),Z267,Z267⟩,⟨(R u80 Z1638 80),(R Z5807 u56 56),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2714 113),(R Z6636 u44 44),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3892,(R Z7777 u44 44),Z3892,Z3892⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5471 u100 100),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1966,(R Z6008 u116 116),Z1966,Z1966⟩,⟨(R Z2997 u106 106),Z6887,(R Z2997 u106 106),(R Z2997 u106 106)⟩,(R Z4390 u103 103)⟩,⟨⟨(R u93 Z1070 93),Z5572,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2241,Z6202,Z2241,Z2241⟩,⟨Z3352,Z7239,Z3352,Z3352⟩,(R (R Z4636 u56 56) u103 103)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5151 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u124 Z1457 124),Z5738,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u113 Z2516 113),(R Z6488 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3713,(R (R Z7612 u44 44) u116 116),Z3713,Z3713⟩⟩,⟨⟨Z300,(R (R (R Z5378 u20 20) u56 56) u100 100),Z300,Z300⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5833 u56 56) u103 103),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2776,Z6692,Z2776,Z2776⟩,⟨Z4166,(R Z7835 u116 116),Z4166,Z4166⟩⟩,⟨⟨(R (R u15 (R (R Z750 u11 11) u13 13) 15) u31 31),Z5494,(R (R u15 (R (R Z750 u11 11) u13 13) 15) u31 31),(R (R u15 (R (R Z750 u11 11) u13 13) 15) u31 31)⟩,⟨Z1999,(R Z6054 u88 88),Z1999,Z1999⟩,⟨(R u124 Z3094 124),(R Z7002 u44 44),(R u124 Z3094 124),(R u124 Z3094 124)⟩,Z4452⟩,⟨⟨(R Z1144 u88 88),Z5606,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2320 109),(R Z6252 u11 11),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3455,(R Z7311 u11 11),Z3455,Z3455⟩,Z4692⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5170 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1496 93),(R Z5760 u100 100),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2554 113),(R Z6546 u116 116),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3765,(R (R (R Z7667 u44 44) u88 88) u116 116),Z3765,Z3765⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5410 u20 20),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1819,(R Z5859 u56 56),Z1819,Z1819⟩,⟨Z2820,(R (R Z6773 u11 11) u116 116),Z2820,Z2820⟩,(R (R Z4276 u20 20) u100 100)⟩,⟨⟨Z921,(R Z5517 u56 56),Z921,Z921⟩,⟨Z2083,Z6094,Z2083,Z2083⟩,⟨(R u64 Z3169 64),(R Z7064 u11 11),(R u64 Z3169 64),(R u64 Z3169 64)⟩,(R Z4538 u56 56)⟩,⟨⟨(R Z1196 u88 88),Z5624,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2337 45),(R Z6284 u11 11),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3500,(R (R Z7347 u11 11) u116 116),Z3500,Z3500⟩,(R (R Z5080 u20 20) u103 103)⟩⟩,⟨⟨⟨Z139,(R Z5313 u20 20),Z139,Z139⟩,⟨(R u93 Z1528 93),(R Z5782 u100 100),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2613 113),Z6584,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3854,(R Z7742 u116 116),Z3854,Z3854⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5438,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1920 u103 103),(R Z5966 u11 11),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2895 49),Z6843,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4328⟩,⟨⟨(R Z984 u91 91),(R (R Z5547 u56 56) u100 100),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z2189,(R Z6146 u116 116),Z2189,Z2189⟩,⟨(R u64 Z3268 64),Z7148,(R u64 Z3268 64),(R u64 Z3268 64)⟩,(R (R Z4576 u56 56) u100 100)⟩,⟨⟨Z1322,(R Z5643 u56 56),Z1322,Z1322⟩,⟨(R u45 (R u15 Z2395 15) 45),Z6416,(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3572,(R Z7390 u11 11),Z3572,Z3572⟩,(R Z5098 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5125,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z1375 27),Z5724,(R u27 Z1375 27),(R u27 Z1375 27)⟩,⟨(R u49 Z2496 49),(R Z6462 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3651,(R Z7547 u44 44),Z3651,Z3651⟩⟩,⟨⟨(R u72 Z275 72),(R (R Z5363 u20 20) u100 100),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5813 u56 56),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2754,(R Z6654 u116 116),Z2754,Z2754⟩,⟨Z4136,Z7789,Z4136,Z4136⟩⟩,⟨⟨Z689,Z5475,Z689,Z689⟩,⟨Z1972,Z6016,Z1972,Z1972⟩,⟨(R u27 Z3018 27),Z6948,(R u27 Z3018 27),(R u27 Z3018 27)⟩,Z4414⟩,⟨⟨(R u93 Z1083 93),Z5579,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2298 45),(R Z6210 u116 116),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3372,Z7249,Z3372,Z3372⟩,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5156 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1484 93),(R Z5743 u56 56),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2521 113),Z6500,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3722,(R Z7635 u88 88),Z3722,Z3722⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z5386 u20 20) u56 56),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1763 u106 106),(R Z5841 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2781,Z6740,Z2781,Z2781⟩,(R Z4176 u56 56)⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),(R Z5499 u56 56),(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨Z2030,Z6064,Z2030,Z2030⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),Z7011,(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩,Z4466⟩,⟨⟨Z1148,(R (R Z5610 u100 100) u106 106),Z1148,Z1148⟩,⟨(R u109 Z2324 109),(R Z6260 u11 11),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3462,(R (R Z7325 u11 11) u44 44),Z3462,Z3462⟩,Z4704⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5174 u56 56) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1500,(R (R Z5766 u100 100) u103 103),Z1500,Z1500⟩,⟨(R u113 Z2558 113),Z6554,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3799,Z7688,Z3799,Z3799⟩⟩,⟨⟨Z455,(R Z5417 u20 20),Z455,Z455⟩,⟨Z1825,Z5868,Z1825,Z1825⟩,⟨(R Z2834 u103 103),(R Z6811 u44 44),(R Z2834 u103 103),(R Z2834 u103 103)⟩,(R Z4292 u20 20)⟩,⟨⟨Z925,Z5533,Z925,Z925⟩,⟨(R u109 Z2122 109),Z6118,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3207 u128 128),(R Z7088 u44 44),(R Z3207 u128 128),(R Z3207 u128 128)⟩,Z4550⟩,⟨⟨Z1203,(R (R Z5628 u56 56) u103 103),Z1203,Z1203⟩,⟨(R u109 Z2358 109),Z6362,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3527,(R Z7353 u11 11),Z3527,Z3527⟩,(R (R Z5084 u20 20) u56 56)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z5322 u20 20),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u93 Z1532 93),(R (R Z5789 u103 103) u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2617 113),Z6592,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3873,(R (R Z7748 u44 44) u116 116),Z3873,Z3873⟩⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R Z5454 u100 100),(R (R (R Z559 u76 76) u79 79) u91 91),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨Z1937,Z5980,Z1937,Z1937⟩,⟨(R u113 Z2933 113),Z6851,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4334⟩,⟨⟨Z1017,(R Z5552 u106 106),Z1017,Z1017⟩,⟨Z2217,Z6156,Z2217,Z2217⟩,⟨(R u64 (R (R Z3290 u56 56) u60 60) 64),(R Z7174 u11 11),(R u64 (R (R Z3290 u56 56) u60 60) 64),(R u64 (R (R Z3290 u56 56) u60 60) 64)⟩,(R Z4594 u106 106)⟩,⟨⟨Z1329,(R Z5649 u56 56),Z1329,Z1329⟩,⟨(R u109 Z2409 109),(R Z6424 u44 44),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3589,(R (R Z7505 u44 44) u88 88),Z3589,Z3589⟩,(R Z5105 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5141 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1413,(R (R Z5728 u56 56) u103 103),Z1413,Z1413⟩,⟨(R u113 Z2508 113),(R (R Z6472 u88 88) u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3675,(R (R Z7571 u44 44) u88 88),Z3675,Z3675⟩⟩,⟨⟨(R u72 Z285 72),(R Z5368 u20 20),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5821 u103 103) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2764,(R Z6662 u116 116),Z2764,Z2764⟩,⟨(R Z4150 u100 100),(R Z7803 u116 116),(R Z4150 u100 100),(R Z4150 u100 100)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),(R Z5483 u103 103),(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨Z1976,Z6032,Z1976,Z1976⟩,⟨(R u124 Z3031 124),(R Z6973 u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩,(R Z4430 u100 100)⟩,⟨⟨Z1107,Z5586,Z1107,Z1107⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6218,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3385,(R Z7259 u116 116),Z3385,Z3385⟩,(R Z4668 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5160,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1488 93),(R Z5749 u56 56),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2525 49),(R Z6512 u116 116),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3737,(R Z7652 u88 88),Z3737,Z3737⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z5395 u20 20) u103 103),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1789,(R Z5846 u106 106),Z1789,Z1789⟩,⟨Z2785,Z6755,Z2785,Z2785⟩,Z4188⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5505 u56 56),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2041,(R Z6074 u44 44),Z2041,Z2041⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7029,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,Z4520⟩,⟨⟨Z1155,(R Z5615 u100 100),Z1155,Z1155⟩,⟨Z2329,(R (R Z6267 u11 11) u44 44),Z2329,Z2329⟩,⟨Z3467,(R (R Z7334 u11 11) u88 88),Z3467,Z3467⟩,(R Z4716 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5181,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1504 29),(R (R (R Z5770 u56 56) u100 100) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2577 49),Z6564,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3816,(R Z7706 u116 116),Z3816,Z3816⟩⟩,⟨⟨(R u12 Z471 12),Z5426,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1834,Z5915,Z1834,Z1834⟩,⟨(R Z2839 u103 103),Z6829,(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R (R Z4300 u20 20) u56 56)⟩,⟨⟨Z932,Z5537,Z932,Z932⟩,⟨Z2146,Z6128,Z2146,Z2146⟩,⟨(R u64 Z3216 64),(R Z7107 u88 88),(R u64 Z3216 64),(R u64 Z3216 64)⟩,(R Z4556 u100 100)⟩,⟨⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z5633 u106 106),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2365 109),(R Z6378 u116 116),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3546,(R Z7362 u11 11),Z3546,Z3546⟩,Z5089⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5332 u20 20) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1536 93),(R Z5796 u106 106),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6608 u116 116),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3877,(R Z7756 u116 116),Z3877,Z3877⟩⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u91 91),Z5459,(R (R (R Z563 u76 76) u79 79) u91 91),(R (R (R Z563 u76 76) u79 79) u91 91)⟩,⟨Z1946,Z5992,Z1946,Z1946⟩,⟨Z2965,Z6859,Z2965,Z2965⟩,Z4350⟩,⟨⟨(R Z1036 u88 88),Z5558,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2225,(R Z6172 u11 11),Z2225,Z2225⟩,⟨Z3320,(R Z7178 u11 11),Z3320,Z3320⟩,Z4604⟩,⟨⟨Z1347,(R (R Z5710 u100 100) u106 106),Z1347,Z1347⟩,⟨(R u64 Z2443 64),Z6432,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3614,(R Z7524 u44 44),Z3614,Z3614⟩,Z5110⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27106 ok27106)
