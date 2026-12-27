import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s29177 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 94568469331996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 828747552714588168) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1130538761970434152) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13356032135) (lf 13087522846) (lf 13356032135) (lf 13356032135)) (node (lf 130304812884133) (lf 123158187999296) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035269) (lf 140754333843470) (lf 128107132035269) (lf 128107132035269)) (node (lf 17114718443) (lf 127553281785876) (lf 17114718443) (lf 17114718443))) (node (node (lf 15944596496403) (lf 89620801191966) (lf 15944596496403) (lf 15944596496403)) (node (lf 6936804533563976614036) (lf 7895981168451274506268) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 117112149942421) (lf 16846094424) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577798329) (lf 135253218738246) (lf 16577798329) (lf 16577798329))) (node (node (lf 7896026205551489900678) (lf 819754099167117364) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1548467) (lf 954873077803057192) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 1130522266074546232) (lf 1810643) (lf 1810643)) (node (lf 3162383) (lf 8560181070686570725444) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3539291) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 109961766567966) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369674949) (lf 1130537656016338952) (lf 15369674949) (lf 15369674949)) (node (lf 15906676933) (lf 91268592222216) (lf 15906676933) (lf 15906676933))) (node (node (lf 109961364447366) (lf 13087719478) (lf 109961364447366) (lf 109961364447366)) (node (lf 96218744414351) (lf 7084261376612771282968) (lf 96218744414351) (lf 96218744414351)) (node (lf 15906513093) (lf 1130517865612050452) (lf 15906513093) (lf 15906513093)) (node (lf 893009) (lf 1153012774138593302) (lf 893009) (lf 893009))) (node (node (lf 86321931657349) (lf 1008913529518686238) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 774706000279437342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106488855) (lf 1130494776941264932) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056435) (lf 17181802604) (lf 2056435) (lf 2056435))) (node (node (lf 119307280507029) (lf 963870381587324982) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575925) (lf 7822320301741961707564) (lf 4362575925) (lf 4362575925)) (node (lf 1843423) (lf 1130531062973005892) (lf 1843423) (lf 1843423)) (node (lf 3408159) (lf 1153055658985029712) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630814725) (lf 3260777) (lf 4630814725) (lf 4630814725)) (node (lf 3825541159) (lf 98967589650476) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 936833944040112140) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1153022668803866632) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049483) (lf 17046683683) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362444841) (lf 7084369463003828371480) (lf 4362444841) (lf 4362444841)) (node (lf 16040648847) (lf 1130504671606538262) (lf 16040648847) (lf 16040648847)) (node (lf 16443416757) (lf 127554355527716) (lf 16443416757) (lf 16443416757))) (node (node (lf 1237015) (lf 117660831105064) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 7379517371482252951582) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 1130537657895387172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445881521099197104318) (lf 1153030367264423972) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1302683) (lf 1144021520621748288) (lf 1302683) (lf 1302683)) (node (lf 864795044384964764) (lf 7379562419573154644020) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345490649) (lf 1130533262130511942) (lf 141302345490649) (lf 141302345490649)) (lf 3391797))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 100067638165556) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 16845488142) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108541542600) (lf 135249326424076) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10671480971) (lf 711654507528044572) (lf 10671480971) (lf 10671480971)) (node (lf 64324987412501) (lf 6715326497336932417564) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309215443) (lf 16845668388) (lf 16309215443) (lf 16309215443)) (node (lf 16577781975) (lf 129754720993336) (lf 16577781975) (lf 16577781975))) (node (node (lf 100615985504407) (lf 954870334929666092) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416639157) (lf 810743593928343592) (lf 12416639157) (lf 12416639157)) (node (lf 119311441764505) (lf 1062940781927301158) (lf 119311441764505) (lf 119311441764505)) (node (lf 3375365) (lf 9076870032243798425638) (lf 3375365) (lf 3375365))) (node (node (lf 999886538786652302) (lf 1144037463741677664) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292335) (lf 9371909876321398472788) (lf 12819292335) (lf 12819292335)) (node (lf 843811) (lf 1130537660848177232) (lf 843811) (lf 843811)) (lf 3506497)))) (node (node (node (node (lf 155655) (lf 3359063) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 105563585773596) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630403) (lf 891797947497889800) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1130537662727225452) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740061028098481635332) (lf 11544059948) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1062944631225090188) (lf 123158724870216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 128106595131529) (lf 10403086356) (lf 128106595131529) (lf 128106595131529)) (node (lf 140203773452463) (lf 1153022669609173012) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190542357) (lf 810737553727979550) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 7379481341585722294300) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 16846258284) (lf 134705007206597) (lf 134705007206597)) (node (lf 17248985273) (lf 135253889826896) (lf 17248985273) (lf 17248985273))) (node (node (lf 31337759301653) (lf 900827139937992756) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564851) (lf 6715398563727063498796) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 1130534360702631992) (lf 2056415) (lf 2056415)) (node (lf 3195157) (lf 1153040265016705092) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (node (lf 100617059360903) (lf 139648580960286) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 140754333794312) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 114358336749576) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033271307) (lf 13087801408) (lf 5033271307) (lf 5033271307)) (node (lf 131404458746023) (lf 864774695634141208) (lf 131404458746023) (lf 131404458746023)) (node (lf 14832672909) (lf 1130531059751780372) (lf 14832672909) (lf 14832672909)) (node (lf 16443662547) (lf 1153029266813255702) (lf 16443662547) (lf 16443662547))) (node (node (lf 117108257235077) (lf 94568939094056) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015777091751) (lf 6420241643651337650206) (lf 105015777091751) (lf 105015777091751)) (node (lf 12617969311018801217558) (lf 1130511269615927332) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 25502253116) (lf 17181868148) (lf 25502253116) (lf 25502253116))) (node (node (lf 101715094446217) (lf 1144014369366499382) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074925) (lf 7084369475098456277038) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 1098986071620747332) (lf 17114587351) (lf 17114587351)) (node (lf 3178789) (lf 1153055659521900632) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3195253) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999399) (lf 116559775957036) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 1130531059214909452) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1153029265873731592) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537246853) (lf 774708756306296856) (lf 10537246853) (lf 10537246853)) (node (lf 1466419) (lf 7379562404179991855128) (lf 1466419) (lf 1466419)) (node (lf 130856783577230) (lf 1130512368188047382) (lf 130856783577230) (lf 130856783577230)) (node (lf 69826975260759) (lf 17181212708) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 47832447000599) (lf 139651063988264) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 9371810767442782191646) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 828753601303609382) (lf 1777753) (lf 1777753)) (node (lf 141304358772929) (lf 1153049058962374692) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1279055281468424204) (lf 1008916280780783688) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4362592287) (lf 7822284278442500816950) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474257) (lf 1130537660177088582) (lf 141302345474257) (lf 141302345474257)) (lf 3506487))) (node (node (node (lf 2617434119) (lf 3359103) (lf 2617434119) (lf 2617434119)) (node (lf 11611234443) (lf 117659824472116) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 828747553117241358) (lf 57730333745161) (lf 57730333745161)) (node (lf 1126030764565946538) (lf 135249460641806) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 11745222791) (lf 774708756574732316) (lf 11745222791) (lf 11745222791)) (node (lf 64324987297813) (lf 774704900767809564) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 12349300792) (lf 1744981) (lf 1744981)) (node (lf 140204310421687) (lf 108864805060676) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118209782161559) (lf 1144008874291871788) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703129) (lf 1008901980485435432) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441666201) (lf 1098969578946330662) (lf 119311441666201) (lf 119311441666201)) (node (lf 3547567) (lf 8560172056890246201400) (lf 3547567) (lf 3547567))) (node (node (lf 303139) (lf 94568200896536) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 1130481580922486792) (lf 17114325167) (lf 17114325167)) (node (lf 1925349) (lf 1130533263338471512) (lf 1925349) (lf 1925349)) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3178841) (lf 1106053) (lf 1106053)) (node (lf 1026919682631049378) (lf 123155772080156) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11953868501719538221060) (lf 972862740790706184) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7852564549) (lf 140754334629998) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205152083657170950) (lf 11678277678) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1433647) (lf 139652204838996) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 747682760227078164) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976937) (lf 108861718052886) (lf 7449976937) (lf 7449976937))) (node (node (lf 46732801187861) (lf 878301993499017246) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638441930791) (lf 7084369465202851627036) (lf 34638441930791) (lf 34638441930791)) (node (lf 8117540287063797563540) (lf 16846323828) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17248886969) (lf 134154915053656) (lf 17248886969) (lf 17248886969))) (node (node (lf 48932092846103) (lf 1144013269854871604) (lf 48932092846103) (lf 48932092846103)) (node (lf 1466539) (lf 7822239236948668891180) (lf 1466539) (lf 1466539)) (node (lf 1126021967398977690) (lf 140754334187576) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3326231) (lf 8560226107782356140102) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531652258) (lf 12214255656) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217821732469624815622) (lf 10403020812) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986815079) (lf 7969732104954111623176) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 14227767331) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 7379472332187444281368) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 129756332327052) (lf 1130538756333289492) (lf 129756332327052) (lf 129756332327052)) (node (lf 7852679221) (lf 1153051257046138902) (lf 7852679221) (lf 7852679221))) (node (node (lf 117110136348821) (lf 98966985670696) (lf 117110136348821) (lf 117110136348821)) (node (lf 100617327796375) (lf 7822194193255813709854) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 1130522264732368932) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720444884563640382) (lf 8560036937906308562980) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 972878684850667668) (lf 900827140743299136) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499757) (lf 7822284274044454305838) (lf 499757) (lf 499757)) (node (lf 17114587295) (lf 140750642962500) (lf 17114587295) (lf 17114587295)) (lf 3309861))) (node (node (node (lf 13221601413) (lf 3277175) (lf 13221601413) (lf 13221601413)) (node (lf 7046766629) (lf 98967723868206) (lf 7046766629) (lf 7046766629)) (node (lf 57730333745223) (lf 1130534357749841932) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 8560226073697495678984) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 819738699561877528) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 9371810764144247308312) (lf 16308936883) (lf 16308936883)) (node (lf 1712329) (lf 1044920335768289302) (lf 1712329) (lf 1712329)) (node (lf 13798700558169410289718) (lf 127554489745446) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47830836371463) (lf 810742501865848876) (lf 47830836371463) (lf 47830836371463)) (node (lf 35737953542185) (lf 9371900839435329765406) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332287348761) (lf 891803996086911014) (lf 53332287348761) (lf 53332287348761)) (node (lf 3187075) (lf 8560118003799113007142) (lf 3187075) (lf 3187075))) (node (node (lf 990895282651873428) (lf 963886881576763476) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8523341879) (lf 7896107289032050409536) (lf 8523341879) (lf 8523341879)) (node (lf 1153045214564942032) (lf 140754334302278) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3359035))) (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 109963377180726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147973) (lf 936833944174329870) (lf 128106595147973) (lf 128106595147973)) (node (lf 892973) (lf 1153022669206519822) (lf 892973) (lf 892973))) (node (node (lf 3422740499) (lf 819740898585133084) (lf 3422740499) (lf 3422740499)) (node (lf 101716973740197) (lf 963856087935942684) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135043605) (lf 16845930564) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372058511608756486326) (lf 129755526299716) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100615985488007) (lf 864786796906020910) (lf 100615985488007) (lf 100615985488007)) (node (lf 864792845495992472) (lf 900818886352863272) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311307448473) (lf 140754334040102) (lf 119311307448473) (lf 119311307448473)) (node (lf 3260681) (lf 1153035866164822072) (lf 3260681) (lf 3260681))) (node (node (lf 1351843) (lf 105563317338136) (lf 1351843) (lf 1351843)) (node (lf 141300197744825) (lf 1130485978969063432) (lf 141300197744825) (lf 141300197744825)) (node (lf 1925351) (lf 1130538760896692312) (lf 1925351) (lf 1925351)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 95668115193886) (lf 1368103) (lf 1368103)) (node (lf 14295834821) (lf 1130533257969762312) (lf 14295834821) (lf 14295834821)) (node (lf 16443580645) (lf 7231799291609604079624) (lf 16443580645) (lf 16443580645))) (node (node (lf 83572078723204) (lf 12080144436) (lf 83572078723204) (lf 83572078723204)) (node (lf 7449468967) (lf 6346382606463792283672) (lf 7449468967) (lf 7449468967)) (node (lf 8560262138234951729288) (lf 1130511268542185492) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 909417) (lf 134150485868566) (lf 909417) (lf 909417))) (node (node (lf 117108257235091) (lf 900827138461597726) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424633258007) (lf 7896071240443822080028) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761367) (lf 2097179) (lf 1761367) (lf 1761367)) (node (lf 1108019664322756792) (lf 135255500439656) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 48932092846089) (lf 900827140072210486) (lf 48932092846089) (lf 48932092846089)) (node (lf 2056363) (lf 7822284272944942678060) (lf 2056363) (lf 2056363)) (node (lf 1810645) (lf 1130517868833275972) (lf 1810645) (lf 1810645)) (node (lf 3440925) (lf 1153051260267364422) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3342691) (lf 2483134469) (lf 2483134469)) (node (lf 2751782949) (lf 14362001448) (lf 2751782949) (lf 2751782949)) (node (lf 118210990497927) (lf 828747552983023628) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 1153012773199069192) (lf 7449927751) (lf 7449927751))) (node (node (lf 1206980094170578948) (lf 14362894422) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 385069) (lf 7379481339386699038744) (lf 385069) (lf 385069)) (node (lf 16040730823) (lf 738675561106538518) (lf 16040730823) (lf 16040730823)) (node (lf 16443662549) (lf 107763145932836) (lf 16443662549) (lf 16443662549))) (node (node (lf 7822230220957885309074) (lf 109964249595944) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651925158) (lf 7084360459103108497438) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804653068487) (lf 1130533259848810532) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304358953199) (lf 1153022670682914852) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 237595) (lf 963875879145463872) (lf 237595) (lf 237595)) (node (lf 12953559197) (lf 7822320302841473335342) (lf 12953559197) (lf 12953559197)) (node (lf 23623114840) (lf 972886381565771846) (lf 23623114840) (lf 23623114840)) (lf 3227943))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 3825541129) (lf 116559910174766) (lf 3825541129) (lf 3825541129)) (node (lf 57729796874309) (lf 140754333827084) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047028777) (lf 1153051256106614792) (lf 7047028777) (lf 7047028777))) (node (node (lf 1215988393071165446) (lf 963853888912908312) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 8929043885775664726162) (lf 9371900836136794882072) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 1130537656955863062) (lf 5839167571) (lf 5839167571)) (node (lf 16577880247) (lf 107764488110136) (lf 16577880247) (lf 16577880247))) (node (node (lf 87421443301523) (lf 864785697394393132) (lf 87421443301523) (lf 87421443301523)) (node (lf 11511025036863824265240) (lf 900814488306286632) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12691792317210438565960) (lf 972868789379727398) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3260675) (lf 1153035864956862502) (lf 3260675) (lf 3260675))) (node (node (lf 34636696838159) (lf 1008923970718318659) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575607) (lf 9371900858127027437632) (lf 12953575607) (lf 12953575607)) (node (lf 942181) (lf 1130531063778312272) (lf 942181) (lf 942181)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 10940022812) (lf 11208351879) (lf 11208351879)) (node (lf 7315234853) (lf 139650191573046) (lf 7315234853) (lf 7315234853)) (node (lf 114912455614601) (lf 1130531059349127182) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 101165002326036) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 954870333855924252) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025317) (lf 6715389547731715719196) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308434414017740820) (lf 13959913552) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249001705) (lf 114362497499206) (lf 17249001705) (lf 17249001705))) (node (node (lf 6715326495144419672198) (lf 900827139535339566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516123) (lf 963870381587218472) (lf 516123) (lf 516123)) (node (lf 14564270233) (lf 1130512370469748792) (lf 14564270233) (lf 14564270233)) (node (lf 3195149) (lf 1153051259327840312) (lf 3195149) (lf 3195149))) (node (node (lf 1351717) (lf 123155503644696) (lf 1351717) (lf 1351717)) (node (lf 140750441922748) (lf 738675560167014408) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990891) (lf 1071984265065775208) (lf 1990891) (lf 1990891)) (lf 3260743))))) (node (node (node (node (node (lf 90117) (lf 3244363) (lf 90117) (lf 90117)) (node (lf 88255274414891845003001860) (lf 95667980976156) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 1130504670667014152) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 140754334580840) (lf 1876069) (lf 1876069))) (node (node (lf 7305658333200028598407) (lf 1335336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 139650862661696) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455598217) (lf 698140415546802196) (lf 114912455598217) (lf 114912455598217)) (node (lf 140203773485231) (lf 134150351650836) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29139004465171) (lf 86865915215902) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002857885867424759972) (lf 9371720694350722990108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510599237781) (lf 15570526312) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577667257) (lf 17181491270) (lf 16577667257) (lf 16577667257))) (node (node (lf 7896026205551422750854) (lf 864790088998453300) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548459) (lf 963880277192015912) (lf 1548459) (lf 1548459)) (node (lf 2056413) (lf 1044936279022436408) (lf 2056413) (lf 2056413)) (node (lf 3211535) (lf 1153030369411907652) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 116558836432926) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295801989) (lf 1107970729612066824) (lf 14295801989) (lf 14295801989)) (node (lf 15906676901) (lf 101164197019656) (lf 15906676901) (lf 15906676901))) (node (node (lf 109961364447364) (lf 12885426211) (lf 109961364447364) (lf 109961364447364)) (node (lf 131403384971431) (lf 7822131139562495524888) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027366541) (lf 972862741596012564) (lf 14027366541) (lf 14027366541)) (node (lf 860241) (lf 1153022669743390742) (lf 860241) (lf 860241))) (node (node (lf 99516339658901) (lf 1144003926154002462) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104703966975552176150) (lf 783713199668396062) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 65426915254295) (lf 828752501791981604) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056427) (lf 135255903092846) (lf 2056427) (lf 2056427))) (node (node (lf 101715094462601) (lf 963877534855512118) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575917) (lf 7896161321232462676012) (lf 4362575917) (lf 4362575917)) (node (lf 17114603743) (lf 1130533261996294212) (lf 17114603743) (lf 17114603743)) (node (lf 3440927) (lf 9003074076237361938520) (lf 3440927) (lf 3440927)))) (node (node (node (lf 78582687194285503361908741) (lf 3309929) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 2751782921) (lf 100067101294636) (lf 2751782921) (lf 2751782921)) (node (lf 44535120453701) (lf 972862741059141644) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214782563847118569510) (lf 7305793433487435923464) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 10537246859) (lf 17046683715) (lf 10537246859) (lf 10537246859)) (node (lf 368681) (lf 7379517368183718068248) (lf 368681) (lf 368681)) (node (lf 130856783577286) (lf 882790749182656534) (lf 130856783577286) (lf 130856783577286)) (node (lf 134705544077493) (lf 129753378816036) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 17044108140563) (lf 123158389325864) (lf 17044108140563) (lf 17044108140563)) (node (lf 1515577) (lf 9371765731446508404766) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 1107975678689460260) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9408965512754617893054) (lf 8560262117887677497380) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1269907) (lf 954873077803057219) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 7896107282434980642868) (lf 1564735) (lf 1564735)) (node (lf 141302345490641) (lf 1071965573368102982) (lf 141302345490641) (lf 141302345490641)) (lf 3424565))) (node (node (node (lf 1543626759) (lf 3441021) (lf 1543626759) (lf 1543626759)) (node (lf 3154485291) (lf 105565196386356) (lf 3154485291) (lf 3154485291)) (node (lf 57730333810761) (lf 738675560569667598) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449976939) (lf 7674584201973245181964) (lf 7449976939) (lf 7449976939))) (node (node (lf 11745222795) (lf 878288799225069596) (lf 11745222795) (lf 11745222795)) (node (lf 31339638464533) (lf 7084261378811794538524) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 11141341222) (lf 14430134419) (lf 14430134419)) (node (lf 16577781943) (lf 134152767569976) (lf 16577781943) (lf 16577781943))) (node (node (lf 118208171548823) (lf 963864884029186092) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719513) (lf 819750793317302312) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272279) (lf 1130533259983028262) (lf 15101272279) (lf 15101272279)) (node (lf 3416479) (lf 1153052357631524902) (lf 3416479) (lf 3416479))) (node (node (lf 999903581552459926) (lf 85772107743256) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292319) (lf 698134917183275016) (lf 12819292319) (lf 12819292319)) (node (lf 942147) (lf 1130538760359821392) (lf 942147) (lf 942147)) (lf 3522881)))) (node (node (node (node (lf 548871) (lf 3424599) (lf 548871) (lf 548871)) (node (lf 125905692565637) (lf 109961632350236) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 1130512367248523272) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 140754334613612) (lf 7852630117) (lf 7852630117))) (node (node (lf 9740205143286557491204) (lf 11543273516) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062952877763674252) (lf 139651399532616) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128107668971721) (lf 16845537300) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911023) (lf 90170020102166) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801155093) (lf 810734798842003486) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424645268) (lf 7822203199355556839452) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 15973179502) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443580633) (lf 17181573200) (lf 16443580633) (lf 16443580633))) (node (node (lf 48929945346069) (lf 963869282075697204) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564843) (lf 7822230229749414133804) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 1130537659237564472) (lf 1826971) (lf 1826971)) (node (lf 3277077) (lf 1153049061109858372) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 11543085096) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504451858498) (lf 698136016963354636) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 9003074085041038983332) (lf 127552476479496) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5033287691) (lf 13422362659) (lf 5033287691) (lf 5033287691)) (node (lf 131403384938639) (lf 900803493189976088) (lf 131403384938639) (lf 131403384938639)) (node (lf 15906414733) (lf 1130533258775068692) (lf 15906414733) (lf 15906414733)) (node (lf 16309182643) (lf 8560226081394077073430) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136316053) (lf 107213926793256) (lf 117110136316053) (lf 117110136316053)) (node (lf 101717107859607) (lf 6641602572536254922782) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104419557713788950) (lf 891802896575283236) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 208914994790460) (lf 17181884534) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 119307280490633) (lf 1144021519950659638) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074909) (lf 7379517380278345973806) (lf 4094074909) (lf 4094074909)) (node (lf 14967038111) (lf 1130537660042870852) (lf 14967038111) (lf 14967038111)) (node (lf 3195173) (lf 1153055660864077932) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3277173) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 117659287601196) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933703852103) (lf 1062934733606715404) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638257831) (lf 7674737322161552801800) (lf 15638257831) (lf 15638257831))) (node (node (lf 11610988677) (lf 774702703288090648) (lf 11610988677) (lf 11610988677)) (node (lf 3691421747) (lf 7822284261949826400280) (lf 3691421747) (lf 3691421747)) (node (lf 130856783495310) (lf 936833944711200790) (lf 130856783495310) (lf 130856783495310)) (node (lf 69826975031351) (lf 101166210285606) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 30238650327059) (lf 783720904101576748) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558569) (lf 7822320294045380313118) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287348821) (lf 1130504672680280102) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248821441) (lf 1153051257985663012) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506572181645) (lf 1144024264971190339) (lf 121506572181645) (lf 121506572181645)) (node (lf 8523358271) (lf 7896107283534492270646) (lf 8523358271) (lf 8523358271)) (node (lf 141302345441489) (lf 1107994370387132486) (lf 141302345441489) (lf 141302345441489)) (lf 3178809))) (node (node (node (lf 4764917767) (lf 3383707) (lf 4764917767) (lf 4764917767)) (node (lf 15772000427) (lf 123157382692916) (lf 15772000427) (lf 15772000427)) (node (lf 99135754527527676485861384) (lf 882790748645785614) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941613) (lf 17181032462) (lf 1941613) (lf 1941613))) (node (node (lf 11745353871) (lf 878296495806578716) (lf 11745353871) (lf 11745353871)) (node (lf 93089501971846011145191444) (lf 783712100156768284) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610181) (lf 16845832248) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805995245751) (lf 114362363281476) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615985488019) (lf 1144008871808360492) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526453) (lf 1144009971319816232) (lf 12953526453) (lf 12953526453)) (node (lf 14564384921) (lf 1130537658029604902) (lf 14564384921) (lf 14564384921)) (node (lf 3178761) (lf 1153029269094957112) (lf 3178761) (lf 3178761))) (node (node (lf 319523) (lf 95667712540696) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 698139315229851656) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 1071975468972752984) (lf 1990885) (lf 1990885)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 139648446742556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953940559313576148996) (lf 1130522262853320712) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564517) (lf 1130538762775740532) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205152083657170948) (lf 11677491246) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3154468879) (lf 123159664394326) (lf 3154468879) (lf 3154468879)) (node (lf 8560262142083443769540) (lf 1130494775867523092) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976913) (lf 114359276273686) (lf 7449976913) (lf 7449976913))) (node (node (lf 83418980840614172431630340) (lf 864777994370547742) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772698647) (lf 9371765730346996776988) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406036) (lf 16509747227) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17248755897) (lf 135254426697816) (lf 17248755897) (lf 17248755897))) (node (node (lf 31337759285257) (lf 1144021519816441908) (lf 31337759285257) (lf 31337759285257)) (node (lf 1466523) (lf 7896026213243641315372) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 891820488761327684) (lf 15101305045) (lf 15101305045)) (node (lf 3424537) (lf 1153035867104346182) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3162467) (lf 2483101701) (lf 2483101701)) (node (lf 1035923583015338118) (lf 12885426216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736550504384708614) (lf 738675560435449868) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047274567) (lf 1153011673687425032) (lf 7047274567) (lf 7047274567))) (node (node (lf 765696608578928779) (lf 14227767363) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 8781505959233624260750) (lf 7822194189957278826520) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 129757137731724) (lf 140747891441684) (lf 129757137731724) (lf 129757137731724)) (node (lf 7852564533) (lf 1153052356557783062) (lf 7852564533) (lf 7852564533))) (node (node (lf 117110136283269) (lf 107214463729704) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642742935) (lf 7895981169550786134046) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 1044925283906158628) (lf 119311441649815) (lf 119311441649815)) (node (lf 210015244697662) (lf 1153012775078117412) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 7969822186296669536392) (lf 954868679756480547) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 499741) (lf 7896071250339426730030) (lf 499741) (lf 499741)) (node (lf 1843297) (lf 140754334285892) (lf 1843297) (lf 1843297)) (lf 3326245))) (node (node (node (lf 11074183301) (lf 3309943) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 100067235512366) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166964745) (lf 1107970729880502284) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 1153035862943596552) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750411) (lf 864774695835664408) (lf 25840603750411) (lf 25840603750411)) (node (lf 12282388627) (lf 7822320290746845429784) (lf 12282388627) (lf 12282388627)) (node (lf 1843409) (lf 1130531059885998102) (lf 1843409) (lf 1843409)) (node (lf 13798732086115580952630) (lf 129753513033766) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 47832447049751) (lf 878300894926897196) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953542169) (lf 810742494416699432) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332425) (lf 1130512369261789222) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 1153022670817132582) (lf 3195139) (lf 3195139))) (node (node (lf 990895282651873420) (lf 1008922877850550356) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4228243487) (lf 9371846814931498893376) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214564909264) (lf 972891879123910736) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3391803))) (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 972862741193359374) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726061) (lf 1153052356020912142) (lf 15906726061) (lf 15906726061))) (node (node (lf 5570224147) (lf 878301993364799516) (lf 5570224147) (lf 5570224147)) (node (lf 99517816152213) (lf 1144000075715117084) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308436063486623812) (lf 13288128539) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249001717) (lf 134153572876356) (lf 17249001717) (lf 17249001717))) (node (node (lf 118208171532423) (lf 900815587817930787) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 954862082686615592) (lf 516157) (lf 516157)) (node (lf 14564368537) (lf 882806692436803640) (lf 14564368537) (lf 14564368537)) (node (lf 3293449) (lf 8707836081472738623544) (lf 3293449) (lf 3293449))) (node (node (lf 1368227) (lf 109961363914776) (lf 1368227) (lf 1368227)) (node (lf 141300197728441) (lf 9127026696) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990887) (lf 140751985139800) (lf 1990887) (lf 1990887)) (lf 3162439)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 30239724216359) (lf 98966650126366) (lf 30239724216359) (lf 30239724216359)) (node (lf 15369576645) (lf 1071941932593037320) (lf 15369576645) (lf 15369576645)) (node (lf 15638241477) (lf 7674521149379438624776) (lf 15638241477) (lf 15638241477))) (node (node (lf 900803497552822404) (lf 12214255651) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449468943) (lf 6715317487938654404632) (lf 7449468943) (lf 7449468943)) (node (lf 8560262142083443769480) (lf 891797948303196180) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 909393) (lf 135249997512726) (lf 909393) (lf 909393))) (node (node (lf 99516339626131) (lf 954849988058832926) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 9371810766343270563868) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587207) (lf 2097307) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153056760108089528) (lf 17181769832) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10330573028832560988180) (lf 954863187500105782) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056347) (lf 7896071249239915102252) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 972885282054144068) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 1153055658313941062) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3424615) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 15033172008) (lf 31338833174565) (lf 31338833174565)) (node (lf 15503909063) (lf 882790748511567884) (lf 15503909063) (lf 15503909063)) (node (lf 7449927719) (lf 7231952413996934955016) (lf 7449927719) (lf 7449927719))) (node (node (lf 1206988890263601156) (lf 15033172003) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 4362461225) (lf 7822203197156533583896) (lf 4362461225) (lf 4362461225)) (node (lf 14027382927) (lf 1130493676490096662) (lf 14027382927) (lf 14027382927)) (node (lf 16443662517) (lf 108862657576996) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822230218758660702340) (lf 116553870237736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925142) (lf 7379508364282998194206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 1071946881670430756) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099734106334) (lf 1153029267752779812) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 253979) (lf 963877535526600768) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 7896161322331974303790) (lf 12685058221) (lf 12685058221)) (node (lf 23623114832) (lf 1130522267014070342) (lf 23623114832) (lf 23623114832)) (lf 3309863))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 7046897705) (lf 117659421818926) (lf 7046897705) (lf 7046897705)) (node (lf 44535120437257) (lf 698140415144149006) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282128667113555558440) (lf 1153055654153191432) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1215997189164187654) (lf 1008913529116033048) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1482805) (lf 9371909843336049639448) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 1107970730551590934) (lf 14430150867) (lf 14430150867)) (node (lf 17114783975) (lf 108863999754296) (lf 17114783975) (lf 17114783975))) (node (node (lf 100615582834835) (lf 864785690951942188) (lf 100615582834835) (lf 100615582834835)) (node (lf 11511056563710483300376) (lf 963864884028997672) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 12691760790363645214744) (lf 1130522264866586662) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3285391) (lf 1153040263003439142) (lf 3285391) (lf 3285391))) (node (node (lf 1288063580369010710) (lf 1008923977362178134) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 12953575599) (lf 8265105220901695832128) (lf 12953575599) (lf 12953575599)) (node (lf 827427) (lf 1130533262801600592) (lf 827427) (lf 827427)) (lf 3375425))) (node (node (node (lf 13355835527) (lf 10469531676) (lf 13355835527) (lf 13355835527)) (node (lf 7315234829) (lf 109964048269376) (lf 7315234829) (lf 7315234829)) (node (lf 128107668906183) (lf 1071941932995690510) (lf 128107668906183) (lf 128107668906183)) (node (lf 8523735087) (lf 107762072190996) (lf 8523735087) (lf 8523735087))) (node (node (lf 14161207443) (lf 963877533110681628) (lf 14161207443) (lf 14161207443)) (node (lf 134702591025301) (lf 7084324429206577840156) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530437) (lf 16846028880) (lf 119311307530437) (lf 119311307530437)) (node (lf 17249001689) (lf 118760544075846) (lf 17249001689) (lf 17249001689))) (node (node (lf 7895918115861830975622) (lf 954858789453594670) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 417819) (lf 900825483422728232) (lf 417819) (lf 417819)) (node (lf 8265118743802991411352) (lf 936849887965347896) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3244301) (lf 1153052358839484472) (lf 3244301) (lf 3244301))) (node (node (lf 29140078370853) (lf 139648178307096) (lf 29140078370853) (lf 29140078370853)) (node (lf 140750441922744) (lf 1130493675550572552) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925315) (lf 1130534363923857512) (lf 1925315) (lf 1925315)) (lf 3293511))))) (node (node (node (node (node (lf 155653) (lf 3342667) (lf 155653) (lf 155653)) (node (lf 88255274414894044026257412) (lf 98966515908636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 882790748243132424) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 1071986461069115419) (lf 7852597349) (lf 7852597349))) (node (node (lf 1122313) (lf 1597480) (lf 1122313) (lf 1122313)) (node (lf 846771849111306380) (lf 116561655005256) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128107668906181) (lf 1130485979774369812) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943791) (lf 135249863294996) (lf 16040943791) (lf 16040943791))) (node (node (lf 46731190509587) (lf 774708756708950046) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759956) (lf 6715398554930970476572) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134704738771141) (lf 16846225512) (lf 134704738771141) (lf 134704738771141)) (node (lf 17248985321) (lf 118761215164496) (lf 17248985321) (lf 17248985321))) (node (node (lf 1253401) (lf 878307492533633076) (lf 1253401) (lf 1253401)) (node (lf 1548443) (lf 1008916274136809512) (lf 1548443) (lf 1548443)) (node (lf 1810587) (lf 1130531062167699512) (lf 1810587) (lf 1810587)) (node (lf 3244303) (lf 8560226106682844512324) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3375457) (lf 1597579) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 117658348077086) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369543813) (lf 1130538755527983112) (lf 15369543813) (lf 15369543813)) (node (lf 16443547845) (lf 107761266884616) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 12886237248) (lf 1138699) (lf 1138699)) (node (lf 131403384971407) (lf 810731499300388888) (lf 131403384971407) (lf 131403384971407)) (node (lf 15906513037) (lf 1130522263658627092) (lf 15906513037) (lf 15906513037)) (node (lf 7986913395) (lf 7674728322658879438870) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108525703317) (lf 1144001175226966046) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407757334) (lf 864777994169024542) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426781003799) (lf 1130504672546062372) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852630077) (lf 17181818990) (lf 7852630077) (lf 7852630077))) (node (node (lf 119307280507017) (lf 1008913531129298998) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575901) (lf 9371900847131911159852) (lf 4362575901) (lf 4362575901)) (node (lf 15101321375) (lf 1071964473856475204) (lf 15101321375) (lf 15101321375)) (node (lf 3490079) (lf 1153051261475323992) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 7046766631) (lf 105564659515436) (lf 7046766631) (lf 7046766631)) (node (lf 48933166964805) (lf 1130522263121756172) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 7674728314962298044424) (lf 16040927463) (lf 16040927463))) (node (node (lf 11610988683) (lf 17047249022) (lf 11610988683) (lf 11610988683)) (node (lf 532525) (lf 7822239225953552613400) (lf 532525) (lf 532525)) (node (lf 122059750949006) (lf 1130511268676403222) (lf 122059750949006) (lf 122059750949006)) (node (lf 1103514964915290292) (lf 134151425392676) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30238650343447) (lf 139648916504616) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558581) (lf 7379562407478526738462) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798002144061472918) (lf 1130538757407031332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249067233) (lf 8707836070477622345764) (lf 17249067233) (lf 17249067233))) (node (node (lf 1269899) (lf 954873085252239432) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 9371846808334429126708) (lf 4362592311) (lf 4362592311)) (node (lf 123709890961617) (lf 1130534361642156102) (lf 123709890961617) (lf 123709890961617)) (lf 3359031))) (node (node (node (lf 2617368583) (lf 3506557) (lf 2617368583) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 109963242962996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852041) (lf 1130493675953225742) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960235) (lf 1153011673955860492) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911367) (lf 89620666974236) (lf 96217938911367) (lf 96217938911367)) (node (lf 64325255864357) (lf 7379409283991684235292) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309182611) (lf 16845684774) (lf 16309182611) (lf 16309182611)) (node (lf 16577650871) (lf 135252279214136) (lf 16577650871) (lf 16577650871))) (node (node (lf 100615582834823) (lf 963877534184423468) (lf 100615582834823) (lf 100615582834823)) (node (lf 12953526455) (lf 900815587817930792) (lf 12953526455) (lf 12953526455)) (node (lf 123709622509721) (lf 1071947981182058534) (lf 123709622509721) (lf 123709622509721)) (node (lf 3449251) (lf 1153055656166457382) (lf 3449251) (lf 3449251))) (node (node (lf 999903581552459918) (lf 86871619387416) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325175) (lf 1130480481410842632) (lf 17114325175) (lf 17114325175)) (node (lf 106994141370981130044981282) (lf 1044953871208480856) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3490135) (lf 548883) (lf 548883)) (node (lf 125906229436549) (lf 116558702215196) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 936833943771676680) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1130537662861443182) (lf 7315693637) (lf 7315693637))) (node (node (lf 9740205152082650513412) (lf 13087637548) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8707709974640019669132) (lf 117661971955796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119311039013001) (lf 738675560972320788) (lf 119311039013001) (lf 119311039013001)) (node (lf 17114718383) (lf 101165136543766) (lf 17114718383) (lf 17114718383))) (node (node (lf 29139004465157) (lf 819744752982736926) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499191) (lf 7895990175650529263644) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 16846274670) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443580601) (lf 127557845188696) (lf 16443580601) (lf 16443580601))) (node (node (lf 31337759301641) (lf 1008913530995081268) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564827) (lf 9371756731943835041836) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 1130538758749208632) (lf 2056403) (lf 2056403)) (node (lf 3162391) (lf 1153051260133146692) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 127005338427527) (lf 11677319208) (lf 127005338427527) (lf 127005338427527)) (node (lf 12027664485213765386246) (lf 698139315498287116) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1892455) (lf 135249057988616) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 13422362691) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 963853888912687128) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 129757137731780) (lf 1071941933398343700) (lf 129757137731780) (lf 129757137731780)) (node (lf 9224480056519836713138) (lf 1153035863883120662) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516339626117) (lf 95668450738216) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669479) (lf 6715389548831227346974) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 1130512369127571492) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089087) (lf 6789149506826970382372) (lf 2089087) (lf 2089087))) (node (node (lf 119309428007049) (lf 900825483422728227) (lf 119309428007049) (lf 119309428007049)) (node (lf 499765) (lf 7822239238048180518958) (lf 499765) (lf 499765)) (node (lf 2089183) (lf 1107993270875504708) (lf 2089183) (lf 2089183)) (lf 3227941))) (node (node (node (lf 10000375941) (lf 3342709) (lf 10000375941) (lf 10000375941)) (node (lf 3825541157) (lf 123156845821996) (lf 3825541157) (lf 3825541157)) (node (lf 57729796874311) (lf 1130533258238197772) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 8560181037701221892104) (lf 16040911047) (lf 16040911047))) (node (node (lf 11611119757) (lf 783715955561054232) (lf 11611119757) (lf 11611119757)) (node (lf 12282405043) (lf 7896071238244798824472) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 1130517865746268182) (lf 1712209) (lf 1712209)) (node (lf 13798732086116386390102) (lf 107763280150566) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 47830836371475) (lf 878297596391964716) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953558553) (lf 7896107270340352737310) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106603545) (lf 882796796832153638) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304291655872) (lf 1153052357497307172) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 846763051944411276) (lf 1144024269602144328) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309039) (lf 7896161326730020814902) (lf 4228309039) (lf 4228309039)) (node (lf 1013431976714764496) (lf 1130538759688732742) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211577))) (node (node (node (lf 4765048839) (lf 3408255) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 139650057355316) (lf 11745452171) (lf 11745452171)) (node (lf 114912455614661) (lf 891797947900542990) (lf 114912455614661) (lf 114912455614661)) (node (lf 893035) (lf 1153011674090078222) (lf 893035) (lf 893035))) (node (node (lf 783713206178758790) (lf 878297595318222876) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337380) (lf 810733698323644444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 13153894427) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310323383) (lf 118760409858116) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 118208171532435) (lf 810743601377476654) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416622745) (lf 819754091852234792) (lf 12416622745) (lf 12416622745)) (node (lf 15101272277) (lf 1130538757541249062) (lf 15101272277) (lf 15101272277)) (node (lf 3211529) (lf 1153030368606601272) (lf 3211529) (lf 3211529))) (node (node (lf 352291) (lf 98966247473176) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 1130484879457419272) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 1130534362850115672) (lf 1876163) (lf 1876163)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 1026919682161262724) (lf 10603528222) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681115941660810297348) (lf 1044920334828765192) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 81372987424776) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370119) (lf 13087653934) (lf 110511187370119) (lf 110511187370119)) (node (lf 7449468971) (lf 139652339056726) (lf 7449468971) (lf 7449468971)) (node (lf 7969930299079227113608) (lf 1130504671472320532) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 909421) (lf 118757322850326) (lf 909421) (lf 909421))) (node (node (lf 86321931657363) (lf 878307491057238046) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508519) (lf 7379562406379015110684) (lf 65424767508519) (lf 65424767508519)) (node (lf 9002984002601856041108) (lf 16510050422) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 15638143161) (lf 17181638744) (lf 15638143161) (lf 15638143161))) (node (node (lf 48929945329673) (lf 864791188510081078) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056371) (lf 9371765739143089799212) (lf 2056371) (lf 2056371)) (node (lf 1843421) (lf 1130512371275055172) (lf 1843421) (lf 1843421)) (node (lf 3375389) (lf 1153040265150922822) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3228003) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 13422362664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14430052551) (lf 1130493675819008012) (lf 14430052551) (lf 14430052551)) (node (lf 7047274535) (lf 7969741112153366380552) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 14228676692) (lf 1155085) (lf 1155085)) (node (lf 3154485289) (lf 7895981166252251250712) (lf 3154485289) (lf 3154485289)) (node (lf 129757137633420) (lf 10403102742) (lf 129757137633420) (lf 129757137633420)) (node (lf 7852433461) (lf 91270471270436) (lf 7852433461) (lf 7852433461))) (node (node (lf 6641530511650192507012) (lf 100059182333987) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968320663) (lf 9371720695450234617886) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 1130531060825522212) (lf 135804116164807) (lf 135804116164807)) (node (lf 210015244632126) (lf 7969822192339821985828) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 972878684850667656) (lf 954868679756505152) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559221) (lf 8265006131814288850990) (lf 12953559221) (lf 12953559221)) (node (lf 193520556769360) (lf 936857584546742342) (lf 193520556769360) (lf 193520556769360)) (lf 3162407))) (node (node (node (lf 13221666949) (lf 3342711) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999397) (lf 105564793733166) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 1130538755796418572) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 1153040260990173192) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603750407) (lf 878307490654584856) (lf 25840603750407) (lf 25840603750407)) (node (lf 16308953267) (lf 9371846792941266337816) (lf 16308953267) (lf 16308953267)) (node (lf 15101206729) (lf 1071941933532561430) (lf 15101206729) (lf 15101206729)) (node (lf 17114783987) (lf 135251071254566) (lf 17114783987) (lf 17114783987))) (node (node (lf 84023517546404981246148614) (lf 819749701120606252) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339638497305) (lf 819749693805658152) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332287332377) (lf 936839992360697894) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 1153029267886997542) (lf 3219847) (lf 3219847))) (node (node (lf 8117414155484147122316) (lf 1144030862041055299) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8523341871) (lf 7896161332227578953792) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214430691536) (lf 1130522267685158992) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3506491))) (node (node (node (lf 13355786375) (lf 10201096216) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964941) (lf 117659958689846) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311039013063) (lf 1130522263255973902) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906676909) (lf 82473304375316) (lf 15906676909) (lf 15906676909))) (node (node (lf 82814444134824463330082835) (lf 878307490923020316) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322573477) (lf 6420241642551826022428) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544182333624451366932) (lf 13288824902) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16577896681) (lf 135253084520516) (lf 16577896681) (lf 16577896681))) (node (node (lf 118209782210711) (lf 900815593925050414) (lf 118209782210711) (lf 118209782210711)) (node (lf 499739) (lf 864791188308672552) (lf 499739) (lf 499739)) (node (lf 15101272265) (lf 1130511270958104632) (lf 15101272265) (lf 15101272265)) (node (lf 3326217) (lf 1153040264211398712) (lf 3326217) (lf 3326217))) (node (node (lf 1400995) (lf 116558433779736) (lf 1400995) (lf 1400995)) (node (lf 106115624304824) (lf 10402988040) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892547) (lf 140754334449752) (lf 1892547) (lf 1892547)) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 100066161770526) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490495621) (lf 1130534357481406472) (lf 13490495621) (lf 13490495621)) (node (lf 15638241445) (lf 8559964864919107715080) (lf 15638241445) (lf 15638241445))) (node (node (lf 109960357789828) (lf 12215148598) (lf 109960357789828) (lf 109960357789828)) (node (lf 25841409253391) (lf 7084252369413516525592) (lf 25841409253391) (lf 25841409253391)) (node (lf 1486246156182241290) (lf 1130512368053829652) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 7315726417) (lf 17181098006) (lf 7315726417) (lf 7315726417))) (node (node (lf 117108525670547) (lf 954870333990141982) (lf 117108525670547) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 7896107269240841109532) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106587159) (lf 2097403) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153055660596461752) (lf 134156257230956) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 84122774184073) (lf 954863182198366262) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150015983770) (lf 8265006130714777223212) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810589) (lf 1130522266879852612) (lf 1810589) (lf 1810589)) (node (lf 3522845) (lf 1153040265822011472) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 17046683688) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430036103) (lf 891797947766325260) (lf 14430036103) (lf 14430036103)) (node (lf 7986798663) (lf 7674674271766769500168) (lf 7986798663) (lf 7986798663))) (node (node (lf 1206988891270258698) (lf 15033172035) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 385065) (lf 6715425574329711493144) (lf 385065) (lf 385065)) (node (lf 16040730767) (lf 747682760361295894) (lf 16040730767) (lf 16040730767)) (node (lf 16443547861) (lf 114360215797796) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957683957892) (lf 116561319460904) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 7896017198347805163550) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 1130534359360454692) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099734106302) (lf 7969885242734605287460) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 221203) (lf 1008911876090257472) (lf 221203) (lf 221203)) (node (lf 12685058205) (lf 7084369478396991160372) (lf 12685058205) (lf 12685058205)) (node (lf 193520556769360) (lf 1044943975603830854) (lf 193520556769360) (lf 193520556769360)) (lf 3326247))) (node (node (node (lf 1543577607) (lf 3375485) (lf 1543577607) (lf 1543577607)) (node (lf 7046766601) (lf 123156980039726) (lf 7046766601) (lf 7046766601)) (node (lf 57730333745221) (lf 1130485979371716622) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257865) (lf 90169349013516) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961448981879698046982) (lf 1144003925751349272) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 64325255864371) (lf 6346391615862070296604) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309199059) (lf 1130538756467507222) (lf 16309199059) (lf 16309199059)) (node (lf 17114783959) (lf 118759604551736) (lf 17114783959) (lf 17114783959))) (node (node (lf 118207768879251) (lf 900827139401121836) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719541) (lf 1008900880973791272) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441764553) (lf 1044926383417786406) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326211) (lf 1153049059096592422) (lf 3326211) (lf 3326211))) (node (node (lf 1288063580369010702) (lf 1144031961552699459) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 12953575583) (lf 7896161336625625464904) (lf 12953575583) (lf 12953575583)) (node (lf 942183) (lf 1071971070926241872) (lf 942183) (lf 942183)) (lf 3408193))) (node (node (node (lf 11208417415) (lf 13087506460) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 116561118134336) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125705) (lf 1130534357884059662) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438324271) (lf 108861583835156) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7748434236364146507923) (lf 1008913529384468508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 7379472334386467536924) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311307530389) (lf 14496235547) (lf 119311307530389) (lf 119311307530389)) (node (lf 17249001657) (lf 127556637229126) (lf 17249001657) (lf 17249001657))) (node (node (lf 7896026205551489900690) (lf 963865988708352046) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 11584834534455200006170) (lf 1008911876090232872) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 190221015138330) (lf 1130517868027969592) (lf 190221015138330) (lf 190221015138330)) (node (lf 3293453) (lf 1153055657374416952) (lf 3293453) (lf 3293453))) (node (node (lf 88253503491431971867082756) (lf 86871887822876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441906360) (lf 747682759421771784) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925283) (lf 1130537662458789992) (lf 1925283) (lf 1925283)) (lf 3342663))))) (node (node (node (node (node (lf 90119) (lf 3424597) (lf 90119) (lf 90119)) (node (lf 99517413499013) (lf 100066027552796) (lf 99517413499013) (lf 99517413499013)) (node (lf 1614019) (lf 1130511267736879112) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 1130534364192292972) (lf 7047258181) (lf 7047258181))) (node (node (lf 40134926082057) (lf 11543085091) (lf 40134926082057) (lf 40134926082057)) (node (lf 1062952877763674276) (lf 117661166649416) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 119310502109321) (lf 9932333076) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114718439) (lf 17181081620) (lf 17114718439) (lf 17114718439))) (node (node (lf 29139004497941) (lf 783715955963707422) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 7084333436405832597532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307415701) (lf 15838961772) (lf 119311307415701) (lf 119311307415701)) (node (lf 17248985305) (lf 127557308317776) (lf 17248985305) (lf 17248985305))) (node (node (lf 13745439023113) (lf 900818886352986164) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056381) (lf 1144024264971190312) (lf 2056381) (lf 2056381)) (node (lf 1827027) (lf 1071957876786708536) (lf 1827027) (lf 1827027)) (node (lf 3490067) (lf 1153035866970128452) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 123155906297886) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 140747891343368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 108860778528776) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 12885450816) (lf 1006739467) (lf 1006739467)) (node (lf 105015105872015) (lf 819738698689347608) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906611397) (lf 1044920335634071572) (lf 15906611397) (lf 15906611397)) (node (lf 16577896691) (lf 8560172038198548529174) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190661) (lf 1144021518340046878) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957927) (lf 900806791724859422) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426780905495) (lf 882795697320525860) (lf 65426780905495) (lf 65426780905495)) (node (lf 25502318652) (lf 135256305746036) (lf 25502318652) (lf 25502318652))) (node (node (lf 119309428007063) (lf 1144014371850010678) (lf 119309428007063) (lf 119309428007063)) (node (lf 532541) (lf 9371909854331165917228) (lf 532541) (lf 532541)) (node (lf 1827031) (lf 1130534361507938372) (lf 1827031) (lf 1827031)) (node (lf 3522847) (lf 1153052360986968152) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174537) (lf 109962706092076) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 1044920335097200652) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 8560172030501967134728) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 711652308504789016) (lf 95118293049477) (lf 95118293049477)) (node (lf 532521) (lf 9371765728147973521432) (lf 532521) (lf 532521)) (node (lf 130855843971214) (lf 891797948437413910) (lf 130855843971214) (lf 130855843971214)) (node (lf 2023543) (lf 135250937036836) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 139646432993320) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772813353) (lf 7822284265248361283614) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798001593970114710) (lf 140748495478820) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249067201) (lf 1153040262869221412) (lf 17249067201) (lf 17249067201))) (node (node (lf 1279055281468424212) (lf 963880284506996808) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4362592303) (lf 7379562420672666271798) (lf 4362592303) (lf 4362592303)) (node (lf 141302345474265) (lf 1098987171132375110) (lf 141302345474265) (lf 141302345474265)) (lf 3424567))) (node (node (node (lf 4764852231) (lf 3539325) (lf 4764852231) (lf 4764852231)) (node (lf 11745468587) (lf 116560312827956) (lf 11745468587) (lf 11745468587)) (node (lf 57729796874249) (lf 747682759824424974) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 1153022669072302092) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480967) (lf 107212853018652) (lf 10671480967) (lf 10671480967)) (node (lf 64325255864341) (lf 7895918118056491204636) (lf 64325255864341) (lf 64325255864341)) (node (lf 8929188018558074372242) (lf 12348489755) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310421719) (lf 17181376568) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 118207768879239) (lf 1008900885470511148) (lf 118207768879239) (lf 118207768879239)) (node (lf 12416639129) (lf 963865983540641832) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 1130534359494672422) (lf 14564384969) (lf 14564384969)) (node (lf 3514795) (lf 7674728341350577111096) (lf 3514795) (lf 3514795))) (node (node (lf 8191210140077751713934) (lf 10200875032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 698136016694919176) (lf 12819226783) (lf 12819226783)) (node (lf 1892581) (lf 1130531064315183192) (lf 1892581) (lf 1892581)) (lf 3178821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539287) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 810742502000967812) (lf 117658213859356) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11953940565910847266882) (lf 1130517864806744072) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7315693605) (lf 1108016358136594459) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605869319544422404) (lf 11677319203) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1062952877763625100) (lf 123159530176596) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 128107132035209) (lf 1130493676355878932) (lf 128107132035209) (lf 128107132035209)) (node (lf 1144045712696983726) (lf 107762206408726) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46731190509573) (lf 819741998096760862) (lf 46731190509573) (lf 46731190509573)) (node (lf 31339772796967) (lf 9371729701549977747484) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002018649834406084) (lf 16375832692) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17248887001) (lf 129756868477016) (lf 17248887001) (lf 17248887001))) (node (node (lf 48929945346057) (lf 1144013272338382900) (lf 48929945346057) (lf 48929945346057)) (node (lf 2056383) (lf 7084369473998944649260) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 140749837656120) (lf 1728667) (lf 1728667)) (node (lf 3277079) (lf 1153055658179723332) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 12080021544) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736542807803314182) (lf 698140415009931276) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449944167) (lf 17180983304) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 13423370312) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 7084324427007554584600) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120960239304844) (lf 1130537656821645332) (lf 120960239304844) (lf 120960239304844)) (node (lf 2007157) (lf 1153040261929697302) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670533) (lf 107214061027368) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 7084324430306089467934) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441748119) (lf 972867689868099620) (lf 119311441748119) (lf 119311441748119)) (node (lf 210015244697710) (lf 7969741127546529169444) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 972861642219094152) (lf 900825483422752832) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094009373) (lf 7379562416274619760686) (lf 4094009373) (lf 4094009373)) (node (lf 1826975) (lf 1130538759554515012) (lf 1826975) (lf 1826975)) (lf 3260709))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 2751766537) (lf 139649520484396) (lf 2751766537) (lf 2751766537)) (node (lf 44535120453641) (lf 1071941932861472780) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 1153030365385375752) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907278172292) (lf 810737553325326360) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12148170899) (lf 8265006119719660945432) (lf 12148170899) (lf 12148170899)) (node (lf 6510223433) (lf 1130522263792844822) (lf 6510223433) (lf 6510223433)) (node (lf 13798732086116386258998) (lf 118758396592166) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 30238650327047) (lf 810742494416699427) (lf 30238650327047) (lf 30238650327047)) (node (lf 31339772715033) (lf 7896161313535881281566) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287348809) (lf 1130511269750145062) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162371) (lf 1153055656032239652) (lf 3162371) (lf 3162371))) (node (node (lf 990878240020267148) (lf 963886874261880899) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228309023) (lf 7822320312737077985344) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564942040) (lf 140750777180230) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3277113))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 105565330604086) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125765) (lf 1130512367651176462) (lf 119310502125765) (lf 119310502125765)) (node (lf 893029) (lf 1153012773601722382) (lf 893029) (lf 893029))) (node (node (lf 1543675923) (lf 878300893853155356) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 900805692213231644) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610133) (lf 13154607172) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310192311) (lf 127556503011396) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118209782145171) (lf 819750800632234030) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526425) (lf 864790088797028392) (lf 12953526425) (lf 12953526425)) (node (lf 14564368585) (lf 140748629696550) (lf 14564368585) (lf 14564368585)) (node (lf 3227913) (lf 8560226100085774745656) (lf 3227913) (lf 3227913))) (node (node (lf 417827) (lf 100065759117336) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 698140414741495816) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876131) (lf 1130537661385048152) (lf 1876131) (lf 1876131)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 94568603549726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11953940565910645915652) (lf 1130531058946473992) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906709733) (lf 82472499068936) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370117) (lf 12080021539) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154436111) (lf 139653010145376) (lf 3154436111) (lf 3154436111)) (node (lf 8560226109437932765320) (lf 882790749048438804) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944145) (lf 127553416003606) (lf 7449944145) (lf 7449944145))) (node (node (lf 99516071190675) (lf 900806791725080606) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508503) (lf 7822284264148849655836) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834291348) (lf 16846340214) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153056760913395896) (lf 129757942218856) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 48932092846101) (lf 900819985864613942) (lf 48932092846101) (lf 48932092846101)) (node (lf 1400987) (lf 7379562415175108132908) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 936856485035114564) (lf 15101304989) (lf 15101304989)) (node (lf 3391773) (lf 1153049061244076102) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3260771) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 14227767336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512007) (lf 747682759690207244) (lf 13490512007) (lf 13490512007)) (node (lf 7986864231) (lf 8560036922513145774088) (lf 7986864231) (lf 7986864231))) (node (node (lf 9887652997285959254020) (lf 14362001475) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362461229) (lf 9371720692151699734552) (lf 4362461229) (lf 4362461229)) (node (lf 14966988999) (lf 16845553686) (lf 14966988999) (lf 14966988999)) (node (lf 13724904574675183108148) (lf 101166076067876) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7822122132367603810436) (lf 105564055535656) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7010591510958326464662) (lf 7084333437505344225310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 118211661586583) (lf 1062939682415673380) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563640382) (lf 8560118002699601379364) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 972878684850651272) (lf 954870336271843392) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559213) (lf 9371810776238875213870) (lf 12953559213) (lf 12953559213)) (node (lf 193520556769360) (lf 1130517868967493702) (lf 193520556769360) (lf 193520556769360)) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 109962840309806) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933703852101) (lf 140747891376140) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 1153049057083326472) (lf 1908841) (lf 1908841))) (node (node (lf 9961448981879698046982) (lf 954846689523949592) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16308920467) (lf 7896161310237346398232) (lf 16308920467) (lf 16308920467)) (node (lf 1728595) (lf 1098963531296833558) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 17181229094) (lf 16577880279) (lf 16577880279))) (node (node (lf 84023517546408279781031942) (lf 864785690750451747) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737953443865) (lf 864785690750451752) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332287234073) (lf 1130517866820010022) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 1153030367398641702) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 1144030866671910996) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 8265096213702441074752) (lf 8523341855) (lf 8523341855)) (node (lf 843877) (lf 1044949473161969744) (lf 843877) (lf 843877)) (lf 3522875))) (node (node (node (lf 10134610055) (lf 13087473688) (lf 10134610055) (lf 10134610055)) (node (lf 3020201997) (lf 123157516910646) (lf 3020201997) (lf 3020201997)) (node (lf 128107132035271) (lf 1044920335231418382) (lf 128107132035271) (lf 128107132035271)) (node (lf 130307833233580) (lf 91269397528596) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10134659219) (lf 900827138327379996) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 6641602571436743295004) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308436063486623764) (lf 16845946950) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16577896665) (lf 17181474884) (lf 16577896665) (lf 16577896665))) (node (node (lf 118209782145159) (lf 900815587818102830) (lf 118209782145159) (lf 118209782145159)) (node (lf 516147) (lf 900819985864507432) (lf 516147) (lf 516147)) (node (lf 15101272217) (lf 891813891691561016) (lf 15101272217) (lf 15101272217)) (node (lf 3178765) (lf 1153049060304551992) (lf 3178765) (lf 3178765))) (node (node (lf 1466531) (lf 117657945423896) (lf 1466531) (lf 1466531)) (node (lf 1153027620231151800) (lf 16845438984) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 1130533264412213352) (lf 1892515) (lf 1892515)) (lf 3227975)))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 105563719991326) (lf 56628540153895) (lf 56628540153895)) (node (lf 125907571875973) (lf 1098963530357309448) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443613413) (lf 90169080578056) (lf 16443613413) (lf 16443613413))) (node (node (lf 900803497552822404) (lf 12214362166) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026049777679) (lf 9371648634557661675544) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832771269) (lf 936833944576983060) (lf 14832771269) (lf 14832771269)) (node (lf 893033) (lf 1153011674626949142) (lf 893033) (lf 893033))) (node (node (lf 117110136283283) (lf 963857187447791646) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 9371846795140289593372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426915254343) (lf 747687708499165220) (lf 65426915254343) (lf 65426915254343)) (node (lf 2089211) (lf 135255768875116) (lf 2089211) (lf 2089211))) (node (node (lf 101715094462613) (lf 954870335600754742) (lf 101715094462613) (lf 101715094462613)) (node (lf 1548349) (lf 9371810775139363586092) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 1044942876092203076) (lf 15101321431) (lf 15101321431)) (node (lf 3359007) (lf 1153049061915164752) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3211625) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 95669054717996) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 1130512367516958732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986798631) (lf 8560117987306438590472) (lf 7986798631) (lf 7986798631))) (node (node (lf 1206988891270258692) (lf 15033983072) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 532527) (lf 7084360455804573614104) (lf 532527) (lf 532527)) (node (lf 14966907023) (lf 1130494776001740822) (lf 14966907023) (lf 14966907023)) (node (lf 16443547829) (lf 118758262374436) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957885309060) (lf 117653516083240) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651826838) (lf 7084369466302363254814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 1098968479434702884) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445881521099733975230) (lf 8560181053094384680996) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1286299) (lf 1144019866924638272) (lf 1286299) (lf 1286299)) (node (lf 12684992669) (lf 7379517383576880857140) (lf 12684992669) (lf 12684992669)) (node (lf 123710025179345) (lf 1130531063107223622) (lf 123710025179345) (lf 123710025179345)) (lf 3162411))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999369) (lf 139649654702126) (lf 57728185999369) (lf 57728185999369)) (node (lf 48933166948361) (lf 10403037198) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241481) (lf 127552744914956) (lf 15638241481) (lf 15638241481))) (node (node (lf 96217938911371) (lf 1143997876692082712) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987412517) (lf 6420178592157042720796) (lf 64324987412517) (lf 64324987412517)) (node (lf 14295916691) (lf 11007123492) (lf 14295916691) (lf 14295916691)) (node (lf 17114783927) (lf 127555697705016) (lf 17114783927) (lf 17114783927))) (node (node (lf 87421443301511) (lf 954857684640227372) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107974297) (lf 1144008871808172072) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384981) (lf 1130531060959739942) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 1153051258119880742) (lf 3350935) (lf 3350935))) (node (node (lf 855771350710796430) (lf 1144031966183538774) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114341567) (lf 9371900862525073948744) (lf 17114341567) (lf 17114341567)) (node (lf 843843) (lf 1130534362313244752) (lf 843843) (lf 843843)) (lf 3440961))) (node (node (node (lf 13355901063) (lf 10603749406) (lf 13355901063) (lf 13355901063)) (node (lf 130303739125925) (lf 117660629778496) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147913) (lf 1130538755930636302) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438291503) (lf 118757188632596) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 1144021518205829148) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 7822194192156302082076) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470319301) (lf 14496784472) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577798361) (lf 134153707094086) (lf 16577798361) (lf 16577798361))) (node (node (lf 7896026202252887867526) (lf 1144009973803499566) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564861) (lf 1144019866924613672) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 972878684984377400) (lf 1827037) (lf 1827037)) (node (lf 3326221) (lf 7674737355146901635140) (lf 3326221) (lf 3326221))) (node (node (lf 88255274414894044227608610) (lf 10469310492) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 565315) (lf 1130494775062216712) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1108013062084804712) (lf 1990851) (lf 1990851)) (lf 3457353))))))
set_option maxRecDepth 524288 in
private def p29177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x447632d911ba12220f288cc2990445427e1ff861109d610522a2c40908e6427a2a1c5430b0e151288bc4db0a81445635386250c01444e2768414a223189428290a09f8f101c7e3510f863643ea731c033005e398a886c63d0a4e10c2885d0ef00c2210c047877390461dca843c1a5210d0cfe3288075087d0cf619e8389067d41ee0f4907aa1f707ac87d510987be3fb2883c7b90f0b213c3c251058bfe17cc881c533087d440600a801102f143fe008817aa1fb07ac12382232176023a87dc63500d208923c7c8450f1d43e624880a086171b7436f817c860f0c2c1c08306a1ef06ec1eb87331f72076a87ac5a7086a14f2807c081201d43ce0b185ab0a814066092859b0a2506061f4901882fb060400e817c8a131b7c2844ec1a1e643d476082531dbd43d612b825f1d6d43ce7158e2304aa387a560c355068e0d4456050f181ee04d27e5c02301863f2a877c6330cb543b63148216a1d714042c850e9815a033a873c0e10055439633c84c2a1c70f8419b50e181ee05ea2f4c5e70bd21a3a86fc58909891d4631a806d0cb61d4441e420183d200e413e8200a1bb02b407650db8b4e164284ec37d213a21727f1c1c11fc61642869c11d21a508de3298236a1b315fc26145d58b42130a2e9c5d50afe174a3ebc87306fa1f943eb50d78642435643787c790ae1f1a869c59b1f6107961f381e483a706fc0e950d189ba1ab2424c85b1091433e0fa8269005542c603090b0a19b0c5411250cb87b60fd23f9c76b0ea31d443f9842ea193007c30050c78c8210be200842ea18b100403684309097211442550c3859a0e72860c1a520cd42fe1c28397050942f60f9864f0c0142ee3f1876a8a5f03ec29784e6a173168426242338c9e01cc11950b7811a1eae3d590b590b61db2859c7e3107942c6200842f215f0234856c7f310b21daa855c467089a302a854c2670559429e6c582e3195d429603784c489e713cc431880790ae201a851c68d01da1312850c407090e427e0258426a13b21ac3e8485f83d2401c102476390be1d8c84dc8270b7142661d283ee88270ffc20950978c624256200842aa1271ea4848c8590fe5423e8478ed104723b02847c251048a3ad2846c585095d422e18a8b76a11307a4100508780e2026a842c06f00ea1312841c9f713de054c4f246a98e421aa2840c3ff0c0e1164209507f8ef61eb283ec5a10b991aa63548590a0f70b8c304803d040541e6303845d0cb51ed61ac87b510b21f2a83bc267016203b283ac0f7026d41ce0b185ab03cd3f261f18fc8a0e3166420c84aea0df1c7c2d486ef0e7d41b60dd83cf028a076a835c3df0e3e1b543a3873ea0d320b441787e083c707040f143fd8aa616d20e3c52b0eca1e8a09fc1b90b7213bc0e341398272005409f43fb83e2012431382f90429028e1fe837f07f5028605180110141419e03880a08eab1db43a9c00f0eaa1d4a832c5bb20c71cd4830c86910491e4e42b8792a073002c0009038a0bf0fa43a1505d8c3a198282dc609040141660f982328e7b07cc39e503d881240f282bc1f30caa08ca39ec32b046914261f2873c89ff13fc2848590a0ab07cc3258232a077002c000903aa0a716642595051859a0ce240ad03f0f991d6e3ad88150ab5413e07b817e8e871c7c3a1504d908a1f3a117c1f3045d411e2039046a097101c0f880570055412626d8590a08f134421350458b3216423c4c85b0f11410e25b85370b21410663e8c7b0b211fbe41187eea07f216c3d54aa5868a2a9281ec53308ea10fa569c4ed15a51ece02982ff02751d7e3af87b281670714059503b8c0e196c7ff8414a073156c8008414a06f211440a50358c9a195415750338b2a134c2575025897612e4158479fa04a1e7a818c679056140be38f82370c9e194c3a1502d8ca608d2815c1f3046d40a607b8178a04f0efc0e8502590d62092811c12f023a00aa810c119025200aa80fc0eb04ce0ac20e8c59b03a140762cc8510a03720342dd41e58b5e070407581e4a01306fc80450198e3e16b43468740a02f07cc32a8236a02b1fac3bdc84f0ef5404e08987ed0f1721143c5501190b61fa2807c65504694036412880990d62022805c797104d20367df8826901720bc40647658eca202a804c59d0772074a803c7ef10461ec2802c3b71fcd400e2ad90018fd2216c409479b8b3a1e6a39ec71f0e793ffe3f4885b107d3ff633286769ff71f0c42b88629ff3099c1574ff78ece21927fac0b50cd63f9a5a0c3d7168104ce09984230a2d3fce1d78fd89fe321a442e4fef876e0fd27f6c3691f6d3fae06481d29fd307d40fb839c9fcf099c1454fe58f6a21643f34fcf9f9e0fba3dfc7dd0f2f21843cb42658ea21efc1324fe381f6078a3e0c8610f813f8620585909fbf13642954fdd8196081c1464fdb81fe1abc2894fd98ce21ca27ebc2cd1fab099c1dd839c9fa706e40e34fd181fe066a7e7cfbf0fb93f361de81231f613f2e0e981cf077a04ea7e4c1c102c2078a7e3c625084d1f8e42c87b48ed31da43f148338ea220cc2f24fc581ee00aa7e1c1c103c93f0626d85129f7f218442f4fbd8fb63eee435879e9f7321c43d2c82f0f4921a643588689f6f0ed41fa4fb587760a1a7d9c86910d61f6a3cdc1bf019a0efc0e947678ece1e6a0e8c1bf024a07427d8c1bf03a13ebe0dc83a5038d3eb60dd83c903b5) (ReplayFast.packedGroup 6 0x18cc2178607223946be2d88fc2a35b181c32d5001a002103a8d5c11f01f946a6302865aa34f184420a519b8a0e109a8b8c29704451d5e3ab80da9e630a5c798516f87723ec28a6c3dd03bd449e1899126a25729c40a98a869e6f011404e4f2d80e60272430c8611e6e09147964ebb8b3a073a3abc7850ead3a2e75d8ebf0a423a2a88ac621096514362868fc6a21b01d4427510b8b62079a883cd2b1a5a164287ec5af03c1428630b8660a0b7019414b8635044540be326843e882313b42084f4380ce3d0a435c86b218d3fae2c384c49e87431c320829710d53cfe7df8ff29e7b0c343784f3181b6441c111485790ae3cf42268f4290d71ff43de822290c3096c1208f3090b7193c82c48598b5e0fac7e1400f8f16003a42bc46308963cfa428c655087d213e324843e908f062c8a6481983162062422c05f21f920ee22a910a812718d40494839890a428241bc1f3205d20d6228916e905f016c8b8482d80be44aa2edc0690bb5208e203911490431004886481f83d2416a099c599026507760dd81dc903b16747f541ff83d207fa102c1e9040907f60f481fc840707a410141c983720722207c3ff081d10461ff8410882f0ffc20b41db8376076a113c1eb044d08860f5822088631004218422383d6088a219c40108651f9622e919a8f4f1f943d3479d8fca1e723eac82f0fa903d641780f48fb320bc416475d8fb21d723bfc7d90efd1dd63ec87748ff7208c3fd477d90461df23ffc8470ffd190e42b86428f87215c3e147d390c21f4a3acc8610eb1200643588008f8b21ac3e2481b908a21423c3c84f0f0d1de642d87788ec321643b0474f90b21d3a321c83b0c85179641c85e4900b20dc2f24803906a17922bec8210af9200640d857c8fab207c2be47d3903a15f224ec80509391e1e401849c8ec3200424e437d8faa0df23acc7d306f903d63c380f480871d84021400f8eb2003a3abc757001d1d3e3a7800e8ebb1d74007514f837e453a8a2c0672289441603f9104a1f306b487c513180da44c219fc409067d45062299140a1db07c487650d18e424342100c60f040114be205852ea18f01b48635073838241ca83dc25520f53fbe1ed8fee8e7b01f439e503d80fe40f28d2c64b20b903f60e180fc8d5b1c84356427183ea09c239dc71f0e751cfe38f873e8e831c7c3a0423183e608c20e6c1bf0399073e0df81ce83ab06fc0ea421783e2085a10ac1f1042908460f88210842707c410946698e4619a221fc409087d0b660fb82d889cf102c273420f83e2083a0f0c1c103c1079e0e081e683bf07040ef51a387661c9a816c07d205945b62d6916c8a77194429d512f80fa44ba837c3e520dd405e0409016a3430e441c58338885718cc200911d0855467e0ac802aa31711748c5518780e2419e0d1809e851f068c83342258c6a07ac8c3822485130a241c1828e846b15f41be8235103d444e22e9112a33b029c06d519b807e444a8ccc47d081214c419f4fd78afe1312154c3e11fad08d641787d4846701cc0f982330c9e0a8c1548234a32f0b6c09d519580e644e23dec7d90f79452e124914aa32706ac0239188846b08d4193c327073946460258487210d463e33284c2a31b16a482f518b807e41e47ff9112a1f7092487d518980e6027a049c2490126461e859865aa05b07cc19a902c97970c5c2938bcaa30b0a4406d518383e60cb432982309f9716747e5513983e644e28c0c2db0225444e1ff8607222545fe28f8b82a2e710048b9517d8b5a1642875c50b21d510561ff8414a2f707ac112514b83d618d48a5423780fa07cc19a8236a2f318cc217500f83e6403a8bbc031032a023a8bac0e3005545ce2908430a23307ac88c500f8656403a8b8c635225545be30290eea273194c89c516d8d1a417a8b5c6d3011d45560d491548a7342ec04445358a7214d2881c07f220513f627e8590897f12fc2c8453b881201fc29d843ea2d316642895167879641928b2c6e522b14286025861b214215cc04f478190b21e02896c61b2259458e05280daa2c3168c2e8512d8a0e44b23e8c86b0fa20df23e7c7cf108a1dc28afc4ed007e044a895c1eb048644aa3c8c7d90f2145763ba87d90ffa10b6200842c8fd30ffc0cb87e8a2b706ac8aa512780da449c898515983e6403a8abc56b0361205e372833c8a2f067404f45158a2a160428b47e989da00fc2ad8813102e216c41187e910a610542ec86d0a24f449c3de481981de13b40aa855b0f221f6440c5155808e027a8a9c6e50a85109e2038426a2a310bc3fbc0db0f0a1fda8a7c59b039d43363f4885b00da43328a6c03f09da03bc20a81550fce1e3642c878c8bb7176c2eb914b86260892894d129011d024e0f58092a2930bec09c51038c92102423d9102a28f17d42fb802a895312a42c845358a6a16428a2c639085d450e030842ea2830184892513f8bae42c289ec4710cc144ee0f98234a19b1fd486340938c7e4332048c0910002024a89cc32d0469413e0cf904ea25b101c89651378c8242c285ac7970f4109be137839c8da742d43f446cf8da617743675135806a427a899c1eb0c7e0c6c112512d80aa44b2898c1eb0c820892897c64b0e7944b62428426a2570a5c11151298eea449e3ec87fd218d4496200863d0a3e10c2891c3eb0b62078a87dc31305ce1ed487d51218a0e04da88fc5f90d1d)) (q (ReplayFast.packedGroup 6 0x16140e2934924264ce29a4cc37185630cc14b82791299484e6b0827b070a0e5c1458d61268e0e3499d82ad12524cec909827b057a25329a0c1c3038a4d029a3c585268b12f42595213986e08e41228c332426311a9a1d0bb01194d0610981f10bda00aa99fc3c907dd4cf699e8239049e2ff299ecd1f04862fe299bd33704a2091468f53379a6608e46ae4d61870a0e5c145933b038607146258d61266e00ac0f88d3704ee08e449453378b0a4cda99dc1c30b0a07140f9933980564cde20384b4a66b18cc858494d838607144a6894b00551d6e28f875b2249497632a808124b94cce7e78728a66316ac37281750a814cbe3e387dea65b1c8c2c8532b83ea07cc15653298b3602b42c8838703a54c9e0b6817300554c960dc87d2a647101c256532187c616ac0ba81e2a63f0f8c0b081de83c316ac0b181e0a63b16ac0b181e2a6370f8c0b881dea63303240ea531783ba4c563cf85b8a627158497d531190d23eec1eb92e103ba19e406884ca9f23169c2654f8589b6169c21a855d21ea14fc363814121ed39467c28e5108923e42987c45b08b2395a986cf871c92119c7c5530b8b5a1cfa984c123060d17e630f86770bf21b12983c5a7087a132a982c3e926071b742d4873ea603169c0ae856b0a81453e092914ea5ff1b748b652fda5961ca2971c6ef25c54bee0928510a5f3059c0da52f78b2e3f3297ac65304614bce27180fca5e3011c04e52ef89a61732975c36f25d54bb61b792d6a5d71d2c1fb52e9876a0da41fb52e780f208ba27bc4f710c54b9633d92e0a5c705a419d52e187ae1cd295cc0ff25714b7e1ed8feca23f17cc88f52dd865601f481451618e924582818c0d120614b6e1b583f69ff73fec17652d98e8e060296bc3b907ed13de40384f6a1c708a487152d587961cca8e8c3d923a14b4e1d686b50e4d4b4633d8734a59f0b3418252cd8c42109a965c7d510c9435619090d50e654b260958512a5430eb49508726a58f1f1c3d152c58c9e08c2961c4df01f94b061b783f4a57f0a143118214a57b048c1825297876e4a5a95dc4db0a7d4ae63578304a56f0dbc051459f8b3e15942e752b58aca41f2959c12b06094ac603c802aa55f21943ec85b4a55b0f7c955c74707f11cc636582cb0e614aa61ec836507ed4a9e1eb8733254b3ee40ee52a3820e3f4a950cffb05dd4a7e1c88286a53b04c47d8529b9fe21c9a94cc7d510e14a5e1ed83f8a52b1b2c39945938ada164c2e7529387b20d747db529182821b1c19d42118c3a0842856c05f08a6190404790ad08614a3e30a922ca51b06748705003832e13b401f900308294a2e30e92898092084a943d10d08fe05a404f510d88fe443240ad23f05ca2052942c05b01114a0e0c9922b25031eac048527f808248fc803909e8397013409e81bf039616427e2c0771f8949f63208222a4f742dc91652798bae088a93bc7730121475e03c91d6a4eb00cc85b9256a4e7066404852718c8a41728b5c035033245ac84f51a789e2469a8eac07923a949be31a865aa4db029c110926b81ae052c3a952698062117c905526785c607f2932c6450cc144f630d913ca49b18a49265263849e184c174808924c31eac101524380a6490a8cbc615232d497e2d58fc2a4bb18a402b9200a4b7014c31382ff0429466e237919aa4b300c40c9883aa4af182491642718cce09c292ac02f24a7016c046525181ee0bdc09d524f8a6611bc428524d80ae109a8f3d1e70405492e30a920aa493015c901450d80aa1432923c0352161446631d9118a48b09dc05d52438c3a490617b8214a47f0b9491f472b90ce1caa91fc613040548f61718b70a477185420952398c7248de01790b0a46b0b3419d4815902a0d628f3d1e7022548ce85d8222a46301f4901522f8e9e1dde3bb80ba9e630194798522d807209dc844522b807e48a61718202a44f12440249086a44b01a4189917a9e63029c7985223888e01ac88e52218c4e0852908c041088e484410151c5a38a027290fc2cd07c20cea90ec57f0a81486e1dd8fe6a433057407e5217848a0a5c5b25215809201cc90152138c3a084a859c24522e242cc83c5211a07e20fc87750db89b6436a907c0410c2a482c171920d8fe21d7c101520b89da1052904d1b10f514816128845d2409481e0ce8098a40b185484490070829480e325861d240344ec82c82150552084a8ffc6290429050e0a1874ea3fb0adc4f451fb87160a2a398c7d70e61120e0258483013947e63148212a3ef45cc290875b8eb61fe28fac071034602628f9c049041d47c6025809ca3df169c26451ed8b4e14f28f5c07508fe02728f4c5af03c5479e3c587aea3cb012c244809c96f30d0c19e831316f1478e0378098a3c3048c8efc3bd0b3a3ec28eed0110825465e0208415040613a48cb51db8c6a092c11151d98c8201b414c886a882300fc20851d78556193c81551d58556216a281c3e3067513f628184fca37346e484a517380d645ca8e9c6a5213e1b4440d87eca3a30d8c1fa51cf8b721f4c41347f780ce451414d87f6a39b0b3418051cb85aa43428e4c0fd0055471e2c584c4a38b15e404c51c38852131a8e0c6a31d7946fe1ee83f8a02b1834053803b04f602ec80a8412a37b16748b751bb87ca0e728dcd0370ff146de3cb8faea29701a48a551b585f6143a8d9c5b30e9946c684890c6a23b) (ReplayFast.packedGroup 6 0x495c22687ad18121dec260894d17cd050e1c28397038a070c003878d20960a1423a8441038211a412e846708aa374c6208e631d7a36d40f4827724ae130481787a90f6231c429987731116285c053805b1996050c942478d8f1a11842338d968f1b303422c8c0488eb1e34003847508ce1a646ee478d800e040423a84610d3212846d244758d32306a003cbf504ba45246bd8cb3005e216c00393351ad1001e42d8bf5000e45246bd8cb3038a070c0f884090056014c12e8397071a12ec81293570ed61f8c3c68deb08ea1a6463d805b105e359432a8851207a146463d8cad19aa20bc07781871aca0554186902a9bd71a646f54c7380b60174639903d18b54d5e017809124aa02340c28c7300ba4d2462d4d698d32370a42dcbf5229235ec659825d1ad212f425c8c6d014e016c92a876b0fc61e0441780db1aa20a4442d4d6997ea45246bd8d69196707140e1904b18761a646278035196535ee8a48bf50d3235ec6198c4f006632ce25c8cb318794d562508c3aa29345249a9c6a3188145262c281c5038645446bd4cc3a692330a6bdcbf5000e35a49a98cdf1af645229a9c25d0b1616142c7910724ea1a6402f805b1b8635448ea8c6ca4e7070c2c281c522a3412c257514984ba49d434c805b1bd613046394d7b84ba495c93a86990f62016c02e8773012206149a48cd50982316a6b4c02f1965335e046806119e930be2c584c28fef029c3fb4bef80ce454217dc25124ad001e0e181c505f6001c5f18c0520962fe412892570d3240fc60d883f038a070c8258bf904a218248779354800f001c67742038972364a003c25d0202070c0df81c52096001c619860900662fbc41f8843207e1dcc101809105b606140c78195185e30b4641c05521e12fbe0e281c3209630cc304869921de1a8c6278c3d09723102003c007038a070c82586a309423af2003c02f04ba09dc92b92750f5a001c3bd80ba865b018421842fb97de097417d876d0ee64044421935320f10bee5f7825d24e6181c17d9011107e1a6483c933b21de1a8c31a8c8319ae30f46e18dcb1aa2495419691d718d9335e66b8c411bba49542608c7099af12e425d8c4f24aa31ea641cd871aee12e46bd42fb84ba00d430387e5082a427c2748ce9012202340c282fb00be06fc6b4914919210bee0df81c1012202340c2818f00c2320c96e813905f6335a641cc9b201e320a5f7d27317c6300401d935704a209145fc8bfd17de1f9484f8beb24b6307a5f7d139184618c43f390910d321a8c60d8c0d0c9e1cf45f79173097230229abd3570c6218d4611913917f94d5e01d8607038606fc32d918b107e2fac808903f082a427c94784e9183e2fe417d8053027949ce30381c3037e096c9ab865b231620fc4219011207e1dcc9398be317d600ec9478415213e2fe42748c1f00a60bfc09e535784b618bc31993590eda4d5c939935598121a8c9aa5359a0224d4a9abd27318354d4e319862f0c0e1a8c9a98c1b18124d5625c8c0ca6a700d420953518cca42f28dac1c3037e16142c78137236a04d29a4c1c3038214cc0bd533b8c62196a8a3c06104a6451a940c247228f06640474df3838607148a34dc789a219826d8c64b0cc1363e17181a7862a2db20c1c1c3071a0e4c0e0817b0306069c19c4d61a502080269fc85f082532ce12e9334820304046834c6980ba061c044494d814e02ea080c94d02024cec5fa421199ea111c681410198624d244a6821118d232cc080869f097a31da080c061080209ec01680a70d3e34fc6cf805700aa34cc65381e9049e08043d487ad0f621d3c3bd8773016e04040444d3f88924052659c4b90d3e36f2634c58509652e2e23384c11b7908462c284b30422093c307922d0f621dcc9a4894d005a12e45c5927b24aa018425e8c6c971731a4127860f245a1ec43b9802d171601842248453011232cc6cd8055194637cc0c987111afd32ce38a85851a7e064c25a80550e1e32ca69fc70f1b1d2e2e1c2827b072e0a2c5c5870f1b9d2e2e6e381f9070a16141c9858f1b72117c6c980550612326c28982e909de2e2a634c24f0c1e48b43d887730f5a1dec13d802d0176001c053927b01121c14386870b1be6114c0cc8d77098231a269bc7051b61323620986d301190846108827b010a0e141cb828b1ac24cf45154211a69225340e18585038a084469b91d518c6029c12c827b005a32343b6877901752ad66a387051a7d08469a4864504f60e141cb828b038607148ea913b156a412c10891a506c2110463490151ae52ad6322913b070a0e5c145858b0b1e348c89791391972350c38a8d2f0a82148c0c7836715694cee2c2933aa69f012466f534d897637729a5c1c3038206140c981871a4632e41958178a6931a546854c8d805a162c2c2858f191a0234048806100ba06648838cb9220634ba646c02d0b1616142c78c8d250a02246318061220e12ec2594c8d832606640c68c8d1a5e32e402a91031a4e1124695534780aa323299dc04b096935862c281c5038634de82584b4989714c419d494d870a0e5c14593411ac20e141cb828b03860e342c281c5096a101c01581f3055e484c99c894d1a6e4d246254d3784ee09ec69b5339a6720a6c14b8d64a673162c2c2858f18ce0a648205213838a07040764d61870a0e5c1459341071a0e141cb828b26764d1c1568d610386))) (q (q (ReplayFast.packedGroup 6 0x33449a5cbeb0995471e2c5858f08fe124429e45cd8aea173211ac235236b0044022800699bf070c0e28cdea10b070c0e285fb0bfa00aa11ac235194e02626f2c06f238d329e2c5908495af162c311821305062b5a648c58b15af42140034235894205042c585850b1e028404c848d091e11e4039853f236a144456b82451b3e329c6de82351bc92b5e2c785850a22162c0a0853f1ab235446a68c91046b1484276818b15ad07660ec8234a3cf184c17491e6a68f1c54182534182961daa99ec243052e0634189928521760882939c449085d495e0e181c503e6020401550b78c2a010485b9088a47306fc2c281c5019e0144256423d847a0232909c2f70a25052e0f587810fc6088c11080d70bbe052c3a74b8b889e2e2a6eecddd223235528e9c3b30e5145461218d6e99b7054c3658cdaa2933ef41f7513f8942364a82bc08120ad44de681824519c544860e181bf2241444e121825d1ab9352612c8d4897d7007c010864517d5439630b926482270cdc120831316c5003e0078112982b1b7429e4101831e14848564007820230542508006a097010430a904b251d41fe872907f088e11746dc50e59b26367c2288d9aa0ff44dc6de4cdf8bda17bc0154007a0fe001c0f881f3266e220a108c2971259001e66f8385072e001c89f8049050a011c01690e520fe30549a78c3119de322413b82fb0f621fbc8898cff091a2d6410884b90d32342a66fc007227e0124872825119bd44fe872800703860714015888504b6094412280990bda37cc66f8ce319d208541af913aa27b08446775137888a3792872cd0320ff30540038101072e162c1c68617091e1984322864b0c920abc90984caa097401c2094dd3889a11646c94d878812130a6c1ccdf049a33a26bdc47f0cc135de2c585850b1e30f413b91069a87357434c8d64994731dc14b8d5c9937347c14b8c62982b0e5c1c29273050a040460a85ef0bfa19da60ac0070b0a12bc5f1c1c3038a101c025802a97770e5c1c681c5038203b426082ae8ffb01249a04143885230ba003c1430ffa30345dd8db517c6162c26184c5000e30ec8ea8d54800f050c5dd87fd1b6a30340038c1502020e5c0e18385038a11244b28d9720960a1263dcd4d1877090c89b4be3838607143d6904b1a1d1ff60a181c30b0a07143fe8be322a22fe25f1cbbb0286162c2618385072e07e41428101000e050c5dd8c1512cb185c7fe47fd8202001c0a18bbb182a185c1cb81c3070a07143fe844f08b6364c825828512ca3ff46e149658b1643923fec143000e2eec60a81c3038a1ff461e89650486093c12c8c37186630e48258ca292cb01840e181c512ca30cc8258d0f18762e86046876d202244fc20949658202185c1cb838503f20a1434d8ffd189d1ff60a18585095e31ec3fe8407070a0e5c0fc8285038607144b28889005525961c2839703f20a14127802f177606fc02a841d08462bf45d089651936042408880910f5607f24b2c24f005e01845f147fd98f600bc0a1800717763054080839703860e142c585850b1e07146c18285220e01846bd8259267a32cc6bb81f3225e44e43fe8cb90a8e350c3ba8527011625949a5802b268e42326bdc617247235ea6c1c14324e5328e8d28715092931ee0a180071776305413b8c7b0ed6424465192731aef162c2c2858f220e348c0308d77225e44e465c88211a85328e13b8273028604040038bbb182a185c12c8ca3247249cc6bdcffd1a7535de8638d1e994709dc0e18585038a45446954c7b84ee09cc0a180071776305463d806100be01746a88d2b198e4d0489780531aee326c12c8193012131ee01782c30119308e69d8d87248632b260acc47182a375c6de81c30b0a071461191511a65308e030844f005e093c5f1d13f24f52eee0038bbb1a051e3622d8be30f19307e60f8d9b08b6374a60fc45f08ca365a608c7010a812eee0a18585177612ba5f5c6170726163c33286010e1a1c043564be7811a42ec88c453980be14e488c4be3a00e48ea5ddc64922791fa612c8d828287001c681814302020e5c1c2861718f60a146518be3177641fc6048c1b0c7207140e1904b180a00ec1cb838d0cc2110424587f718222f9c90982af22760c343f48c230df2309a3f4c6610882147c8e98c1f0e1a496c60087e917d52eee60d81c50386412c1cb838d0c9619243238df317fa0abc029829917761c3c6134bbb97d6308c6048c050b1616142c78c110a7a1444276851f1775328e65181430b1635ec32484ca9af7328c0a181010c2e41fc6bd5143986e35946a887f718cd41fe23b866099470e141cb8c7b050a050c1c68ca308824694731c2af2425343e01780351875328e25d81c503860e141cb8c7b050a412c0a18cef19ea00d40308e630fea1ff48088775011a0964674870d0e2a490c6518d0e9cc7342c25d8cf50c72450a6f5c4ed0eb5371e677844919e935ee2c584ca9947469c89a8ca29ad318e48584cb3849e09646914c7b8202185c33b85f11b8d216e83f80ba88eb0d841824143820219940a184750c2e19da3d6c033005e30ca3c6c24f251d11d60038d028287001c0a18d02840722e42a588b4828719140808385072e0a143118dc6800f040400384750286128425c878d08c21154101478d9812111c602414388ea001c0e181c50f1a412c0a18be317f2303413b803904a2) (ReplayFast.packedGroup 6 0x2ad6030808d0ed61f8c00380791a16446467149358b160e341c9858f0daa1cfc38286ac90d7104c80390888e73162c39c80e9098918fe14886a6805b0044003802d126a341c04180110c7e001a353c64110d5035e1cb838d1cc500b600880070106341c3248ab517ce3004324804f009a014401680170022006468386170d4e035a416c08d0eda404491d46a780a2307c02f802d046a02343b6876b20221f8c88c8413009e341c30a8d3b0c7f185c33280cb0ced035e60f805f046a341c64b8d271b36035c8bb853924c61dac6d28da90fc6199430086a71b5a18fc41684c118d52b4e0ca8ad2956b341c0418011000e013c3f48ce3185601440168235186230cc636819501221db4808903f156a35cc9258d22956b00440038051009e00b46318d27234e2ad2631c23518c648fc69b8da898db366c6978d7f0c2a4a0a631c6152455311e62389ed02122812623c1110216278a619c58f0b0a00440038051009a144411a81bf22b228dc4ff81090222279c1af8a2e98630044003804d191130ae3248c0188f642825f3c64908ee42823f4c083088219248508d0681af06545f38d9a8107341c04187e91a06119c23080d697cf06140c38cc2905f07c4027802a8fd3340c0418d070d461fa401a80d68fd32f9c35187e9180212e46aa805f046a12e42608c71268620ba600cbe70d461fa411a8c2b2672300402d808d0ed61f8c8ed8d42985703446004be781061fa42049257009a1a8c5f38c9f0d3212e46564be7846a1fa404186a31a0e30ac3b6901117cd30ae32a808d0122016c0ca8c2b0982300634c8c009857016c6398c709803162c2c2858f269a41025c5c05f19c51fce3f98d068fd3020c68387e90fe700d42558cee8fd32e2c3f487f297cf1b9c06b4b8b846a2e2c3b68cd6971740445c5908119dd2e2e2558d06926b341c2c584a509851fce68384a51b691fa611a933481af12942558d968107001c041807901ae350c11a8007010601e406b8d070fd235243f98935005e1a646274935800e016411a808d0ed61f8c8ed8299046a18d48588dc28fe7001c02c8c471aba37e40178be681af020c25e8007010601e43f480d70fe636f46238d5d103f00bc61d47f3846a1fa404180d70fe618cc858802f26a51fce3f486a31b69035e5c58dd708aa36d2041c7e9046a341c06b80831b7a31b461e80a7005e351c92a876d0ef2341c31180070022084c13980ba8107001c02c82350106115431992370c66115411a8c2b0fe63002373c6070825020e0038059046a341c6238c77005e332c046876b0fc6020c668807d1aba0366320882c8107341c63b8c47000e332c3fb8df90cca016411a802f011a1dac3c09091014e035c31187e9004202140a08821010637fc32790bd103e0a44332858b0d1e131426886e90dce44ac06c47398cca1ce4347481f9a0e332c02c8235005e02343b587812339035e3f4800700b208d46838397071a070485f87ad1a9202343b6876b207e424440f840118620a44156822900fa035c6998c4718ee33440f4927b04ee029c3a985d71642053421840d78802001c02c82350f5a02343b58781212218cc2188d2b18c630cc65c80a701ae05340a989350e9d34ae0038059046a18cc68392750d46491c9aa8c40903f36f46bb881f1a5535266a484551997332c2278dd69a9336f46a3c46708c244fc6da4ccb88aa11242508d9e9967318c8a28d3a986308d451690bf057228aa608cc71199631046aa8c01005e029c14b9340980349546184bf9a0361ca25f5c80d0e511fa6003807b010208d43f48ca317d610dc51a4beba672119c25c87fd9aaa0a5c63847e9871a001c03d839701020ab451642359a0e08d43fe911317d60cbc0038081046a1ff45f5832f000e444c03c87e897d709741278d328fd31ff42c584cb0cca08d41c9858f22261fa412e824f1b7a31dc69980610c460cbc0038c470042004401780a7217a085410982f904e61ab48c1829101b61e0c3bc894c8fd309743f44235846a162c5fc832f000e2fd45f586471822300404080792142309e26884c498231c045f5cc11046a2fe41978bf5000e01f46008beb000e01fc2c5807709953046608823517ea192c600871122a130465fc832f000e004430b8215046a2fd4608871117d60d848a88397071a01e415882309823185c5fc832f000e004410a8021046a2fd40f88397071a0e4c2c7833b180201e411882b10cca180435d86ac9803090c6a4432f809e0cba5fcc235184e2fe411a824d18223002613c24f19661c446a34c118e22309a5f1d18520ad206602a91208ffb08d45fa432f8c460a0c1094235865e338c0398235000e1ff46c1432f846a090467442358b16163c11a8185035206b40d1832f182207cc89c8be30a8244dc40c885120fe32d467a8cff191233bc68a806b1bd520660f98be3034606b40d481c3038a110404b8df3005644ec204830d196a33d4644806b19de33fc2908818a26f192c1b3913a982308d40d181ad0b16163c8e39137182244328e3d137065e08d438081a3035a06a40c291e5196a338c67a8cff191233bc68a8069088a37aa197c06f00e601d489b858b269508d62c58235065e01bc039807500e232f4122934e865f08d40e181c1000e011404f8df30ffa4cdc65a817b02f20cbc8e35337a66e1cf465c825119a11ff614187fca69f)) (q (ReplayFast.packedGroup 6 0x1b1c0a0854098833ec40e980ad204530f609781d488eb0b34098847498730e9c393885d1f7621a40ee8c3785364b82619c3d70e6530c61d987971f7e3f4c95c91a2985f0424616c3b31fa530ae2d183e50e7d308e26984c8983f3eec43481db062e1cca0f3c3e701d6079a60dc1310d82144a608d115095d30361678ad6981320942dc4c058dbe0cea600cc45188616420e3c1c703b5003e0538037001d2ff60a381da96830f445a04be78b7241843994bbb8a963f7a5d0c5b107d61cfa5c5c57f0b0e2d9e36092c895af0abc15880ad256125de1dd929f060525d634386db0e7525ce26984b2926b1b7439d492f80aa43ac966486b8d02180241dc3b3039120e61f5910a894f129c2c84325806a181c41d86330c0e43bc01a883f107a404484884150a9a0cb2191c32506ee0c8a417c0330c1220ea416c4791e6d1ff6311828104251fce808903f232d1fa603988388f5b44342d3861b0a8a1dc62cc90488ea7186c2388081084e213c39cc59921b5178603880f7033a05fa11ac1c3038a20ba0a1c07f0a76050a0c1c07f028714cc0c1408386260892016c02d01062fd2067ccef19fe111467a4083a36a08d40e181c50106033c0f988850055033e8da81c5037e020c00380cf04e6341c255886b0286110411a81c10bc243745dd82910ea618fc3b845e18106001c8da8d0710d607141cb81c3071a0ab42f08c9b1122225401545e1846a050c2208d07236a020c00384a5095607140df80cf04e61ce431f847f0f5a367a041c143010608d42c5858f00ea01cc04a806f00e214fc1c68397055a070451689e7142a28e40a387f2828708d404185e1000e0e34039839700de0ab4516814300ea341c65187e914691fce65e829718b51fa683f84a10ffa11342318db8828717840038d0721ca01d40a14739838a06fc0678273046a18fc3f945e1a36a178404e463f8c2a1ce22f0cd07094a329a06bc6150082035a041c0830bc246d403a847d1be610fc2b5809a890f051465a4083805a2fd431f8d07236a020c2438007095620b400382351a0e21ac3f4482d9ba636d42238d96890f3794041c63f090e020c6838397071a1284252800700e601bc156882d00de317a416c073227a485c671463f8106340a243c083046a162c22085e1090e12348da882d1b7a18fc6ae84c50b162f9c261463f925e07140e0806d1e8631dc31f80ec925f01cc0378d5d1e8631da416c92f105921ae0df81c510d524be56b8d0690d70a0c067482d9922110411a87e88fe7364c6a68f4318d51fa60df81c5019e09cc3d686070e7247023d6c6a31b2d1dc66c986a71a991d4e2c585850b1e441c68f86a780da1a9a39cc04110d5035e8d382e92419020e016808309222fd2041cd070c2e36c4683861724ca341c11a83970b160e341c9858f055e020c2f0806f00e24ce485086470e2a1d0c19c854701ad17860168bf48423010430a90888107341c00384ab005a08d425280828287162c03784ca81af07045918b6b16ce336c5b1408381ae0e5c1c682af000e020c99c804503860714496892f0055020e6048c0d183630145fe844323b100b66838083005a110430b9265028630bc683802d028612846e341438fd200b60168d07010608d41cb81c3071a071410885e10286102492b847709760ab425c933912ea00ac02c807f094a0e341cb82ad267225cc4bb8393011a1db43b587e30f021ce488c8c3718ce32f46b787530e220cdc5d547398b1616142c78c4f1aca41049368cd4842308440a1c14319e9084639c802d046a341c204925709561eb41088b8b19de102492b81c5038600ac0f887f3006a02343b587e3223213043b84211881200b492b821100be016c6334211871a10240169257072e0ab40e281c30f5a00ac39c8d07095608d44168c6b04223532416c1f11a0e12ac204802d24ae08d401a808d0eda1dac80887e30fe648ec2098c9b24f11eb639c80831a0e12ac204802d24ae08d41cb838d00b201ec15687ad065e20b23d6c01f0c92102430b87ac905b1dc434d8d971bba00d49a147719a761dc46d247f39a3e35343b8c03310591ce611a802d0286001c39c8059004236d492b807f00f6304239cc007003e00840168d070106185c1cb838d0e721dc4324925700f60ab452b93390f5b199434789350c011dc60a180831a0e43943d64739a11a001c02c8143010608d46838471187a00bc046876b0fc61eb4322877100f201dc6a88cc71b9e1ce48998dca8f5b1a6c6e14143810608d4683842900c2050c01780310bc21fcc0038d0f0f5a30b4620912d2486310c61c819901221dac848912518a6191c34d8c4f0e72315a3f9c7f30285178625084a51a1d050e68385e1094a050c2f084291a0e020c30b82350b16199433b84a5095609cc1418ba1098a2f9c03090b718f52f9e0e281c1055601e40764ba180c22e846934ab5804243222f0c007010610a460085e10ee201dc03c8061046a02343b5909100c212f461d842d211a32f429084851ab11dc62c58c268ea7029c93545e180c208d40468771209a1dac84887e30eda001c200802d1a0e020c30b83970b160e342c2858f156a0ac45f3864b00fa42c42eb85e10c72313c8208cd524f6029c6598753042a03bc11882db18460c340c683589803341c04190e500c208d4046876b0fc6185c55a8db117cf10a48a1933924f9) (ReplayFast.packedGroup 6 0x1a16342868b0c010c6626d855d0b321064287426190d2098433c92e084c30f3c0dd8fbb10d2077418c80d10fa20984158416b82e205ac01553418b323f0218cc3d118660c640ed4d4d8e423532138c0b104e141fe2ce83bd20fd4cf627185909ba71e8c6a4c7930335335663583bd037e16748f0881d19aa374c6a45339837e16747f041318d82166c098533790ba1ca28a8c3d71f7621a48a853358602189c18251c18b5e47028c2c3bd025a4614183533380fe05fa6b2c2cd1ac904c60988fc0a653187c7fe531980ee05e27e0c55f1f814ba63a392e8a1d3437400890e8a62716642564fb787ba3eda980c43b09854bee2d78fc88eab1d5404752f587ba3fb2395c79d0e5549d62c685830a213d4693a8f511c454b8e3df83eea5bb4564265415f82be43f2968c3a5253f04247e94ecb847e3b2a0b2c16521c50bc61dd82f1253d48ee1dd820724754b26327868e9ea309741218f50a58b42cc87e4df389c21b5c35d8df2a2e30f5c8b892e0a57b15ac2a14e4b888e392a7dcc3d71f714ae62608542a56338e41228e56a5470b3419b529f84fe0e7294ec1e300ee3f0a2c3c58703c54a5685981dea523300c12d8c16a0ef41dc86e828aa51b10d49405283808a026a902d2051c714a062d384c283ab166c0ea527d9b22380c12f8c28a4f701bc4358098a4f301bc04e886b802603b23a0c5ad12ea21ac3a04eb587ae325c0a991709c3f387c12982471d69387e710823b1c3d49d693a8249048e38aa93aced104be3882179c2f3073949ce2b5920aa4db03fc0d9526b9ea638e41298f3282b316bc0f181591f85499e16686df0671498e038817ea26f0ecc89b52578d8e1cda7dcc267055a3fe406886791f72077292ac20912ed493e039913a9f733ee497046ed87d21bb25d0c6df1741492e2758f6aa48f152438c523b818e0a127efc54d1fbd48ae0a28320a42f05040f15211a58a405c9738f90a41b3fac29f520ba5ea405c117807d0a854816719823f1cad46d6166912b05521c848da51f9878a0d341f7432382921b2c19151db874e1c9a8e3c6ef0e8547061c482cf21663f0a8dac2cd05520f84391822aa34f15ac0b181b0a33f169c428519d8d8204ac18346ed8d121a0c376415982b242ca8cdc4350929465e363916c906f0fac2d88836a31b01bc03b81aea30b013c0e651839b2e21ca8bbc435098d45d68ac8542981b0e241c88c0ca2e33ee40ed515198664a440ed51478b0212d26ebc1f71bad44861e59120a0634b8481881dca287058c0f3513f9a36347415451399fee20ea6f2c68d1bc944de7df8797077630c441d872921db0e4487651358ad60cf482b9152a2671c8c135839ca2570eec10486bf0605448642e8867223b307c6cb511582460eec87d511382be467a885c06f013943ee06681cca1db02d4335828aa1cf1e5c7e950e584121afc18350c98dbe36c285fc159258542ce07390e681d303a48ba4fd583860b3c7ea505b8766416c7e940e58cbe1afc38c40df81ca037a846c207024e0c1a840cf591d5a0c4c7b8507f825a4c6282dcff7234541262d88fc8a083046c096802aa04705840f3501b98a6145241bc83700f246ba69dc5671a75106e35f865f0412106a7e7c4e70b213f2e3278e6380fa416220dc675083537fe1c883830605037e06f802a9bf3078c7f1817e9be70b443564deb86060c1402982129bcb0fa46d8826701d6079c81682b29bbb1b748c64dd7859e00aa376c3bb1faa3fa416886008dd31bb43744dd3823600aa295c4d70a55373e1578dc70561372e2c292390965371e03c913a9a9b0b441ce43099a9a0c226e1c209051136f68a4906c9b7301cc1174db5883215c428a4db18b620fac3a14dad8d1218026d4c6c11a851ba637486009abb16646ae4c418b3631026d2c4d10961350e2b78d429b3f1b7c8b64d9b878a3f3a6cbc76907dd364e8d180ff0d5e14526c1c57125f535fe05a8d7789a241c26b9c4d1096535be1df80cd051535961f1839c8cd309ac3344d5d883212b2635c3bd18d535660a981da83ab0eec09880cd03a9355609585149aa315bc0988d428837106c315422b8c021b8c11583389a9b0e4414646e38db21b8c3004503859a140a6a4c3bd1f61351e06884cd23dd350e20c85149a7710d42a14d37849e49ea699c03d24c534be31a90b2864b111c1924d2b891e36c2569c45f15a514e612185389a4f017c99e4d23837e4ca268fc3a72665343e02f92809a17114c8a34d0784a249d2671c0412409336e30a921099af111c88e4cd580263f2a23ac6c108e933461ea92d09837166c60d475398ae1d4a665c60526751e36019878c998f01849394cc387ca4b8a65ec4e3260132e626d931298d300c46344cb3877a4af2656c3ab2545329e01e9266994700e491d4c9f807e482a0dec06522e103d60de80f484cb07b4132478788061e1a24ec40309391d8620187609937062487d4c9787a24a52611c5a118452e2e2b98b8a92eb16b44ba49738b2a25ca416c07510593246020923a991301b493e4c7b80fe4d2263bc45f226931ce01f91a698e3067c96e4c6d80e24a32635c59b2539319e02a919a98c701fc9274c5f848a416a410c06b104120760df881c98b70ee40e841e78b5e079a62bc40924ad314e02b91f890a302044284c4f80ae43b2621c3d71f7621a46214c4587ba4c72621cc3303b6)))) (q (q (q (ReplayFast.packedGroup 6 0x3aba803d007082d50be7d58f791e963e34172804124fe111491f8f990f5e14ec8268eb103220d6aa16cfa509d63e327a0cf41088a3ceaa15c3d906ca0fd2a14c145079e4c52a13c82726f71e5c7df883b23a602d49bd50b5985a42d40ed5425995a42d45fe539785964e5a959c2cd06be4aca606c2d10d0a30323ebc2630fae334227bd2d30d6a13daa11c3ab1fa54fe603c9054a69b4fe4263526787aa2f9a85fc36124cd360e2cd8d82905f095c4174d518d823542685c0331a15139608c90be88eb0ef423a40e381c64d3216bc2d709c94d2e1cb802d0cd60e1414541d98376076256bd34b15ad052e031814aa5fb0e9c97e4b7982822de2423c3ff108d30e61ea8c3895972b2c5e7855515912b2e2ab8553159550561d29414a843160c2564d1f878a347a30cc61924a9418e83185b8a83f14cca074e1f9c3e388c1278eb6a83b1434180541b87621c9a8a9c16922a5406e09586c1203646725f5cbeb0b71505ea0b89c70a962712a0cc9c71332273475a8918a33b0db48ce54178a9e154c4e85415a5c607227e7c1171f9d504e1e48bfca13301f48704bb7879242625d9cba9176e3ad45d954118b4e14faa07c07f087d1e7e3cf85baa81b1954300540ba2a221729fcd1ef087d4fd69fa89f30aa22a1a9edd3f927b5502651b855513cd501e2f3843e96d72dac15b8b5ea80b0e241bf8302a80703e409b53fb83e24feaa00c51f08554fd62ab93f4a7ff162426151ab89be46aa6b2c1c11ac90c26065830909614f6e9ed89f2a5234a4412c825d1b094ff61d281c8a7f707d414353f98aae154c4fa53f780c2335a9fac54f13ed4866335802c9f9f138c90c4f2f9e5e2b2c2a88bd49e5f15542a58acc8613015c1844e3593ca155451142cf859e0e541688fce9baf0ef46eb8305060607c48204e319e5e38d411c8e309e5f093c1218f2ea7e7167425653f1874e4cfa8d5c2cf23554a263119288a4330b3c90c42ff98a6144417f850e81db004c00880eca7df28d453d82bb14ad4fb62d68db107d614ec0f153eb86860fba8e4c1a9034647229f4c07527cf012404e479f8f3e076a98ad31503b54f96024910aa3771c7c16691ba810701a404153e3824e045c85943098776014402a8308a7b32c8450f53d7822e049c07452a382c615a429f4b5780ee01e49514b29a7b229549eb8b2916ad285650c8a1f0576285268fc34d1a3d4f861e485bb0f3e0772594c2b514652c865948b23056e2c82594c2bb05822ca29efc3c9262d4f761ab834d14614f669ec8a3f058228b29edc55515094f6615b82bb14554f5e15a8a44a6cf0074008813c8d731ae49b353d587a62ff29e8d3d5252e4f429eaca3b058629329e9c573204206da9e8ca3b057a29729e7cff10e514f3616593988f470f3c3d14cb98b3632e2435c06f10d6026a98cc02326314f2e2cd8510a793031c09081cca78f068c0f153c580920262011c023003a03b28d7c6250d89371e1f58dc7235d4f0e16592c7879e4b1a9ddc59d02424eea90bc5af242d4f0636092b28e63098c39853bf82ce01bc0da50fb877e43ea61ec59b077e031c61e53bd87ba47a239bc3d10e6d4e061f0938085df0e8417753bb8192073a9dcc161036105d60ba81e6a76f0e9c39446d78dae138429e415fa166057c01547a38f461f1c91553b5a06221729ccc26307521d628dfc3b9237d48ae165834924554cbe7fe866527310c7e16583c526e24cbc18f53b39f7a4dc29d8c2a50f414ebe75b9377a6ee3f4a9d6c3e50b5a4e9c3408742a72b1b749ca53ab8dbe1d0a190c34906414ea63358288a74f16b430086e90d0e1d0a355cff50fb90b6635584e305b14dfe1ed83b726fd4e961eb8dbca7470b5419c518385960bb2356c3cb2305139627286aca74321cc39a50319f7621a481852a18d6a042c95053799fa6468c07f9378a73f4dcc7fb92d290e70ecc439539d86a64b8c656487390da21cc6cbc2a51b2d4b061ee92c0a73705ac94a53998bce1a3a9cbc14921ad4e562af9116a7270f741db83f8a7231bbc8b6419b828e066a422c4530c8221128e3c3e5238d4e3e3248600a71b1d1c39f53798d5e3f02985c3e50dbe1d1c9854d499a921e62152c3b326f109c615282708e630f3433d8730a1af0f4436590d7192d4e2e33c86c70e5d4e2611482aca70f099c7f38287009e4e1630e8214a1a31ae48685383809208529c0cfbb10d245441c89030a6ff099c7fa886d0f4240c289ac6e502d244d29bec6930e514dee33584b0a6f31e5c7df8fd305ce468a9bbc2e923454dd635e871ca6e70eac0888fd2a6e30f141f74ff587661e5c7df8ff4a0630f5c818536f808e04d26acc3cf1ab13fd641d8ff50e514db632386f0a3ff015c8ff536b8f321f0c17552c782a60c8496381daa6d3005400e8098a6cf1af4300472b87661cac41d4ecb9d963b7a9b2c40b080e143a6d6c04f009a0c02341c6831b594d8e182805306054d861eb81daa6bf0f5c0ee535d8b3212d29adc3b521954d66268928ca5bb4b741594e39849238e29abc0eb09894d562d880eb03ce1a348b693538992132c268853aa69f09b406180b2a41b169c906501d88324072106c61f0ced04b6096820d060d460e8c18734a69b09b4059534b83ea07cc15752a5a5c20f5c952534986024cd410953438c4619da39bc6cb0e6d1a2e16686bf0d7608aa137c72304dd) (ReplayFast.packedGroup 6 0x38225e7cdc1094236da5e3cde9094237525e0c6070c0a36aa5dfc27921112c5603993e6935b181c22390ee8da3147c31e86d092ef01ac293843290bf436c428484d8cf6419237fc3b10ce22fe2376c71f0dd9087e10f86fe90931e5c7df87d9106704fc8d147ef87d64ba23e6c109185a402ca2347cb87be4e32102c03d0c2608122eed1f70a4217742ad86b71092204a3dcc071008e145a3d5c7ab247d099618983590f9609943f185da84cb1f343e588490fc609923dac5dd0d6d1d7e0de894d0ef61ee23a7c7b522611c9622080690dff191c330435b84f22d4a11ec06f013507a6019823c83b3063c290855a81e3017c121808c81bb1904862406981ba186c30b861d0e021bd437c80690f9a40fc0788f791e963e340f48faa81e31be437a87010c06187430b861b043e03740ec80690f9a40fc07886ff06b63cea37fc4570e4903c60788f4106b611140208f6d247e3e6a1adcf6b1f1e0b9413c81fe81e33e342228f9880d301a40ec80dd043e186c30e86030e021bd437c8f411dee11140208f6d1f361fbc91f406983b203c406e821f0c36187432f87010dea191c37c910d0dca493c37f845700d221343af835a8dff14ec7b58f8f1e763aa437f8f5480d3076406e821f0c3a1be422b80690f520d6e1ad872581e63af425c86951e990d6e0ec865f01ba186c30b861d0e021bd437c8f4b285e0b141084069843e076422b87e306b6191c078910d0dca493c32f80dd28761c0437c80688dff064418982e506b101a629d86950dfe01a475984b91d591bfe7ac84b91ec501a629d80690dfe0c4c84084b91ef51bfe5ba82bf04410d6e3f1864701e24434372924f0cbe14ec06e861b0c2e187430187010dea1bfc37c8f791e964d9c7af8fab1d620b94132c6b70bba48920ecc6170dfe1be40ec82650d423e92132cfa51f3a12e434a8fa683b3076437c86ff1f29076637c86ff0c8e1bd4380865f0c3a186c06e80f11f1207643d487e30f5e41347d48f751e8e0b9402080a1030a20541ad830d057e493c6448f5a83b31be437f86f50e02187430b861b01ba3e240ec8f451ee63e8c0f4c041247d07667a380f384f20842078c61b0dfe1be40788f890df21bfc0788e550df21bfc380865f043e03c47ba80dd0c3a1bd401a84491e8e50c47d48815061a3aba078c0dd043e186c30b861d0cbe180c38086f50df203c472c845f1f1903c6078845308be3dac0cc8f831f1e3cec29d80331d522054186831322b23d52078c6711c66396c72484eb0422010480340dd843e186c30e865f0e02191c37f86f901ba03c47d0943308be1114a168e330dca08ec9358e4f010244ea078c6f90dfe03c4a1a80dc81e3037430d861d0df203c41268f3a81e303c433880dd043e186c30e865f0c061c0437a86470dfe1be422b84451f0e03cc372924f1eae3d94799853b105a12ec25c88331cca39b474f80691e9a00ec189829f0c76105c7f2822681e71114301910d2886217c7cd40f1843e186c30b861d0e02191c37c8f8d286e1114039913b1f321b9488640dd843e186c38086ff0df23dd47b5845f1c82087c37c86ff0dea1c0430b8f750c363dac222845707fe187432f860328923dc47b68f391ef23df425d853b221a20b40f480410cda19c43928e711d4612e43728e67082e018c0538f7b22b21f9c3a78f530f021d8407980f1053e037413281d890673cec7a784eb1e8d087ea1d861b0c2e187432f86030e021bd432386ff0df225dc10f8833135a2dc469f834b177d26b641986f90dfe191c37a87010cbe187430b861b287625dc10f89ad16ee0d147b58f791e7219c431f49ad8df21bfc32386f50e02197c30e86170c3650ec4bb82c7043d20ce37c86ff0c8e1bd4380865f0c3a185c30d943b12ee087c41982c716e120ce32f86df0df21bfc32386f50e02187430b861b287625dc10f86c710660b1c5c3483390660afc16282c716ca2d641df938690670f2c96a82c710e62bba10fc5eb0c061b1c5e0821f0dca1b7c5e88bd310662d141eb8c3310da21c43cb8fbf0f4a4b4c5fe8bcf1592145409280ff185a2c52419cb7b0bde17b44198355159205840f393ee90670f8c7ba8f7d1ef23ce4925867105d22f3c5cb8e890b32143c25a80f9018a01349cd421f935e2dec5e089ad0d8e2f1c1a382cb1eea3dac7be8f791e72492c358866d179e32442cc87e70a1e20cc26d821f0de22f447a98dc7258e2d124bbc603288a51045e38b7b05b634fc1a78ac9233a2f3c9b3867112ee2e5aa20cb7b0dca0b345e8912b06062e5ca2086711f4a3e64a1b8521205a3ac269fcf6b1ef23ce433880411a7d51269258f74a88f152c2dc5445858a0b1c4bb8b58a86b1874a1a4eaf9f2a14ec8ac8eaf06263d6a925d24b1ef9510e30d861d1e8e3cec7a0845f221a38caa20c37f070214ec4288336a87f03fc28a543d8b7641846194fa19f423922a16d42d1c6608ec720542da4d6392442884451c9d4d9ea168faaa5e34d9c978543b8df21c040514f65808208eca1d8f650fdf1ec427587ef082d50ee102823b05ca3d927abcf411eae08ec7b65001a002156aa1cc5990a1d217e02084eb05ca217a7d0cf3b04a63daa7c3cebd1f0e3e84a1c804109d6217e42f8416a8733af47d082e51ee150de7bc8f4b04763d7aa19cf7528663d1aa1ac24d1e8d50ce1298e54a86311240c68f950a76)) (q (ReplayFast.packedGroup 6 0x1564a1e81568b6b06448fb4225809e1c043e786f70d2e16d46ce8d8104b636046f886050c6646a441f883d20221f8c8488f3318b2329460982251ab640b49118cce844b01b48a5822501ba333c397c30d0a3217822dac72f0b6a12343e785dd24fa1bdc34b86050c66013c32d883d21222d94030917896cb16d4397848d18511cbe2da848d0d2e1f3c38086fb1b5e1cbc9fb8c248b6b1a5c3e78701099a013c38f8d1d0b9616d437d872f84b636322dacb87170a16d4412882710d23efc399872f06e61a4439446f78e022d9437b8d1098b318cc66346f78e021bda5e5d0910e461c8449c86010ca6431c6a746f78dee345a5b2cdf11bde1bcc6fa47cf8e02345c38187010f9e37c2410d0cd18e51f3e37e8df48e9f2e0435a8b708353012417b81a926d204ea380c63d009e1c043a787cf16ca36746d387070e262f046ba809323aa096c4104b658e9e2d943898d0096cb1f3c3a78701070e0e3c38f8d0d16ca172c55ac3f50e991f3e268874f0d8e1774214804f0b120e3c1ca858d1b42379c3898d85156a1f3c669854706762f2a55ac63d182e00d455a4be98672091c8454ab5956a305a410c65b107a424441040939a9e024c6ba4b658c0e013c6c0825b135a20f484880931ab64754410409380da024a55ad29121612086027882122f201840338c7517d231743e7c049091a421a3a7c7010bba380c7088db30e9e1a7c705474f8c0e013c391832f26863164139803b08261fac3bd894d097a3202380c6990d2d1bd602992408d2f34142eec69709161d3c2ee861d0e461c840f8865d0c021624214858d0d8e14f445c851f0a4e333c442824304b2356c8978d808bbb1a5c245874f0c3a013c391872103e219743008ab500324e142ee8daf0e022d946ba45dd85b600d43e786f50e021774816888516ca090c6a545dd8bba2d9612c88848bbb362c6c08cc10c2213ac0c785dc8f9f0b6c0308df116ca44ec18683611b1a09640cc83590f9e023a5b2cd6d04862212518cb870cf62d9234bc61d24ca34341cc86970c3a49941c7905d0c960abc3a7804f19ca0a649fc8b65048633923a7c74f09a218740278399071e49948d28c1d17fe0abc14c8b650482300c3888c288e9f18742148589091e49949f284ca8d2f1624214861d24ca132a089c113089e11246cc4113981e110c603404f8d2e28c48ff8441249a044c027874f225a33dc5fb84531a0128c6089804f19ee2fdc2248cf0905b160c257832f09591d3e1c38583072a163436093470a251a5e682804f022633dc22a8bf6835742ac60784551b6d044e027844100921a5c0d5938523fe044c6df8e33014201cc0388cc91aa60e3c1ca81ad0e9e35e2089c1ab23fe01249c2869700de01c40398441014233c41c78399055a111c2228c791abe379c14b81ad022506ae22080a10d2e01bc2c48021009e1c8c39081f1035620b46df861d19421802416c69700e2013c66480731aa60e3c1ca874f1af206b4666474f868609241898337146106ae34b818505b601c4039882d08a2111c6ab83431a7e1d3c1c38395199e06ac6624d3f870e0e546ad8d4f035706ac69f474f862609243a74d57870e0e5466681ad035635d469fd1110609333602784410b0616347198e71249a0fec909482d8d2e01bc2c4804f105a3414650c6450995044e6698d5f071e0e540898d84905b0e3c1cc869700de01cc15680210e461c840f8860104123fb4594469788824f9a328c583095d18d6231844b1b7d14166dd8de7089a2f1a027c441009e4fa431a404f809e3aa42828da105073aa41418c528a0b013c220846708d20e1c1ca865123fe358c926864d0d3237b47338505060a1c4c70846519b3212e469f4635809e301c6b1864d183a3aa460b8697181e17967568c52809f07c439087230812013c300864d1e8e118422093e90a631a6460e4227983a2ffc1cc838f055e0914328420f8d3237b2027cf4708b21174230840d08820e3c1ca8627009e303c7368de1009201d404f908722b606b46668ca1189635f464d8d56809f189c311860707fe0e3c1ca84bb009e016403f808100ea2fc45ff8c13183230845f4863509723074331829f041e309438183370a61083e0f586a5063617943de8226809f188c2068583041e013c25a420f8bce12ec311843f17ee10241cc838703e220b404f80b3051600ac7e7820e9e8f3414754c1f10c3a3aa2328c29916c514c6390871f0ca214c2625d15918962142706c4b91c193d163918721081250327a0c51f21293cee8ae808e8de31c8438f8653066a1bc279cc05324a13cce2238c729d671a8c34f8c0f09423062758cc0f08c6304a757c4b91b4d3ab61cc83870946128414542839ac619346fd8ead18920a0c34a8df69d5b358c3268dfb07320e1c05a828b09421a6c6ec4ea98e461c84204938e9d4700bc0464e9f8e461c7c34782910d4d14c629886f09d131b2c6c68d6d06263372736ce6d1b3a11646ea4e719b0211446bc4e6d88ba118c6cc4e678c52319a6efc6991bbd3996370853c9cb733dc2288d009cb3396422684591b2939666db84471b3138ce719844708a23672719cdbb08ba3652704c4a11c11371e8638dcc9ac71c8c39081f1080e18a43004bd388121c8c39081f117a61804316864d235a34fe34c8da699131a647034bd38c46189c5e986350d3e358a5e9c69f2352) (ReplayFast.packedGroup 6 0x346c2e585bf0b8a34747f0472b880e4c8c257866b0e0302d437bd13923a51b9e2038ef68da3101c20585990a1e4c4c25786af0cd602d4395432989e2105a193c329064d1a5e03991548c8f016c233808c8c8b0174019818d04a6023a313c4f118e60b9c80945e587623f622eec3b9188115662ac8e910a463c022acc5210a3e3a6a277c4ef1cf613ac74144ef89de13b477944998ae6145218dc31b09323c1c2288ef88933118c2258efc88fb09441268ede86373c143518f0c8507010420a422780ae001462b925c800b001467d85e50001001635180050002089c2448d04844f00147a3800123fe015c9268283099a162418d812b044d0c6e1c383950d820c12141c4cd000249340028f470c52015c2c4858d07f61bd48b481ad044f429404f404f984a0c541134005800a00046b186a3050636fc322869b1b89001621484cd0e46000420387210c5200140008d63009e3acc34d8c170c8a3072027c6a1009e1a8c34d84991c0e359c18d832f103e11f224cc0011ac6013c3228df71abe0cbc40f8c4888fb4764628431b8486359a000c001099a20b217cc58921490bde03a847d2332027c84381ad0675024e0d6809e8003000467d809305f2126417b8dbf0d2a0c6a17bc61d1d520bdc605449985f233ec00084991b7e15643888dd08ab300042688d790c3a013c391872103e215643008259127115666bc838f072a191c3258dcd17d2354a24ccea91a0a0be617c849919f514c603892068933000467b831b8972343217cccfb0d22024e00080931b2a37041978c3f00760be46df831b0d3237121acc83f20221b9a18dc31b18164a24139832f187e00ec17c8dbf0c0e013c37387eb20221dec41f894d18de47546a9824524dd0c6e1978c3f00760be46df8623009e1c8412e86991b8a0c6c6a986e70da603c218dc88526a10be61978c3f0c46013c391934304e60bdc60582f91aa613448d242f98486017c078876d0ed61de43f1894d223231bc25e8dc485ef013c1cc838f0e3e123c69592651aa637141578a31048237443888d788127013c391872103e2102475480931b4237dc197862318923d14300803b1abe18b43268dfb05320bdc60b847927d10bde121805f246603c2049c4b90125076684f8fff20f1024e1cc838f03b2024c112c24519c9076602781f103b232243118f4517a5076641e87e303e21a6470386231e8a359c62f84bb18f906a61cc838f0127409482b400980ce45e2000c0011059001685e93fe8003013c11280010d2e18cc002925b19e241e48c5883d212245cc6428009196240b48638c92801318cc7a040058d2e18cc00082250a921774214804f0e42160c38f858d03e2143c5e080931b56196c41e8841212241348b98cc5001213bc64c80050932301c3a79141065a0b6c17b8daf0a3215346ba8bcb06b2179c79e40099b5615242c685830a1e013c1c38395170212640248005193247d40048d7481271a5c0008225064a18cc027809309d613b46108caf000a41e466c883d212245ca049c6970002013c319903b19ad002618282e716e5000611285490bba10a40278721000212640048da1182e0184049862724b649d465486c515a6065427682f903661d6c6c28e01048e40b46af40938bba00246d08001182e00d4112804f1bfa13ac63b87e70fda1fc484890370eea45040ec8e0119a640b46af8d0f1b0a1bf470140098002002412e8c0680131774112854900021c8494880090c4e496c17c92750d8900262ee8225000215242148499009e1c842c1858d0a1e0024311825d184213ac12289c517fe4d44298400980021a7c12e8c1880031774000925b07f63414049800904b63252049c5dd00020fec3808d048013013c2ee822500020fec68286330fca1f9c848800901261bcc6c840939e823632004c04f0bba0894024800124420b6c68287e50fce42443f6878b032e457c0049178800317740008d04800b01c40ce93c4800308942a4858d0b06143c024804f0c662f040008dab012645cc66c91f500020012049c04f0fea404464f8caf0352001612d8d8a80030014000809306361bf41228d70863708940278633048a352c6a784eb0b69024e002809302af33941248cea8127024c1228cbe812701248fa4001800a2f0411285490b1a160c287804f02ae000427584ef1b5e331464c809303463ce2000c00502ae089402485dd248e1b4400091f51989000628f804f0636204c40890112122427c000912486370c6c2ac46d1848a35b22acc049009e1bdc2ad431b80b201bc0388c5d1a5e32fa0abc589085208942a4858d0a7a18cc2c1850f0092013c1c7839503e20504290917306821fe440d815709d647dc4e88559179a051400e92c5169d055e6d78d4f0d4a0c6c3684005844a18cc2a4858d0b06143c0278073000a055c8b987f91036156427584ef1b5e326435286d1061a0c5c9278d750bce1bd22acc049009e1bdc8fb4157844a15242c685830a1e2f0400280730092013c0ab91f519ba331427585590def061404c45598a3e40e43ad4157844a15242c685830a1e00142ee8718800b18cc112804f232a40b400291730ab10016329924f061a16342148589044a1524816853f232a1b1c266804f0e3e1fd43fc90110f1e40dc37b806b0e0213ac84f800502ad1c0612d8d748def40b48ca855984b633020abc52117c2))) (q (q (ReplayFast.packedGroup 6 0x173c06791e113111b9e78a8ef709da3a1a067c5c906361b9c18d881311de0c6c473836f105a3fbc067482d8636239c2fd85ed0032101c10988eb203619dc33888f91de23c3c7708f211d8613ac12a8f1d0e0a3c5a409c5fb0bda101c268881327e51b9e3c789851f9a23d22e4c82d074e16142e7840708161b9c4c68989063617244778d830406209c7df87290cd619c44a9859d019a12d2373c6e711da0e9c18d88db11ce0d449b883ef267e23cc1e588e3209223fa373c5850b9e101c20589c90636172447b86e7112a271447dc8271f7e4b4a476c3a7105a236c47685c9080e102c6c182c7127a4b4c406820291db16144c6894306a24dc41f7933f134a0f2c490904913c1236e41685850b9e101c20587dd1f7e105c46d89c9131a360c96989d291b7105c3f087d90fba3efc2e4840b23b61abc80c8203840616e2416c5c90636161420388db11fa23ec41687dd0fc23efc3ec91db0b721abc2a58d5511f120b646d831b11ce0e9c416834b26e1236e1b6840b183623b446d86af00324c242f69115042523b62c288be91b717241d391db10ca219c3ec8769105a4dc41a58941288e24f244ad4170b7120b61b6831b105a228444a82c711cd225616683ed003206fc1de812319660c049a493b90d5e00141548a1518722252450c31b10fa0b342fa85ed004200640df83bd02460c040029201118a21061f290be905b172418d85850b9e17b400c8407081626644d288f31346360c091899f0a9616e44138fbf23b61abc42045c98812454c45085c7074e0c6c2e785ed0032101c20585c9139a23fc6c1894913ae0d2c9b887dd1f7e476c96986af13260db446d45c9905a17241a2834b126517261d385c8905b171c1d383ed063616141b6882d23b61abc47693710fb621a496a86c70e9a1c5a476c3a7063620b48ed86af06960db42f6801911ce236e0918841a61243ec109482d8812454c2e3885d10ce1da44168841069625241e288690812102c60f92d50d8e14f4879857f1f9a238a420c8691f7610248a985c706da23cc4d5812325aa469c36389110a8605047d6482da6e20fbc1e589aa8b934dc43ed886925aa1b1c2e4478f8b3a1e3a2c2c5950b09207e44092e11189204e3cd86768fdb0c6c47b47cf87ba497a3cfc1630a7d1e3e18d88f48eb70f6c85446e7824a4f2a2e7c6e70eb611442e784410bea17b420386611ddd1d6e20385cf08123ba22e7c6e7088a117420488111df9165e2cb85ce8c1f183c5df46e78bda11042fa8661080e3bb437384471e191b9e2048efa8da318f44bb45cd8b5a1f2a2e4c409081647b22e3c5a90dcd170e1e7879e8b17449c77244f58b3a105e18d887c819f0af447640018b2a0c6c067841709a613d400085750b0b134c83e4001819e23dc2cb8001081233dc3f6907c8003033c2e285fb0bea1024203840b0b4216440008ce127fe131434782ab19ca08e474f44f5819e105c2058d1d0ba615d447b859708f913c62ca932289ab16846c3447d8b42164220bc1bf11ee13542c585850b99033e2048407019d0c6e204840709ea105c067c47d09e20c6c0678cf5088616fa278c40919ee111c4088d04863713c420585c3063617042e3859086371024408831a8b87102c2e185c90b2113c623e84091e061e3c22285bf1e2911f63688409080e33c477b8ee919de112c3f68eec882f13d422085f50bda10240108019080e1f3c408913d082e33c47748eef08aa11447128eed09e21d6c2de88270f2e3efc61691a3006e204c0c281ad034a3b647478c9b1d9a48049278eb9061a11f440a48138042006404f475b882e101c2048ee909ea204477784511dda115471284410042006404f8407035a3b6412d894289e3105c20384091dd213d43e788111dde11443ad441789ea1f3c2788445082e02d43adc83b0f2e1d6a20bc4f509e2111c3e788110882111478684491c56204c76f80210032397c01d915b210e026c7408e97030a03bc20b875b904e16f445f44178eb60a948098fbf0eb6468c30884169027008400c809289e313d4220840910223bf478184611c4e117477d84090042006438987071db63bfc04f915b0ae639f4278825b1279204622085f50bda19823e7c4f50812101c3c787cf0e1e2044774844b1dd9204622b84431df51f3e20484070f9e3ba42268eee8f9f110c22c8efc8f1f10242038ef708863c0a395c4611c9515be0f681ef0eb113d627a856f117d16fe2df8cf919f61fb4785456f8ade22ba373c4090816305227ac4f50b7622bc20388270f2e3efc41d91d3016a19ac6d246d18da21b9c20385c30b9233c46778fe08da3101c775456f89aa1f3a27ac8af07661b44395878f0a92159c2ba85790ade276c46d89d309b213d23f6c5c70b823f8227ad29f02121e6440384f48f1f1b442a4878f21351cae45786d1099a101c3f688110e56509c2a485b8902313343e7472b93a6166439547ed915e1b442a4875b104e1fb42dc88be8fdb15d436847e587960fba3e7c5950e551b4626686d10e56165445f46d1899a101ca1384cd0b721f3c36882028f9f1334204840b0f9e1cac2bf853d0dba23123e7c4cd080e1f9445a87cf0f2e3efc6c98c2c8fcb1f941d987971f7e20ca3f2c4cd0f9f21b420590f527164a323c7c4cd080e4dea3c5cff723a51d6e3cb8fbf185a13c48d145c58e3e168c7f045bf8b96) (ReplayFast.packedGroup 6 0x3e607c8fe306fe3ec226ac3531271105e259892f095d102600083e104ce0b341548fd5038a4d2c6d6802b16ae4e2218dce8d1c46061c73c40299e5e00a211ac001046a001a101cbef000642c2067c01521fd00a65eb8bdb0a9a2b3a012c0251c56090c768402584ba0914710400192660002010d311104900661af921e8003105c00c88250052000445f8021063623dc47785bb0bea080a00cc409004222a4012886925aa1b1c7dd80cf1f5a050495e83cb00321cd4014841728320d9c33d938112f1105e46d8020819f00a400c802111b62462014c0010fad009601088db0042006449389cd0b9e15ac4ef8549000222fc45483c90ae64c540a989ab06ce16e44138fbf1142204a00cc019115217240104019882e008406785490042000445f8025003216e4412882710d23efc2bc878f0042000445f80250f3e23ac4e389cd1f9a325c2bf8fc91331008601088bf0b0a16fc01088bf00521352010c021058e2212010c8770a920c6c00c88d511ea15442aa8025137626dc0988949130a1abc1d6872710ba21947dd87d90b7600a420484cd0042130a43bc8771153006445440218b4e16bc010487790ee0094462492b8d8e2eea43bc3cb10ee0e9c2dc88310ed20fbc1ab8884924346dc413491587422482010c01911aa270448a8021137524861a983ee91031a545fc484da7be0a6c83147d780321e3e3a6878e89ab133426a45f58052102426692808bdb0e943f2401980321e6c20b411387b2044a27ac35d20a1102e1ea884c880f0f6c7fc429f9daa3c8c14f8e68842f4814440825d1e91006600c85f484270ebc94f411386ba48d200cc1130002084c00c84f5267222fc26889210b4e15ec2e7402187ae2ff200cc40b0b3631ac20380210426006404c85ed042e044c2668001117e257445f89210e26173a205c11300021f5c45f44078e1e101c20587050a1d2186430824d1d9522363878f2a8beb044c2668001111a22fa109c36f003217b41098113099a000445f85f5125625dc46d866092ef008400c8ec1238a033a4aecec112571bfc495488d863622323ebc78f124117ee1ea87d6822717ec2f68407022600a420490d892830ee48e844f5805210249ff800109ea173c45f8921899a134437f895c923b00146988d2909d6350227ac5890b06247438784f4923b17ec2f68677123a00a434f86951bf524760148e070d3237da45cc00504f23af245ac399131922be22684671c85042e26c810b09ed2206127823904a238da40fc5770b090d8e1b18fee9027264c96989d68b8b39244098e4e89e30edc960417ba79e4b82014c029124205ec266802909e219ac2ca802d0b89204e2238e5687fb0ff4016417b902616fc0bd43fd8d3e340a0bdc8bf004a00a2089c677095900a633c88130bf617d434789771282231444083d7005222fc40f88710f4a1f6408985790ae6247445783fd1169044e2a488770b7a2ff448e8567117100a64a08881081200a40108019080e16842ca84f10aee15d42b1866b10ee22bc04d88b902f6051c0168fe1022633224c6c005050d2626987930c92ef134c2fa85fb0d1e204c33c84cd03ca22fc2a485bd104a21a440f4961875e09ec0e44953800a0e641c38286928310242d79356902719e44a085fb0bea1a3c20b881303ca173c4e6891925c221b47df879b0bca25724a4c59b26c9250e1dc83f492831614490c8bf004b009438f85b1124124f69d98d589273504c7de933e91d7262496989c4911b1bfc475487d8aa216e2012c87d099a009243ec31b0dfe21f43cd888c8f1f101c3c78ef691ff0f7c47f49338e3e16b4490d339082d00962d684090042009485184c2923b133c457491188aa391247fc74725d923f683483ee8b6f16dc8058cac91f3001490048f38d8215cc6aa48ef824a15cc477479f8812102c2b585ab0f3d17262b985c891df101c20593ca905b0ed441648ed87d64c72473c2cd07ca3012471c0ff2379236e2bc80ce912b16ac95147bf8f7e3f4a416c2cd06ba0c12408c3a723f11fb6166835d07b20cda3c7c4091e0620442238f1a8d67402c2de45ff87aa418a27acd1d1a363f82067c5cf0bda17fc203840b0b92033c16d84f513621acc18d88f51b0626dc36286b51e511ace2e4858509ea1e3c18d88f5037e102c3a685c78e3e45f227ac0cf05b616142f680190bfe101c205836f0b8e085427a8943063623f46c189d30d8a1ad4771824d1d8913d6067836f09ea0f7c3a392ed07ee0edc2f6801905b6085418d8ec911ce07ec47544f5882e17b400c80cf05b6171c10a836f081217fc203840b1b061b1441684f51292275c35a854b1dc6277c1a39153135513d6067836f0bda006416d85c7042a17fc20584071b061b1441687ed09ea1ad4359893d1d6e07ec3cd896089eb171c06782db0bfe17b420584071b061b140df83ad1a221c9c27a88651fc21f642d382028d6717b400c82db042a06142e78409080e0b9435986b51d7224f448e8347133e40040b08e8a905b3c4476e82e51d7d1fb61eb87ed040620944138fbb10d23efc0ed8c3325a6148c4e847ed87ae10243f68fbb10d2076c61981410d8e150a3f6c85d25a622d22e3c36f019e0b6c2c285cf0bda10242ff89c90fda316c4e286c50d6a3b8c78894170b8e454c62289cd133224645a08c1f10ba4b4a3f6c5cf0fd9033e2e780cf0fda)) (q (ReplayFast.packedGroup 6 0x45cc6858c99198a1ee460341a999d6182412a927f035211741928dc906b60a0a22ec60918161146877883f06b7404464841a9835233da141c83f26761bcc6e641a984aa483c93f86090e4218cc66d90ef05b620fc41e901121220a0c8b984e906b632bc362861f03510d6e65b82f981ee067402387f284771f5c04188a1035a1c8c38f823b05f21a649648d8885f30e641c790250d4635f211dc0010106214432a81a703e6228432b81ad0e4616241c7871f0b1a09548ac9057170e4cc43728b270e32310c34586b910ba2dc49698b8083531a7c65541a7914222fc0d688a1010608ec0d386af000a0e541c3830303e606a46988255117211447a286211bd20be41ad44518cae1a7c28241a988a2118c0d48db7094223120d4c1f31e8a18840d4869f1c0e12e446a41a983e63d1431086910352235211dcd811ce2118c0d48d7c834f07cc0d3845108c6117411d86910b9217d47a28bcf1c6517d6312861f1b4517266f08e091b5508ee22e846308a207cc11d8f450b9218947068de08b933abc736423b80021c8c3908e331b92371431290bc834f07cc6f781a71cda38cc7a284b90c3e37b43488de8834f00040f986570e461c843128f45217a14143488dec810722840d6800507320e1c1ca8157034e020c43b85c90bea08ec3cf8bfb1826308422e8c070a1a1284251830117da30645f2828d0e9d1e7e0028399070e16242c183950b1a11a42308d311bde367428684a109460c046528de9051a30043a7c2e30c6b09f45a945f59b0211a460145c997fe11a46ad423b800a0e541c386af0606055c1c785c917f6304c17284510476302c29d833717e20c4c5b645c9800a0e541c386af0606055c23484551a6236ec01988b9247e22d43d4853b0fc6452c6674083914206b400281a702ae34746758083182634c46ad85c90b7e236a041c00502ae2fdc6728ce1033220bc2df860919ee345c29d8082867f0d149b841a7914206b41c3838f02ae1d3c17c81a716b20b141fa8b7a834f012c1c78395034e0cdc0ab85890b1a17d419f88eb0a7d0cfe19f8e5a8beb195c38c858d0b12150402582f90cae00143918387072a1434106830111d639c447785f509461e7c31a885691df1c7c5aa8b5f16b62d4c365848291d701d404e474f835a347445081a702ae1d3c37988bf0e3e2e1c1c78395066e2ddc2c4858d0a823a245c1474f835a0e3c1ca88a1034e0cdc0028157070e160c2c683030a1e23ac5bb874f1b1635ac1898cd891d7228445fce331cda12e445f41a7800a055c1c38583072a16343dc830111d61444477878f16e22dcc719853b034d23be3dc858d0b0623ac2888005072a0e1c18087210d8a187c4778045096923be038809c91d701c48f848db8de637c2041cce5010632da46acde908c6376a409c8130fad22e66c082e51bdd204e4098cea915337241728d78834f0e541c78339000a0e1c181891d115222d42758d8b1ad6069c70948b5872a0e3c19c8d811ab6069c6f848a9872a0e3c19c8d751a9e069c6d7423b984a00145fd8c03071e0e545ff8339034f08ec0d345c9800a0e541c383031b0237bc12985c8908b066442248a19a0a34740d6838f070e0fd42c485830e3e2284977874c91431c3c68e4885869a4e92409c2e51a211e3e002878f1a4a35041738c8e8f1f429c17282e919291c2658f8bc5273e2f7a369d39f1695120e0028d4505c632c217bc6250e31083e65186d31d4506b6454848305ee347438981ad08d222d425c820e835b347438488a10e261bf40d68483044a0bdc44288430ee61e3c25c88b88f1f00141cc838f0e3e0abc5188ce51a7a07a602f81e889070bdc3c784830972204a45fc6990d3e37b4703845d0942369a241c2f71a3a120c3898e33099a128445f88c58d3e370245fc4510d3e2f1c7194483835a347411287090dfa1c4c4508885107a42442418dc71ad9120e2c685890a7a0894241858d0b1214f40028885107e20f481f87e3117e34b46a982fb18be443c61f8c6f199201140379066917f45fc8d88d5a8907120c605917f182522e60028ce11a2e33dc68086092282446c99d41ad9a3a1c4c68e82f7035a120c37e81a917ee22d42c4858d0a7a2e0c6808cf700c20014192851f1a8a36bc68384a318a922d623484550e2636ea241c00504a209745fd41ad8dfa001434b8483014206b46708d171a02322c67882510c62462a241c073090522a63c78d049143001430486051a812216937865b0c6235b243bceb108ce11a46ea48139a1a1a64682465184a208e46af46358f3e09e431a8de885ef1e3c32882f68f3f22e46ed46518ca21e7c409869f1bb5204e351879f8ca237643508df68beb00143cf85f51a711e7e13c82771899194617c87230c4219da17cc00507320e1c14284ab11690bde3c78d052842347400286a31d7a09446ef8d99000a3af439182f7181e118417c8273041a37846489011107e332c37e8de285f31184002863f1d790bde328838f0f3e0bdc2f7932b1ffa13041398e590c7d0bde17c83990b120e3c1ca858d008a1e7c40990df055a19544289195201e44ec17b85409027000402283950b1a02b48e4809a85f301d417c47d7800a33823cfc0450e4616241c7871f0d1e1934262806f01364f1c86e478f8e2234722fac27b1869173e13c90b68b930b945b845bf871e0e5436383392115) (ReplayFast.packedGroup 6 0xae448343399112005c1ed8339057225b219cc3b103761abc00b83db07b20f7c1e186b507e60ce44bd899b059617ea1f9c3b1134e25fc16585e504c6427219cc01707b60f6419c83f1857225ba19cc1bb002e0fc41ed83c30bee17bc19085e510ba21a43998c970d8e25f42af84db21ea198438c432185960eb42fd4017802e0e1c1fc8339002e17f42f787110cee0c8219cc017070e0fd2112c1f303e208943288d34864307cc0f88d09211e338413c8928802f0c84338833903ea007c01381f7002e0da494983b5119225541ce81c1120a05e42434017867207d40fb8017073a0ff41fc401787e60ee400b8027256e04d44778e8686730c841fa839f076a0ee43c5895111ca028c47481f303ee07c43a587470df2259c4b4833912aa0f4448c886d104e1cd434985ba91cb07cc0f888ea8f1719c419043fd8e220ff2190c02d1fd20c843c585fd0bde07cc11c86771da51e2e0f885fd0bde19dc761432192520ee41cf88e50f1617f42f781f1039219dc190491d83ea07dc1db93fb24320e722e8c5950ba124663cb8fbf054a4eba329c7971f7e194a47bc53d0a7e1b1c0a090d491eb16a49ca48ef92a2232408388e8864309ec13b8ec2862b0b2c19042ad85620c5415648eb90c224a246dc5a7086a309a46acd49185923168a481da917f0b3487145b78aae16da45cc1470aa24c5245ad20d098e050433c917091531b1c0e345d18b42134c2e848a18b5e0cb67e1929d06591d8e3b192d290ef10d4a08485786da06c2411c5a30e920f7c39f47bf874a1efc2f645138f2e3efc9bc450f8a26320c28748139f763eb23ebc5a90e751ed61e5879f87424e723c7c3c91ba6076a3a7c7971f7e30b47ed87268e831a1c34081aa841f116c107428184fe0a041ce40978b5a41aa04ac097012a00aa391cfeb21e91bc6372816925791bb612191188dd300d422d805f19191b8e13d80ba8d8b02b402680008be33f0c1bf81d2845717c41b082cd0be6179c1154307860e314c9ae46b98dbe30aa354cc5f21764a12332c6650c9a06aa27fc6a909fe1b12345c05b005e0222342c86d10e21e5c3d281dd001f30b4007883a8d071e5442e8652883b107406484ae8ca720ec8e980b50cd625ca312c3d71f7621a49af873501a219e4611400180023f122eec0010bb918860008c0c8c3f00046eb460380024f8a300c00127ad17d600093d28b97000482045c980021ae20b5c00102d5057e000815e8b7f0004889458980024e9a2c1c0012759147e00092c48a2f0004345450580021a1227bc0010d05120e0008cd488c700043a0445d80024a520acc00102b1114600091c081d30004074442b800242ca06fc00101bd0e6600086ec872b00048da433580021ba2196c00118810c960008ad6862b00049a8422b800208aa171c0010dc50a0e00093268477000481042378002433a0d6c001217906ae00086008057000401541a78b5224d20abc07508e610fc39c8544810718143da91a880b30d84828405380a6480a027c0591a3a1bec11b81a7035a2284041815700b200141c3838f072a0ce411d8ce5009e01bc8ad8301191633846758d8f1a2d013e0d584c1009e119c6ef404f872a0e3c19c804f180508ee68e80590b9606b41c783870e3e2ad211bc1ad1142020c0ab80591a3a0e641c783950df61c1c19c82ad19ca33ac0028395070e0c0c11b8b63052e318211bc005062a35147098c7f05ca0a5c5b041a7835a2284041815700b234746728ceb0b7e1bec68b408380b234740d688a10106195c1c3838f0e3e0fd40d392910e9a00141ca8387035a016468e87070606152445085cb0aee158c2b681ab15562e0c5c0810b16e106a626c84f6834f0e3c0d6838707ea016468e80730b061c7c3a685cb0aee027c0258045095d020e1ca838f0caa507c625405980b206a404188a10cae06b4948807323e101660d681a9010607cc02c8f450c4a00141ca83870606069c5b881f31e8a18944094059800208ec0d481a7010607cc4508657035a001439187210b12160c2c68283220e18cc171832505b610ac32986011046180c3c790ef00aa20f48489173065a10c465d8bfb00b2019c11b833501ee067463280df205110ae2c680050b12160c88382e31a4a1c8438c86250a1a1b1464784e9032e46e42ad4325810608ec141858d000a16242c1910705c606b445081a9034e195c1c38395064a1b1c29e8bc3283a1c62192c001010608ec141858d000a16242c1910705c622840d381f30e461c846a286530c02180c21542e3800a146428f85211a8a1bc465d4283835a06a40d38005070e0e54141850d06022dc400088a10c1206b404181a70e421c8c0f981a905061894300850d0ca608ec19294011af20b8c64e432589063632141c1ad11421824041823b0352069c14188a90f1e18cc8778055107a210c848877322e633ac1728d0b19b2308403e8516850700141ca8387035a0c0c0d38b70847706a40d388a1035a00141c383951a6236043048255050636ec877883f207e41ec652850d04750a0e45080051a6206b46c082550352069c04181f3070e0e547a2862504770c0c45c8b708353069c45081ad0352367411d86991bda12e43518dd4847700146988d8104aa18242288dba8353069c45081ad1a3a08ec3eb8609035235d46ca82550c6643bc41f883d108640fc848877320f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c784427984f23c7a14bc4b904231a64791406580ca0844784406580ca39a406e8f010d361304791421180ca39a406e84bb1e0101960a58e2d05f639840228065052e010406e8f0100ea08e42528f090d463c642c5860f04221ea43c080db014a1a8478f8f2b03ea185c382866505ae00aa307c27304f2259478f458b81ba3c040a58e2d08fe01d432480d12699129617d8e6100ca0374780823909723c8c88c87b7207e183c2528f1e85f7185411c81bd84ee029c2fd414b81ba3c0401981bd1dea088c78c864905f6117c22d8f131e1240f425d8e9b1cd2162c0a58e6085f706f477a86150066017c06e8f010472216c730858b1cd212ec31d422381ba3c040f4c6990d4614e479141bd80be03747808239037a3c640f4911918be3c8c2608e6883d300cc3db903f05f6183c73084ab1e3d06f6019805f047206f40f48e69052e494c3b6876b207e1f8c30782231e3e175c255922d1cc107a606e8f01098207a479141bd81ba3c04238861b0c92017c11c81bd1cd212ec2608f091e46119488c8f130f76319ca0f87731d0a31a474d41bd8dd23c4c23281bd1e111ba606e8f0108e21924019941f1d36349c38a8ee48b17037478082390c2a162c30786e91e3d1bb638a8f128dd3129431dc6e91e11162e02f87a90f621f8c3b9911924a63c8c22d853989723c220a5c041052e08e494780a702961ea20dec0dd1e0212ec7348239094639840de820189723c8a0dec63b1e61037639780dd088206f471680330892114c77a8f130c3644b474287151c5a3b940c992650a723c8a0dec0dd0e5e1904036823904023bd40208443088a3c2478990f91dca06f43db903f051f48fc13dc70b1e4d06f688c81bd1e4612f473442018e5e186c06e84410096109c274823904023c242258f13210e43e4888912d1d363b947938e85007a03bc0c491e684031904036823903f212842518f1f1cc209ec10080390ebe1ea473487e322320a2625e8f2281bb1cbc0fc87511c5a1bb4784848f01ba3bd425084a31e3e0a2413d8a4681bb1cbc3a88e2d0dda3c2424784290472162c06e828f1dc91d460198c3a8e5f3c643978f190c8208e42208455089a111c7168f091dea1d44025809d05f601bc3d48e690fc606f23a8cf191cc21cbc22384a31de91cbe30482390ea11bb637686a31e311bb611c8f431cd201bc8d887e71922479477a40dd81ba3a1406b920f1e4e1c2c78940dd8c8201b417c87b70fea45ec39780dc8b173c0411c858b21f23c4c2a185591705162e74d82390b1507a60f490bb0dd90b5636c82d50675137626e904491fb01a49ba4725837e16a426d84a9197113ee38b87250e39127e213849f09f61642477c45f22d505fe00a801102fd23ae024918887e30fc465648e987964e82473c6af10ba476a472c7a11f763efc41293b70d4216ea46ec3a50fb61f747dd87971f5a062c7e948d584be496218fc3a1063d145e1b0851685030014140441d8b3a107226ac3a109a9014e0028052865300fc194472b88b21caa467c349272d233600292489193001491848c5800a480a376c05f0dd914c6023853089eb0f6427a48a58922464a174c36111cd00262268008840b0ba4102489d800a485235cc7450d71224630e93828cd319cc3344889a53a37e218fc345063d1cc61d4873091070eac9bb451787c2145a43cc21916f10b3e1c982ce8b130f942c442f1800a0bc21cac3610729216e01c8d368f1715cc5b346198c2e1862353c36d278111461e7922a83ef07dc228467789b6157443b463f8fb624522fbc3df0e8e4c0a203d19d18a623ca112c8fd0b7107d633b81f504490a6614c8e73052e3d8a0fac3b703ea07c414280cd03ea07c41db8285016a4fec33586f710f108961128407057e2242203c22512e20af449b42258d262294148867703e607d40f884070bee0edc3ad8953009e0a1422084ab098208940f981f10f161a9c690863f1a9d1e2e696863f1b291c8e1f4839c8d270b1c4414677802e256416389288ca3050416590d68bfb30dc9af45fb8072216c84445f787b624722f7c4350e4515962b292b502c6078425d8542890f0d9c89a43fd8a964c521fcc10711a908961ed92971fde2474388822487e70f2446243f18f2e209c43e43398a9e16e2190d2b91b610a6e1a283a71b361c9a13dc27b04f2397214ac2cb254105e613b8ce2804f0e9497192d0803f15542dc4017803e0dac051801706fe007c0fb81f106d60c0c1ed81f30e0a218447282b91259007e00f801707b60f7c1ee83c302f2009c4b48951120a252c1d682cb03761c9c42e88690fa20a5439a4027802e0f6c1ef802712fe0ad44a24027876205e400f801707b6009c4b6892d059607ec1a38ffb2835009e15a8179002e0f744808027126105e600b83db07b20fc44aa40278376005c1e182cb273221b4668401f802e0f6c1ec83df07860ce419081bb003e263c4b489a712fe0eb413182cb0eb21e8495b906d11b9007e1908339002e0a6c95b83d907b625bc1ee801f004e05e446681451d390a6e1f98cd085330a6c14c8e6e87e70c8419c801707b221c43d283f313024adc83688ce87e7005c1ec889d10e21e9443681bb002e0f0c1659399256e41b44644321802e0f6c1ec83df07ba24244868907124624142fe85f70bde19dc34783210cf619c47024339802e0f6c1ee8339120a) (ReplayFast.packedGroup 6 0xcc780847b01023c4c02982591d8e002477a927f00cb3c9c02bc7051e5500ce772802f1c5a09642208e2d00c2002477a803522ba0232017c5311a2a22747638e9b005e110423f8f0100d6002477a842d06b61fd2017c0471e59002668a800900aa00bc71680331e0203c478c861b225a1224789850d1e4e015c76a864b113a34ac34b807320b2493c7638f091dca027c3dc80190de20b9422585591785015e019800901e23c648968f13005e38b424487b90ab2150c74d80651d8e490c772824110f100e68778f00806700bc7168d151a2e1eb423980391e3100be68a8d1700ae3c640198ec701063a6c0178f0100fe0372017c00900ae3c640198ec724863b9468a805501063a6c4648ed5048e017c0f5912d1e2606640f880ff1a26100422980d91cd21b140008e61014a00bc0488755108a42b43b6876b0a361de43f1913106220c3c07a80b901760ebc131837c81b300cc76380571e323454004805501063a6c4648ed5225a3c4c22992431dca091c0cc80d924ee1eea041c00900ae3c648968f1300663b1c9218ee5033202140a081b50106150c2ac82591559020e00480571e3244b40198ec7248602140a081b51e263b940cc861b00aa345468b847101ba1d4c2868427003a3b5479384e9048e099416d8c4f0f3604d2019c00900aa015c78c8d1700663c043a982108067093c00480571e3244b4789845300c210a401980831d3615640c78f3a8107019476a81f30012015c78c912d1e260184019805501ee44bc03e8ee50056342c04180a50eda1dac7938779207e1e0428684811e1207fc734810101b6175c15c908883ff07cc36292451cc1020e30980331a160b94129926080633b1c197803080af09740418f010c6600e42208057246e39820fec6c51cc1020e2178039801201542868f270c0a07f410180391c5a07fc7638033247e40fc41f8083259a3c7c3488f2304aa43bc34e822684ab115423382278a723c02041c1ff1d8e080c004850d1e4e07f401c8e2d006648fc81f883f0f5e212c17284e90a0e020c2348f1283ff002428682030686195c92685070e3100e6113800900aa01cc01c8ec70c52493410a812b013d00e612a8f13044e080c0fe80090a1a3c9c3028d151a2e095c2858039207e20fc41a885f1e0100e6004850d1e4e0b9491f81ff00723984255827884af002402a92cd0061095611391930011089e76a8009044e141c926823f80ca3b1a113c2030686195c004850d0e31080e0048ee5044e080c76342279dca019476a82271c5a095411f87131e5508fe0fe800900aa3c4c11f8e9b201e31c439e807d0656179c82784270b5614047324255830a20bc1b391591e0108fe234818f1555089e00486970423019476a41fd801207f477282031d8e095c11f8e2d0d2e3b52101c6290de907f6004805504be09541248e2d1d8e3b544758629249a04ac10a408984b6022201ed0c71da900260048e69007a06f678c86a31e121a64144415789820842078c03109420b5a004c0091e3e00f405bc69f1e3100260048ec7007a3c641288609095606f47304057895600c634f8f1e801300f478c8e85016e00dc0188e611c5a015c76a8c5f0f761fec0788f010012128c78440578c52015c68a8073065e23e478f864f08c902de31480571a2a02dc716815700e6089c47c8f010c9e3c8c58a84410fee398419781958d2a3c7a0abc0b71c5a00f478c8ed518be1edc3dd87790ff603c478080091e1212842518f1f1cc2029c37140f1807a3c643148d151a2e055c3268210816f18a402b803d1e323a1468a8d1704ba02dc0c98187032a3b9474d8f1303fa3b5462f87bb0ee6191c0788f090882115424f84b71e0107f6195900f00fa08bc89d8f01052218b422a8202816f02dc0fe8f01085f11b416b41fd816e110412e92850ed6424402d9178816f0974942876b21221aa476a8d151a2e493405b8f010d3e002478f84a11e1102de39c8850807b3a1468a8d17007a39a42178f0108e21eb47168031016e3b5403282431d8e015c06e924d00fe13a474d818701de31a43b6878923024e1205bcd171a2a1eb4716805b01021d4c06e80511d8e39841278277014e2f8c05380310f061e143bc903f0ede02dc0fe81070d1510be2178f090902186c2508f1f24ca119634a8f22885f00f473480670c363a142329265085234542208489090a38b478980311876065476a808b0eda1dac81f9091085e10b42eb855900fa44bc4668ee51d8e09349144465807a13348e14101889e42c201ece85007a01dc037807b00f23a6c7168f011daa00c4121810105f500f601e82fb911a3c4a044c0931dc900f668b8d15007a3b1c06e80891e010376238884f0e724932044c03d1d8e02247168d15119a3b541218e85032a00c402f84532251022602b8489221500f674280651daa0bec78484a3097612047308f0101ba3c4c01e8e2d0096442a01ec277007a093c0ca80611a660224793876d207e329c3868ee481bb00f406e42fb9d0a019476a803d05f63c4c06ec7e91c5a093c3f48e2d0c9644ec3858715061a3c9c77280dd10290bee0328ed505f611948f88e2c88cb093c2328a3485f73a1401e8441091211c47168f01049e35a48ea8f2284471bb4772414ba3623c0206ec19903263c4c8968e8480cb345468b80dd1e02052c71680651dea1eb41118f1885af)) (q (ReplayFast.packedGroup 6 0x456c7428053007e3c040178f1900123bd44d6883f202231cc79387071e55014e0178f1900a6015e1288ec680a700fc0198ed500e600bc78c80090092096c0448ee51e260fec8c386970ab21454277854317b900fe0198ed500e600bc78c803d007e094404480491d8d00fe0198ed5007e2c54763403f807a00cc76a807322b63a1482b915910a214cc01f8e61008a024c772921f247900fe004904b1de900f6789803d00663cb476a403d805e3c640048ef5008a011c0248e611d0a3b1c2768178806700bc78c824500663c0401e8f431cd100f601781bc806700bc0f48f18805f00bc76a823f00a63c4c38a80331c5a014c78992271d36015c74280ef00123bd401f803d1dca0624313827a80af00cc71680531e26489c74d8491007a00bc76a92431dca0cf4189824116ed014e0198e2d00a6152402b8e852486016c298854280af015c01e80091dea01747728f270c22400c28c805e80bb00cc71680531e0200f40178ed500123bd41fd805c80bf00cc716802f1daa014c780803d00123bd402d8e8500ae01764108f2680b73b940178ed5006638b40298f010c824a2c44883bb007a002477a8d1724b63c9c27585b51d36178463691a11ac9014e30e86491af500f60048ef50882223478984451e02192401e905d1d8d00f601782108067020c0178ed500be002477a8035048e00f401987bb0ee61fec687808f1e26063474d910300b900f60048ef5006a00bc76a844908be116c7808f131e12440c25d803d1d3500ce0178ed5048e017c0048ef5006a00cc3f387f10eea343c0478f13031a3a6c881814a807b349c7344033805e3b5412380091dea00d40198e9b0bb6104a019c0091dea00f478080331d8e440c7898c771e4e496c2088e84807b00bc76a824700be002477a8035215e00bc01e40338066014c3b6901100b501768638f0080b700246488ef480a700bc76a80091dea00cc12380351a1e19147898e9b22063c040178ed524120a3a019c02f1daa091c02f80091dea00d4224845f08b63c047898f09220612ec74d870b06263c9c91f87a90fc6088425c829e805f01ac0198e2d00123bd40178e85007e0184734805b00a61fc43ba92850116096422f822280a7017403580331c5a00bc32580531e3e428405c848b1dca06dc12c89e680a700cc716802f1d0a002477a860d24d2014c789406180ba01ac0198e2d00123bd40178e85007e12ec780844900c2022c3b6901118e6019202ecf09006601747728e2d04b200bc0048ef508b601ac51a89e70af206da02ec0331c5a44bc74d805d00123bd422d806b005e3a1401f808b0eda404463980a480d700cc716802f1d0a064c0c38ee5225e3a6a019c0091dea00bc742803f0c96345444e8ec7006639840358e69010239a47308f0900123bd4053861504ee25342fd877b049a1fac7728ca321f2115c7894081891e428478f80811e0212e4232408184fa002477a803f202a2534222877d1e261ec438582051e4d01ae32591d51e461a6c784848f21420652029c70b06523c9a019c0091dea345444e8ec70c2a01cc82a864b249e0f84186802f1d0a0114029803323aa0a8419291eb1e5a026478084410922056c7898e9b00d60202029c48f1e6d00ce734804500e6192c927802f1e12014c0198f01221a11fc04f836722ad00ce74d806300123bd468a889d1d8e1854325924f061a01cc0178e850852110c0408f130922024c019809e8103156442340339a2a2274763802f1d0a3b940d8803304f5014e02280091dea345444e8ec70c96493c039802f1d0a44bc77292871e02110c04081a500a5020602280091dea027c24880539e260934907403380123bd4221824d01ad00be0178519006638b4452910d1e2614c42ac403381023c240048ef5006a116c0198e9b00ba014c763924324b63b94793818d0c22022c8ee876c80a700cc74d80811e12014c041c0831dc9014e0048ef508b600d406c806480670204784864b03e6002477a8d1501ee44bc03e8e631dca014c14882591d8e00cc78091031e2606640428e690d8a1e34730408580123bd422d803500b6083c0478e610ed601343c09163005500ce68a807d00a63b1c8978ee504b203dc0048ef501023c2422d8035010a10a4030820f1cc20134019808d092a1db40d087f2810300bc0048ef5017638b4040848b08ee3c4c780855900c244bc772825911de019206cc64504a61eaa040c2fb017638b40048ef5005e14644288f010892192c8508f1f03e634542ac912f00fa398c7728053010209640cc8ec71cd235840fe40bb805e1464452848f221a3c4c3dc85588173002477a87150e1a3c4c63b8f26814b1c34793402f805e020e3888f2a8067020c784402f814a39a4019802f1c5a3b94325808120ae398c1188f011d36063412c80091dea11245c184871555020632590a11e3e3b940048ef51a2a345c12c80b91e0202048cf885122b2014c1f08ec70176117c789910318961c2c29684fd243e0e041c882d31e4e072c1728e61051a18d205dd0a11e3e016c00485cf1de902e632590a11e3e002477a8449006a494c3b6876b207e424407991451d8e49c479140a5806600bc7168ee50c96002477a8d1500f247540298f2304b23b1c0418f09097642847808f1f0892018431c80f3212610c2041c0091dea116c51a4033805e38b47728d150882) (ReplayFast.packedGroup 6 0x33b418e84730432009449d41f38aaa155c4e184050802100c40887db03bf2004097c43519e502262028403011206ec1eb87d310da077a044c405080602241b9837907a2200442e87270d5e04bc18c8916825f4c8408e8996811304bc0448c6b09b6242c48b85a7086a072c372890f06920b2c47b412f825e1f6c43481df83be1cca097cc6b04a204744c38915135d04762d58c6b09b6166c0df811d1f823ec428886bd070e13fa08ec5ab09b6047409782531a4601cc015843903e5094e2d584db0b3606fc7e1838f0b2109464858915122500060708000849b19e406891ee809b013412c84050806473c1ba8beb06f2088e34a906283bf1b1c0e5405f830e078a026c87b009a05d446181df00be27642fb89bc80bf088c4dc874700be46fc48f42238bee229a0efc175117a017c45b887f0f3623b4990888b10ea227c3388d1e8297058c2b5812310ad02262d5825a809b21ec026825900be052c092887f03a24eec044414b91664784111889882770f740474089a29e0e0406184e501b600ac1bf8573231a077a03dc3e70112077a026c04d10e9017e20284030376473a026c251028e0134470814911e20f8c90b404d8a320964128824d028e0524026807b07fe101420183a7239e017c1298ced19fa06242838c8680f70504489899507c647a203cc25d2089017e2028403044a0de48e7404d8772051c0a0804d1f62166c12a891a809b05040a38079077204bc026891b03a60f7402f40798282051c0a48079229a21fa03cc14100f2052c9de891a80f3050400e807b00f2099409d87ed133909961ff84011dd2141c77d425184b2100420282510a51098e2d8825a84bb137c045425b87720f740ac424d849a09660ba88bc849b0934274851904a5095e03a94070a89094e0ba83ff080233f4679825319d909361268c0884ab0f7402f916e84a711bc2bd4251a01a16e2127c70325ad05d62e8874b02ea229a126c405080620020e3c147038d08fe38f823e848b216426093ec847f1c948a7423ba1b6136c0e281c30476059c21e92ba847701ac01584230a2107f61e581fc8467083c100c5231865064e37281ca82eb168440f820110ea165411988c3009e08ec43f81c10b220afc44981e701d605d407d81930a6e4cca0bac5a103ce03ac0ba8171184640bc0c9423b8402013c1e586250fb60b1448a888b11320eec40893f1057e227c1a18157112508ce3a285d084570fac04742278ed217b2111c3ff080a4b4c35a84f28443045406e4215859a0d7c66142119aba19ac3809070840b0814394420f83761014201857d0f4e076a102c66b1ab9080e36e90f4840315d42c241ff8376101420188b50fa603443d0935e83fb101420187d525fa21c434a873483eb10d445a41f38b564aea0f8c3b5218507ae1668361266a020491a41e99eee395c1238f5c83b307647c584491f2d076623084551f05073e7dd88690bf9072e2cd81bf0abe136c87a804f21b506f620184050fa506ae26990b8834b0ecc5fc41a1a5a621943ec801e833b3b7418b8e9481f3181446a40018b5e167404580f9071e0e1c0f180011f6103e60df80f90b21065661785550d65064e26984c4831f22048b34017802e22820c3c0170d89025600b809482f3005c332416b802e1d020afc0170455056600b832c82af005c2044001802e00020a5c0170bb9040600b862081ef005c30140f5802e1802079c0170be903c600b85ca81d3005c2e440df802e05aa06ec01702bd036e00b85be81b3005c2c440d7802e160a05dc0170a3d02e600b8516816f005c28240a5802e13da04fc0170905026600b84628127005c22e408f802e0562046c01701d1022e00b842a8113005c06f4085802e0e52041c0170669020600b82e280e7005c141406b802e08ea032c017035500ae00b802a80c307340e7837f00bf15fc0f14017802e0b0c0fa405d8dba36c202dc4cf0dfd005e3498937002e09cc0fa405784363a82029d30d13123e7c2308e52808321a4668403f9f761a0a01ec3bb237500ee33c928c807314bc2c8403589b6157c88b91650a7d00ce26d855f0b4e10ec7324025804a1c4471782431dad00c61998331073900be03180a70ead00260178f1900123bd401884591e12111c14b8f008063002477a80311c5a00d401f802f1e3200e441e884321221dcc9298e69006612f425d8f231e0218bc6634033807e00c471680091dea00d401c88430ee6494c7348033005e3c640ab8496807300fc017803d1e3100c6019802f1e3200c43198f0108f20b5a018c03f00123bd40178f190c0e00c434c86a31e463c2425c803900123bd40178f190c0e20fc808841509d220f4848803f0066123423c8f131e02076464f91731e4e3a1474d819d05f203dc3d98ec68063002477a802f1e3200ec7308041006100fe029803f1c59014e017825d1e3100fe0178f1900ae00fc78f805b1daa01cc0298f23005e3c6468a8d17065e188c02492891cc2085447c87fd04fe096c32a8ee51e020bc419387f71b720a9c734405b805e091478c4053805e3c6468a8d1704ba0914128825b1c5a3b547638ee500921ff4119403f805e02da019c02f1e3200cc716825d005e3c6401f803d807a0b5a01fc0091dea00cc7168035005e0d6478c403d80123bd40178f190c0e43bc32d8f01005e3c643178200806700f40198ed500e6))) (q (q (ReplayFast.packedGroup 6 0x133410893f4807f040412a8a930b4600fc02b8a7f07be1d24411824f0b2d00fe12d8101141e00fc53f83c9057e296c13181dd01a21a34611426387661e847dd87971f7e1f6c616883b2346474c1f782e7016a19ac90d8a68807f283c01f810104b60edc1ef86b925d6098c53a425584b609ec52d826702020fa412a8a7f079223940ee80d10b5a367c34692dc84f7095413b427980c6034c130425584aa1d1c08042618f2e098213bc2bf14fd0956080825504c904fe1d98795104a217441d85bb234602d4266813f20a62a32132c18114b5096e525825b1496040415c92d914b5098e83689f684c3002c1d98c2d039203bc01b922e84bb0ed41668c310379094e1298a5a8203040452d8255857a28e2129c2bb14710406080825194960b0c51c41d790e203443d2935e82032a54129810114d20eb412881d714fd04061188a7f074e094c133923b077e06fc0428a75110a44844fb812306da43948ed87290d5e19ac65981011fcd094e507825314fe0e941eb825d1496099c12a8a6910e61cd433c82611fea0a941bf85ed20621f6a130c3d70f421f749af83ef01a20d1415883e114e90976129825b94fe09661608a3884ab0e941eb83bb1fea28e443687a10fba1ccc9b083ef0d8e05041a1834b243e29d2129ca0f07b60ecc9bf8a4b04a6098453a83652701094e3ca885d12c2474a128c3db04ce35bc818866b266d08c61b5935a83af0b1c51c405783ae094453492f713ee1ae43a28a7502fa051451c818112ea296c118805684a30e9c2d186b90e8a29d41a2933f0fba3efc9698593151909161bf9150837b1e844368c3326c21b1c0a08112830f1344108400b84b2002c0dc84050806061c1d9857d0faa06f43ce8865104e468c09f88b2847f186c0b5423b828223d20c3c259001610142019325104e16ec26681b90faa21940c3879d047e072405a823a847f0ecc005423b8e5219ac829420f8d820c620ffc3d1007507f634d873483271b044164187801606e420284030af9025e2d68097013223f439f417582d2205c378919f006905561db942a8297158408e412f8842108c0b5807901264d4c6d8411d8b3208ea02fc3dd0b56017c3e7400b82ea002c45e40c989a23572056c6dd064220e2005c00b10f5022626d88db203a061c838404d81860324015400d8b3a134446d841d251a01dc015816b015a3042005c04d0112002c006811d025e15542a889d50bee273a097c8df11ae17dc2a588d8823b003409788d30f360472097c555025e26d2006c549001a0ee40aa85570aa2052c0fe892513ba06ec0de87a120da064c4d441fd8bee1d1c48f8d19255206f44d087a120d905561dc88df0bee1d1c46c8d19237e4aa40de88c711a21e846ac414b84c60552006c14b001a237c46985b107d605641df811d858a232a006c5490aae15440aa85b107d605641df811d001a26e208ec5b1023a1b7426d81df848a14f20aac9cb023a27720a5cc6b080a100c0a5892511be26fc4c881bb0792200431f414b98d6052c202840303be06ec40081bd0fb61e840aa88d311b23eb46ac852311a21b7c00441df918e154448f41558aa226e44c5835327e1052e36e81ca8017013404481df0296002c3cd896b0582251a005c1df0296002c097c79b058a257a005c1df0296152c005879b001b258c160893e8017077c0a5854b0aa615242f185df11da1b7400486cd10aa1e441d3818507fe101420084030016245c8f0890b25a621744008cf319da11cc097400b801a002c202840303760f24400820f0fb6055418b83ee8297052c0fe88ed080a100c2fb89b512261e6c8f081bb12b6260c40083b10d6a217439341fd829615244df89d50b3a4eec804855322de030c4e58115012a0dbc97c802a8297052c47f89dd0a9627520efcc5b114e07441cf81250a92101420181df03760f24107880102821f6c9f581b083bf07441bf81df263a08fc49241df824a15240ef8419116e153c45641df87fe10142018ced0a2a20044734089809a02240ff854f0a9615440ef81fd04a6094443a41fd83fe152c2a781fd11660ffc67684191159077e0ff887f080a100c0dd929903bd094e8048ebb136a04944694251818603242ce854901b609444e1814b22de0dbc08a80950369094662d81d1024a26bc1bf8587203907fe201840503fe247c0dd880110ba1e6c2f2896283ff07fc4dc823387720f7440e85af00023f0a0ffc3ed0e5a07f40ba874d1a31077e1eb8232829726e42a589b4811302240df814b03a20e1c39c414b811201342a488b30aa6077c6228163263a4c841e1814b03fe10d44c389af132e08e635a829a83ff101420084030a861b1c399886d19e61f4a0f9c0ad035e4634022802a83bf154c2a491e103be10142018987122e4b4c0dd92ca83bf077c412885d0b764b4c266890b086a07fa0efc4050802100c0ef412f87fe10141bc837503760dec48592d30d6a217443187c50f86201c27c80ff036e06bc1a1836702820bb4487890304720c72044c04d0a92101420188750aae155404489c303e6246c0dd83d71002209409741f38aaa4c844ce83d10b56155c4e183ff080a100420181f3136a0f740f18141025e2094400825119e633b40cc847317e504be20284030b76133409787d310da00ee01d8734825f1004097425187fe101420084030f8a20041bd8cf319ce) (ReplayFast.packedGroup 6 0x1ce2056c06d0abe136c2d980ad04061d32056c5b30b4e01b409e855f0f36013c056811d009e157c26d85a70b661d3418587390b320e4c1c6850f21a21d0c35e816a827b23d43a640ad8abe136c3a686dd03bd01b60b48435015a1e6c0d18f0300da15ac78a86f10b4e1b5c22081850a3208e49ac88db0cf2475c76b90c70ff240dc2ad819f065621dc19e858109c606bc6b9813d03e5067e2b58141033e45c411fca13273e29b20d1c06d02d210d42b5816306fd05a6056806d0ad61e6c78a84130aa629f450684cf057e069452c8181152102b603680ad02d210d4378856b0b4e1b5c2d9874d04721b7469d8141082e1334946823f0d0205ac0d1832d05ee124a20bc5bb0b8620944098a6e82d316cc3cd80ad00da15ac197814102d216cc3a6823925fe0e54209855314fa105615f8a588827282c542939f14c902b6036856b02c616cc056874c88232a442058a588813295c2058a8a835f032c0d7914686ff169c29f84e30dae0cac03680bb0b020cf4065837f228e4d14204437f86fe41ca204c669084a01921bfc37f23f5100606585a706b2150420084e1084a0cf403284b3097219a2201c435087a100c7e380fb097612b2202c1c32679100e06581af09690cbe1ff85430656169c1ff854109c20cf42c78359197a10d421e804f080603ec04684bb065e4374259440387fe0cac2d380cb035e10061ac8541096a138419e41af809601540d743278b02130c608816a833f10d47818f150b4e1b5c22085190e5a1b7439d80090d020cb4193871b033e3a1a1ffc6dd0e990b565a88fad17b101b63cd85b3027201b416a43278c7a42543fa87f92022206c36685d90d4a327c79491af1ded0b561fd874d1d0d01b63cd806d05aa10d422086ef0012169c8e38681061a1cb409c85190ace1b5c367832d10a61fec1fd8e81212e39f216ac79b00da1bbc00483e52642169c8e3906f27220c3439681390a321b3c42987fb064e152438787070e260fec1ff839502821b4416a833b1cfa082c169843d098203ea1ffc9fd14364e7c511420b8d0e05ac19e8425041618aa193c13927b60fec73f40fb864e0314015406d80da10d42d386dd0ace4bfc69d90f50dae03ec46d93191b62022c25e868102d6107c196849280db1cb43cd81390a321b7497f800927b60fec73f8e870e1e1c1c3898e811d0639e431886a50d9a215442987bd0ff601b473a86d1229639f480b8e7680db39fc28c81410a660e5473e8239086620dc0368e7687f7311c50689f5020e299a1f3c26b05150e7e38f82670e4508fe21a928d233608fc24d438f871e43ea1cad31507920f4c52a42398472287a1c7c1bf0b3a033420b433fa3aa0cfa1bccfbf06f10e1e1e58825223a20c21beca210aa6288a1bdc5b9104e3efc1e590630d2a4eda1b8d3db0b7220c43b483cb074e0dc211cca23143a08e450d437994464b4c50d437593f61554548437187de4f744f7834b13cd0d6e43887d90b7621b47df86a1276d0d662c0921c868327ec54881a114d90cfe1668340867b19d43398064864f0c9c01543358796245212fc25f03d10cce383871306090bce00282f28663394439589111efd0cbe04584e3097e5042196c65d0cbe0192195c43b0dc2150a0ecc1d90b890ca62109438864f08dc059401982d200620aec3a1067d031e0b3815c8183030406341d783ae00ea190c3711dcd0c7626d85990f1505760ae802a862f057408a81b0862715a4015809525f10a561a4829486234c741c481e102c6038406e822125e50c3e8308cd085f715545d1401d803a10fa063c0c700550be61b0921e85db0e9c152933e844f209c41882a5044d0b9e1d581c881331af404c829782d60a5a10fc71709f6087c38e42e58cd6451a097c3bf279103f638f85b1208a137c26e83eb025d036e060858101ba036c07e42e3876e0ac61b790ca849f08445a640018b5e4eec2ce800121fa093c2f841eb87760704166816107c64c7c89980f703d5097e12f8e388247048c0d842538c161adc42582b0805f094c213400b801600ba16bc00b0d09003e005800e8597002c3ae42c18016200a158c00b10090a9e13480de854325cc9669032853f013c25f4017877e005a14dc04f21d50a5e3798db0851f0f1c3cf407ba012207486980c301be01ea146c3d527990a263cb8fbf186220ec87691d285070d346de427f84222f4213ecff5104d09ee1ef874725b509de1668c3084bb0d7412e4265819a4012131c747237d08be973822f00fa453212dc113213213d212cc747256d09462d6825084ab1e8c8364253802a139a128c73f0daa026209fc36d21c904063a585d0807f00fc09f8a0e807f094453f82591496040454a803f144a37941294101879609645258101152600fc512865310da334439a8a5b0cf20f9c80f425182022a4c2ca803f144a134c0f2865322c2296c4368cd11529093e06180da8203040409fc79b04a1040609f803f144a04049aa8a5b057e1d1c53f4101807e28940808a94827f04fc54a8265049e09da09fc03f144a040609f8100834b069434a9166827f283c668886d10d23efc8e9866b027d093e127803f27262892127ca4b141e00fc512824f152a19c42f286ff0dee219426684cf016a1d9c543935514b641c415f8a8d14fe4e7c6178a690fde27da127c03f144a179442e886919a204060f28a5a80af)) (q (ReplayFast.packedGroup 6 0x136c0638021006b169c027814a804b008c0108c45013a0edc1b7856b00a6009446d9359277e19e486e811f0656050401a917105b100d615e8a18804b0274011802100a601c42b5836f0f36009401a8237099a077a029c79b00a502762fb802280e3121c9394053945a08fc51e4035809e17dc2d380351ea218640bb93010cc100d62b585f704060272012c06d0826133c208840b0aa61d8c5284021806a04f401a8023076e069c01a8023076e17dc14d8ed7004200941fb8ee707ba091c93d8e2e804b008c01a836b0f3604e2010c035004617dc76b8d1b05361f3c0108ee7048e09247178f1b0142123c0b54021804a008c2fb829b06d60d0401080a100a5008601185f70f9e00d468d85a70ace05ac78a84cd1c6a00842dd4025804617dc21d84350049014e01a80230bee4f6c0b985a706d61c5410b92b1249a014c266840903b2021c25c84bb053227aa029c04f071e014c2094035804617dc2d3807109b600cc2af8035004a031e87a86f3063100960508241004a090a038c5a7004617dc1db824b086a159c14d942b2422031c03883f5046e0e341ee8e35262220942dd84cd02d649ec07640718dfa1c440128d3b00e2423a16cc2bd14bd0a6e5168a3d2812097e33d85fe8497008c2fb83b701424f6c120942b242200947a8870f046d090e0508243048100d6731803484873d4482e8e1e848328d45168a3d099e102a11fca3713fe08e607a8cd0818f297c1ba8a3d14f2086c767403b818e00ea038c071278908de76782411db9082e2d491c6840749e462280a08137136c10582030135085613480b28417012c0238510840701c403a92ba83d3169c0a541a7a55248420d1c4d1067a35720cec1e904be39041258f52832b063470a417984ce0edc95f900481db50ac905802501d9019e2c7806682d30d9437e873d22e904763d08fbb0f2e3efc412883281db03b47a88e1f0df24e142a184f5263102762d3811d23de13142f4911f00ea15140bc8169013905de2f4926482e739541218f5a82db2aec2a98ab882d710d42b385a70bde05ac2638feb0dc24cb4347416b8b0210d443b90f51fae1b9498c41678516188c142411fa23e1a3c19e83e6816f08a40bb881680cf163416c839c807715a443b4023816e04f401d802314fa02dc011879b1412019c6f9816d14f6133c2a981951e2a15ac4f840f5876603d201dc0230f36282452a8a7d076600ec54180f519a100ee0338df3016e4c0c01d81a6816f46cc97f80b681eb21b4424887081af007c8058c2e816f008c03385b307fe1d3400480b701ea27c4476836d0ad608dc18e8a1f14de035c20b8a7d14f605042a9819c81eb008c033879b1412065453e81a311ea083c50f814114f6155c1ca40b78046019c26780b714f5035e2b58202816f159c101402382ce008c06b930500ce37cc68e8d1b05521e6c2d3873901ea035c68e8d1b0e72008c98280671be60aa413383bb0f360a1c1458209018a02dc0b540f58cea0cf405b843b26b2132c261811f01a203d426684a10ad64f843738a2282d74d6408f826702d63f3c015808d260d047e1b8811e82d70eec7ee416783ca008a06bc0d7236504de16686e507c20d8400c9235060a4d8c83a40d7a5fe008a018c1ad2341008e01885490f36019c2af856b0ace008c06b837b023f27ec5098a91032a133c54540d78b4e37cc36e87d70e7e00ee1c5897502d60cf41048fb4804716cc033874d00621c4c1ff8df301ae00ec2d980670e9a00c438787130e0e0ffc2b3856b0abe15243cd811f01a2008c435931901da4f7c09b89e527ba0c6a08fc5a90ad6157c6f9811f02ce05cc7c88547041605aca0190e482e716a421d84b90cd21d0c03282092809059e2d4856b0abe37cc2998239099643940b5411f8b521314264843b02d601ce19e9254807716cc03380730e9900c603385b3006200ec1b6874d1dce121c9058ed704820afc51640fb985e2a4201dc0310b661d3468d8f151a3a1ce41ba93db079613441ad803a8063019c018831d06da3f3c36e8df30b6603ec1ac854306560cbc19e84030e2d03ee0338031042a23b47e78df30282059c07d84cd082e285207dc5a9077603ec86e907702e64c0419e40fb81f647bc06581728063019c36e85a90e3e0eec11f84db03461b0447a807f22d204cc08f8030847f019c11f82038dba16a46f9807311b6134469d8203086a01dc86e8326847f4f6c36e85a90e3e019c0398a1507924f7c98a80d102820d642a1832b080a10f420080fa81af0b3406b4239a20241d211bc2150e99035e89580d683bf10242a98410835f1b0c194407f89b614f403f9116827b347409e4031846e00ac81481c5006221020d1c5ab0382157c36084db063245a414d9438833f0f2c1e28b4282e71a1c0b5833d1b8505b69ac841b016d01ce6f986dd10b236c407084bd0d0e05ac19e86bf22460c240394169819612c209cc13907f63a1a056c82710621da4176406d847e2a42033c06d09b613a43cd85190abe02b40b48441086a43d443b86e502da3c5478180670ff240dc2ad8185220205cc8788e8680cf10b4863909500ce3b5c31c8e6b23ae3c920b9c7f9206e156c0cb832082db136c2af90f50dca21dc21a8441006613a428c889502da05cc78a81e51e0640ac76b90c70ff240dc2ad8321032e0664743936f1c5d05a6027813d9a36) (ReplayFast.packedGroup 6 0x19e40b686c10b32052c18c8b08835b0dac2dc81ad104e20941b583b507b20b3413b9151161d06b62dc882728520ed40d6828916090a0614085510aaa00fc0988a58850350a42dc88251f76297c1eb8be726c21b1c0a0811314a506b6a1485b9035a2e2479f8826827b03640498223165205cc2a88147027a2952111cb37058e2c8a109c22317d506b656f94291609069e0df83a4824f03440d381130fda1bac29a8f910bd2199c0d64093824e024c1ce8a5125ea2952093c09314a20a04049829713d60ed452f8127147e00843cd803f140621f417b882704ee294a093ca5f0bca0ec442e886510d21d9c3ec821314063f4c43e812701fe0e2c01f4213876a017c109803f192e294a14bc1690503024c1ce8a5484270a5c04f412781ae2962049c093057a28ba054c86123e63d42049c2130152049c04942138152024c3f78b2884132e6c1fb8bd483ef2bec58b8b190bca2034a2341eb971e084c5e44093815205a404941179076474c05a82e4812702a41ce8b290126448c01085b1007a1c7c0e0885902fe01e406c8a0901ae29f2049c5b107d61c7c2d98b290042082441b81c120fe167406690fb03aa164408d8029059e022c27380930bd64ccc93184c5184e411c2bd84b5050238c451940bb86c20cfa054c0a925ea02a41ce8a831652008401f81eb022e29bc66886cb10de1d944368fbf004200fc1dd836d0b661d341cd91a314fa1abc5dd908d028207dc05d4117a5ea478450440bb860a045c05d40a981520e74179835d07ce28221ffc02116510f9e668886d1f7e1e6c2f28a4486bb0bcc54143078f362ada179c36b1f6d0a5e1ee835d16ae4c6a129ca0105e633420e9c5e51401017e2ce916f00be074a07dcfbf0f2e0ecc41d8c2d0e5202d407f866b060d02a61ff8253052e02a42dc88270f2e03ec4fd40a987fe0a5c2dc88270f2e3efc2f285af037207041d9883b185a1ca405a80370cda35dc027904509ae473c05487610eed0a5e1f38297007d0f9e01f85510a9e2b54268813e84a7094c1ea803f08020f9a129c4e907aa06e401f840320c6499c2dc867d0cfe1b244138fbf07662fac393856f04a5100e02b840a880315442a589f487ff07041d28239804208e4527823913f62a441fbc5e51fee084a11cc021057208e452443e78cf6418a1d2c739009e022626880890ced0a5e2a8854b15b104fe2a8854f04222b52096c5570259049e42c83eb06da049c04780f7211a04fc35d8296873b0afc1638a2c87370db42b986c10d4e4acc38e871705a24db2115c4cd04222a2a093c3eb04a204fc093822a872b2a4464b8a7282db4d640b6438fa1f61e4c7e8438b8d824d0219fc6df067d0dfe0b98b2886f72eb41078baa85330f141d3834d05310de62cc814a86e315cc1b381b285a707bc5da82bd16f90466169811925850d6e619886f0f8e1142146c28d10d903be077810f00150ab61c882d105590d061f293aa867f0f9482892351f961d0a197c117024e00aa195c14124d907be16382bf16d107b60f681ef0fa10ca61d983b115310c9e103802a864319ec0bd430b857e0ae4557430986120d2c5524309954e0d4455e42fd8d564fc217cc3b30e9d0a9e6ac867b054d09ae16289e881b327ac041c2bf057a2aa2007c0ef001d00f61b082cd0382020c01e826b22561aec06c42f78aa20f443658be685e73fc42f242ed8f2a1e5c3ce8869104e219c970937d0b750b6628488411f960ba2155c22921c109ee1dd81c107c60d8416692cf26c60c0c899912b03b2020413d4269829209a2153c7a510e21cda134c34907f1082636f82e910823f2c6d84083838200f41b080831bfd05661df83eb0b62056206fc3b72559020e38f83bb1aca09a41f282cd038244cc10482070106037c6d8833f10710a6e136819685331544112427b854e140a0cdc0ff0335005e1f1801684ef0d8413b419b8aa2066a12bc3b9285509361eb88b882df0d8489b415f87a622e209cc085073604e2096c4cf0b7902de37283e1037e0ef41b0815f059a37cc17c80b704de01940b780b9266a04b4015830304da07620f8c3c9050506461d283c9032216e411281f12629092e7df85e4849313340634247901a1792121c3a307422902120cb9125a22be211fc01f1445065e1f090c282730d8409c4191874a065c46e933f0f2a064440941979f5e0e9446e8197267d08de1638ae8844310140154217886a080a0b6c16d0aae15545dc42038b4e4c420f8c189124102262ae808882eb0d9c0ba41df824208820ecc2fd05e503f60e080fc82470da409141a787b207c20cfc72109b9042e2a6810a82ef0f240cf4173804200fa0b5c47304ad05a61da827a82bf0f840af4157876624620a5c3b30a2504f61e4931482730eec0ab411f878e0f2c52f40ed874a0892063c86d0f424b84126935e81430f5c05040b3820e42d2050c4350b4e3eec43481dd03b603440a091771fd619e492b8546813b0504174407186860a22029cfc3071602ca011c3a7044900860118021252e014c01082e30045014e02980230042136c1db855f00663fbca1585a707b6099c37e81691b9e14f4260875a80a7008c0108231013a008c01083db04ce0d0402980710b7216ec2a493db1c6a133421a8fb9116a0aac9464071904a209c818837880a707940104025a85229e2010c02300424adc01080250ac2)))) (q (q (q (ReplayFast.packedGroup 6 0x19404e907f05b6020c2fb8131016e04ce2ce818903162e545c883d70aaa007c2d39317104a4c440688435087a04ca0c5c5e50dfe3efc1248a7883130f3c0d6942882674d3c07dc04f0441027608989e500ca044c04e803f10fa209c7df85e5142d02760898131142e179443287d9047d01961678065013a0ca407d89e90ce20b1437f805b17d62b342668ac90422062204ec065059e044c4f2809d01f72a741628a98813b0b6c041809d01f64bfc55b40fb858a27c204ec12701fe0e2c1648aaf156601fe0d280f504e9019616782db0106019407d813300fe08dc57d8b0111ca504a03fc19101ae01fc5cd8b990aa221f43609429104e02745c7407f8bca1bfc43284cd0fb221f403f85b8826709340c581331631062e1268191024e08245cd80ff0d82016c6a18bd081f7044c1678065049e2ccc5978add10fa1f3414c882716622cb4360809d86c203ea032c2cf05b6020c0328199031608dc57d8b03074e0f2414188e51f5a027457c42378bca21747dd906d058a2c446cf8b1a83170b6c041819103164bfc5cf418b81ae044c16d80830bca21744328fbb0ece1f6461685b901fe062c1c592ff05a9066603282cf03320b240f5c23715f5066639682db0106064409380d701fe0e2c0f58b9907c20b341b0940b0bc9019608982cf00ca2b8c1628adc80cb044c16785b301ae06644328065010d066608987670fb230b40cc82bc859f0b6c1188082824f0ecc09342c98bca06f60de86fe849f179437f805b10ca13343ec801f10fa2d3c1278ae684830f240a28283069a1e3c1d1855105f507ae0f5801f048206441628afe84832f245ec814522e250a433c9359159507ae41288271f761e5c83681eb058a09020f5c1eb16210af671a85b8855f0e9401f42a7859a065c0028302852f439c413419584de02e20c4c5b30052152c2a8827e81f30c6c07c8189032903e674c8e971d22385c07c8e7484a71794521413f87220b4405282ae82270b6c0f28083812603b40ed8083022604fa0c9cad51d6a2b0a09fc16906d6279409f83d9059a0af43ca8825288e27d40c9847501fe30b44f1413f93ca146414b8fbb104a0a9ca2385bb0a9e08e426682c904a6100c09f42c983aa354415c8ab0857b45444fd423984722a8a153c3d30b724c54412815310d2334456342979ab227ba089c1db01da057c0894289861e21f2089c083012603b40ed81690aa2097c51440878bca2cc2041c1db01da024c0898083057e15443cd815f10fa2b8c413882b0f9a0ecc3cb8fbf0ffe2d1c0e48729016a19ac9ae8b25081a10645a284cf010e1964235411383b603b4049811302be0c2a13fc2c51565094e54f82a7153508e65628eb515b1083e59f82f71691076e012803e83af091c2dc41bd899a3efc063409b84362ba2012c0ed06fe026c01291e10bee0c7401081bd141a2a44524867b076619c40bd41bd80420f4c0de81d70aa6047407a81dd25ca034446d8a8a83af097c4608062837b094c5094025804a026a093c2ed1fa500961bf80ed00420ed401284db0b320e941c9836b0d82157c17f8302804b17dc11c85a700420f4c0d693170b724c540688825104e050446d8fbf009e074c0df859d2012049c202804d004a10f498841ad86ea4f6c46d84d103ad009601289fa81370dfc07680930136478418e80210ad617dc514825f06fa236c9ac90e9265e17a49a2858121ea0da41da92b707ea1bcc1c48dea81370dfc07680930135066607f838a813717dc1b58a2904be152471a820f0b32013c2d390db013633a45fa819913c905b61d99317262a16e4805800e823b0ecc08e4133858a2c0203fc5b3159a00a42ab827e80cb0e94032874d1a35019636e871f0b4e37cc36084db0abe00cc39c813300fe06bc8428064829f21744328fbb0ece076c1958c2c827b19c41d8832080c70f4c98a93170b72018c06988271f7e3fcc1304113857e0ae459740ed94a201c609e809300e2053c50c8a5f01da0ed40b9811302da09dc0de416d9d6a294a089c1731d6a0ed408981ad02da2c2c111c2cd0d4d06b662d89411759044e75a83d70a964c545f381410d8e044c0d640ed943203b41118a3f0dfe133402d8a590422295a076c36d04460ed452f8a3f01ea4b8433c80ed0aa6152c01f935914ad088e111840723c22c2a111d1e115ea2c3c02d867107621bfc2f28b0917d6133442e80a10a962c320a7c16900e102ee34d86a102f501c6049813d165202ec111828900e20eec0a78a53059a1a9c52c414f82e63ad452f407186da05cc0a7854b288e0b3403888271f7e476c3578cb314050a260498a1484470eec59b822317621b04959831d1765088e1dd81730042511c5d9882704ee445458340bb827a024c5948223017629520a7c1730792152c98a815314a502ee0b9814f0a9629645c580bb14a60a064728d58829f0f2498a814102a60ba452940a7879e16e498a9317104e053c3cb8261014e20ea13ac69b25c106b68f08b0481df0f2441288271f761e5c7d681dd1f5e03bc9fe416d961e3ad4582414b8bca133c95740ed876206ec2dc88270f2e3efc61881c90e520b24166827514a60f3c3ac407187760f242dc80ed00e2209a007c063001e3f4a09eca51012604f44f5816914320a040d685550aae154414083b5007e297c0a5837b037a09dc501414b8aae051483691710f42) (ReplayFast.packedGroup 6 0xb1c515413b90ba03cc5f54129806e040c42e8fbb037602061eb81ed0101046e59d854f167903ce7dd8869015308049b040a7868a24f2051c3e920be0acc3638219063d026612f80808003029c0008061838216c40cf83eb01320fac04d808e8003000405381c1055d01269ae8c4f02ad004e2dd8339045500060008012808b069434d88e88027004c0f292fb14860ae4529401383ca024c00980a70b3215cc594836f027604a421181b7008a012425784cd0b76055c4134013861a029c2cc800f0b5e07940498b2907ba0dbc09d929d0026108c04d80f3008a12d4051822f265e1bcc38280a915d60184579409b8252108c24c40618d9619ec7078f610e62026a00ac015024207cc03040a78002029c08d815304b229f20a9c11b027f0b14524411b82a623b4053c1e50236311409f8a59014e292208dc1e50126059c0dc813f14b200fc08d8a4882cf283409fc13f03ca4e7c049413f827e054c6228a0882a7079404980fb81f61d8a0a7c8fb288d04fe0f282bf140504ce58d8c97162104c664b8fb302b9046e97d8a9114e60a341ca4113a64200fa07dc54b007d03e62a581a8813b209441388691f7e325c129407f8386137c2e3400f80fe0b6c007809c80ff01fc16d800f012603e40b48b21165d03e603f82db001e024c59a807f05b6003c0ed809300e200a42038b310a96097a03fc02923c201fa053c2b714f901fe16d800f00fe027615c807080ff0b6c007807107a600a40ed8519014e02741748141262a03e415f807e81f31d1c16c409d85b6003c01481db013a152c2038a4880ff101c03f409d814e027416d800f00e20f4c014836d0b7203e442682bb16d503e64138825059a2bec5cf80c7848a09da04ec2cd05b600a41b6800f03b614641da86a7018e16e4a23809d04ba2bfa063c3d9076a0b34412882722a209dc58140a7814e0b6c007807103b600a406380f9080e152c28c807f05022e4207cc3d3262a054c15f8b8e818f442401440a785b6003c0ed80710052101c1e98519014e031c07c40e381c62f22053c519014e027207cc25f172903be56e8c5b165d003e0148407001d038e1e78eb502a60ff45ec40c79d6a054c04e9314801f003c8f08028814f152c75a8b90813b2e942a58ba680ff2e642a58b9a80330cb438c400f8032003c0f28a16801f0064014800f25be07aa007c00f00320274524807f149d02761d9800f00320a4401492df173e255c5cc82ed024e04740e4810f020a0202007c0191402006414882db00520614053800f0a9229242a5855306da00fc04e8a46801f0f241d981bb0b724f7c98a88270f2e15bc077800e814f006401480a70a924b7c5cc836d0a96154c5cd809d172d029e1d980190b72209c3cb8fbf1fa61c9c07f86af110e2914053882d148502e63388bea8033075c0f280290172006496f82c515c5006605c81e50052006496f82c5168d00660f280b90a96031c014837d145200fc00c80f50dfe287426681fe818f288c014836d0a9615241be809d007d02e601480c701724b7c16281f705922c6a063c0b925b20b1497f81f68173038c07c82db00520ebc0c280c71fe60b1442e886517b226cc7dd87670171038e96f8028818f00a41b685490a96154c01f8fcf00323fcc33886ff03163efc37b84cd079e02d4063814f01c6025454540f9a5b20b1453e854b015503961da92aa81734d84007935e80331b9400c409d9be61b7404e8ddc81574bfc01f409d81ca0292040d36100164d7a039c2cd02ca0cbc034c1c5053500a601482db010604e416d8083005208c40b98065022627944f8828113dd019601482db010601940b9855100421c7c1dd811300d20b341548d1b19fe0ba442082ab066501a6014879b022600a4010817d02e6154416d80830462019438f83e91faa0eec1338081016a032c192868900d2051c65a8e9d1d2a35341cc87070e2601ca034c87d104e1e5c03493fd05322b82040c3e90776099c9a5828b02ce0a141cf8d4d067a0bc4156813f040e0bd40ec903523c608b446280f880d33fd4571406580520b6c04182310b661d3489f85b305b6020c118874d022601a40328519028e05f474e406985b6020c118811300ca1544107817705320e9c1098b4280cb05cc014402b837616e44128fbb104e0f5c8318be726be4d842b786630c6e1b2429282c1239e02ac3c34029805203ec13589f08053027407d85b30226019463591df01fe04c4014811b20fe0ef40df82db010604cc1f082cd06c209bc05c82a704da00ac11490e3108201640a08c6d0e9a1b1c0408069033a43dc5af82c516fd04ce099887d003e2f32099c825104e3eec7df85e51726504c5c740298b660904014942882630b6c041806520fe027463580b725fe04ca07dc065013a062407d803f20fe044c16d8083035a420c0988d5125b206640c9854f262906b616d808307b60dac1de81bf02260b34985826f017220b4153825b04da1b1c30f90e3028243dc4fd4131a1064b6411c819907f903ee0c48065013a41fc16d80830bee04c405b80fb03330f5c1e78ac681f706b42ce85b9262e209441380d11f7e4d3c2f28ab70b4e080c46d843d01f506260328189007e154404e811305b6020c12688b910fa50a41b98825104e20247df85e50e4e1abc1048475033108260a38199261620b45d2892b04b5066696c8b948313)) (q (ReplayFast.packedGroup 6 0x20c07d803f01be053c3cd8a230002135413f4105829e288c0a783a1014e29ca079c4bd095d037e06f802101064bfc59440df81be03cc041935502b22ca200dc01b0001037e0df871f020a037c2d4877081bf020c088879b01be45b46cf86c7143e27c412a8a6e81bf00fc50f80df13e10446082810fa04e0002085c79b0001041604180f301f74bfc1ff40f3810600fc06dc14f14f9020e96c8082818b000400789ec811f05cc00040838106024c2d881c101b6061438f87470bee098c5d087cb007e0314363855107e2042c5038a0d079a052418a80f30f91020e06d8185010603ec07685f7011e00fa07dc0db01f6008401f83f1020a0fc40af887d140628b441490fb06aa1e4c0cd41058f3627f207dc0db0bee00fc06f8a170572286206fc15f10fa091c51f40db81be00044f58001057227a2060cd5927624f0a047c15f1435022e01489ec8037023c08a81df0116006c060408f825e023c1c483bf039a036c7d8408b8b5e048408a81df0116014a00ac1e10622058c00a40f3901614ac82240e987560b6c0fc91ff287e03a2062ca5313d6031450140ef8f362912074d36b284503162a88268818703cc9c08343031502fe1e4854f067202b40b640198b5a15cc00c40bd878e16ec05dc3ab104e365c418403b89c600ea00cc3670dbe0d04340868701d2472c00c40b9879206ec1d093e10b760a4c41388310eb23efc3b491db05ba4cfa05bc3a70176063a04bc2bf01d901ce1af8072801716bc005407f8b3201fa012c5190049017e1dc805e80cb0614032408385b6020a03cc2db03b501c60628214806b0b6c0384033816e04da005c1c100f1000e05f8003017900060008035001616640198a47042210642b8800d899a16ec41387971f7e030a000c00f0066002c00080350ae600341b78441009e07a401f854f0672209c05c8097099e0ecc5fc866f0056293a05ccfbf0f2e166459580ef05f2220c05c8f3481df0a945954035801a002c62d803307da0004077836f0ae6025c58180fb007e3e1401a40fb806600340058c5b0ae60dbc04b8b03001e2bdc1d683ed000203bc0828afd09a203ec0644105806600340058c5b0ae60dbc04b8b03001e2bdc1d683ed000203bc2a78beb0cde00aa061c11705f100ce0058033030e030a07dc2050cd604ea04bc3df0e8e025a061c00b001a316c16189fe8173313c08b4033801a002c01983df06de15cc3a3821f0d7a0942019c0c3001e00cc1d782c300b62dc40948b8680670034061800b18b6003c07d83a901720b0c5798153027a153c3388aeb15e205ec1ed82b102ea19e41c180331b9d02e658f85e501720b2442e80f3163903ee1618aec8187002c0618187001a002c62d800113f9030e000805b1441002e061800b149102662dc88251f760262005c0c30016003447f80fb149e0dbc969885d10d233440cf8a3e81f7003c520400b824a030c006800b01f60442005c00f15ee003c4a7800d001609645c6400b81ea04741d9812719a20bb49af9361020a043c005883a82232804527811107560672088ca01148e0eac2a98110824b056c061c001018600340928a2311fe2a441b7813d033e2962092c0c3001a00040078a2300b61794542885d10ca1f642dc8125007e17dc10b806c824b3eec0798d5900da4c2c53940c3831205dc061812481f3085c42e40c3801a0dbc0c980f9007e15e406140f991c603e20c9c00d11fe0dbc0078a6d027a067c0764189801a05dc00081930311030e18b80c283530dbc0cfc3db1285030e9dd900901860c4a0c9c8ff06de0ee451492d310ba21a466890cb14310626000800f143503ee2fb80fa82ef04942bc8177001a003c0c4819f0bee1d1c01f854b0d6a19c40c9419f801e0034092817703120ea4036819f033b04449b9854b033a1e520cfc1d310ba053c0cec217007d06262f2885d10ca1f64a23803f0bee085c53641778002003c4fe939f143504460888176824b00040ce81250a9600fc00688ff001e154c1be8a65151606f4969412580020674006800f0aa6152c532803f024a17dc0c4419d801e1d8c0ccc05b14c9064e7d485f91f4904a633885e5024e04f409486f683130b243844177852e16e20a9c14b15dd04963698ae48153044407c40a187ae4c5c29192a6809b0ea40fd8188801b05dc522815302ee0284026805b001a29ea026c247014205dc0a9803f288e167453e85ad00fe1bfc02d8125099a29ec6bb8db5019201341068437231d02860508177148902860008177143e2a0c0078a6307521bfc02d85e50ce2133453d885d17d602847dd8869015200fa0bbc177058a06645278153032604942dd84cd0002285c1e488e5099e077452385ad019203446da9329099105de1628001142e0f240078a41048620c43b4817707dd06661628001142e06640078243017616ea0ccc00f0486209441883870ed2290c3f28343039e4e0451f4193858a054c0008a17149206645278193288e16e401f8553001a291a0ccca490792003c52081930b764b4c42e886903f9064e00788fb148100360df859d0b8e13842d6871f080a1b740068d3a83170f2c1124189868e460a0abc4cd02ad05de1a88a2a82b7000450b411982b604620b3c86d0f42209c05485b882af084453d415382a629140ab8153001e298c37f84cd099e29ec9cf821114f9055e5048153858a) (ReplayFast.packedGroup 6 0x1c400980030126070402b89e300ba0e94201825e80bb278c9cf89f480af015c02e800280af000c049801300e2020c1ea81c113c627c49cf80bb0b7227d42dd83a500ad020e001801301260afc00081731412036c000817304be102c2a7815680ff281c505931f02c2046407380e100d602541b84079800205cc50480a914f901c60388233000501c6001801b13e201c40b991fc80e3000c00d80130126053c4fa813113de005c8fe401380e2000c04980130342002c548800b03820e9401f83f1142501c6001823300e2002c0098003012607041d28a83007e01ce07d82c5149d01c600180930026018e0d0806180162a42009c0610006004c02ec4f10001004e001809300ba018c1e3800102e60b6c005806d142602ec009406380162a0a02ec05d021e018600589fa80bb000c049800b02162b640a78adb00be2b4415b8306808332b402087948087155412f4025804a2b8c0b78b3e806b05cc4fe8a23288e053c07a88271436325c1dd82771439009659c814f168d000e001800b1452286466888710fb2009450d802900f2511c511833911e6106451040258016000c50c8a2919a221c43ec886d0f2e009401f817300022794656801f13fa069c51140258016000c50c8a2919a221c43ec886d1f7e511c51183ad0816133426782051441000e001803507a60b6c0128079001e0eec0328029008613a4095805d1d6a334433d887122e21e940a08151029a4d7c8d580d103aa01c4205825f099e1524030806306d206cc04a88ab05ad018e00783bb001616cc3a6839a80c3088c503405d8052010c09584e9006a0f4c03c8065001e0b6c00588c103aa284c0b6854f1b522a2a021c00f04e601e401a80290086334433d886d10e245c43d287d9028205449af944701a622c412f80b704c2152453e81231419010e01a80790052002c4608a910a96018c0858a12803306fc1574003800600640b9800113d600fc0058a5f01da010c52c83a51f0a06fc52b8a03099e16da021c1a101d900660058a5f111e03b412689eb00020eb40a782ed14b2409c501883b185a02d408681031aee02642a78a5680070f4c00c800319a219ec43891710f4a1f640ee80d101aa010c01f817311b60004532812d13d9010e43887d9112e051c0a6944713da299c000902705ae2812001c01900060f4c66888710f4a07740688173007e002c205825f099a010c8f783a5265e372a021c54901a205cc000803f03ea4f6a001c019049a053c1d683d30376334433d813d0816097c436886f10e221a48b8817b099e148c290851d1f7e15bc0a8814d014219bc336869d0faa1c9c069849d0f0e1ac413087750efe0b2c3f582c10006103c321829d043a1d6404882e105be010a00cc00b14da00640b982b9149d006600588c1029e057c54889fb0002409c50980630a9e061c545400b801600a400c871f001e0fa47ea805d04ce06048b6868d06da1b6c37986fb211a0234159902d249e06d202ec3bb06be01a403982cd239a0594193400b8016018402e801900fe4d540628a1b0322281203fc01900fe002c6f28a1a80ff05cc005805d003223946ac8d9f14c101860df801900161e6c2ce806126aa286a033c6ff14810186005805d00320f2406292ff22da171c01f86c709ae15440e3405d8016020c53140198032002c04b40198016020c00c806514c5006600580930106287c00580c5003203b404188a30f36282408a806309a208442a58a7c8033002c041807902e6000455f400b8032061406f82db010601841a9807f07d6448c42c814100160fc40838cad0f3e0fe401f81730f320ddc2a4855500ba4c841e082710f860bbc09f80670d5e1664287400b80fe0794041837f003201fc1f580df0106061442c85b10e3e146404d8599001603f444490c901e6032c594409b8342283203fc061003201fc0c883f102e6045a03fc0190136018406f807f0155026e03080830032026c0c883f102e64f6204dc01900c2037c041837f00ff13544fe4061803201fc03083f1015501fe041801900c20fc41bf40618106037c504401980c2079400c406180c2020c06c4061803201fc0008de500c200040b9814f082901fe00c8083000205cc03080da8033030400c8173000209aa00cc0c10032367c03f89e50742029c4f7407f8032053c06080ad0002099c8b681810de6367c34685ad1446287404d807f011a028a056c01922da1b5436d8d9f01820e840538001029e037c5038a731136068c05f8a708033030400c82bf13d5006606f8019029e288c50c89fd017a13342678211144100661d080a70002053c00c80ad0b720ce41d080a711ca3eb429180090db61b7c36a8105034629c200cc0df1406283450380b90032133c50540c1810603040b9800113e1030604180df029e16b407f83e9030245b43468d9f0d8e1bcc0608aa1168e000404d807f04ce023496e40c19412030453740ff8106037c06d8a1f13e215cc07f80b51aee04545838baf0672153c41288271f760a946ac8edd06ce2ea208aca091146018c2a78a7a81ff295450488a300c61bdc2a7866b019229ea06fc79b01be020c9aa8b2881f70e841a9855110fa43ec0668023104e03fc1bb87c11f7e0bac39481f92751037e06f879b01f6045408bc2c5142d045600080df04d60e841a984d507e608ec01f4111800227a40d08a4881f7))) (q (q (ReplayFast.packedGroup 6 0x15e0008a5c80ab000454740498002289a022c0011499010e0008b9c808300045ae403580022df2015c001142100a60008a3a804b00044fc402380022a5a010c0011511007e1e59414802f000400b401b80020b4a006c001001a29aa005c81f001606a400980010f360b14526401786a228ea009c0011501002e40f800b23c2003e0008a6a801b4b4c547400b903e00040f7881f00020eb45408a5d18b623fc5478a970d6a4a6c6684003a7a2000600181e5001a0004007802900064b7c00985b300420eec005874d002e0e6c01a40178b66002c000800f0052000c96f874d0026005c006808f00420eec75a81671f7e02dc58883b323a60e6c33780e30a9600aa00bc0030002003c133802925be0eec00585b30e9a346c68e8196801b0004001800f0776002c00d8ff50f4204e451480010052023c0058d5914f1000602180010082009400b808b001a290433881991afe1bda006c1730aa2008a000c041004a005c001800100420edc00f92c10086008c9bf8549001a046a020c01f0086009400b8a63034a1334267821114c9009600b80250082299a012c043002e299c06b808b0086007c2dc882707662fac7df91a3002e182c41288690006023c64b802b14c2408c0124043802e004c5024041802e15542a5808f0115009600b8a1a803f005c0058a6c802f009400b801f273e01040b9803f273e010c65687970f3a209c43385bb23a613343358dcb074a19c4088404393ea27a40c3805b13e501062a485190aa24fd400689f4804b005c00f801313c615442ab809b007e0224505401f802e007c012808f0a9e00042a48013000601041db92c126fe28840068034808301140098079001a29ea012c01f002e023c2a785490026002c0368a8b001b166420c800d0421007e00b808f0a9e0004001801b003e0b8c0478013141204c405b807f13f9007e047854b0026283200ccfbb0101005e00c80250082007c00b85b9104a209c4348797195a010c1bc803e8087325c4f74017803200940208013075a16e44138fbf0e4e1abc00b803f09b616642af8fc12872015409a81c30749005e00c8025003e16e441288690082004c64b8a9b049a005c570401f80320094020801f0035010602085b9104e1e5ca118fbf054a220c8d186af05c215cc0748ebe8083010404780130b7220944348c97140d010604780010026000c0058b130b72209441888690ed205741718132804b0064012804107560d942dc88270f2e0b9c05a802317d619ac024401f803e00fc26d855f0b320be484d40238046000a020c025008216e44138fbf0026074a020c3651fde000a012c0250082010c2dc82270b72209c3cb8cad13e1010600c80410087009400983ad1412062c1a889fe804b006c021800b13f62a0c01283f10225010e00c801b008316e441383670ae60a9476e4025801627ec0c88a28803f002c1f889fa8033000c00c80410b722094413883110d21e5c3b480430756007c65682e726e6325c05a8ac500022fac152866b0bda40145e44019802616e441387970086508c1fd80410b72010c00c82270002004c02085b9104e010c00f83ab1f7e000c1868beb2346182c01590230049010e009876314190106009800b00d9008e1db827d0b71007e04780130b72209c3cb83fb2845006e009800b1425006600183630001004e00b801b0032004c032800b037e29b450d824d055d006e00c801300ca002c5368a1b14ce0f5c126855520c605cc01f93170cf2351c0334019803206fc1d2801300360d4c01f8551003e0f2c011401f8026006c00580728033006400d83a100260d4c2ce81bf0006010419a86ad0fba1f8433c8fbf0fb2007c0218021010e16ac0f380eb26b213247c8804f2085010e009804100360f2c1a980428083018c00940198082004c00d84d50031010600d80b70026006c1a983a1267e1f843ec801f00c1006e02b8041002606fc00d85510aaa00fc0b9805f074a04441648a228037015c020800300ba0eb42dc8beb0cd60994038805f0036027401f40718cd6004c0df83a5019200fc1268a170296288202ec05700060eb45f5866b0ce2099408840578026068402b8551037e0abc53e4057875a2fac33880ee8083004c0d0800b037e2a441578013001621f43cd88270496293a00dc3b900f5005e0f28002802706fc0858013002e00fc02f89e5074a002c4fd808b13ea1d8c96980f927b5005e08580030036042c00b89e9001627ec1258166803707944f240178216004c00b89f5187a000c01480cd02f1005e085814f0115004e08589f1002605cc1354013821627c4135810b13e2004c4fa800b13f6022c09889ef0036005c4f2401b801627ec045813113de0e8400189e706a2030c3ed87e48027002c4fd808b0742152c0c5835113cd000e00180410036004c04981c114060fc4656803f0f2e0e94413801f14b10106001800b003608cc02080130126070452a811f06a60cd43f087d9003e29641d28043807e1544011401b8082006c00183dd0b5e004c04989eb00864bec51681e314a60d1c328401b8036010400980030126280c0228a548087004c04789ea8037000c119800300360362020c00b14be004e02b80130006024c0e0805d04660a2401f83a50082010c506405d80ae004c00181c100e200fc1d2804300b901c602b82890025017615f8a7c80af) (ReplayFast.packedGroup 6 0x2c00280450e1e1bec0008009000e149c77c8efd001a389c025823d008d001e7488e97001e3a4a002c00b007600b4428800707260e3463d83370009001e01d803d0016001c00892cd009e0072003c03b007a002c018843f205e17cc2f38043005e0a7a002c00b007a49340168819070a0e4c1808023000a33a2000c03b000200840129191000e1c4c0094007809e00f40008021004a001c0188037008e01dc01a4007804a007c01e8001005a013c01080450082011c014804900ee001c8ea80cf094e0f8c00d852e806b01442138cdf0bd600e2000c03d004a000463191050286010c2978031053d007e01d801f004a00f4016817f259a00a200fc025007a014421385eb0a5e013c01d804d095200d400f404d8382007a012d0c1007a000c299853b220a21440c1852f009e013200fc02d02f900560298025003e00347524013802a015402b80131cad00567cf8f93002a394a02bc00f00a90076014804d00a2109c2f585e7003a139a02acf97001a393a029ce1b1c32005c70e40018baa0002026c063000101261508000808f06ac00040458ba20002021cc23000101062e08000807b15b4000403b8ac6000201bc5a1000100d62d280008067134c00040318b2a0002016c577000100ae2c28000805325cc000400b8aea0002002c00b0009006e36c93a28017002c00d40279c4a005c71540198052009c00c80171c7d00a67b38e3d003e3dba013ce3b001a3da2012ceab00323a9a011c1010001006e002801b16ea0d245b7401b9582006a010c64d281d007e23080208033116c010401788b2008200ac4550041004e2278020801f1134010400d88ce0082005c35706a60d345b64005861201745544003892e010c01040018016000400783bd037e0d84014800323760ba4420803b00fa001487080f10b6202c40578052800b003c000800b08ea0154014802506c2007c001803b007e1b7c0df83bd2376004c16692cf266a1abc35d801523b636c442e800d0091000e007800100160b341de81bf00060114002801700ae0f840ca40058046007c009800300520f2c007800b06c200048c280050032015a002c00f00160d8400083bd059a0c0c002802508ea0154034803307c2187c01f88bf02e208a42a684d9028201244548058803f011c005400d828e3eec40493d51fbe465c02b400b801e007c00581690025002e006803f0016203c3d38029004a007c007800128260124032809e801b007c2fb800c8017016c007801f0002002c01280270d8e00b4009802b074e0d3402a8939009236c40ea8045056e1a3402b402d8b9a007a015c001001600942a68013058a011402d800100160094009834d074e0524007802d00820fba013c05b0002002c0128149004e3f7c02a4027800231ac007401f8046003c000801f046601241b58027027a1e6c022402780be003a00fc013074e016c01a8027004a07c400f8048804f003c88a8000801f000c02280270002095c007402980160002010c021020229ec1638a3480370d3c5de40158cce00c2007c04d0001000e3cd8001800200dc00184f10019000e000801b004a00ac02d80010006003c118805702d2008c0148cd1069e086c43787c706460052001c003000200ac02d80250046233c00a402b80024bec0238013006e0004015802500c2008c42c803d01d6003c147805680c31ed4007827b0d5e1b0482d810900a9011e0aa8037808a0b0c014402d87860f141e8801301ca008a013c2c50025007e15f80608033011400bc2b500510006000801700ae000c15f8012802f000496c800d80260b1c0144001804e00ac01180490002015c0068013002e011c00983bb05fa1d3468d808500b60d2c014401780260ecc0dc800f002e007c5db87bf0fb600dc0818018802f003c00b8012801b015c1b783db1fde4d6c1fa804507064ed40064001809200040114027809200ac01280670766009c011806b00261ed4442800f005a016a035c06b001e0dac000805fa6b6015a000c001027a017a035c0b3284a05040a2803f00b60f641b286e506760e04a15402780ce009402480270bee05a401f9425001d009e03380250092004c1d982c50f3e011400783bb057e015c013805500d600fc5fe81f10f4209dc02d406b9be6377426d855f035e0292013c06b004d00b60168bb700d70d5c014406780920f3c1e483d700b6004c985802280cb448c03b8858802b005401f403b877a06fc16683e523761bbc10591a10676193c01d8e6280c7165423e403b8546468200ac015004a00ec00781c12642016c1d2829500a901860f28056808f0b14022403b85e6006e0f2801a802b078403081630ad606d40d8804701c2037401d80f701ce01ac00a92f080c3058c2b59143188a01841ac85650035018637e856b02c60784030859f0ba6160425d941080c3450c622801a80bf19ec9729171254a09e4436405d86122b0455f404380860cc439588ae80870cc4021845b08863932021ce47089e3e0201ac035058e0b0c021402d86c20b343ed80c70fb900360068ff318b600aa003c007046a0e5c1c2802d0cd60a1c91c404d80b6003c1dc805d004a1e6c0e8804500aa1ad496988630f860134014405d8466012402d800f052a0154001802306b6233c36381cb007d000e3a3800280830e3c3ef4035806a0b140204001800222ea02dc00114ed)) (q (ReplayFast.packedGroup 2 0xf40018f0b1e36005c0068ef702d638ba001c03300021c4c38a800b1e163c6c0078f02800300cc000870f00890006002800b0012000400a80070022002c01d80050012000c4288f50802300b44f34009801201d40378046801300b40059283006200142574007803206340138e28800b00cc016803b007e) (ReplayFast.packedGroup 0 0x15803300021c4c38a800b0076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29177 : (runProg 6 (evenMask 217) (s29177,get4 s29177 0) p29177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [12] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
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
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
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
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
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
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h46 h47 h56 h62 h64 h72 h80 h84 h102 h103 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s29177 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z906,(R (R Z4753 u8 8) u72 72),Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5986,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6668,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z3984 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1139,(R (R Z4854 u8 8) u72 72),Z1139,Z1139⟩,⟨Z1856,(R Z6168 u64 64),Z1856,Z1856⟩,⟨(R u103 Z2827 103),(R (R Z7196 u16 16) u80 80),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z460,(R Z4190 u84 84),Z460,Z460⟩,⟨Z1354,Z5096,Z1354,Z1354⟩,⟨Z2171,(R (R Z6324 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u124 Z3087 124),(R (R Z7459 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z563,Z4422,Z563,Z563⟩,⟨(R u93 Z1485 93),(R Z5375 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),Z6508,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3382,Z7735,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z957,(R (R Z4774 u8 8) u72 72),Z957,Z957⟩,⟨(R u102 Z1755 102),Z6020,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2554 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (R Z4004 u8 8) u72 72),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1186,Z4926,Z1186,Z1186⟩,⟨(R u102 Z1962 102),Z6204,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z7331 u64 64),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z496,Z4236,Z496,Z496⟩,⟨Z1383,(R Z5193 u84 84),Z1383,Z1383⟩,⟨Z2198,Z6352,Z2198,Z2198⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z595,Z4491,Z595,Z595⟩,⟨(R u29 Z1501 29),Z5466,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6548,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3462,(R Z7816 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3797,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z994 24),(R (R Z4800 u8 8) u72 72),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1818,Z6070,Z1818,Z1818⟩,⟨(R u49 Z2591 49),(R Z6838 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z281,(R (R Z4045 u8 8) u72 72),Z281,Z281⟩,⟨(R u24 Z1212 24),Z4991,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u103 Z2022 103),Z6252,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z2988 124),(R (R Z7405 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z512,(R Z4292 u84 84),Z512,Z512⟩,⟨Z1412,Z5248,Z1412,Z1412⟩,⟨Z2238,Z6392,Z2238,Z2238⟩,⟨Z3261,(R Z7538 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4552,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1552 u126 126),Z5598,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2467,Z6584,Z2467,Z2467⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1042,(R (R Z4826 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1834,(R (R Z6112 u16 16) u80 80),Z1834,Z1834⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6944 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u103 Z341 103),Z4123,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1317,Z5061,Z1317,Z1317⟩,⟨(R u109 Z2121 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3033 124),(R (R Z7439 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z544,Z4344,Z544,Z544⟩,⟨(R u124 Z1443 124),(R Z5327 u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2272,Z6430,Z2272,Z2272⟩,⟨Z3329,Z7628,Z3329,Z3329⟩⟩,⟨⟨(R Z772 u80 80),Z4708,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1590 93),Z5842,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2498 49),Z6620,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3716,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z927,(R (R Z4757 u8 8) u72 72),Z927,Z927⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5994,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2526 49),Z6680,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z162 u8 8),(R (R Z3990 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1144 u88 88),(R (R Z4863 u8 8) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1860,(R (R Z6174 u16 16) u80 80),Z1860,Z1860⟩,⟨Z2831,(R Z7247 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z472,Z4202,Z472,Z472⟩,⟨Z1358,Z5105,Z1358,Z1358⟩,⟨Z2179,(R (R Z6332 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u124 Z3091 124),(R (R Z7466 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z568,Z4432,Z568,Z568⟩,⟨(R u93 Z1489 93),Z5419,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),Z6520,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3413,(R Z7753 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,(R (R Z4783 u8 8) u72 72),Z979,Z979⟩,⟨Z1765,(R Z6028 u64 64),Z1765,Z1765⟩,⟨(R u113 Z2558 113),(R (R Z6785 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4008 u8 8) u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1192,(R Z4941 u84 84),Z1192,Z1192⟩,⟨(R u102 Z1968 102),Z6212,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2927 113),(R Z7361 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z500,(R Z4254 u84 84),Z500,Z500⟩,⟨Z1391,Z5208,Z1391,Z1391⟩,⟨(R Z2211 u47 47),Z6364,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z605,Z4511,Z605,Z605⟩,⟨(R u29 Z1505 29),Z5521,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z6558,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3488,(R Z7831 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3843,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z998,(R (R Z4806 u8 8) u72 72),Z998,Z998⟩,⟨Z1822,Z6080,Z1822,Z1822⟩,⟨(R u113 Z2604 113),(R Z6847 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4062,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1254,Z5002,Z1254,Z1254⟩,⟨(R u103 (R Z2027 u101 101) 103),Z6260,(R u103 (R Z2027 u101 101) 103),(R u103 (R Z2027 u101 101) 103)⟩,⟨Z3011,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z522,(R Z4312 u84 84),Z522,Z522⟩,⟨Z1416,Z5267,Z1416,Z1416⟩,⟨Z2242,Z6406,Z2242,Z2242⟩,⟨Z3300,(R Z7556 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4572,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1556 29),Z5656,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2475,Z6592,Z2475,Z2475⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3880,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1076 93),(R (R Z4832 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,Z6126,Z1838,Z1838⟩,⟨(R Z2731 u101 101),(R (R Z7080 u16 16) u80 80),(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨(R u103 Z345 103),Z4130,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1327,(R Z5073 u84 84),Z1327,Z1327⟩,⟨Z2136,(R (R Z6306 u16 16) u80 80),Z2136,Z2136⟩,⟨Z3038,(R (R Z7444 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z548,Z4366,Z548,Z548⟩,⟨Z1451,(R Z5335 u84 84),Z1451,Z1451⟩,⟨Z2277,Z6438,Z2277,Z2277⟩,⟨Z3339,Z7691,Z3339,Z3339⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4736 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),Z5960,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2507 113),Z6636,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3725,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z931 u84 84),(R (R Z4763 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1734 u38 38),Z6002,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2530 49),(R Z6700 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z166 u8 8),(R (R Z3994 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1148,(R (R Z4888 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1864,Z6182,Z1864,Z1864⟩,⟨(R u56 Z2841 56),(R (R Z7298 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z478,Z4208,Z478,Z478⟩,⟨Z1365,Z5127,Z1365,Z1365⟩,⟨Z2184,(R (R Z6340 u16 16) u80 80),Z2184,Z2184⟩,⟨(R u124 Z3096 124),(R (R Z7471 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z575,Z4467,Z575,Z575⟩,⟨(R u93 Z1493 93),Z5447,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R Z2328 u101 101) 109),(R Z6532 u64 64),(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3430,Z7770,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z984 u84 84),(R (R (R Z4787 u8 8) u72 72) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1789,(R (R Z6042 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u49 Z2577 49),Z6799,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4021 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),Z4956,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6228,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u62 Z2953 62),(R Z7391 u64 64),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z504,(R Z4262 u84 84),Z504,Z504⟩,⟨Z1400,Z5215,Z1400,Z1400⟩,⟨Z2223,Z6376,Z2223,Z2223⟩,⟨(R (R Z3233 u61 61) u64 64),Z7495,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z614 u80 80),Z4516,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5535,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2424 109),(R Z6566 u64 64),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3855,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1002 24),(R (R Z4813 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1826,Z6088,Z1826,Z1826⟩,⟨(R u113 Z2615 113),Z6857,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z4075,Z300,Z300⟩,⟨(R u93 Z1287 93),Z5011,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 (R u102 Z2057 102) 103),Z6270,(R u103 (R u102 Z2057 102) 103),(R u103 (R u102 Z2057 102) 103)⟩,⟨(R Z3023 u60 60),(R (R Z7417 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z530,Z4318,Z530,Z530⟩,⟨Z1424,Z5297,Z1424,Z1424⟩,⟨Z2249,Z6414,Z2249,Z2249⟩,⟨Z3318,Z7582,Z3318,Z3318⟩⟩,⟨⟨(R Z720 u80 80),Z4652,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1566 29),Z5711,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2485 u80 80),(R Z6600 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1091,(R (R Z4839 u8 8) u72 72),Z1091,Z1091⟩,⟨Z1847,Z6138,Z1847,Z1847⟩,⟨(R u62 (R u56 Z2749 56) 62),(R Z7127 u64 64),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u1 Z420 1),Z4143,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1335,(R Z5082 u84 84),Z1335,Z1335⟩,⟨Z2156,(R (R Z6312 u16 16) u80 80),Z2156,Z2156⟩,⟨Z3051,(R (R Z7448 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z555,Z4378,Z555,Z555⟩,⟨(R Z1460 u84 84),(R Z5342 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2283,(R Z6448 u64 64),Z2283,Z2283⟩,⟨Z3355,(R Z7711 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4740 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1639,Z5968,Z1639,Z1639⟩,⟨(R u113 Z2511 113),Z6648,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z936,(R (R Z4770 u8 8) u72 72),Z936,Z936⟩,⟨(R u102 Z1749 102),Z6012,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2550 113),Z6769,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z3999 u8 8) u72 72),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R u24 Z1155 24),Z4906,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1868,Z6196,Z1868,Z1868⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R Z7304 u16 16) u80 80),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z489,Z4216,Z489,Z489⟩,⟨Z1376,Z5142,Z1376,Z1376⟩,⟨Z2189,(R (R (R Z6345 u16 16) u64 64) u80 80),Z2189,Z2189⟩,⟨(R u124 Z3102 124),(R (R Z7477 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z585,Z4476,Z585,Z585⟩,⟨(R u93 Z1497 93),Z5457,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z6540,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3454,(R Z7790 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z990 24),(R (R (R Z4793 u8 8) u72 72) u84 84),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1800,Z6058,Z1800,Z1800⟩,⟨(R u49 Z2587 49),(R Z6817 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4028 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4969,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u103 Z2009 103),Z6238,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 Z2975 124),(R (R Z7401 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z508,(R Z4276 u84 84),Z508,Z508⟩,⟨Z1408,Z5236,Z1408,Z1408⟩,⟨Z2232,Z6384,Z2232,Z2232⟩,⟨Z3242,(R Z7521 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4531,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1529 93),Z5544,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),Z6574,(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64)⟩,Z3501⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R u24 Z1006 24),(R (R Z4819 u8 8) u72 72),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1830,(R Z6100 u64 64),Z1830,Z1830⟩,⟨(R u56 Z2647 56),(R Z6877 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4099,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1304,Z5041,Z1304,Z1304⟩,⟨(R u45 Z2084 45),Z6284,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3029 124),(R (R Z7434 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z539,Z4326,Z539,Z539⟩,⟨(R Z1437 u60 60),(R Z5317 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R Z2263 u60 60),Z6422,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3323,(R Z7611 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z741,Z4675,Z741,Z741⟩,⟨(R u93 Z1580 93),Z5737,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2492 49),Z6608,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3978 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1108 24),(R (R Z4848 u8 8) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1851,Z6148,Z1851,Z1851⟩,⟨Z2787,(R (R Z7191 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),Z4164,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1348,Z5090,Z1348,Z1348⟩,⟨(R Z2161 u46 46),(R (R Z6318 u16 16) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u124 Z3083 124),(R (R Z7453 u16 16) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z559,Z4384,Z559,Z559⟩,⟨(R u29 Z1475 29),(R Z5357 u84 84),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u124 Z2288 124),Z6500,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3373,(R Z7726 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z883,(R (R Z4746 u8 8) u72 72),Z883,Z883⟩,⟨(R (R Z1656 u80 80) u88 88),Z5974,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z6658,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3665,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z907,(R (R Z4754 u8 8) u72 72),Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5988,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,(R Z6672 u64 64),Z2522,Z2522⟩⟩,⟨⟨Z139,(R (R (R Z3986 u8 8) u72 72) u84 84),Z139,Z139⟩,⟨Z1140,(R (R Z4858 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1857,Z6170,Z1857,Z1857⟩,⟨Z2828,(R (R Z7199 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z465,(R Z4191 u84 84),Z465,Z465⟩,⟨Z1355,Z5101,Z1355,Z1355⟩,⟨Z2175,(R (R Z6326 u16 16) u80 80),Z2175,Z2175⟩,⟨(R u124 Z3088 124),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z564,Z4427,Z564,Z564⟩,⟨(R u93 Z1486 93),(R Z5376 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2316 109),Z6510,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3384,(R Z7740 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z959,(R (R Z4777 u8 8) u72 72),Z959,Z959⟩,⟨(R u102 Z1756 102),Z6022,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2555 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4005 u8 8) u72 72),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1187,Z4930,Z1187,Z1187⟩,⟨(R u102 Z1963 102),Z6206,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z7352 u64 64),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z497,Z4250,Z497,Z497⟩,⟨Z1384,(R Z5194 u84 84),Z1384,Z1384⟩,⟨Z2199,Z6358,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7484 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z599,Z4492,Z599,Z599⟩,⟨(R u29 Z1502 29),Z5488,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2411 109),Z6552,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3463,Z7824,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z61,Z3799,Z61,Z61⟩,⟨(R u24 Z995 24),(R (R Z4801 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1819,Z6074,Z1819,Z1819⟩,⟨Z2600,Z6839,Z2600,Z2600⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4047 u8 8) u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4992,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u103 (R Z2024 u101 101) 103),Z6254,(R u103 (R Z2024 u101 101) 103),(R u103 (R Z2024 u101 101) 103)⟩,⟨Z2992,(R (R Z7406 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨Z513,(R Z4296 u84 84),Z513,Z513⟩,⟨Z1413,Z5257,Z1413,Z1413⟩,⟨Z2239,Z6394,Z2239,Z2239⟩,⟨Z3263,Z7546,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4563,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,Z5611,Z1553,Z1553⟩,⟨Z2469,Z6586,Z2469,Z2469⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1044 29),(R (R Z4827 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1835,Z6114,Z1835,Z1835⟩,⟨(R u49 Z2682 49),Z6951,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4124,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1321,Z5062,Z1321,Z1321⟩,⟨(R u109 Z2122 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3034 124),(R (R Z7441 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z545,Z4347,Z545,Z545⟩,⟨Z1445,(R Z5328 u84 84),Z1445,Z1445⟩,⟨(R u124 Z2274 124),Z6432,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3331,(R Z7629 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4733 u8 8) u72 72),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1591 93),Z5954,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2502 49),Z6624,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z928,(R (R Z4758 u8 8) u72 72),Z928,Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5996,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),(R Z6688 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z163 u8 8),(R (R Z3991 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1145 u88 88),(R (R Z4867 u8 8) u72 72),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1861,(R (R Z6176 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u103 Z2832 103),(R (R Z7293 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z475,Z4203,Z475,Z475⟩,⟨Z1359,Z5108,Z1359,Z1359⟩,⟨Z2180,(R (R Z6334 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u124 Z3092 124),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z569,Z4447,Z569,Z569⟩,⟨(R u93 Z1490 93),Z5436,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6524,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3417,(R Z7758 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,(R (R (R Z4784 u8 8) u72 72) u84 84),Z980,Z980⟩,⟨(R Z1786 u39 39),Z6030,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2574,(R (R Z6787 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4009 u8 8) u72 72),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1193,(R Z4942 u84 84),Z1193,Z1193⟩,⟨(R u102 Z1969 102),Z6216,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2939 113),Z7371,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z501,(R Z4256 u84 84),Z501,Z501⟩,⟨Z1394,Z5209,Z1394,Z1394⟩,⟨(R Z2212 u47 47),Z6366,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨Z606,Z4512,Z606,Z606⟩,⟨(R u29 Z1506 29),Z5522,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2421 109),Z6560,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3489,(R Z7847 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,(R (R Z4807 u8 8) u72 72),Z999,Z999⟩,⟨Z1823,Z6082,Z1823,Z1823⟩,⟨(R u113 Z2605 113),Z6848,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u102 Z292 102),Z4063,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u29 Z1255 29),Z5005,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6262,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨Z3018,(R (R Z7412 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z524,Z4314,Z524,Z524⟩,⟨Z1418,Z5270,Z1418,Z1418⟩,⟨Z2243,Z6408,Z2243,Z2243⟩,⟨(R u124 Z3309 124),(R Z7560 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z715,Z4587,Z715,Z715⟩,⟨(R u29 Z1557 29),Z5666,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2478,Z6594,Z2478,Z2478⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),(R (R Z4833 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1844,Z6130,Z1844,Z1844⟩,⟨Z2734,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z346 103),Z4132,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1328,(R Z5074 u84 84),Z1328,Z1328⟩,⟨Z2150,(R (R Z6308 u16 16) u80 80),Z2150,Z2150⟩,⟨Z3041,(R (R Z7445 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z550,Z4367,Z550,Z550⟩,⟨(R u124 Z1452 124),(R Z5339 u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u124 Z2278 124),Z6440,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3351,(R Z7696 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4737 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1595 93),Z5962,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2508 113),Z6638,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z932 u84 84),(R (R Z4767 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1735 u38 38),Z6004,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2531 49),Z6704,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z3995 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u24 Z1151 24),(R (R Z4889 u8 8) u72 72),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1865,Z6184,Z1865,Z1865⟩,⟨(R u56 Z2843 56),(R (R Z7299 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z483,Z4211,Z483,Z483⟩,⟨Z1368,Z5137,Z1368,Z1368⟩,⟨Z2185,(R (R Z6341 u16 16) u80 80),Z2185,Z2185⟩,⟨(R u124 Z3097 124),(R (R Z7472 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z579,Z4468,Z579,Z579⟩,⟨(R u93 Z1494 93),Z5448,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z6534,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3434,(R Z7775 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z985 u84 84),(R (R (R Z4788 u8 8) u72 72) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1791 u39 39),Z6046,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2578 49),(R Z6805 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z244 u101 101),(R (R Z4023 u8 8) u72 72),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨Z1200,Z4959,Z1200,Z1200⟩,⟨(R u102 (R Z1974 u101 101) 102),(R Z6230 u64 64),(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u62 Z2964 62),(R Z7394 u64 64),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z505,(R Z4264 u84 84),Z505,Z505⟩,⟨Z1403,Z5216,Z1403,Z1403⟩,⟨Z2224,Z6378,Z2224,Z2224⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7500 u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z615,Z4525,Z615,Z615⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5536,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2435,(R Z6568 u64 64),Z2435,Z2435⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3856,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1003,(R (R Z4814 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1827,Z6094,Z1827,Z1827⟩,⟨(R u113 Z2616 113),(R Z6862 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z314,Z4079,Z314,Z314⟩,⟨(R u93 Z1292 93),Z5014,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 (R u102 Z2058 102) 103),Z6272,(R u103 (R u102 Z2058 102) 103),(R u103 (R u102 Z2058 102) 103)⟩,⟨(R Z3024 u60 60),(R (R Z7418 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z531,Z4320,Z531,Z531⟩,⟨Z1425,(R Z5314 u84 84),Z1425,Z1425⟩,⟨Z2253,Z6416,Z2253,Z2253⟩,⟨Z3319,(R Z7587 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R Z721 u80 80),Z4656,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1567 29),Z5716,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2486 u80 80),Z6602,(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,(R (R Z4842 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1848,Z6142,Z1848,Z1848⟩,⟨(R u102 Z2770 102),(R Z7169 u64 64),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u1 Z421 1),Z4144,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1341,(R Z5087 u84 84),Z1341,Z1341⟩,⟨(R Z2157 u46 46),(R (R Z6313 u16 16) u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z3079 124),(R (R Z7450 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z556,Z4381,Z556,Z556⟩,⟨(R u29 Z1468 29),(R Z5345 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 Z2284 124),Z6494,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3357,Z7713,Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4741 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1645,(R (R Z5969 u16 16) u80 80),Z1645,Z1645⟩,⟨(R u113 Z2512 113),(R Z6650 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R (R Z4771 u8 8) u72 72),Z941,Z941⟩,⟨(R u102 Z1750 102),Z6014,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2551 113),Z6771,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z4001 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u24 Z1158 24),Z4909,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1869,Z6198,Z1869,Z1869⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R Z7305 u16 16) u80 80),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z491,Z4227,Z491,Z491⟩,⟨Z1380,Z5147,Z1380,Z1380⟩,⟨Z2191,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2191,Z2191⟩,⟨(R u124 Z3103 124),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4486,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1498 93),Z5458,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),Z6542,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3456,(R Z7795 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z991,(R (R (R Z4794 u8 8) u72 72) u84 84),Z991,Z991⟩,⟨(R u103 Z1808 103),Z6062,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2588 49),Z6829,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4029 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u24 Z1206 24),Z4972,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u103 Z2010 103),Z6240,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z2976 124),(R (R Z7402 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z509,(R Z4287 u84 84),Z509,Z509⟩,⟨Z1409,Z5237,Z1409,Z1409⟩,⟨Z2235,Z6386,Z2235,Z2235⟩,⟨Z3258,(R Z7530 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4532,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),Z5566,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z6576,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1007 24),(R (R Z4820 u8 8) u72 72),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1831,Z6106,Z1831,Z1831⟩,⟨(R Z2652 u60 60),(R Z6882 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4104,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1307,Z5046,Z1307,Z1307⟩,⟨(R u109 Z2110 109),Z6286,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3030 124),(R (R Z7435 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z541,Z4327,Z541,Z541⟩,⟨(R Z1439 u60 60),(R Z5321 u84 84),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R Z2266 u60 60),Z6424,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3324,(R Z7617 u64 64),Z3324,Z3324⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4676,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u93 Z1581 93),Z5738,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2494 49),Z6612,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3979 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1111 24),(R (R Z4849 u8 8) u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1852,Z6154,Z1852,Z1852⟩,⟨(R u56 Z2796 56),(R (R Z7192 u16 16) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4168,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,Z5091,Z1349,Z1349⟩,⟨Z2164,(R (R Z6320 u16 16) u80 80),Z2164,Z2164⟩,⟨(R u124 Z3084 124),(R (R Z7454 u16 16) u80 80),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z560,Z4394,Z560,Z560⟩,⟨(R u29 Z1478 29),(R Z5363 u84 84),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨Z2290,Z6502,Z2290,Z2290⟩,⟨Z3375,(R Z7729 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z894,(R (R Z4750 u8 8) u72 72),Z894,Z894⟩,⟨(R (R Z1657 u80 80) u88 88),Z5976,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6660,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z908,(R (R Z4755 u8 8) u72 72),Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5990,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6673,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z141,(R (R (R Z3988 u8 8) u72 72) u84 84),Z141,Z141⟩,⟨(R Z1142 u88 88),(R (R Z4861 u8 8) u72 72),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1858,Z6172,Z1858,Z1858⟩,⟨(R u103 Z2829 103),(R (R Z7200 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z466,Z4194,Z466,Z466⟩,⟨Z1356,Z5103,Z1356,Z1356⟩,⟨Z2176,(R (R Z6328 u16 16) u80 80),Z2176,Z2176⟩,⟨(R u124 Z3089 124),(R (R Z7461 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z565,Z4428,Z565,Z565⟩,⟨(R u93 Z1487 93),(R Z5377 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2317 109),Z6512,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3385,Z7742,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z960,(R (R Z4778 u8 8) u72 72),Z960,Z960⟩,⟨(R u102 Z1757 102),Z6024,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2556 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,(R (R Z4006 u8 8) u72 72),Z194,Z194⟩,⟨Z1190,(R Z4939 u84 84),Z1190,Z1190⟩,⟨(R u102 Z1966 102),Z6208,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u49 Z2895 49),Z7354,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z498,Z4251,Z498,Z498⟩,⟨Z1385,(R Z5197 u84 84),Z1385,Z1385⟩,⟨Z2205,Z6360,Z2205,Z2205⟩,⟨(R u62 Z3176 62),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z600,Z4496,Z600,Z600⟩,⟨(R u29 Z1503 29),Z5493,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2412 109),Z6554,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3465,(R Z7826 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z996 24),(R (R Z4802 u8 8) u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1820,Z6076,Z1820,Z1820⟩,⟨(R u113 Z2602 113),Z6840,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u102 Z283 102),(R (R Z4048 u8 8) u72 72),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4995,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u103 (R Z2025 u101 101) 103),Z6256,(R u103 (R Z2025 u101 101) 103),(R u103 (R Z2025 u101 101) 103)⟩,⟨(R Z2997 u126 126),(R (R Z7408 u16 16) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z518,(R Z4310 u84 84),Z518,Z518⟩,⟨Z1414,Z5258,Z1414,Z1414⟩,⟨Z2240,Z6396,Z2240,Z2240⟩,⟨(R u124 Z3296 124),Z7547,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4564,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),Z5616,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2472,Z6588,Z2472,Z2472⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1065,(R (R Z4828 u8 8) u72 72),Z1065,Z1065⟩,⟨Z1836,Z6116,Z1836,Z1836⟩,⟨(R u113 Z2708 113),(R Z6958 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z343,(R Z4126 u84 84),Z343,Z343⟩,⟨Z1322,Z5063,Z1322,Z1322⟩,⟨(R u109 Z2128 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3035 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z546,Z4348,Z546,Z546⟩,⟨(R u124 Z1446 124),(R Z5330 u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2275,Z6434,Z2275,Z2275⟩,⟨Z3333,(R Z7631 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4734 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1592 93),Z5956,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2505 49),Z6630,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z929,(R (R Z4761 u8 8) u72 72),Z929,Z929⟩,⟨Z1712,Z5998,Z1712,Z1712⟩,⟨(R u49 Z2528 49),Z6692,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z3992 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1146,(R (R Z4883 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1862,Z6178,Z1862,Z1862⟩,⟨(R u103 Z2833 103),(R (R Z7296 u16 16) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z476,Z4206,Z476,Z476⟩,⟨Z1360,Z5109,Z1360,Z1360⟩,⟨Z2182,(R (R Z6336 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u124 Z3093 124),(R (R Z7468 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z573,Z4452,Z573,Z573⟩,⟨(R u93 Z1491 93),Z5442,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),Z6528,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3422,(R Z7762 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨Z981,(R (R (R Z4785 u8 8) u72 72) u84 84),Z981,Z981⟩,⟨(R Z1787 u39 39),Z6034,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2575,(R (R Z6791 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4011 u8 8) u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),(R Z4946 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6218,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨Z2942,(R Z7376 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z502,(R Z4258 u84 84),Z502,Z502⟩,⟨Z1395,Z5210,Z1395,Z1395⟩,⟨Z2217,Z6368,Z2217,Z2217⟩,⟨Z3211,Z7490,Z3211,Z3211⟩⟩,⟨⟨Z611,Z4513,Z611,Z611⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5525,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6562,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3849,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1000 24),(R (R Z4808 u8 8) u72 72),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1824,Z6084,Z1824,Z1824⟩,⟨(R u113 Z2613 113),Z6850,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4066,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1281 93),Z5006,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,Z6264,Z2030,Z2030⟩,⟨(R Z3020 u60 60),(R (R Z7413 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z525,Z4316,Z525,Z525⟩,⟨Z1419,Z5271,Z1419,Z1419⟩,⟨Z2246,Z6410,Z2246,Z2246⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7563 u64 64),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R Z718 u80 80),Z4588,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1564 29),Z5687,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2483 u80 80),Z6596,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R (R Z4837 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1845,Z6134,Z1845,Z1845⟩,⟨(R u62 (R u56 Z2736 56) 62),(R Z7094 u64 64),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R Z347 u72 72),Z4136,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1329,(R Z5075 u84 84),Z1329,Z1329⟩,⟨Z2151,(R (R Z6309 u16 16) u80 80),Z2151,Z2151⟩,⟨Z3043,(R (R Z7446 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨Z551,Z4370,Z551,Z551⟩,⟨(R u124 Z1455 124),(R Z5340 u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u124 Z2280 124),Z6444,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3352,(R Z7704 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4738 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,Z5964,Z1606,Z1606⟩,⟨(R u113 Z2509 113),Z6640,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z933 u84 84),(R (R (R Z4768 u8 8) u72 72) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1736,Z6006,Z1736,Z1736⟩,⟨(R u49 Z2532 49),(R (R Z6749 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z176,(R (R Z3996 u8 8) u72 72),Z176,Z176⟩,⟨(R u24 Z1152 24),(R (R Z4893 u8 8) u72 72),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1866,Z6192,Z1866,Z1866⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7300 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z486,Z4212,Z486,Z486⟩,⟨Z1369,Z5138,Z1369,Z1369⟩,⟨Z2186,(R (R Z6342 u16 16) u80 80),Z2186,Z2186⟩,⟨(R u124 Z3098 124),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z580,Z4471,Z580,Z580⟩,⟨(R u93 Z1495 93),Z5453,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6536,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3451,(R Z7781 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z986 u84 84),(R (R (R Z4789 u8 8) u72 72) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1796 103),Z6048,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2579 49),Z6811,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,(R (R Z4024 u8 8) u72 72),Z247,Z247⟩,⟨(R u24 Z1202 24),Z4960,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R (R Z6234 u16 16) u80 80),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u62 Z2965 62),(R (R Z7398 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z506,(R Z4265 u84 84),Z506,Z506⟩,⟨Z1406,Z5221,Z1406,Z1406⟩,⟨Z2229,Z6380,Z2229,Z2229⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7515,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4527,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1527 93),Z5537,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R (R Z2456 u46 46) u47 47) u64 64),Z6570,(R (R (R Z2456 u46 46) u47 47) u64 64),(R (R (R Z2456 u46 46) u47 47) u64 64)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3857,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1004,(R (R Z4815 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1828,Z6096,Z1828,Z1828⟩,⟨(R u113 Z2617 113),(R Z6868 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z317,Z4080,Z317,Z317⟩,⟨(R u93 Z1293 93),Z5020,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u102 Z2067 102),Z6278,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u124 Z3026 124),(R (R Z7421 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z536,Z4322,Z536,Z536⟩,⟨Z1427,(R Z5315 u84 84),Z1427,Z1427⟩,⟨Z2255,Z6418,Z2255,Z2255⟩,⟨Z3320,(R Z7596 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z722,Z4671,Z722,Z722⟩,⟨(R u29 Z1568 29),Z5732,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2487 u80 80),Z6604,(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3975 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1105,(R (R Z4843 u8 8) u72 72),Z1105,Z1105⟩,⟨Z1849,Z6144,Z1849,Z1849⟩,⟨(R u102 Z2779 102),(R (R Z7173 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z429,Z4148,Z429,Z429⟩,⟨Z1342,Z5088,Z1342,Z1342⟩,⟨(R Z2158 u46 46),(R (R Z6314 u16 16) u80 80),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z3080 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z557,Z4382,Z557,Z557⟩,⟨(R u29 Z1471 29),(R Z5352 u84 84),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u124 Z2285 124),Z6496,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3359,(R Z7717 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4744 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5970 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),(R Z6652 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R (R Z4772 u8 8) u72 72),Z943,Z943⟩,⟨(R u102 Z1751 102),Z6016,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2552 113),Z6773,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4002 u8 8) u72 72),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1160,Z4910,Z1160,Z1160⟩,⟨(R (R Z1894 u38 38) u39 39),Z6200,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨(R u56 Z2852 56),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z492,Z4228,Z492,Z492⟩,⟨Z1381,Z5151,Z1381,Z1381⟩,⟨Z2193,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2193,Z2193⟩,⟨(R u124 Z3104 124),(R (R Z7480 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z593,Z4487,Z593,Z593⟩,⟨(R u93 Z1499 93),Z5459,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6544,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3458,(R Z7802 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,(R (R (R Z4798 u8 8) u72 72) u84 84),Z992,Z992⟩,⟨(R u103 Z1809 103),Z6066,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2589 49),Z6831,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4031 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z4979,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u103 Z2013 103),Z6242,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z2986 124),(R (R Z7403 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z510,(R Z4288 u84 84),Z510,Z510⟩,⟨Z1410,Z5241,Z1410,Z1410⟩,⟨Z2236,Z6388,Z2236,Z2236⟩,⟨Z3259,Z7532,Z3259,Z3259⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4535,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1532 93),Z5587,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6578,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3873,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1008 24),(R (R Z4821 u8 8) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1832,Z6108,Z1832,Z1832⟩,⟨(R u124 Z2662 124),(R (R Z6932 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z326 u39 39),Z4118,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1311,Z5058,Z1311,Z1311⟩,⟨(R u109 Z2115 109),Z6288,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3031 124),(R (R Z7437 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z542,Z4332,Z542,Z542⟩,⟨Z1440,(R Z5322 u84 84),Z1440,Z1440⟩,⟨Z2270,Z6426,Z2270,Z2270⟩,⟨Z3327,(R Z7622 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4691,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u93 Z1582 93),Z5768,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2496 49),Z6614,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3980 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,(R (R Z4852 u8 8) u72 72),Z1114,Z1114⟩,⟨Z1853,Z6156,Z1853,Z1853⟩,⟨Z2802,(R (R Z7193 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z455,Z4172,Z455,Z455⟩,⟨Z1350,Z5092,Z1350,Z1350⟩,⟨Z2166,(R (R Z6321 u16 16) u80 80),Z2166,Z2166⟩,⟨(R u124 Z3085 124),(R (R Z7455 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z561,Z4398,Z561,Z561⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5368 u84 84),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z6504,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,⟨Z3378,(R Z7731 u64 64),Z3378,Z3378⟩⟩,⟨⟨Z904,(R (R Z4751 u8 8) u72 72),Z904,Z904⟩,⟨(R (R Z1658 u80 80) u88 88),Z5978,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),Z6664,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3710,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z926,(R (R Z4756 u8 8) u72 72),Z926,Z926⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5992,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),Z6676,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z161,(R (R Z3989 u8 8) u72 72),Z161,Z161⟩,⟨(R Z1143 u88 88),(R (R Z4862 u8 8) u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1859,(R (R Z6173 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u103 Z2830 103),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z471,Z4198,Z471,Z471⟩,⟨Z1357,Z5104,Z1357,Z1357⟩,⟨Z2177,(R (R Z6330 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u124 Z3090 124),(R (R Z7462 u16 16) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨Z567,Z4431,Z567,Z567⟩,⟨(R u93 Z1488 93),(R Z5381 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2318 109),Z6518,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3408,(R Z7747 u64 64),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z962,(R (R Z4779 u8 8) u72 72),Z962,Z962⟩,⟨Z1762,(R Z6026 u64 64),Z1762,Z1762⟩,⟨(R u113 Z2557 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4007 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1191,(R Z4940 u84 84),Z1191,Z1191⟩,⟨(R u102 Z1967 102),Z6210,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2921 113),Z7356,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z499,Z4252,Z499,Z499⟩,⟨Z1388,(R Z5198 u84 84),Z1388,Z1388⟩,⟨Z2209,Z6362,Z2209,Z2209⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R Z7486 u16 16) u80 80),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z601,Z4510,Z601,Z601⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5498,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6556,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3467,(R Z7829 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z997,(R (R Z4803 u8 8) u72 72),Z997,Z997⟩,⟨Z1821,Z6078,Z1821,Z1821⟩,⟨(R u113 Z2603 113),Z6842,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z290,Z4055,Z290,Z290⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5001,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u103 (R Z2026 u101 101) 103),Z6258,(R u103 (R Z2026 u101 101) 103),(R u103 (R Z2026 u101 101) 103)⟩,⟨Z2999,(R (R Z7409 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z519,(R Z4311 u84 84),Z519,Z519⟩,⟨Z1415,Z5261,Z1415,Z1415⟩,⟨Z2241,(R Z6398 u64 64),Z2241,Z2241⟩,⟨(R u124 Z3297 124),(R Z7551 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4568,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1555 29),Z5653,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2473,Z6590,Z2473,Z2473⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3879,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1070 93),(R (R Z4831 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1837,Z6118,Z1837,Z1837⟩,⟨(R u113 Z2720 113),(R Z6991 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4128 u84 84),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1323,Z5067,Z1323,Z1323⟩,⟨Z2133,(R (R Z6305 u16 16) u80 80),Z2133,Z2133⟩,⟨Z3037,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z547,Z4350,Z547,Z547⟩,⟨(R u124 Z1449 124),(R Z5334 u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u124 Z2276 124),Z6436,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3337,Z7689,Z3337,Z3337⟩⟩,⟨⟨Z776,(R (R (R Z4735 u8 8) u72 72) u84 84),Z776,Z776⟩,⟨(R u93 Z1593 93),Z5958,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2506 113),Z6632,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3724,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z930 u84 84),(R (R Z4762 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1733 u38 38),Z6000,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2529 49),Z6693,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z165,(R (R Z3993 u8 8) u72 72),Z165,Z165⟩,⟨(R Z1147 u88 88),(R (R Z4884 u8 8) u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1863,Z6180,Z1863,Z1863⟩,⟨(R Z2835 u120 120),(R (R Z7297 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z477,Z4207,Z477,Z477⟩,⟨Z1362,Z5114,Z1362,Z1362⟩,⟨Z2183,(R (R Z6338 u16 16) u80 80),Z2183,Z2183⟩,⟨(R u124 Z3095 124),(R (R Z7469 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z574,Z4466,Z574,Z574⟩,⟨(R u93 Z1492 93),Z5443,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),(R Z6530 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3427,(R Z7767 u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z983 u84 84),(R (R (R Z4786 u8 8) u72 72) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1788 u39 39),Z6038,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2576 49),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4012 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),Z4955,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6224,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨Z2946,(R Z7382 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z503,(R Z4260 u84 84),Z503,Z503⟩,⟨Z1396,Z5211,Z1396,Z1396⟩,⟨Z2219,Z6374,Z2219,Z2219⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7494,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z613 u80 80),Z4515,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1508 29),Z5532,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6564,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1001 24),(R (R Z4812 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1825,Z6086,Z1825,Z1825⟩,⟨(R u113 Z2614 113),(R Z6855 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4070,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1286 93),Z5007,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2047 56),Z6268,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z3022 u60 60),(R (R Z7416 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z529,Z4317,Z529,Z529⟩,⟨Z1421,Z5292,Z1421,Z1421⟩,⟨Z2247,Z6412,Z2247,Z2247⟩,⟨Z3317,(R Z7565 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R Z719 u80 80),Z4651,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1565 29),Z5710,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2484 u80 80),(R Z6598 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R (R Z4838 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1846,Z6136,Z1846,Z1846⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z7106 u64 64),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u1 Z408 1),Z4140,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1330,(R Z5078 u84 84),Z1330,Z1330⟩,⟨Z2152,(R (R Z6310 u16 16) u80 80),Z2152,Z2152⟩,⟨Z3044,(R (R Z7447 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z554,Z4374,Z554,Z554⟩,⟨(R u124 Z1458 124),(R Z5341 u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 Z2282 124),(R Z6446 u64 64),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3353,Z7706,Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4739 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5966,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),Z6644,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,(R (R Z4769 u8 8) u72 72),Z934,Z934⟩,⟨(R Z1737 u38 38),Z6008,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2549 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z182,(R (R Z3997 u8 8) u72 72),Z182,Z182⟩,⟨(R u24 Z1154 24),(R (R Z4897 u8 8) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1867,Z6194,Z1867,Z1867⟩,⟨(R u56 Z2846 56),(R (R Z7301 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z488,Z4215,Z488,Z488⟩,⟨Z1370,Z5141,Z1370,Z1370⟩,⟨Z2188,(R (R Z6344 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u124 Z3101 124),(R (R Z7474 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z581,Z4475,Z581,Z581⟩,⟨(R u93 Z1496 93),Z5454,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z6538,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3452,(R Z7786 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3771,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z988,(R (R (R Z4792 u8 8) u72 72) u84 84),Z988,Z988⟩,⟨(R u103 Z1798 103),Z6050,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2586 49),Z6812,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4027 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u24 Z1203 24),Z4965,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u103 Z2008 103),(R (R Z6236 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2970 u60 60),(R (R Z7400 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z507,(R Z4270 u84 84),Z507,Z507⟩,⟨Z1407,Z5224,Z1407,Z1407⟩,⟨Z2230,Z6382,Z2230,Z2230⟩,⟨(R (R Z3237 u47 47) u61 61),Z7516,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R Z617 u80 80),Z4528,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1528 93),Z5541,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6572,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,(R (R Z4816 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1829,(R Z6098 u64 64),Z1829,Z1829⟩,⟨Z2628,(R Z6873 u64 64),Z2628,Z2628⟩⟩,⟨⟨(R Z321 u8 8),Z4095,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1299 93),Z5036,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2083,Z6282,Z2083,Z2083⟩,⟨(R u124 Z3028 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z538,Z4325,Z538,Z538⟩,⟨Z1430,(R Z5316 u84 84),Z1430,Z1430⟩,⟨Z2260,Z6420,Z2260,Z2260⟩,⟨Z3321,(R Z7604 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z724,Z4672,Z724,Z724⟩,⟨(R u29 Z1569 29),Z5733,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2490 49),Z6606,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3976 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1107 24),(R (R Z4844 u8 8) u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1850,Z6146,Z1850,Z1850⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z7189 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4152,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,Z5089,Z1347,Z1347⟩,⟨(R Z2159 u46 46),(R (R Z6316 u16 16) u80 80),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u124 Z3081 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z558,Z4383,Z558,Z558⟩,⟨(R u29 Z1473 29),(R Z5353 u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2287 124),Z6498,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3372,(R Z7722 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4745 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1655 u80 80),(R (R Z5972 u16 16) u80 80),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2514 113),Z6656,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,(R (R Z4773 u8 8) u72 72),Z945,Z945⟩,⟨Z1754,Z6018,Z1754,Z1754⟩,⟨(R u113 Z2553 113),(R (R Z6779 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4003 u8 8) u72 72),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1167,Z4920,Z1167,Z1167⟩,⟨(R u102 Z1961 102),Z6202,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z7319 u64 64),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z495,Z4231,Z495,Z495⟩,⟨Z1382,Z5156,Z1382,Z1382⟩,⟨Z2197,Z6350,Z2197,Z2197⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7481 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z594,Z4488,Z594,Z594⟩,⟨Z1500,Z5463,Z1500,Z1500⟩,⟨(R u109 Z2409 109),Z6546,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3460,(R Z7807 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,(R (R Z4799 u8 8) u72 72),Z993,Z993⟩,⟨Z1815,Z6068,Z1815,Z1815⟩,⟨(R u49 Z2590 49),Z6833,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R (R Z4032 u8 8) u72 72),(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4980,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u103 Z2021 103),Z6244,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z2987 124),(R (R Z7404 u16 16) u80 80),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z511,(R Z4291 u84 84),Z511,Z511⟩,⟨Z1411,Z5247,Z1411,Z1411⟩,⟨Z2237,Z6390,Z2237,Z2237⟩,⟨Z3260,Z7533,Z3260,Z3260⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4551,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1534 93),Z5588,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2466,Z6580,Z2466,Z2466⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1009,(R (R Z4825 u8 8) u72 72),Z1009,Z1009⟩,⟨Z1833,(R (R Z6110 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u124 Z2668 124),(R (R Z6940 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z340,Z4119,Z340,Z340⟩,⟨Z1316,Z5059,Z1316,Z1316⟩,⟨(R u109 Z2116 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3032 124),(R (R Z7438 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z543,Z4343,Z543,Z543⟩,⟨Z1442,(R Z5326 u84 84),Z1442,Z1442⟩,⟨(R u124 Z2271 124),Z6428,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3328,(R Z7626 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z771 u80 80),Z4692,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1583 93),Z5773,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2497 49),Z6616,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3983 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1128,(R (R Z4853 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1854,Z6164,Z1854,Z1854⟩,⟨Z2805,(R (R Z7195 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z459,Z4188,Z459,Z459⟩,⟨Z1353,Z5095,Z1353,Z1353⟩,⟨Z2170,(R (R Z6322 u16 16) u80 80),Z2170,Z2170⟩,⟨(R u124 Z3086 124),(R (R Z7458 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z562,Z4418,Z562,Z562⟩,⟨(R u93 Z1484 93),(R Z5372 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),Z6506,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3380,Z7733,Z3380,Z3380⟩⟩,⟨⟨Z905,(R (R (R Z4752 u8 8) u72 72) u84 84),Z905,Z905⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5980,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),Z6666,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29177 ok29177)
