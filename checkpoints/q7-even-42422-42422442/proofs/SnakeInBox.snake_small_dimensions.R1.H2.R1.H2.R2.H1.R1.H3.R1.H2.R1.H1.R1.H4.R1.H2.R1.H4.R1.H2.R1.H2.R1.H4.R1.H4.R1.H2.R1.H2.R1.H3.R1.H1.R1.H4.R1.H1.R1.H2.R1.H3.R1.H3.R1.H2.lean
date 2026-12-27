import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s31750 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 8560181070686570725444) (lf 57349)) (node (lf 35737416605737) (lf 9371846801737359360040) (lf 35737416605737) (lf 35737416605737)) (node (lf 1513262256791076940) (lf 1135039060378615872) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16175145169) (lf 138005084799024) (lf 16175145169) (lf 16175145169))) (node (node (lf 11476770955) (lf 107214061338670) (lf 11476770955) (lf 11476770955)) (node (lf 516139) (lf 9298077842039919706156) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 1135043453861691470) (lf 1810587) (lf 1810587)) (node (lf 135805189939383) (lf 1099008061853302892) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 98966046916740) (lf 139646433132579) (lf 98966046916740) (lf 98966046916740)) (node (lf 1581241) (lf 131953072914478) (lf 1581241) (lf 1581241)) (node (lf 1925315) (lf 1098963530357309448) (lf 1925315) (lf 1925315)) (node (lf 16175079617) (lf 8781325797102559870990) (lf 16175079617) (lf 16175079617))) (node (node (lf 98967590600836) (lf 9371846796239801221150) (lf 98967590600836) (lf 98967590600836)) (node (lf 114912455614601) (lf 1080969475899523126) (lf 114912455614601) (lf 114912455614601)) (node (lf 9150666052579047833768) (lf 936833944576983060) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3359035) (lf 8560226081394077073430) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 1089971177462849682) (lf 1116985074618368040) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 14430134419) (lf 1080987069293789256) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867109) (lf 135252279517302) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13758734477) (lf 131954280759331) (lf 13758734477) (lf 13758734477)) (node (lf 2056363) (lf 9298167914032467279916) (lf 2056363) (lf 2056363)) (node (lf 6241820749) (lf 1144050653250650196) (lf 6241820749) (lf 6241820749)) (node (lf 136905775456441) (lf 7231790284410349322248) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 118208171532423) (lf 1135043458626453624) (lf 118208171532423) (lf 118208171532423)) (node (lf 97926681115943859833552900) (lf 9371954891426951331886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1941733) (lf 1130511268005314572) (lf 1941733) (lf 1941733)) (node (lf 3457285) (lf 7674737325460087685134) (lf 3457285) (lf 3457285))) (node (node (lf 57727112241161) (lf 1144001175227105310) (lf 57727112241161) (lf 57727112241161)) (node (lf 15772262603) (lf 131953609834550) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873101) (lf 1130511268676403222) (lf 132507057873101) (lf 132507057873101)) (node (lf 3162439) (lf 129754720993318) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1613957) (lf 107212987547678) (lf 1613957) (lf 1613957)) (node (lf 65424633159703) (lf 7527055302971760164908) (lf 65424633159703) (lf 65424633159703)) (node (lf 65427317907527) (lf 1135019264605585484) (lf 65427317907527) (lf 65427317907527)) (node (lf 9298276040563618513076) (lf 936857584546742342) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 96217938911371) (lf 112155823800355) (lf 96217938911371) (lf 96217938911371)) (node (lf 16980091061) (lf 819750794927980590) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 9372081019704308629600) (lf 8523604055) (lf 8523604055)) (node (lf 14020088513050675216444) (lf 1044936277747367944) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269899) (lf 783713201815928862) (lf 1269899) (lf 1269899)) (node (lf 118210990497927) (lf 8265042163909842763828) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 698140415144149006) (lf 16577798375) (lf 16577798375)) (node (lf 3375389) (lf 936830091722620948) (lf 3375389) (lf 3375389))) (node (node (lf 15771984011) (lf 6420241649148895789096) (lf 15771984011) (lf 15771984011)) (node (lf 130305886871749) (lf 1080973874617188416) (lf 130305886871749) (lf 130305886871749)) (node (lf 8855504637150434525356) (lf 16845832230) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3162451) (lf 129754720993328) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13355835527) (lf 131954482937896) (lf 13355835527) (lf 13355835527)) (node (lf 1107989974220161174) (lf 9371765739143089799212) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510256201) (lf 123151745450062) (lf 6510256201) (lf 6510256201)) (node (lf 113038991888536552793096246) (lf 1071971070926241872) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5570207763) (lf 136352529055822) (lf 5570207763) (lf 5570207763)) (node (lf 12819292335) (lf 900815588220796974) (lf 12819292335) (lf 12819292335)) (node (lf 1843409) (lf 85221278351368) (lf 1843409) (lf 1843409)) (node (lf 17114833089) (lf 7674512144379207122956) (lf 17114833089) (lf 17114833089))) (node (node (lf 1843359) (lf 819741999237611550) (lf 1843359) (lf 1843359)) (node (lf 4899528713) (lf 1144013269855010868) (lf 4899528713) (lf 4899528713)) (node (lf 136904835915977) (lf 1062934733740933134) (lf 136904835915977) (lf 136904835915977)) (node (lf 3326247) (lf 82466593619990) (lf 3326247) (lf 3326247))) (node (node (lf 61026049810471) (lf 7379508369780556333096) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806795) (lf 963875879145603136) (lf 61028331806795) (lf 61028331806795)) (node (lf 140203773485231) (lf 138005219033126) (lf 140203773485231) (lf 140203773485231)) (node (lf 3195235) (lf 1044942878038360132) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 548871) (lf 3195253) (lf 8560226107782356140102) (lf 548871)) (node (lf 1369129474381430824) (lf 8265060171711282511912) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 132505178579145) (lf 9372081002112122585152) (lf 132505178579145) (lf 132505178579145)) (node (lf 7852679219) (lf 138001864130628) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 963869282075574307) (lf 1155085) (lf 1155085)) (node (lf 1548467) (lf 131952938696748) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 131955757334612) (lf 1826971) (lf 1826971)) (node (lf 9372063017957162926262) (lf 1108016360619688046) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 2080563219) (lf 1117010363385823267) (lf 2080563219) (lf 2080563219)) (node (lf 614467) (lf 963865983540953134) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 698136016963354636) (lf 7315726437) (lf 7315726437)) (node (lf 1144052859925168320) (lf 1071934784022036494) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 125356406571140) (lf 9150503881753393463326) (lf 125356406571140) (lf 125356406571140)) (node (lf 128106595131529) (lf 8265042165009354391606) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 1062934734143586324) (lf 16040960235) (lf 16040960235)) (node (lf 3408193) (lf 9076843001849941131286) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 1387172460931489812) (lf 1080981569588084776) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 6241820693) (lf 1117024662405972040) (lf 6241820693) (lf 6241820693)) (node (lf 68727329300533) (lf 936856485035114564) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 25840603750411) (lf 1135012667535679552) (lf 25840603750411) (lf 25840603750411)) (node (lf 4362575917) (lf 1144046258291195948) (lf 4362575917) (lf 4362575917)) (node (lf 761933) (lf 9298167937122211463254) (lf 761933) (lf 761933)) (node (lf 16712016057) (lf 7231799291609604079624) (lf 16712016057) (lf 16712016057))) (node (node (lf 963857191810515078) (lf 6346436652957855711262) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 918844288368394372) (lf 9298276001523035996206) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 1130517865075179532) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 8781587005880947834894) (lf 3178761) (lf 3178761))) (node (node (lf 15637881001) (lf 9298122870339612098590) (lf 15637881001) (lf 15637881001)) (node (lf 1679437) (lf 1080981570527608886) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 1130517865746268182) (lf 130307900154029) (lf 130307900154029)) (node (lf 3293511) (lf 936856480001851430) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617319431) (lf 1008893184392585246) (lf 2617319431) (lf 2617319431)) (node (lf 11437512780695877238806) (lf 1080959579623637036) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108007568553951430) (lf 9150548943038434689100) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1135043461982748852) (lf 1062958374113345606) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1171597) (lf 131955087138892) (lf 1171597) (lf 1171597)) (node (lf 4362592303) (lf 1080963977804431406) (lf 4362592303) (lf 4362592303)) (node (lf 8523603999) (lf 9372081032898448162936) (lf 8523603999) (lf 8523603999)) (node (lf 9335178535360133824700) (lf 7674728314962298044424) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 156136825651212) (lf 1080959578684112926) (lf 156136825651212) (lf 156136825651212)) (node (lf 1035937878814244998) (lf 9298077846437966217268) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16577781959) (lf 85221681004558) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 936849887495585812) (lf 3490077) (lf 3490077))) (node (node (lf 59926672416781) (lf 8264916056523206393896) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960662733) (lf 918839882737614912) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 138001997414438) (lf 1957999) (lf 1957999)) (node (lf 3359067) (lf 891820483057057840) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2751537159) (lf 918841537910636588) (lf 2751537159) (lf 2751537159)) (node (lf 106115288719529) (lf 7896071249239915102252) (lf 106115288719529) (lf 106115288719529)) (node (lf 991317) (lf 139646433132622) (lf 991317) (lf 991317)) (node (lf 140204444672231) (lf 1107999867945271376) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14161207443) (lf 117653516222499) (lf 14161207443) (lf 14161207443)) (node (lf 17114325167) (lf 9150485876150976970798) (lf 17114325167) (lf 17114325167)) (node (lf 876647) (lf 882790748243132424) (lf 876647) (lf 876647)) (node (lf 17114734817) (lf 936849886958714892) (lf 17114734817) (lf 17114734817))) (node (node (lf 352291) (lf 9297978755151535980574) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 1080987067951611956) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388457) (lf 1130538755930636302) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359023) (lf 936831191234166806) (lf 3359023) (lf 3359023))) (node (node (lf 91277957880799342247591950) (lf 9150404808059149271080) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 43435743043599) (lf 1135012667535818816) (lf 43435743043599) (lf 43435743043599)) (node (lf 1144046262788374702) (lf 138001863180336) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3178857) (lf 1044949475108126800) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1597573) (lf 3162487) (lf 9076861042636729712710) (lf 1597573)) (node (lf 7717969971) (lf 9371864816135868874792) (lf 7717969971) (lf 7717969971)) (node (lf 132506252353737) (lf 109956800561224) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443662547) (lf 138002669437008) (lf 16443662547) (lf 16443662547))) (node (node (lf 5167489029) (lf 1144014369366499382) (lf 5167489029) (lf 5167489029)) (node (lf 1564851) (lf 131952938745900) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 131956428505172) (lf 2056395) (lf 2056395)) (node (lf 8121147509) (lf 828739306377019400) (lf 8121147509) (lf 8121147509))) (node (node (lf 5838921751) (lf 1117015860944044099) (lf 5838921751) (lf 5838921751)) (node (lf 1663171) (lf 1135002771931168814) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 698140415009931276) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 1107963581577953294) (lf 3187075) (lf 3187075))) (node (node (lf 88858040197222780681601030) (lf 1008893184392675358) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8560226109437932765320) (lf 9371864823832450269238) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 1130537656821645332) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 114354578391078) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 3441023) (lf 10000343173) (lf 10000343173)) (node (lf 12416622741) (lf 9150593959243499175976) (lf 12416622741) (lf 12416622741)) (node (lf 64327135043605) (lf 131955086180428) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434528969722038816768052) (lf 1062957274601717828) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9961448981879698046982) (lf 918844280247222307) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 499765) (lf 7527082325669036064814) (lf 499765) (lf 499765)) (node (lf 16980353229) (lf 1144046261109768278) (lf 16980353229) (lf 16980353229)) (node (lf 1040507) (lf 882780298319020040) (lf 1040507) (lf 1040507))) (node (node (lf 7896026205551422750854) (lf 756691604454309918) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1630279) (lf 8264961099116549947444) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 1130533258238197772) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 7305586274501646270484) (lf 3326217) (lf 3326217))) (node (node (lf 1400875) (lf 9298167906335885885470) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 9298167919530025418806) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091565) (lf 1071941933532561430) (lf 139104396091565) (lf 139104396091565)) (node (lf 3490125) (lf 1071971067906097190) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4764852231) (lf 1134993975838007326) (lf 4764852231) (lf 4764852231)) (node (lf 135802505339063) (lf 8264952087519248678956) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108007568553853078) (lf 9371954907919625748556) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69827109511255) (lf 1098987171132375110) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1712271) (lf 5637783619) (lf 1712271) (lf 1712271)) (node (lf 4228309023) (lf 7527136368864564609070) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 698136016694919176) (lf 14967038111) (lf 14967038111)) (node (lf 14093884496544902398014) (lf 8560226073697495678984) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1288081172555022350) (lf 810734799982854174) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 44535120453701) (lf 1008905279020580916) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196222757368004648) (lf 882790748645785614) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3440927) (lf 7305793440084505690132) (lf 3440927) (lf 3440927))) (node (node (lf 15906349229) (lf 7379481348182792060968) (lf 15906349229) (lf 15906349229)) (node (lf 130305886822541) (lf 9298077853035035983936) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438291535) (lf 138004279394342) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539291) (lf 1107994367903711280) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13490004103) (lf 131954482970668) (lf 13490004103) (lf 13490004103)) (node (lf 136902151184565) (lf 9298023798844391161900) (lf 136902151184565) (lf 136902151184565)) (node (lf 12691900407449786155080) (lf 1135024762163740750) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 136905775440055) (lf 1071984265065775208) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 5704425491) (lf 16106815523) (lf 5704425491) (lf 5704425491)) (node (lf 1441187619047702576) (lf 8265060175009817395246) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892581) (lf 936833943771676680) (lf 1892581) (lf 1892581)) (node (lf 16980582625) (lf 9076861010750892507148) (lf 16980582625) (lf 16980582625))) (node (node (lf 15369347241) (lf 8265006123018195828766) (lf 15369347241) (lf 15369347241)) (node (lf 7047094345) (lf 1117024661063794740) (lf 7047094345) (lf 7047094345)) (node (lf 136905372803273) (lf 85222083657748) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211569) (lf 936831191234248726) (lf 3211569) (lf 3211569))) (node (node (lf 104465350082702) (lf 9371810772940340330536) (lf 104465350082702) (lf 104465350082702)) (node (lf 100949364644900102929465358) (lf 9150548936441364922432) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194349) (lf 138002668585008) (lf 16175194349) (lf 16175194349)) (node (lf 3342697) (lf 1062977067757174888) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1597579) (lf 3187075) (lf 9076897092324469669996) (lf 1597579)) (node (lf 16308936883) (lf 1144006672785195048) (lf 16308936883) (lf 16308936883)) (node (lf 1728595) (lf 1117002666804412488) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 138004548485228) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13758472331) (lf 107215269298240) (lf 13758472331) (lf 13758472331)) (node (lf 1466539) (lf 1080981569856520236) (lf 1466539) (lf 1466539)) (node (lf 6510321749) (lf 136355548954708) (lf 6510321749) (lf 6510321749)) (node (lf 136905775554793) (lf 7231763262812585050120) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 100615985488019) (lf 1144037459110920259) (lf 100615985488019) (lf 100615985488019)) (node (lf 97926681115943860034904130) (lf 9298122879135705120814) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638241477) (lf 137998104920076) (lf 15638241477) (lf 15638241477)) (node (lf 3260675) (lf 1098979473678565390) (lf 3260675) (lf 3260675))) (node (node (lf 88859811120685952352403462) (lf 1008893184392724510) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1116992771199713334) (lf 1663051) (lf 1663051)) (node (lf 68726792478765) (lf 85222217875478) (lf 68726792478765) (lf 68726792478765)) (node (lf 3227973) (lf 107764488110118) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1155205) (lf 13086916643) (lf 1155205) (lf 1155205)) (node (lf 9002857885867424759956) (lf 1135039058768003112) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839052823) (lf 963882476215369804) (lf 5839052823) (lf 5839052823)) (node (lf 139104933028021) (lf 1098986071620747332) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11745222795) (lf 1008916280780783688) (lf 11745222795) (lf 11745222795)) (node (lf 1024061) (lf 1080962878292787246) (lf 1024061) (lf 1024061)) (node (lf 6510338127) (lf 1135039062526099552) (lf 6510338127) (lf 6510338127)) (node (lf 2056435) (lf 936823494652854280) (lf 2056435) (lf 2056435))) (node (node (lf 172041) (lf 8264916051025648255006) (lf 172041) (lf 172041)) (node (lf 98531217785703672605851654) (lf 1080969475765305396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798663) (lf 1130537656284774412) (lf 7986798663) (lf 7986798663)) (node (lf 3162383) (lf 882786895388786708) (lf 3162383) (lf 3162383))) (node (node (lf 11611234443) (lf 1144046257351671838) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947140) (lf 9372062982216054931510) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 1130538756467507222) (lf 130307497500845) (lf 130307497500845)) (node (lf 3178833) (lf 107764488110128) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9597689991) (lf 918841537642201128) (lf 9597689991) (lf 9597689991)) (node (lf 1107989974287311026) (lf 8264961094718503436332) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 6510272585) (lf 9298276018015710412876) (lf 6510272585) (lf 6510272585)) (node (lf 65428660084791) (lf 1044949473161969744) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1712265) (lf 123158389325902) (lf 1712265) (lf 1712265)) (node (lf 8523341855) (lf 9150449847353957941294) (lf 8523341855) (lf 8523341855)) (node (lf 15101321425) (lf 698140414741495816) (lf 15101321425) (lf 15101321425)) (node (lf 9408965512754617893054) (lf 9076861008551869251592) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10671546511) (lf 9150395795362336374814) (lf 10671546511) (lf 10671546511)) (node (lf 5436416071) (lf 963869282075836468) (lf 5436416071) (lf 5436416071)) (node (lf 13282196222757233557544) (lf 936833944174329870) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3162407) (lf 8560226080294565445652) (lf 3162407) (lf 3162407))) (node (node (lf 26941189349415) (lf 7895990182247599030312) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132620) (lf 1008911876090347584) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192090799) (lf 138004682096678) (lf 132507192090799) (lf 132507192090799)) (node (lf 3490145) (lf 1071984262045827120) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13490266249) (lf 900827139535339566) (lf 13490266249) (lf 13490266249)) (node (lf 1116998273120780456) (lf 918828887621337132) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827037) (lf 1144037459110920270) (lf 1827037) (lf 1827037)) (node (lf 135805995245751) (lf 1108013062084804712) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 5704687637) (lf 136347495596099) (lf 5704687637) (lf 5704687637)) (node (lf 175926223028272) (lf 9371864819434403758126) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925351) (lf 1062934733338279944) (lf 1925351) (lf 1925351)) (node (lf 16980385985) (lf 675618011981463566) (lf 16980385985) (lf 16980385985))) (node (node (lf 12148121733) (lf 7896107270340352737310) (lf 12148121733) (lf 12148121733)) (node (lf 114912455614661) (lf 7379562420672666271798) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150666052579048063176) (lf 882790749048438804) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391797) (lf 936849887629803542) (lf 3391797) (lf 3391797))) (node (node (lf 130854635823246) (lf 7896107275837910876200) (lf 130854635823246) (lf 130854635823246)) (node (lf 53331750412365) (lf 9150593972437638709312) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194321) (lf 138004547862576) (lf 16175194321) (lf 16175194321)) (node (lf 3309933) (lf 1099009163311087726) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 90117) (lf 3309935) (lf 8560226106682844512324) (lf 90117)) (node (lf 11215908654132681343016) (lf 918826688195428392) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1513262256791076936) (lf 1144046259633373248) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1085498367919587536) (lf 135250333057072) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11476787339) (lf 1008901980485435427) (lf 11476787339) (lf 11476787339)) (node (lf 417835) (lf 9371864818334892130348) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 1144050653250650190) (lf 1827027) (lf 1827027)) (node (lf 9372063017957968363734) (lf 1130537662727225452) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 98966046916740) (lf 139646433132611) (lf 98966046916740) (lf 98966046916740)) (node (lf 1597507) (lf 1116988373153202222) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 1130537656016338952) (lf 1990851) (lf 1990851)) (node (lf 1144052860462170336) (lf 9076473702282449567758) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 125356406571176) (lf 918821191039942686) (lf 125356406571176) (lf 125356406571176)) (node (lf 128106595147913) (lf 9150449851752004452406) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052578913616040) (lf 1130517865612050452) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3391803) (lf 8781587010278994346006) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 1482805) (lf 1134999473396285480) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 9150593976835685220424) (lf 16309182611) (lf 16309182611)) (node (lf 68727597867093) (lf 138005219573878) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 112711552835717) (lf 131954280783936) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056347) (lf 9371954890327439704108) (lf 2056347) (lf 2056347)) (node (lf 8389369941) (lf 1144052852273938516) (lf 8389369941) (lf 8389369941)) (node (lf 16712114409) (lf 7305577260705321746440) (lf 16712114409) (lf 16712114409))) (node (node (lf 118209782210711) (lf 1144050657881211000) (lf 118209782210711) (lf 118209782210711)) (node (lf 125907840344261) (lf 1117024660661141550) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547845) (lf 891797947766325260) (lf 16443547845) (lf 16443547845)) (node (lf 3482023) (lf 8560181040999756775438) (lf 3482023) (lf 3482023))) (node (node (lf 57727649128457) (lf 8265105202209998159902) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980235) (lf 1116992771199762486) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873069) (lf 891797948437413910) (lf 132507057873069) (lf 132507057873069)) (node (lf 3211591) (lf 130854232637478) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 86867056025630) (lf 1105927) (lf 1105927)) (node (lf 11437260579116744491030) (lf 783720898397323308) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 65426780905495) (lf 1144026463994544204) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135043461982863540) (lf 1130517868967493702) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 96217938911367) (lf 112163272949836) (lf 96217938911367) (lf 96217938911367)) (node (lf 16980091053) (lf 819750795330633774) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 1135043461646352504) (lf 6376054815) (lf 6376054815)) (node (lf 14020088513050138345532) (lf 1062950676256882696) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 156134677839884) (lf 783713202218582046) (lf 156134677839884) (lf 156134677839884)) (node (lf 127007083520135) (lf 918833285265195060) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257863) (lf 1130485979371716622) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 1098959680723877908) (lf 3391773) (lf 3391773))) (node (node (lf 1053937981860438154) (lf 7379472340983537303592) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 112713566560397) (lf 9150485886046581620800) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007368015970476) (lf 107762541953062) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3293523) (lf 130854232637488) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355901063) (lf 1116999921246863400) (lf 13355901063) (lf 13355901063)) (node (lf 106115288719541) (lf 7527136367765052981292) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120967253) (lf 16106815566) (lf 8120967253) (lf 8120967253)) (node (lf 140204444672243) (lf 1130534362313244752) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10134659219) (lf 138551552344142) (lf 10134659219) (lf 10134659219)) (node (lf 12819292319) (lf 900815588623450158) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 137997836484616) (lf 843877) (lf 843877)) (node (lf 17114800369) (lf 936825693676027916) (lf 17114800369) (lf 17114800369))) (node (node (lf 1843393) (lf 7896026205547059920926) (lf 1843393) (lf 1843393)) (node (lf 57729259986953) (lf 1080981570393391156) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915945) (lf 1071941932995690510) (lf 136904835915945) (lf 136904835915945)) (node (lf 3457321) (lf 101165136396310) (lf 3457321) (lf 3457321))) (node (node (lf 61026049777679) (lf 7527082322370501181480) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806791) (lf 1008911876090396736) (lf 61028331806791) (lf 61028331806791)) (node (lf 140203773452463) (lf 12349300784) (lf 140203773452463) (lf 140203773452463)) (node (lf 3260771) (lf 936857586492899398) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228021) (lf 9002947965552190685254) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 1080976072029863976) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 918844280381472840) (lf 14027432137) (lf 14027432137)) (node (lf 7986896979) (lf 108864000450630) (lf 7986896979) (lf 7986896979))) (node (node (lf 3020005387) (lf 1008905279020367907) (lf 3020005387) (lf 3020005387)) (node (lf 1548459) (lf 1116987273641574444) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 1117010363385823316) (lf 1728715) (lf 1728715)) (node (lf 9372058511608756486326) (lf 1130538762373087342) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 2080563207) (lf 1135024766928781398) (lf 2080563207) (lf 2080563207)) (node (lf 680003) (lf 1008901980485746734) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 1130481581190922252) (lf 7852597349) (lf 7852597349)) (node (lf 1144050660901912768) (lf 101164599607310) (lf 1144050660901912768) (lf 1144050660901912768))) (node (node (lf 30239724216359) (lf 9298077834343338311710) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035209) (lf 8265060179407863906358) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 1130533258775068692) (lf 15906726059) (lf 15906726059)) (node (lf 3440961) (lf 9076861016248450646038) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (node (lf 12416622771) (lf 9150548923247225389096) (lf 12416622771) (lf 12416622771)) (node (lf 7852433477) (lf 9372062992111659581512) (lf 7852433477) (lf 7852433477)) (node (lf 68727329169461) (lf 1130517868833275972) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43432789794827) (lf 1135014321366990912) (lf 43432789794827) (lf 43432789794827)) (node (lf 532541) (lf 9298276000423524368428) (lf 532541) (lf 532541)) (node (lf 1024093) (lf 9371954913417183887446) (lf 1024093) (lf 1024093)) (node (lf 1121531563521933496) (lf 7674521149379438624776) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 963870386419851410) (lf 7084306415907579953182) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8412634141899923931268) (lf 9372062977818008420398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 1044920335097200652) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 9002947934765865107470) (lf 3211529) (lf 3211529))) (node (node (lf 15637749897) (lf 9371909846634584522782) (lf 15637749897) (lf 15637749897)) (node (lf 42336231399437) (lf 9150548930943806783542) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823949) (lf 1044920335768289302) (lf 132507057823949) (lf 132507057823949)) (node (lf 3342663) (lf 1044942872669356070) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764803079) (lf 1008913529518686238) (lf 4764803079) (lf 4764803079)) (node (lf 11437512784544503480342) (lf 9297942734051098345516) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 999917328870719638) (lf 1080987069562224716) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023543) (lf 1130533262130511942) (lf 2023543) (lf 2023543))) (node (node (lf 14026924173) (lf 1117004865827602467) (lf 14026924173) (lf 14026924173)) (node (lf 4362592287) (lf 9150404811357684154414) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 129752774959212) (lf 15101321431) (lf 15101321431)) (node (lf 2089087) (lf 8560172030501967134728) (lf 2089087) (lf 2089087))) (node (node (lf 1279072875734794252) (lf 9371729702649489375262) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8486466154191170060422) (lf 9371864822732938641460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365787996358) (lf 137998239137806) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3522845) (lf 1044936278552674324) (lf 3522845) (lf 3522845))) (node (node (lf 90673421238059478307651596) (lf 1080958479843557416) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 8265060184905422045248) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438324303) (lf 114359611818022) (lf 69826438324303) (lf 69826438324303)) (node (lf 3391835) (lf 936856480001851440) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4899282953) (lf 107213927071788) (lf 4899282953) (lf 4899282953)) (node (lf 136902151184567) (lf 8265006130714777223212) (lf 136902151184567) (lf 136902151184567)) (node (lf 794697) (lf 1008923970718318670) (lf 794697) (lf 794697)) (node (lf 140204444672215) (lf 1130538760359821392) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7748434236364146507923) (lf 117660831105108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325151) (lf 918829986730311726) (lf 17114325151) (lf 17114325151)) (node (lf 942183) (lf 1130511267736879112) (lf 942183) (lf 942183)) (node (lf 17114734785) (lf 7674728317161321299980) (lf 17114734785) (lf 17114734785))) (node (node (lf 417827) (lf 9371765731446508404766) (lf 417827) (lf 417827)) (node (lf 7047028805) (lf 9150593965840568942644) (lf 7047028805) (lf 7047028805)) (node (lf 136904835899593) (lf 698140415546802196) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457327) (lf 1071939182068547606) (lf 3457327) (lf 3457327))) (node (node (lf 91277957943850287122169870) (lf 7379562412976084877352) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028197556239) (lf 1144019866924777536) (lf 61028197556239) (lf 61028197556239)) (node (lf 1144046262788341934) (lf 108862053597232) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3211625) (lf 1071971072872398928) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 9076861048134287851600) (lf 1204359)) (node (lf 92487031301390908245950482) (lf 1008898681950814248) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101206729) (lf 963880277192114248) (lf 15101206729) (lf 15101206729)) (node (lf 16577880275) (lf 127555698122856) (lf 16577880275) (lf 16577880275))) (node (node (lf 5167751181) (lf 900827140743299136) (lf 5167751181) (lf 5167751181)) (node (lf 1564843) (lf 1116987273641623596) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 1117015860944044116) (lf 1663131) (lf 1663131)) (node (lf 8121147497) (lf 7674476113383164837896) (lf 8121147497) (lf 8121147497))) (node (node (lf 30238650327059) (lf 1117015865977405536) (lf 30238650327059) (lf 30238650327059)) (node (lf 1728707) (lf 1144009971320127534) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 85221546704908) (lf 7852564549) (lf 7852564549)) (node (lf 3195139) (lf 891813890819145742) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120685952419553314) (lf 131951999172638) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1044945627757707400) (lf 963870381587415094) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224444023324234301610) (lf 1130538756333289492) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 127550328537126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122437) (lf 3473791) (lf 1122437) (lf 1122437)) (node (lf 16443187381) (lf 9298167911833444024360) (lf 16443187381) (lf 16443187381)) (node (lf 1761367) (lf 1117004865827618892) (lf 1761367) (lf 1761367)) (node (lf 139104933028083) (lf 1130533261996294212) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9961593097067773902854) (lf 918844288233209928) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8389107765) (lf 810743596075876398) (lf 8389107765) (lf 8389107765)) (node (lf 138553499295948) (lf 9298276023513268551766) (lf 138553499295948) (lf 138553499295948)) (node (lf 1007723) (lf 936823494652772360) (lf 1007723) (lf 1007723))) (node (node (lf 1543675913) (lf 8264898036627138740254) (lf 1543675913) (lf 1543675913)) (node (lf 47834058006599) (lf 864790090139303988) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986864231) (lf 1071941932861472780) (lf 7986864231) (lf 7986864231)) (node (lf 3195149) (lf 7674521155976508391444) (lf 3195149) (lf 3195149))) (node (node (lf 3154485291) (lf 9371954882630858309662) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162573) (lf 9371954895824997842998) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057627309) (lf 1130534358420930582) (lf 132507057627309) (lf 132507057627309)) (node (lf 3359055) (lf 1098992666072973350) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2617434119) (lf 1144001175226966046) (lf 2617434119) (lf 2617434119)) (node (lf 135802102669463) (lf 1080962878158569516) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 1117024662674407500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827109511223) (lf 1130537660177088582) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1155209) (lf 13086916686) (lf 1155209) (lf 1155209)) (node (lf 8523341879) (lf 864786791604420654) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 1130481580922486792) (lf 17114587295) (lf 17114587295)) (node (lf 14093884496544365527102) (lf 8707800026287440527368) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1288081174635470870) (lf 7896017198347805163550) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 4899528773) (lf 131953475567668) (lf 4899528773) (lf 4899528773)) (node (lf 13282128667113555558440) (lf 1130511268139532302) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473695) (lf 7674728321559367811092) (lf 3473695) (lf 3473695))) (node (node (lf 15906218125) (lf 7527055300772736909352) (lf 15906218125) (lf 15906218125)) (node (lf 8707854109071898132676) (lf 9371864829330008408128) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438094895) (lf 129752774836262) (lf 69826438094895) (lf 69826438094895)) (node (lf 3318163) (lf 1044949469739221040) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261111943) (lf 864786790262095907) (lf 110512261111943) (lf 110512261111943)) (node (lf 136901614280873) (lf 7527172396562072010796) (lf 136901614280873) (lf 136901614280873)) (node (lf 778333) (lf 131956428505166) (lf 778333) (lf 778333)) (node (lf 136905775308983) (lf 1130534363923857512) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 172037) (lf 16106815555) (lf 172037) (lf 172037)) (node (lf 1441187619047702576) (lf 1080976072432517166) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1925349) (lf 1130517864806744072) (lf 1925349) (lf 1925349)) (node (lf 16980582593) (lf 5534689832924518449166) (lf 16980582593) (lf 16980582593))) (node (node (lf 12148088965) (lf 1080969474288910366) (lf 12148088965) (lf 12148088965)) (node (lf 5436416009) (lf 1135039059573309492) (lf 5436416009) (lf 5436416009)) (node (lf 136905372803241) (lf 137998641790996) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244337) (lf 1071939182068629526) (lf 3244337) (lf 3244337))) (node (node (lf 130854635823274) (lf 7527172394363048755240) (lf 130854635823274) (lf 130854635823274)) (node (lf 100949364644899552838074382) (lf 9298122889031309770816) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192107217) (lf 127553751547952) (lf 132507192107217) (lf 132507192107217)) (node (lf 3457387) (lf 1099005864776204392) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 12282388627) (lf 963862685006069800) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 1135017065582329928) (lf 5839167571) (lf 5839167571)) (node (lf 2007157) (lf 130854233006190) (lf 2007157) (lf 2007157))) (node (node (lf 112711552835723) (lf 963875879145439267) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466523) (lf 9150548925446248644652) (lf 1466523) (lf 1466523)) (node (lf 6510321741) (lf 138554572243028) (lf 6510321741) (lf 6510321741)) (node (lf 136905775554745) (lf 7674485120582419595272) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 118208171532435) (lf 1144037463741677664) (lf 118208171532435) (lf 118208171532435)) (node (lf 97926090784102505085681668) (lf 1080987067548958766) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908965) (lf 101165472776204) (lf 1908965) (lf 1908965)) (node (lf 3293443) (lf 7305793436785970806798) (lf 3293443) (lf 3293443))) (node (node (lf 1384489) (lf 131951999221790) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 1135007169977630774) (lf 5302231115) (lf 5302231115)) (node (lf 68726792429645) (lf 137998776008726) (lf 68726792429645) (lf 68726792429645)) (node (lf 3260741) (lf 108863999754278) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221601413) (lf 878296495940796446) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 1144046258022760488) (lf 1499191) (lf 1499191)) (node (lf 7986667543) (lf 1008918473160163404) (lf 7986667543) (lf 7986667543)) (node (lf 136905641205941) (lf 1130537660042870852) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10671480967) (lf 131954818703432) (lf 10671480967) (lf 10671480967)) (node (lf 12953559221) (lf 9371756733043346669614) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 1144046261780856928) (lf 8523620447) (lf 8523620447)) (node (lf 2056427) (lf 882806691161735176) (lf 2056427) (lf 2056427))) (node (node (lf 153933104447496) (lf 1080958479172468766) (lf 153933104447496) (lf 153933104447496)) (node (lf 98531217821732469624815622) (lf 9150449850652492824628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798631) (lf 1107970729880502284) (lf 7986798631) (lf 7986798631)) (node (lf 3244303) (lf 936830091722539028) (lf 3244303) (lf 3244303))) (node (node (lf 15772000427) (lf 9298275992726942973982) (lf 15772000427) (lf 15772000427)) (node (lf 100344827885064449117683724) (lf 9372080996614564446262) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127393965) (lf 10402267174) (lf 139104127393965) (lf 139104127393965)) (node (lf 3211601) (lf 108863999754288) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134560903) (lf 107213658636328) (lf 10134560903) (lf 10134560903)) (node (lf 9076653869361651925142) (lf 1080963977670213676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794711) (lf 9372062994310682837068) (lf 794711) (lf 794711)) (node (lf 69826975162423) (lf 1130531063778312272) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 114358739894408) (lf 16107724878) (lf 114358739894408) (lf 114358739894408)) (node (lf 12953575607) (lf 9298023799943902789678) (lf 12953575607) (lf 12953575607)) (node (lf 1843423) (lf 1130485978969063432) (lf 1843423) (lf 1843423)) (node (lf 17114833145) (lf 7674485122781442850828) (lf 17114833145) (lf 17114833145))) (node (node (lf 14966579351) (lf 9297969747952281223198) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874311) (lf 1008905279020630068) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803303) (lf 1130517865209397262) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211559) (lf 9002947938064399990804) (lf 3211559) (lf 3211559))) (node (node (lf 26941189316623) (lf 8264925063722461151272) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854107422429315212) (lf 131954280874048) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735783) (lf 134150821412902) (lf 140203907735783) (lf 140203907735783)) (node (lf 3514795) (lf 1108015258624950320) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812293645844612) (lf 918841538044854318) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1116998273120764072) (lf 8265060173910305767468) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 1810643) (lf 136355548954702) (lf 1810643) (lf 1810643)) (node (lf 140204310323415) (lf 1130538761970434152) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 98966046916740) (lf 136352529055828) (lf 98966046916740) (lf 98966046916740)) (node (lf 175926223011888) (lf 95663149400110) (lf 175926223011888) (lf 175926223011888)) (node (lf 1990887) (lf 1130533257969762312) (lf 1990887) (lf 1990887)) (node (lf 16712081633) (lf 675618012652552206) (lf 16712081633) (lf 16712081633))) (node (node (lf 15369412781) (lf 8265042151815214858270) (lf 15369412781) (lf 15369412781)) (node (lf 128106595147973) (lf 864791189650931766) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052579048063144) (lf 1130511268542185492) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424565) (lf 1107986673470193686) (lf 3424565) (lf 3424565))) (node (node (lf 26941189365801) (lf 8265042157312772997160) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750412361) (lf 9298167925027583557696) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177961) (lf 130852286480432) (lf 16175177961) (lf 16175177961)) (node (lf 3342701) (lf 1108016362565845102) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 9002947964452679057476) (lf 286725)) (node (lf 1369121227842879528) (lf 918826688598081576) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1513262256791060552) (lf 9298276011418640646208) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 7986913395) (lf 138005219033136) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624500363) (lf 1008913530592428078) (lf 13624500363) (lf 13624500363)) (node (lf 11585104751533025017898) (lf 94563637772332) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1827019) (lf 1144052852273938510) (lf 1827019) (lf 1827019)) (node (lf 9372063017957968363702) (lf 1099009161364930670) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 12080816260) (lf 139651063988308) (lf 12080816260) (lf 12080816260)) (node (lf 565315) (lf 1135002771931119662) (lf 565315) (lf 565315)) (node (lf 1089999768121016514) (lf 1107970729612066824) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1144052860462170304) (lf 78068547108878) (lf 1144052860462170304) (lf 1144052860462170304))) (node (node (lf 125355869667460) (lf 8265060166213724373022) (lf 125355869667460) (lf 125355869667460)) (node (lf 128107132035269) (lf 900819986669961270) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 1044920335634071572) (lf 7449976939) (lf 7449976939)) (node (lf 3350935) (lf 9002947939163911618582) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 1387141674136125460) (lf 1144006672785244200) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 1089988771729391762) (lf 9298167929425630068808) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867061) (lf 891820488761327684) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 918828891447050372) (lf 1116998268757762112) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9224227824150015983770) (lf 1117024660526923820) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 761941) (lf 1080987070233313366) (lf 761941) (lf 761941)) (node (lf 16712114361) (lf 7674512142180183867400) (lf 16712114361) (lf 16712114361))) (node (node (lf 118209782145159) (lf 1144052852273938499) (lf 118209782145159) (lf 118209782145159)) (node (lf 112713432342661) (lf 1135039059170656302) (lf 112713432342661) (lf 112713432342661)) (node (lf 2007269) (lf 1130512367516958732) (lf 2007269) (lf 2007269)) (node (lf 3514795) (lf 9076689875064563744782) (lf 3514795) (lf 3514795))) (node (node (lf 1333091880732508168) (lf 1080981568916996126) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 15772246155) (lf 1144014369366638646) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 1130512368188047382) (lf 139104127639757) (lf 139104127639757)) (node (lf 3227975) (lf 134152767569958) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1006706695) (lf 86867056287774) (lf 1006706695) (lf 1006706695)) (node (lf 11437512784544503578662) (lf 7895990184446622285868) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804116164759) (lf 8265105227498765598796) (lf 135804116164759) (lf 135804116164759)) (node (lf 1117027414004498612) (lf 1044943975603830854) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 783713206178758790) (lf 963882483530252364) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564735) (lf 7896026214343152943150) (lf 1564735) (lf 1564735)) (node (lf 8523604047) (lf 1144050660901109880) (lf 8523604047) (lf 8523604047)) (node (lf 16980549869) (lf 1071957875511640072) (lf 16980549869) (lf 16980549869))) (node (node (lf 156136825323532) (lf 7895990176750040891422) (lf 156136825323532) (lf 156136825323532)) (node (lf 1035945575462789314) (lf 8265060178308352278580) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577847527) (lf 85221680922638) (lf 16577847527) (lf 16577847527)) (node (lf 3440925) (lf 882806691967041556) (lf 3440925) (lf 3440925))) (node (node (lf 1417261) (lf 7527046293573482151976) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 9298059838636526469184) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298226494919463764140) (lf 138001863180326) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3342675) (lf 134152767569968) (lf 3342675) (lf 3342675)))) (node (node (node (lf 891795199122014343) (lf 783720896249823267) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 101717107974313) (lf 864785691690139692) (lf 101717107974313) (lf 101717107974313)) (node (lf 794709) (lf 136347495596110) (lf 794709) (lf 794709)) (node (lf 136905775538391) (lf 1098992668690514000) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14161191059) (lf 139646433083459) (lf 14161191059) (lf 14161191059)) (node (lf 17114325175) (lf 8265042160611307880494) (lf 17114325175) (lf 17114325175)) (node (lf 876645) (lf 101165472743432) (lf 876645) (lf 876645)) (node (lf 17114800353) (lf 101164465389580) (lf 17114800353) (lf 17114800353))) (node (node (lf 15033958558) (lf 8264961087021922041886) (lf 15033958558) (lf 15033958558)) (node (lf 5436416069) (lf 9150548929844295155764) (lf 5436416069) (lf 5436416069)) (node (lf 128108608430249) (lf 1130534357884059662) (lf 128108608430249) (lf 128108608430249)) (node (lf 3309867) (lf 882787994900414486) (lf 3309867) (lf 3309867))) (node (node (lf 91276186993368266130636814) (lf 8264961092519480180776) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535523106831) (lf 131954280923200) (lf 44535523106831) (lf 44535523106831)) (node (lf 1144046262788374758) (lf 16845832240) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3309923) (lf 1071965575314260038) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1106053) (lf 3277173) (lf 9076734941847163109446) (lf 1106053)) (node (lf 3691421747) (lf 9150503887250951602216) (lf 3691421747) (lf 3691421747)) (node (lf 15101206733) (lf 918844280784126024) (lf 15101206733) (lf 15101206733)) (node (lf 7986896947) (lf 138001998348358) (lf 7986896947) (lf 7986896947))) (node (node (lf 5167489035) (lf 1008913530995081268) (lf 5167489035) (lf 5167489035)) (node (lf 1548443) (lf 1144008871808450604) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 1135024762163740756) (lf 2056403) (lf 2056403)) (node (lf 2039929) (lf 1108019659154571380) (lf 2039929) (lf 2039929))) (node (node (lf 3691241495) (lf 131956428505155) (lf 3691241495) (lf 3691241495)) (node (lf 1614019) (lf 131953072963630) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 698139315498287116) (lf 7047258181) (lf 7047258181)) (node (lf 1135043461647171776) (lf 936826793187737614) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 30239724199943) (lf 86867056377886) (lf 30239724199943) (lf 30239724199943)) (node (lf 1044949476249747652) (lf 9150503894947532996662) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943819) (lf 1071941933398343700) (lf 16040943819) (lf 16040943819)) (node (lf 3473729) (lf 12348424230) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9592613174099549683717) (lf 3383707) (lf 9592613174099549683717) (lf 9592613174099549683717)) (node (lf 16443154611) (lf 9298122875837170237480) (lf 16443154611) (lf 16443154611)) (node (lf 5704818709) (lf 112155823816780) (lf 5704818709) (lf 5704818709)) (node (lf 112434676557187077582389332) (lf 1044942876092203076) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 43432789794823) (lf 1144019866924613667) (lf 43432789794823) (lf 43432789794823)) (node (lf 8389140541) (lf 9372062976718496792620) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 1117024663345496150) (lf 15101305037) (lf 15101305037)) (node (lf 2056315) (lf 74770012225544) (lf 2056315) (lf 2056315))) (node (node (lf 963870385950048390) (lf 7379454321087469649950) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1026930679425286276) (lf 9372080992216517935150) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986815079) (lf 1130531059214909452) (lf 7986815079) (lf 7986815079)) (node (lf 3227913) (lf 9076861011850404134926) (lf 3227913) (lf 3227913))) (node (node (lf 128105521160329) (lf 1080987066475216926) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551710733) (lf 1080987068085829686) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057823917) (lf 1130531059885998102) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391821) (lf 936857579513495590) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1543626759) (lf 131954482855966) (lf 1543626759) (lf 1543626759)) (node (lf 135802102669491) (lf 9371729710346070769708) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553951382) (lf 9150593979034708475980) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69827109511283) (lf 1071965573368102982) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1171593) (lf 1117004870861127756) (lf 1171593) (lf 1171593)) (node (lf 8523358271) (lf 9297978763947629002798) (lf 8523358271) (lf 8523358271)) (node (lf 17114603743) (lf 698134917183275016) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902529118) (lf 7674737322161552801800) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1302559) (lf 6715425577628246376478) (lf 1302559) (lf 1302559)) (node (lf 1035945575395639430) (lf 98961684283444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1908841) (lf 101165472792590) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 1062950677062189076) (lf 3359007) (lf 3359007))) (node (node (lf 11611234445) (lf 6641611585233067819048) (lf 11611234445) (lf 11611234445)) (node (lf 130306960629957) (lf 1080976073640476736) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324271) (lf 138002668584998) (lf 69826438324271) (lf 69826438324271)) (node (lf 3473755) (lf 936857579513495600) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740205152082650513412) (lf 1008900880973791267) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 136901614297257) (lf 1080969475228434476) (lf 136901614297257) (lf 136901614297257)) (node (lf 991329) (lf 131955757334606) (lf 991329) (lf 991329)) (node (lf 140204444672183) (lf 1062977065811017832) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1220629) (lf 123151745450051) (lf 1220629) (lf 1220629)) (node (lf 9371810785588483047582) (lf 918829987132964910) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 843843) (lf 891797947497889800) (lf 843843) (lf 843843)) (node (lf 17114603713) (lf 8560226075896518934540) (lf 17114603713) (lf 17114603713))) (node (node (lf 12148121769) (lf 864777995511398430) (lf 12148121769) (lf 12148121769)) (node (lf 4899512329) (lf 9298167918430513791028) (lf 4899512329) (lf 4899512329)) (node (lf 136904835899561) (lf 85222083575828) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506479) (lf 101165136478230) (lf 3506479) (lf 3506479))) (node (node (lf 91277957943850287122137102) (lf 864783492666884136) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197523471) (lf 8265105220901695832128) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144045712696983726) (lf 138001997414448) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3228009) (lf 1098992670636671056) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1597575) (lf 3277175) (lf 9076861061328427384936) (lf 1597575)) (node (lf 12282405043) (lf 131952670261288) (lf 12282405043) (lf 12282405043)) (node (lf 16174948553) (lf 1008916274136907848) (lf 16174948553) (lf 16174948553)) (node (lf 16577880243) (lf 138004280049768) (lf 16577880243) (lf 16577880243))) (node (node (lf 9887797121270128132100) (lf 107215269249088) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1564827) (lf 1135001672419541036) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 1135030259721961556) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121131113) (lf 639585916427550728) (lf 8121131113) (lf 8121131113))) (node (node (lf 47832446984211) (lf 1135030259721961539) (lf 47832446984211) (lf 47832446984211)) (node (lf 1613893) (lf 1080981569990737966) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 137998104838156) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 936849887092932622) (lf 3219847) (lf 3219847))) (node (node (lf 88859811084653856798556166) (lf 1116979577060179998) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044949476249747592) (lf 1008906378532208694) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1941613) (lf 85222217793558) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 134148203610150) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 134702591025301) (lf 9371954888128416448552) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839151175) (lf 1135019264605536332) (lf 5839151175) (lf 5839151175)) (node (lf 136905641320629) (lf 1071964473856475204) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9961593105863866925062) (lf 109956800512035) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 499757) (lf 7896017207143898185774) (lf 499757) (lf 499757)) (node (lf 1826911) (lf 9372062999808240975958) (lf 1826911) (lf 1826911)) (node (lf 2072827) (lf 1071931485487153160) (lf 2072827) (lf 2072827))) (node (node (lf 188437) (lf 1080956280149180446) (lf 188437) (lf 188437)) (node (lf 56630151012359) (lf 7896071253637961613364) (lf 56630151012359) (lf 56630151012359)) (node (lf 7449927751) (lf 1130534357749841932) (lf 7449927751) (lf 7449927751)) (node (lf 3244301) (lf 8559964871516177481748) (lf 3244301) (lf 3244301))) (node (node (lf 90068884478223274941366282) (lf 1117024659587399710) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59929625468997) (lf 1135039059707527222) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127590605) (lf 1098963531296833558) (lf 139104127590605) (lf 139104127590605)) (node (lf 3408207) (lf 1107999865461932070) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764917767) (lf 878297596123529256) (lf 4764917767) (lf 4764917767)) (node (lf 135802505322647) (lf 9297969755648862617644) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120885333) (lf 1135039061183922252) (lf 8120885333) (lf 8120885333)) (node (lf 66528440148023) (lf 1107994370387132486) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14026907785) (lf 117660831105102) (lf 14026907785) (lf 14026907785)) (node (lf 4228243487) (lf 8265006131814288850990) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 698139315229851656) (lf 1843297) (lf 1843297)) (node (lf 115457101795695841518534718) (lf 8781587002582412951560) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1288081174635470862) (lf 8264952079822667284510) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 57729259987013) (lf 1116991671688085556) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751456828358694338600) (lf 891797947900542990) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490079) (lf 8707745989688981749780) (lf 3490079) (lf 3490079))) (node (node (lf 1062952877763674252) (lf 783718699374067752) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8117504253868195217548) (lf 105558754050112) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503516619794991923246) (lf 138004547862566) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375457) (lf 1071971067906097200) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11342520453) (lf 900815587817930787) (lf 11342520453) (lf 11342520453)) (node (lf 864792845495992488) (lf 8265042159511796252716) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761931) (lf 1117015860944044110) (lf 761931) (lf 761931)) (node (lf 140204310421719) (lf 1099005862830047336) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 434197) (lf 16107724884) (lf 434197) (lf 434197)) (node (lf 175926223028284) (lf 9150503890549486485550) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990885) (lf 1044920334828765192) (lf 1990885) (lf 1990885)) (node (lf 16980517089) (lf 828743704826249230) (lf 16980517089) (lf 16980517089))) (node (node (lf 15369412777) (lf 9150449838557864919070) (lf 15369412777) (lf 15369412777)) (node (lf 57729796874249) (lf 9372062981116543303732) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789159081) (lf 101165472841748) (lf 132506789159081) (lf 132506789159081)) (node (lf 3277107) (lf 1107967979624464406) (lf 3277107) (lf 3277107))) (node (node (lf 130853629149326) (lf 900812289685913640) (lf 130853629149326) (lf 130853629149326)) (node (lf 1712209) (lf 9371909865326282195008) (lf 1712209) (lf 1712209)) (node (lf 16175194345) (lf 138004279394352) (lf 16175194345) (lf 16175194345)) (node (lf 3195245) (lf 1108013064030961768) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 873778601320824964) (lf 3375485) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 16308953267) (lf 1008898681950863400) (lf 16308953267) (lf 16308953267)) (node (lf 102158438002440724053245970) (lf 1144024264971288648) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727597867123) (lf 138004682702958) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11610988677) (lf 1008911876090257472) (lf 11610988677) (lf 11610988677)) (node (lf 2056371) (lf 1080987067414741036) (lf 2056371) (lf 2056371)) (node (lf 8389402717) (lf 139654083887188) (lf 8389402717) (lf 8389402717)) (node (lf 16712130793) (lf 8559928836122088685576) (lf 16712130793) (lf 16712130793))) (node (node (lf 118209782145171) (lf 136355549569144) (lf 118209782145171) (lf 118209782145171)) (node (lf 97926681079912863791333380) (lf 9150593962542034059310) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 138001058463756) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 7674728318260832927758) (lf 3318163) (lf 3318163))) (node (node (lf 26940786663433) (lf 1116979577060229150) (lf 26940786663433) (lf 26940786663433)) (node (lf 7181295691) (lf 1144014369366589494) (lf 7181295691) (lf 7181295691)) (node (lf 68726792233005) (lf 101165472858134) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293509) (lf 114361557975078) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1220741) (lf 864777994370547742) (lf 1220741) (lf 1220741)) (node (lf 30239992635415) (lf 9372062974519473537064) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003847) (lf 131955086229580) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461493) (lf 1107993270875504708) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11745222791) (lf 1135017070347386952) (lf 11745222791) (lf 11745222791)) (node (lf 12953559213) (lf 7379517380278345973806) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 9298276029010826690656) (lf 6510338079) (lf 6510338079)) (node (lf 2072701) (lf 891813890416492552) (lf 2072701) (lf 2072701))) (node (node (lf 1302683) (lf 9150359766565317345310) (lf 1302683) (lf 1302683)) (node (lf 98531217821735768159698950) (lf 7527172400960118521908) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 1130538755796418572) (lf 6912794663) (lf 6912794663)) (node (lf 3326223) (lf 1098959680723795988) (lf 3326223) (lf 3326223))) (node (node (lf 11745452171) (lf 9372062969021915398174) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 900825484228100160) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298240007368016167116) (lf 16844718118) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3244369) (lf 114361557975088) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355786375) (lf 107213658685480) (lf 13355786375) (lf 13355786375)) (node (lf 1107986675685277846) (lf 9150404810258172526636) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 712777) (lf 9372081008709192351820) (lf 712777) (lf 712777)) (node (lf 69826975031351) (lf 1062963871671484496) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1204243) (lf 136347495546915) (lf 1204243) (lf 1204243)) (node (lf 12953575599) (lf 9371810776238875213870) (lf 12953575599) (lf 12953575599)) (node (lf 15101305041) (lf 85221278269448) (lf 15101305041) (lf 15101305041)) (node (lf 17114833137) (lf 828743704692031500) (lf 17114833137) (lf 17114833137))) (node (node (lf 8191210140077751713934) (lf 7084369466302363254814) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120453641) (lf 131953475616820) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789404873) (lf 1044920335231418382) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227943) (lf 9003056024455457079316) (lf 3227943) (lf 3227943))) (node (node (lf 61026184060967) (lf 1080959579355201576) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898083468) (lf 1116998268757852224) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192058031) (lf 138005084799014) (lf 132507192058031) (lf 132507192058031)) (node (lf 3539297) (lf 891820490707484740) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1006739467) (lf 107214061289518) (lf 1006739467) (lf 1006739467)) (node (lf 516157) (lf 1080976072298299436) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 138554572243022) (lf 1810635) (lf 1810635)) (node (lf 140204310323383) (lf 1071986464089030764) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10000416900) (lf 138546787287107) (lf 10000416900) (lf 10000416900)) (node (lf 12953575609) (lf 963865983540903982) (lf 12953575609) (lf 12953575609)) (node (lf 1892547) (lf 1071941932593037320) (lf 1892547) (lf 1892547)) (node (lf 16712081601) (lf 7305586271203111387150) (lf 16712081601) (lf 16712081601))) (node (node (lf 15369347205) (lf 1080973872335487006) (lf 15369347205) (lf 15369347205)) (node (lf 110514274869385) (lf 7896071254737473241142) (lf 110514274869385) (lf 110514274869385)) (node (lf 8855486620552901755048) (lf 891797948303196180) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359031) (lf 7674737329858134196246) (lf 3359031) (lf 3359031))) (node (node (lf 35737416622125) (lf 1080973873006575656) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396644407632502292552) (lf 9371954901322555981888) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 132507057856721) (lf 138004682096688) (lf 132507057856721) (lf 132507057856721)) (node (lf 3162479) (lf 1108019661100728436) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 90119) (lf 3178869) (lf 9076861041537218084932) (lf 90119)) (node (lf 1369129474381430828) (lf 7896125290236420390952) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 123709085556937) (lf 9372062987713613070400) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852679251) (lf 107764488822852) (lf 7852679251) (lf 7852679251))) (node (node (lf 7453250302387237781643) (lf 131954482987054) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564861) (lf 1008900880974069804) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 1008923970718318676) (lf 2056415) (lf 2056415)) (node (lf 9372063017957968232630) (lf 1130537662861443182) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1237015) (lf 131955758227542) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 1144009971320078382) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 1130538755527983112) (lf 1876069) (lf 1876069)) (node (lf 1144052860462039232) (lf 936826793187655694) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 125356406538372) (lf 1080976071358775326) (lf 125356406538372) (lf 125356406538372)) (node (lf 114912455598217) (lf 7896107283534492270646) (lf 114912455598217) (lf 114912455598217)) (node (lf 109412288176133265261412394) (lf 1130531059751780372) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375425) (lf 9076734915458884042774) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 11363716799950764785684) (lf 8265105207707556298792) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 64327135158293) (lf 9371954905720602493000) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 1130512371275055172) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1171471) (lf 1116999922857476160) (lf 1171471) (lf 1171471)) (node (lf 4362575925) (lf 1135039059036438572) (lf 4362575925) (lf 4362575925)) (node (lf 8389369933) (lf 9150593984532266614870) (lf 8389369933) (lf 8389369933)) (node (lf 136905641238713) (lf 828744803935240200) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 819742003734659206) (lf 1144052856904466556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1026932878649893058) (lf 1144046258425413678) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876165) (lf 936833944040112140) (lf 1876165) (lf 1876165)) (node (lf 3547567) (lf 8560226076996030562318) (lf 3547567) (lf 3547567))) (node (node (lf 12416524425) (lf 9150548917749667250206) (lf 12416524425) (lf 12416524425)) (node (lf 1053954476615417994) (lf 8265105215404137693238) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 936833944711200790) (lf 139104127639725) (lf 139104127639725)) (node (lf 3260743) (lf 891820483057057830) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1543577607) (lf 107212987596830) (lf 1543577607) (lf 1543577607)) (node (lf 11437512784544503578646) (lf 8264925065921484406828) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116066455) (lf 1080981572004003916) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135041812513980596) (lf 1130531063107223622) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9597722761) (lf 1008918479804039244) (lf 9597722761) (lf 9597722761)) (node (lf 4362592311) (lf 8264961095818015064110) (lf 4362592311) (lf 4362592311)) (node (lf 6375989279) (lf 1144052859924365436) (lf 6375989279) (lf 6375989279)) (node (lf 16980484317) (lf 7305793433487435923464) (lf 16980484317) (lf 16980484317))) (node (node (lf 156136825651220) (lf 8264925058224903012382) (lf 156136825651220) (lf 156136825651220)) (node (lf 963880284776317062) (lf 9150503893848021368884) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911047) (lf 137998239055886) (lf 16040911047) (lf 16040911047)) (node (lf 3473693) (lf 891813891221798932) (lf 3473693) (lf 3473693))) (node (node (lf 59926403964941) (lf 774711500119310376) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724033677) (lf 918839882334961728) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007367613317292) (lf 108862053597222) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3277145) (lf 135252279214128) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1122313) (lf 878297596391964716) (lf 1122313) (lf 1122313)) (node (lf 136901614297269) (lf 864785692092792876) (lf 136901614297269) (lf 136901614297269)) (node (lf 696393) (lf 138546787287118) (lf 696393) (lf 696393)) (node (lf 136905775538359) (lf 1130537660848177232) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12013723795) (lf 139651063988302) (lf 12013723795) (lf 12013723795)) (node (lf 12819226783) (lf 1080973873409228846) (lf 12819226783) (lf 12819226783)) (node (lf 827427) (lf 138001058430984) (lf 827427) (lf 827427)) (node (lf 17114800321) (lf 936825693676109836) (lf 17114800321) (lf 17114800321))) (node (node (lf 319523) (lf 1080963976730689566) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 9298122882434240004148) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789388489) (lf 1098963530759962638) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457325) (lf 891795194289373206) (lf 3457325) (lf 3457325))) (node (node (lf 91277957943850287122169894) (lf 1080963977401778216) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028331806735) (lf 1116998268757901376) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080995317913796782) (lf 107762541953072) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3342691) (lf 1107994372333289542) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1204357) (lf 3309941) (lf 9076843028238220197958) (lf 1204357)) (node (lf 3691405331) (lf 9298077839840896450600) (lf 3691405331) (lf 3691405331)) (node (lf 16174948557) (lf 1080976074177347656) (lf 16174948557) (lf 16174948557)) (node (lf 16577896691) (lf 114361558589520) (lf 16577896691) (lf 16577896691))) (node (node (lf 3020005381) (lf 1144013269854871604) (lf 3020005381) (lf 3020005381)) (node (lf 2056381) (lf 1008900880974118956) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 1144031961552699476) (lf 1728667) (lf 1728667)) (node (lf 66528440393833) (lf 1130538762775740532) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5838725143) (lf 131956429316192) (lf 5838725143) (lf 5838725143)) (node (lf 1630403) (lf 1116988373153251374) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1130484879725854732) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 1071934784022118414) (lf 3162371) (lf 3162371))) (node (node (lf 56628540203047) (lf 963857187447881758) (lf 56628540203047) (lf 56628540203047)) (node (lf 936859236700815496) (lf 9298077847537477845046) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943787) (lf 1130534358286712852) (lf 16040943787) (lf 16040943787)) (node (lf 3506497) (lf 107756703318054) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9463472261) (lf 3408255) (lf 9463472261) (lf 9463472261)) (node (lf 12685090997) (lf 1080987067146305576) (lf 12685090997) (lf 12685090997)) (node (lf 7852433429) (lf 1008918473160114252) (lf 7852433429) (lf 7852433429)) (node (lf 112434676557187077582389300) (lf 1130531062973005892) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 43433863667727) (lf 1144019866924638272) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094074925) (lf 9372080991117006307372) (lf 4094074925) (lf 4094074925)) (node (lf 16980386013) (lf 1135039061855010902) (lf 16980386013) (lf 16980386013)) (node (lf 1024123) (lf 101164196872200) (lf 1024123) (lf 1024123))) (node (node (lf 963870386419851398) (lf 7527028273677414498334) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1026932878448541828) (lf 7896026217641687826484) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274567) (lf 1062934733606715404) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 828744804740546580) (lf 3293449) (lf 3293449))) (node (node (lf 127555698237576) (lf 9150593953745941037086) (lf 127555698237576) (lf 127555698237576)) (node (lf 59928820162629) (lf 9150593966940080570422) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091597) (lf 1062934734277804054) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457357) (lf 1044949469739221030) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617368583) (lf 1116979577060089886) (lf 2617368583) (lf 2617368583)) (node (lf 105015777091735) (lf 7527082324569524437036) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108003719927611542) (lf 9298167931624653324364) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69827109511271) (lf 1130534361642156102) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 14026924169) (lf 1144026468625399884) (lf 14026924169) (lf 14026924169)) (node (lf 4228309039) (lf 9371765740242601426990) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 1130480481410842632) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544902529086) (lf 8560181037701221892104) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1288063580368977934) (lf 7527082316872943042590) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1646665) (lf 963869282075787316) (lf 1646665) (lf 1646665)) (node (lf 13282196222757368004680) (lf 138001058480142) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408159) (lf 1071957876316946452) (lf 3408159) (lf 3408159))) (node (node (lf 15906218155) (lf 7084333443002902364200) (lf 15906218155) (lf 15906218155)) (node (lf 121509793800333) (lf 9150503900445091135552) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030076637231) (lf 127553751547942) (lf 61030076637231) (lf 61030076637231)) (node (lf 3490139) (lf 1071965570347876400) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11342520455) (lf 1008913530458210348) (lf 11342520455) (lf 11342520455)) (node (lf 106115288703145) (lf 9150449846254446313516) (lf 106115288703145) (lf 106115288703145)) (node (lf 991305) (lf 1117010363385823310) (lf 991305) (lf 991305)) (node (lf 136905775440087) (lf 1130533264412213352) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 172051) (lf 123158389325908) (lf 172051) (lf 172051)) (node (lf 1581121) (lf 7896125293534955274286) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 1130512367248523272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980582641) (lf 9002947933666353479692) (lf 16980582641) (lf 16980582641))) (node (node (lf 11611218053) (lf 7896071241543333707806) (lf 11611218053) (lf 11611218053)) (node (lf 57729259970569) (lf 9371954894725486215220) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108474212521) (lf 137998641709076) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178801) (lf 891795194289455126) (lf 3178801) (lf 3178801))) (node (node (lf 91277957943849737030778894) (lf 8265006128515753967656) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465414) (lf 1080981571198697536) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192107241) (lf 114359611818032) (lf 132507192107241) (lf 132507192107241)) (node (lf 3309929) (lf 1107999869891428432) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 9076870070726705397868) (lf 1204363)) (node (lf 12148170899) (lf 1116985074618318888) (lf 12148170899) (lf 12148170899)) (node (lf 16175079633) (lf 131954817794120) (lf 16175079633) (lf 16175079633)) (node (lf 16309182643) (lf 129754721378412) (lf 16309182643) (lf 16309182643))) (node (node (lf 11610988683) (lf 105558753960000) (lf 11610988683) (lf 11610988683)) (node (lf 2056383) (lf 1144008871808499756) (lf 2056383) (lf 2056383)) (node (lf 1810525) (lf 1144037459110920276) (lf 1810525) (lf 1810525)) (node (lf 16712130805) (lf 639585917098639368) (lf 16712130805) (lf 16712130805))) (node (node (lf 47832447049751) (lf 1135030264486920288) (lf 47832447049751) (lf 47832447049751)) (node (lf 46734412161093) (lf 9150548926545760272430) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 85221546786828) (lf 16443580645) (lf 16443580645)) (node (lf 3227907) (lf 1071957875914293262) (lf 3227907) (lf 3227907))) (node (node (lf 88859811120682653817520134) (lf 1144001175227056158) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044949476249731208) (lf 131953609785398) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68726792478797) (lf 137998775926806) (lf 68726792478797) (lf 68726792478797)) (node (lf 3195205) (lf 135247849455654) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (node (lf 16443154581) (lf 1117024660258488360) (lf 16443154581) (lf 16443154581)) (node (lf 7986667591) (lf 1144026463994495052) (lf 7986667591) (lf 7986667591)) (node (lf 139104664576181) (lf 1130534361507938372) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671480971) (lf 109964249694280) (lf 10671480971) (lf 10671480971)) (node (lf 8389107757) (lf 8264952088618760306734) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 1117024664016584800) (lf 6510338135) (lf 6510338135)) (node (lf 2089211) (lf 101164196954120) (lf 2089211) (lf 2089211))) (node (node (lf 188425) (lf 774706002963824670) (lf 188425) (lf 188425)) (node (lf 98530627489893313900199942) (lf 8265006135112823734324) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927719) (lf 1098963530625744908) (lf 7449927719) (lf 7449927719)) (node (lf 3326221) (lf 81367081992212) (lf 3326221) (lf 3326221))) (node (node (lf 11745468587) (lf 1135039058096914462) (lf 11745468587) (lf 11745468587)) (node (lf 59928551661581) (lf 9298276005921082507318) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 1107970730551590934) (lf 139104127590573) (lf 139104127590573)) (node (lf 3457359) (lf 1108015258624950310) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 900827139132686376) (lf 4765048839) (lf 4765048839)) (node (lf 855785096552530070) (lf 7527091331768779194412) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 712789) (lf 1144046260438679628) (lf 712789) (lf 712789)) (node (lf 69826975260727) (lf 1130538759688732742) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1712269) (lf 123151745400899) (lf 1712269) (lf 1712269)) (node (lf 8523341871) (lf 1080969475362652206) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 1130484879457419272) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114783983) (lf 9076734907762302648328) (lf 17114783983) (lf 17114783983))) (node (node (lf 10551960982613777367054) (lf 1080962877219045406) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 40136939708425) (lf 1144013269854961716) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757367775272) (lf 1130512367651176462) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3522847) (lf 7674737328758622568468) (lf 3522847) (lf 3522847))) (node (node (lf 1433647) (lf 783718699776720936) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 963875879145553984) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735787) (lf 130852286480422) (lf 140203907735787) (lf 140203907735787)) (node (lf 3408225) (lf 1098992666072973360) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13490004101) (lf 900815587818102830) (lf 13490004101) (lf 13490004101)) (node (lf 1116998273120780468) (lf 918828887218683948) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12765696389844770111562) (lf 1135030259721961550) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 140204310421687) (lf 1130537662458789992) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 696341) (lf 136347495596067) (lf 696341) (lf 696341)) (node (lf 1441187619047702576) (lf 9298077843139431333934) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1876163) (lf 1130531058946473992) (lf 1876163) (lf 1876163)) (node (lf 16980517057) (lf 7674512145478718750734) (lf 16980517057) (lf 16980517057))) (node (node (lf 15369314437) (lf 900806792530427934) (lf 15369314437) (lf 15369314437)) (node (lf 7047028745) (lf 9372080995515052818484) (lf 7047028745) (lf 7047028745)) (node (lf 136904835670185) (lf 138001058529300) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309875) (lf 891813891356016662) (lf 3309875) (lf 3309875))) (node (node (lf 1071961176664260750) (lf 900812290088566824) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523156041) (lf 1080987068756918336) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192074449) (lf 129752774836272) (lf 132507192074449) (lf 132507192074449)) (node (lf 3244397) (lf 1108015263054217324) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 16308920467) (lf 131952670310440) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 8265105225299742343240) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415221) (lf 138005085356148) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13758472325) (lf 1008913531800387648) (lf 13758472325) (lf 13758472325)) (node (lf 1400987) (lf 9150593961442522431532) (lf 1400987) (lf 1400987)) (node (lf 794717) (lf 1135043453861691476) (lf 794717) (lf 794717)) (node (lf 16712130745) (lf 828743704423596040) (lf 16712130745) (lf 16712130745))) (node (node (lf 100615985488007) (lf 138554572824700) (lf 100615985488007) (lf 100615985488007)) (node (lf 97926681115941660810297348) (lf 9298167915131978907694) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 882790748511567884) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 8560172033800502018062) (lf 3326211) (lf 3326211))) (node (node (lf 57727649128487) (lf 1134993975838146590) (lf 57727649128487) (lf 57727649128487)) (node (lf 5302214667) (lf 1008906378532257846) (lf 5302214667) (lf 5302214667)) (node (lf 13429720636300764741676) (lf 882790749182656534) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3342661) (lf 127555697704998) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221666949) (lf 900827138461597726) (lf 13221666949) (lf 13221666949)) (node (lf 65424633258007) (lf 9372080988917983051816) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003799) (lf 1117004865827668044) (lf 65426781003799) (lf 65426781003799)) (node (lf 1135043461982863588) (lf 1130538759554515012) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745353871) (lf 112163272900684) (lf 11745353871) (lf 11745353871)) (node (lf 12685058221) (lf 7527091332868290822190) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 9372063005305799114848) (lf 6376054863) (lf 6376054863)) (node (lf 14020088513050675347548) (lf 936849886690279432) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269907) (lf 9297933719155262193694) (lf 1269907) (lf 1269907)) (node (lf 127008023060679) (lf 900818887158333492) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 698139315632504846) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 101165002260500) (lf 3424537) (lf 3424537))) (node (node (lf 15772016811) (lf 9372080983420424912926) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114897932) (lf 8265042170506912530496) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368016167084) (lf 12349300774) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3342673) (lf 127555697705008) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10134610055) (lf 1008898681950502947) (lf 10134610055) (lf 10134610055)) (node (lf 1107989974287310998) (lf 9297978762848117375020) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 991319) (lf 117653516222542) (lf 991319) (lf 991319)) (node (lf 113039213253971786519593014) (lf 1130533262801600592) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1543675923) (lf 136347495546947) (lf 1543675923) (lf 1543675923)) (node (lf 17114341567) (lf 7527172397661583638574) (lf 17114341567) (lf 17114341567)) (node (lf 1843421) (lf 137997836402696) (lf 1843421) (lf 1843421)) (node (lf 17114833121) (lf 7231790286609372577804) (lf 17114833121) (lf 17114833121))) (node (node (lf 1581215) (lf 7379517371482252951582) (lf 1581215) (lf 1581215)) (node (lf 7047028807) (lf 1116991671688134708) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404841) (lf 1130531059349127182) (lf 132506789404841) (lf 132506789404841)) (node (lf 3309863) (lf 9076861015148939018260) (lf 3309863) (lf 3309863))) (node (node (lf 61026184060943) (lf 9371729708147047514152) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523139655) (lf 1135012667535769664) (lf 44535523139655) (lf 44535523139655)) (node (lf 140203907735727) (lf 135250333057062) (lf 140203907735727) (lf 140203907735727)) (node (lf 3162467) (lf 936856486981271620) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9597722763) (lf 95663149137955) (lf 9597722763) (lf 9597722763)) (node (lf 516147) (lf 9150503889449974857772) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 139654083887182) (lf 2056413) (lf 2056413)) (node (lf 140204310192311) (lf 1130534364192292972) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12080816274) (lf 138551552344148) (lf 12080816274) (lf 12080816274)) (node (lf 1581245) (lf 1008901980485697582) (lf 1581245) (lf 1581245)) (node (lf 1990891) (lf 1130534357481406472) (lf 1990891) (lf 1990891)) (node (lf 16711950529) (lf 7674521152677973508110) (lf 16711950529) (lf 16711950529))) (node (node (lf 15369412741) (lf 9150485867354883948574) (lf 15369412741) (lf 15369412741)) (node (lf 128107132035271) (lf 8265006136212335362102) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150634525732254580904) (lf 1130512368053829652) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424567) (lf 8560181045397803286550) (lf 3424567) (lf 3424567))) (node (node (lf 35737416622121) (lf 9298059825442386935848) (lf 35737416622121) (lf 35737416622121)) (node (lf 1513254010252525640) (lf 1117024661869101120) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16175177937) (lf 134150821412912) (lf 16175177937) (lf 16175177937)) (node (lf 3244399) (lf 7674737355146901635140) (lf 3244399) (lf 3244399)))))))
set_option maxRecDepth 524288 in
private def p31750 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4c397806ca32f162436285bc8fe31cc43f88552a32b1fc439851938a860d26187834886970c3c031844706950d261a78348a14b12ec85251918b0a17523fac81b0fe9463e28984310c611ce640c87388fff204c3ff518d839214441db9166a3171d641025189802e0312104c1670411461e018807aa30b05640944781905a1e041425183869e01ea8c0c30104f144d60b3819d226945fe1f6917322f545f628a85890bde17028bdc53507da0ce28bcc4ff0bcd45de187854307060d22196c30d065945d619c9173816a1cec3d251718a8215ea8b7c48b090a1122866c29903e108260ca82090eb343343ac516d851607c28b5c4f50d05456e186803b22b545a61298278a2cf16142cf5165846a03fa8b1c4330d0d458627e801ca2bf0c1c1209115226e449e89387a8a2bb0c3c28a803b06f6456e1e8832aa2b30f3c1e18494a2af198c2825155809644b23f0c5ef22911e7640d87e109dd1c7638e879c9023201c40c8810a2a7150c1bd85190afd454611a8644a29f16242e0514d83ba17528a5c305004a0c7a8a4c5890bcd451e2f7853f0bcd45162f79080a28717ec2bd51418c1e1b1431f513f8dae17a289ec7430e9d43760df82a48f2f43743cb513b804a446a89cc1670a7609040cb513782ce14f40cb513583b60652899c1d7018944c63d49127032944be01b90aca25b0c1c29c8437067544ae006801301f944a683487a2a24f1f4c3af5125890a0f4a891c5450d16448627f85eca23f07740ca511d8b7e13fc31f511b860a144c215831ea18f05640954451861e0df4863444f889e120c22851198c1e148c2825117885a0c7a3c8c30d0f21014e1208052a22b14e4221833aa2271f4c397425f80b601ea12ec25d0522097a029c16700a544460b381db032a02c4887c75d0e77204c39d510d801e0034093510b801a04a2029c53100a6065a1a2c30f068944260308348a20f1ac425d82d90da219268128152825f0e1428c8578825704bc009812a8c8700e40c045c78c9213d432145c38b8e13cc2e15105880e12b41ee4767900a1d9a881c52f0aa944062938188a1ff0b8412b50fd81c604a287bd0f71fd11fc63c287f0a1f7147c82d47a190321e8419c50f98a5e14c47d650f78d2a3fb2080c0e3020143d6071807f00391a2635b86b50e0d1a1e34384fb0d1143ce7eb86951fa543c618684ad065d43be12388310eff205c3bf50ed8a8a1b5c34250eb8f46202640d8808a1d306e400e50d180964342873c53d06730c1c19c4ffd8d2a3ff2872c30700ae0cea406c8011019438e10a82a4a1c300fc07e50df8bd61ca2861c35d2185437640d872aa1b71fb43b9c8130ee543662a990d7832a43562f587e8a19b20643b750c3a186433403650d3a1721ee2868c3070672433e03687a1219b206439450cb9c021a3c70250c9836e07c2863c0350659431628286b90c261252861c30702ce1d643d081970caa0cea860c53f0af542fe16482f2a17b0b2417a50bb85560bd218ec305063942e640c87a0a16f120424983d4a16b07c42f350b18d7242c2859c3050a1a0d9c18e50b18c221252857c50d06d61552856c0e301f942ae168810d02a542a616a80af02a9426e164909aa14f0adc2ce86c288eb135c17b83bf8fb21f6c3c743bb877611d41df4105885e051a07fc0ff001e041238ac0330a4a08cc0d381868e27002c38a8712869b018c1a650a589ae1b4c851c82b0fa91cfe40b873e869b0c3c22385490699428617486d8a11314ac2ab400980120004844509f843a0a9284ec21504b1426e15682f69fdf3fa43498feea133005c094509781c604b236cc6b70db1425618680410039203e1bd908a8ffb20643fe471d8e3a203a849cd651ac61252848c52700820caa847c7d30f3942361bf908b8a86421a043c141010d4226286855520be0c7a3e3c8010f8d0d1e1878346a10f0c3c1a450858a8e07ca83cc16f00391d3683c874ca10717240fb47538e461d4a35fc6af0d7d42062c485e4a0ff0c047b6507d81ce049a83dc0e3024d41e641687d4a0ef06dc0fb5075861e0d32839c4ad080e0f52838c1b70b620752837c7990e6b204c39a4c55a0de1b7c3748c54a0df312c36e8c4e8f6720b43d947f790261fda836c60f0c7d41ae25683d4a0d3206c3cb47b78e861f5a391c7230f6d419e40f87d6a0cb0af482250638aee0e5a830c77b102e1d1282fc79710361faa82ec62505661b0282dc5890b7d41663bd88171045415e2a285e4a0ab06dc0f9505389e21a122c1c469182d16062c084f10b05414627d84ff0bc9413e27884f30bc9413617c8826a09702242ca9044a093151434250479056207281fc2b1207d41160db81d4a0870e8c24a50418d6a0b0c2dd86c88fbf1abc3ef503f8d5e12ac31286c0a07b40bc17a503b8f121d0e4108742a07340bc179477990421de281bc3110626125281ac215206706dc15f82a4a06312ac0a3502f903e1e223efc4ab0d811e46291832c8bd720643ac45e98bd213e42f547278e4e1e42388c7110fbe13ba3b5c8050ed540b617482dd0e091da64168768903f208440f502b8f0e40a6416874ca04f0554812c8350eab1f6c3aa482b905a20aa811c08903a91d2617b8725905620b43c342fb897212f44ca42f98e4a1d2213ec2fb04fa0be2810c49f0556051a80fc4bd0596054a80ec3a107a5406e62983f918f5) (ReplayFast.packedGroup 6 0x44640198ef11f16061c15f8f2c9f17404419e901506be14bc91180330a4e149480390190052446c3ca90b9234e097c7c54f2da2324114808833d202a0d7c9118fdb1f6e489422cc19f03b6274219ed119244640440198fdb0356146c0c382bf1f6e14f402b922906a60d6480390132122033c06a840f081a3cb477890450afa076c03e853f202e0fb405a8aff0e7611643d2833ca453489490f80330a36488c80880d307ca0144778920b065a401a88cd223202200cc06680d901a63cb48098ef100a20d641f29119202a06ac913c51b03094466297833924161e9480387bd22324242911d21f2022488c03c803307ea0e3428d8fb7030e3fdc9119007069e1c5411890191ebe144c015921d0f2a42e48e59225819a3cb2911c34f1fb60e241c39015202614bc0668f2d00a20f9419c87a90fde488c0cf8fb6a4471f9480c87151fed488606983d8a21f0f94887521f81b2404a90ec42d063d48461a78fdb06fa0e0c1c09007202a404c0cf9210a43710e41ac833aa433149c0c352178526075290ac527030945de02e9176a42700cc0c052118a62031c89a8ef088fb401c23e8f2d1fb6435629890d488fb067c7ed43dd8a6206840ca43d787ae11f41ee481b8a7a015c0ee83e3103547ce01591f2a41f16cc3015135a26a429a8d3c055234d48360a68164a41700a41d8915f87fe1eec3dc90692172457a904c05122f6077c8b95207837e1412902d05f0aad198621d8660a4071fac2a740818b1e02040e15201a0be153a8ffc46d23fd41be288807d0052072404a906f063947fe22d8caca3fb1aa48fb51fba14e41a43f5850d0a9d47e626a8164a3ef14fc28a85ef0af547d61d790b2a3e710b418d51f18d4644728f7c2e505491a2e828868aa3db14242a751eb80b643f28f4c54720e920b6027882ca3771a7c8dd50d5a1aa44528f3c60f0d2e46aa8f2c4ad07a5429e01490a6a3c7144c18f4b878d5216024bcd1e312f204345c351e38222043c4af51e182220cea8efc07d0f7d47764fc810f1259476e2868804a3b3076c0ca47178e2e02d2200c4010169475e01a91d58a320caa3dfc1db10411cf62a086a10afd1006200873d0f7d2b0657e81171581474e271831c8e2f1cec38b5129a2520cea8e8c7bd0f3115663f485578ab2138c2ab51cf8fd2153a8e6c4d302b947261d18086a35f0a6413051a98e361d7a8d2d1410f49457e18e84e3067145063de83fea26b417c8e250d5a1aa4712898c78705e9449e8e2850d00561fac834831ea2330ea41ff50d9a1b2439a88bc52f0671445602781db0a620652888c68f0aa1443e297833921b3434c20150c3a24e44da853c3b12165206e40d90e6a113147c195505d85c20962416d1cb0a7a076c40d4821816a443c0ca481b8f561d840ca4819847604aa40bc53b2185041624f8104902b40dc8d74813809e4442402c53121b1200629890888fe714d489847e7861a47223f2c35f23511f8e02291a48fb7012489a47d9861a44623e9c05722bd1f4618391148f9f1abc8534319860a0c6218dc30506350c8618283208333059c0cc419182ce064219dc307067506560b381948327059c0c946cf8d621b3a36ac6b10da91b4635886d08d9b1ac436647cd8d5e4172360c6af0d810cde1838336867b0c1c19e46c38d5e1b0a369c6b10da51f2e1b591168f271a5c8a047578f261d5a3a5c7930e951dde3ed87768f631f6c3ec47858fb61ec238fc7850e3d1cf63c2873c8e6f1e1439b47318f0a1cc2390c7d30e411c6e3e9871a8f531f4c3d44587900a161a016c80500591ebe40287ae8ec720143b1477b902e1dea3bac8210ee90a1641082848f5b20843d64783905a1e0a3bec82d0ef91c6640087188f93200440a47bd90261ef2399c81b0e651d9640c87648e1f206438745878fe6161a277c7e709dd1f163f284ee8f871f8c27744778fa211da3e0c7cd08ed1e0e3e484768eef1f3c23b47758f9611da20ec7c508391d963e0841c8e431f0c20e42858f060a12109c77704251c663ba8212836b1d940da402d8e4200b2005c71900151c5e38b800a8e1f1c3c005471b8e36002a38fc71f00154476362851d2239472e29e805707ca0ce28bdc05122f544de02b9136a2ab0d848aa5109861e4422873c05721cd42a626390a881d704fc07546198d7218621d3c311074d0ca61868328865f0c3419745938d76164a212c3130849057609e815c8d931ad436447df85721f7a195c30d06550c9e1868326869715241a55091861a4242820c4b1208147261e3832aa3670a641498258a2a30dac8d944e589ca17520cbc53102ce45440cb51c786fa421a8e2c50d0aa5470e01a837d00f5470602e9086a22f00ac88b50d9833e43628dfc547210d46f62c485bca2b7147c8ad503585c240d23b0c7850ec146ee36b8686a37300c485650d787460f62844c19f02ce42240ee90d6a35715148d550d982ce077486c51b7a1aa154a8dac4cf214146ce01590af20be445a8a8d0d50aa91a6e34d9150a22f0c142869116a36340ec17851a7860e469a8d7d0b1092a03a4212431f860a0c7a8d6c167032d44c60b3917b03c644c28d5c6d70d05450628e9140a353142c34a9102a34f10e419d511f82ce447a8d2c5312269468e0309074a34314342958552a2a3183c2919150a33f162436b85e4a33b00fc856519b804601b28ccc7ef0e5f)) (q (ReplayFast.packedGroup 6 0x1240ca875b20d248721d5c28d053e075409f829502820eac84a883b10d2007418792fb1cfa07246998d1f1a46344c97e81f303ba34ac44381ab0aea33341ab88789cfb120424983db053e0a546978e7d03e6374c0ee809310f54c260369307a32a4712982c0d103ed4c0e0688d60a5f70a3414f81d510d20eac14a81f325f6050409e9301818a4bfe97f81df03b6375a97fc493091212042478d4503ba424a899c141027a03121d5c3ab10d3345c6fb828d053e0754249813f0902050484a883b003a0f6c6f3819b061e0edc28880291bd621a4459831d00f21e7c670873125fd21a61aa83571be606ac670483b827e050443447a18336344c0cf92271a5512861a787a087570eac146829f03aa124c09f8481028220ec0e49095003a0f6c68f830f09ee348c0c2819b0942219c6938351119222cc80cc0790aea0e42250c1c9061e348c0a0813f212a347c68984a100ae14f40678ccd004a0d5c74044a18a0213f414f829503e21282740c141027a03140eb901890d3061427b801c90770a3414f81d507561ed4240849307b620ec43480d110cd332e16582f490d304fc0a088690039219e43383b3075e347a433cd27076e38a241dc29f027e0a540a081f125f6007409e886b10d220ec0578d51076e34223dac13f02824252250c5f90bcd0fc62f380d103e10eae09f8141003a0a3414f81d51a5e17246e9830f1c92015c29e830d1c6200a427b8141027a06140c4819b075639b40d58cf906ae01b439485eb23b206548998d608757066c6e9830f1c92015c29e830d1c6200a4665829f052a0d542868e812602423c3d4831f063a429c19c833b09420eac20d84bf0eea1ed41f880a703b607c40498866a60314f43af87ef222a3f6c6b080cf1cb93a061868e31061e39241aa854d0336374c02b802919f206bc118823300da3624740872b20d2478a97fc04b00d94bf66998d2f0a12345c09f81411a26425400e8d1f061e348c02b835510094bee09f814110ce00720c1c23303054be60498148a5ef16842d58504a5eb127481e86c28f171dfc3c552f38d76163424a52f1893e4a1a977c409064a0e5a976c11b02420072975c4bb0d62127c3ba41f9846e07e2974c1bd03ed4b9e186831107a54b9631b863d0a094b8e27d84f10c894b861cb838f0a8641d293cc2d324f11ede3db84d6a5bf0cfc1c652dd89161214226514f8be6453a96dc35106d23af20e5c2a903fa072a96cc28b050e4a8a0fcc525031107d60fc829303e9072e0d981caa5af16bc1e952d5a36607ca969c51b03114b46312862718354b3e2e482dd03e54b3621080ea86970d2c12c52cb85b2132436952c9855e08a294bc5210309420e07692968edb029c84141eb8eda07aa963c52103051db63aa876ca4f312ec93c47cf894e1f3a82cc62b20b14b163258260a5871c6c3e252c18b5a168c282529f89824a7a95fc2cd0da14af64148c28a5770acc31586c0a573027404b801ca56f085411c52b5890a0f62959c51f065940e681c86c0a563192c083825ca55f132493d52ad85e640bc36152ab89160f62954c78507714a9e1cd83b8a0b30acc82c86c0a54b177c17481f2a54702f40f852a1903e1b0294fc6510da14a7626380af02ad4a6e2908186a5330ae425585950d854a5e30d8238a52b0e6c1f85293834e4042948c5b3251f02840ea528d8ea60fc2345c5450d154a2e16c90270da14a262e986d2a50f03d40a35059a0b2089a2c8c1d5010a16441d352858946188c3605283898a49ea614c6230fbd160e2c18c292503119c64c47778eee20d293ac09324e949fe16e81f6a4fb1974368527b85a649e632986d0a4eb0c5c93c9275077549e615784a1012603e40a55277817e07da93ac7af0e8d49ce32586d08f0b1e1441352718a4a060a937c3a70929160e2378582a4db00f40c0526b820e192c12d5269812624ea933c51b030549960318346a4c7146c930c0330309494e28b9252a4bf038c84a525d8a7a065292dc1d7047604c62198130a4b3444c3f78556a3131a342ab413182b2017c8c48130a4af017c8c25255822244da929c53f0bea1a8c2bd4ff780c246fa7afc5f70af90cf619e8f5f1fee494611880fea49f03d44f1524d82b204c28f1c43123c51cbe397875ea49710c4893524980fa0644923c0b102261c4a8bcc4fb22f14876011836d2439491601c8184a463149c91852438ebe0d3c3975225807a4892920c03901b548fe01e8525046e061a91ec523065d48ee2938041065d48e63c482f4a46f1ca485c91a6a46b13fc2798644a4670084022806ca4630104196522f8fe201b2916c1e307b91f9e1bc87e6a457038c07dc23101f548a628c83850fcf00ec3f3511f8a6e447a912c1a90a36488e1188186a43f14dc3ed52118a2e1a8c2bc508b80c6422a76cc5431db1436e29b802121b5405629a80212029477e1d08592a307085412d511980c2422a86dc1e3203301b480bd0df032940561f190d09db30dfc884433d867a04e476c501386f60caa7edc35b0aa53ede82f85529e5b013c8ef4ef18a4a061a19ec33d1f6d11f610290db0aad0cf619e8ef106fa3f6c80a8f2d242211f2778c33d00ba3bc4808c03300f5401e15f90449fb745dc19e4f8b81420f5a796c33d00ba3bc401991829de3069c7fb433da0220cf480a835f01a63bc40cd8fb7244a3f6c416921e9de3) (ReplayFast.packedGroup 6 0x38e62a2919e8a3b01448ba4103827e0504081851d0f274254674451d832e068c28e87b51a3e1e4c2ab4d718272380c6bc47938042068c3f7911300da01246e1451d864204fc0a086950d26425471c87931c79040e0cb832102061a543498d71034614726b8cd010f26341228ec321032e040c28e916520d21fac6b891c49d13375c2a28dde9ae3065c19081030a3a459483487eb23421a4c34a85290a5e14c41908e891ae217c48cb451d8d261a54395911320d21fbc8d08e89260e14a42f8851c9d133a243c98e848a3b143428e525980960cea081c1030346496408181a3240a45928cbcddf069a467c8c2c1371b6145960d180250f96446c8b28d1b2466429c6a680d11c1d459603680491bb645946b64e03827e00f407e4103999a33940818235833e3372081c1030a623372081c0290a1a04fc2aa91510fd63354834911b1a0208d401e81028a3b009489d831d07521474742919f1d19147628e8793232e3a226b8ce550f2639420cbc1971bc50eae06c838c832f0eac6f9813f027a35c409481270476094c6dd8e03265a4ca48c293150d26065c99380490fd633848349322a65b123c2448449061e4c9609f8141003935c66cc9325263e35c2995c51f26354ca61bb836b19c200d46f3518583424612992cd99264a00c46b8c1351ae14c969928d98a64f14b43498554a64b04dc6705323806a00c46f387cb1ae14c861e28326a62b143498a531f827e03f298dc3c5065537fe1b391348757345c1908493027e12040a083ab003a0c346f3931b1bde0f541d8830d1bce140428a85fb0b7a1b146ff842b11854c6e0a0813f075600748b083210a2a17f498f931b0af54c7e6f1830f1bd60c346f38489091e1a9c3508dff1c061124215843711d54c6e0d48de2a5fb0e241965161827e05048b043ab87564bf2893c1f301890eae893819b07560c846f380311ae2345c216931b1bde42dc1d8836500ee303298dc5150912123c2fe838b0afa150c2a08deb1c0611241a984371825449e893918580663382893d1270a7e0c8428a80110b1214142f783ab1bce345c1b6931b211a37ac98f8139230a35c298fc04b06da1cac3949069217244ec8968dff0c1e380a98dcde71a2e37bc85b83b1007a17046b8931982de10b45025127807a449a2e1c6c50b85461609f8489091e04f49198d49026e3b646f18d99230a41ec1298448a24f449c1d58de7006235c421693191bf60a7c14a8dbb03e6033c6a481e300ea275a98cc3ab1bce00c46b8842d1a2e37bc85b83b100ea281298acde7075700d4670803f0ee10c8619083ab00664bf601e912799c21dc609c8d7086430eac1908771006633e26c4c0d91cb929e621691268ee30c841d5803d02723622190c3ab051a0a7c0ea8771064201dc240803509260f6c98a8035039203644338a7308ce29e2190c3ab0ee24c5419083b725f90c863b8832107560a3414f81d5262a4c648df8ced03924c6c97e531d80fa025298dc49309020c541a983db14e54c661d58771262a124c24092fd062a0edc1ed834f07560c843b8828d053e075498a931b03920344668906f26314c6e0e4828d053e0754249848107b233c41d98a7d01b64c6c98c83150bea0e5a98ccce9007e4c6466a531b94e63fdc1ac8ceca63303dc53c5315806633323b8c3ab0ee200f409c8d0ca6270674689530b8096344c4e5c19d0fe314f4740477186420eac00f828d053e07544e5930b0ee2012c3f8922f1aba373c0ce853d1d020d5c98a522f809614240d183630a5e48ba3f8c7f126264c560208e2ca6270d5c83747f18a12068c1b1852f0fe248ca3b8c01f2626072472281a3262a1d6c3b8820503ae44cc6aa9317a22a371a98ac509027e050483490951c4a0edc1b7831ca627124c2408547210e0d3c1bc83db262603440e48d51076e105453e5313808a41bc7168dc30346076c1ee930da1be48ca985c3ab26164c34249848107b2272c03383210756007c146829f03aa036c9898e591c82068c7fb834f1b9601242988e80a6270724033931114e601041cb5311869e0dd47fb8e44a61b124c24083d91396072403383ab051a0a7c0ea833126164c341ae930f872a29ca986c33100ce04fc0a08e5906c629cc84a8390a61701044334e7d809601246e34a4f86c20dcc72049cb83920eac146829f03aa124c09f84810282272c84a803d02e606a41ed8e7d149e03d46ba4e7d876e381a4e5c1c906420eac146829f03aa124c09f84810282425401e851b07b639f40c189cb033a370c6b68ddb076e10c453c49cb938a219c2fb89ca9cfb07246df8e07033a39f2837c3b720dd0c8614f829503e60c82980c7f9211e0c7297ec041006633a297dc0d119a1487609e841702c939f61db89c490d30314849432187560a3414f81d5092604fc2408141212a00cc01e83db064238d46998cfd1b1a0edc0e4886902e603d45274869938a1d660ce8dd6864312042498141027e42541ed83ab007a00cc146829f03aa0c843ac8d1f199a34342888d13033a21a23acc141027a07243ac83b7260229023acc1c919d2370c0ee819d13810c8601e8033028204fc84a801f033605cc73e81c9064233a46e181dd0a6e0124102875903290c860e483b70a2246345208a4f0ff20774847832101f235b273ec19b007a00cc0a0813f212a347c6668d0d0a22344c434c1dd0a6e))) (q (q (ReplayFast.packedGroup 6 0x45f40fc819b0352382c02580f083f3050409f9095107600f40fc83ff07c6382c7128d7d0306478c72841f99c6a22cc70d91e303063a12078d015060e41a40e28021092604fc2408141212a0f548be8e35063a139c2898e8503f2363404580f091630fc473e819700420fc4036819d1b8e04fc0a0830711820ffc3dc90b9067214d445848c1860e04fc0a083e3116342540cb81c502060c9c1f883490642124c24083d522fa38d445888b39c3648946c648b18042022c07b80ef06361e54460870e8693124c09f8481028234ac67a8e591c8a00841ae830700960d2459e909507aa0e4471688b11166022c00e803d1b0a03c4395933300d903c6834871301e20c6a59ecd2b19ea3964722834906ba124c09f8481028242541ea839114e622cc00e803d02f2361407a8b3c869304fc0a083b10691203e1b683731c51170609e816487e30fc48c98d67064e203c6788ccd07e20c8428a830f092604fc24081411ae216242f79095003a0f54674803d0b820ec498c8cd49ae3359c4078cdd064e0fc40cb829f027e0a540a081f319fa077484a89d399e23334249848107aa33a41d889d315be15d45794d67901e33741938cf1199a0fc42a18321061e065c249829f027e0a5424081410336339484a922507aa33a466a83b1085a275c0f98cfd03ba2bb24ebc5150536123c2c491f70a0a1a9c3508618901f0fc40cb880f033a36fc9128854901f065c19383f10a860c8428a830f092604fc2408141101e344c02489d70f6a0f542e18d1f00da1cac39490690bd6447c69985890bde17042de911b003a141469b816f0c6647da69fc06d21be447a4ebc80f064e0dcc693480f87e2464c0cb832707e2150c1908515061e124c09f84810536123c0a0880f07aa275c2c485ef0b8216f400e850502de47dc319869d0c31275e010830f027e050400e803d13ae0124036872b0e5241a42f5911f1cc238d46c683b123e5275e0a0813f061e007401e8855827235b2407c80f07e30c9c0818197027e05046958cf51cb2373c1a48049033a00841d8836900da1cac39490690bd60c7427187db032a48246ae4349a12a38b2193c103032e0fc41938d2b1ce233d442a89d71b9e0674024911f0ebe444c9918d5d069200f48b04349869248ca4ebc103064e33d409c8d8490ab040c19383f1053e0a54722930510a9273609f803d01f52156081832719ea0fc473881971a56050409e836122ca03146ae432787e2065c190829f027e0a540a085150bfa0c9c84a8855199a33f467489cd1ace33b40f9835322ca44cc66849cd99fa050409f9095053e0a542a1854122c233740f9803d03ba33546828ced19d212242478449085a10dc58448559ae2065c068829f07e20a540fb83210bfa21542a192ff24ea42340ce89dc90ab35c40cb80d1053e0fc414a81f7028204fc19390950b860c842fe85151ace423497f8855003a05e401e9275033a01244e6806d13ae1ca407c85eb1b1a487c69f52759a26375c6e391651a89215697f885510fa06746eb8dc707da3512846c3f101a2065c14f829503ee050409f8327064217f40b7801d25fe221a6b3c13f02820c3c1bf8d669ae3050409f8327212a0c842fe8515069e08d418785431acf00740b7857c8b8700840128d1e864f0fc414f8295260a44cc1f8819725fe0c84193932f0b86102c206908d046a2b965728ae388ca2b8a2e1c3210bfa14542e084f90b861aa40d4857a8b87170c6b3819b2651359e19085fd0b86050409f85150b82140400e801f064e4cbc1f883f5032e165414f8295265205cc0f98d6701a24bfc5738a4915722bcc93a8b0c9acf0d3c1bf9133266a1cac39490692172359c89d8d709acf3944742917b1acd4cd6036804b1c15170e19085fd0b850c9e28a83c5070a0c9a997c3f10642065c6748cfd0bfa145414f829519ba07cc0ee8ce50352060c9128d0119aa10c45865329851a0a6c933883b237f00f411c514f8d5215ea1f8c3210b1217cc1f891bf0a2a453c2df853f0bca102c36d8578a37f0c841f88103032e34ac67a802119ea4ca4290914f266646fa0fcc03d03f146fe6e7840b009246fc0368e450e52034429e8e398bd61f6c6ae43f18642040c0cb932f07e234ac71c9333833a373a71cc5f32652008471c85210be6162414d848f1cf2433c722830f0a8e46fc28286190d8a102c2de50cf8096433c8aa53318a7e17921f8c3210be6162429f829f052a0fc2997c103064217cc2908141027e42546748cf50a7e4234998801d007a05bc0bc8cd50af610b49978ced0912123c6828449086e03d45ac5331a11a33b429f85210be61224247932d0af64cbc6828907889210dc483532f8d423392996c1a919c94ca60a0813f212a0d3c8df823519da0d4c674423586da0d847124103827e05040818235212a0d3c8df837719da0d546745321a6420dbc1ba8e28a64333c41b38ce8846b08d4081837706e233c298ace25260f147c99042358206065c190829f027e0a540a09095262a33f4674835519da4c8c66881f703be08d40a0813f061e007401e8cd50bfe4c1a98ac141027e42540cb832103460dbc1b18e25061e007499185ff26294c8e14f8295028204f48935315807a35e471a829f052a07dc6a881df260f27740b980f5157148260eb9132a32f0344678517580ae20128b2c07d07da482271ec4330251) (ReplayFast.packedGroup 6 0x1ff614f8295027a24a406d85f7138e07dc05789c08f6b066c0d192271c250826097883b01e208240d7800d0926120406883d91c2e2714221d21510cd08260788061025e010c00687b50bea082430084431b8e375c6e5872d86ba4052221c7bf1c35082607880431a261efc699412f81e20034670812f19a2110c146829f041207540218cf9199a072439685f501a2333467c81c90926120467883d9076629f23dac19b244d1cb666e8ce119fa489c0cd87be8413110c078812f19a2018402f800d04121ed4996872c8413145466e8ce1053e0a540cd8ce50fe233f40f981dd0412150435091428fe3005429f89d68f6b110c078812f19a2337467080430f7e33f429f87b48f7f07748c5911e8f6b17bc2c480bd0bcd110e078812f19a201846768cdd0a7a017c66c8ccd19c2010c67a819f0886077467e87b519e20d6c3e991351a0a33a42a287bf0b121f64680850b1fb61fa42f590b9226e0cec672823b086646ea3dfc0f1025e33440308ced19ea1ed4678835b19c23334249829f051a12040ea8cf907b207241d9930e8f6b04bc97d444399a233746708cf5033e0184676853d00be010c0ca875b0eba17ac83487730fd21e7c67c80bd0412110c8cb819f0a7a3f6c40d90a70a1633f46748d010b1215143ec444386be33b2104ccd919ba33b424482950536123c682826108a6110c1208ac4825f333467080f1001a33740ed8209025e33d40cf91150eba1dcc3cf8cf90e5a0812097c0f1025e33b40318ce519b2489409a8cd486670a340ea92268413338466e81db052a029c14f81f1199a0a34104833303aa33e40e480db0c022922199c209014e0ccc2fe80da866704bc67682090336338466e81db052a029c14f81f106660d3c1bf837b13a50cce1048515025e33b42a180f100c615e42a18489091e0d1434e844c8413066c0788ce119ba076c021813d19ea14c4199820905de13840b2479f839208123c9d0910e670f140ea472d838a4a5a199c0a701b504be66e80a719c203c4006829f051a0a540ed81f1025e066c0cf8cf519ca489c28d922503aa061c66a82331a0210bc06d85fd161904be05380f1052a0a7c0f88ce103b614f4666807d008647643df875f0bd60f941f687a90fd233c467e812f067644b42198d05066633d43f291e71a010cce2fb913e825f0cc46668ce1053e0a34244848f06be0d4c1998cf519d217dc29f85e9025e45240ea8cf903922914272c66b089103ee09f802301f634321fbc1351ad90fc61fb836b07e10fde712835f1c590fc61a98e44870f013c3df43498a3e00d41c3931a81e3040c06c80f0800f0ec4003431b9aba076c6e741f98b12451a0cbc13f02820c3401a801c8207040c07881970642124c14f813f052a12040a0909500660f548b0801d03f20c6c0f8834907e24bfc8a485ef07ee373c6a28dc306b60f94028920a87ef14f40ed8d5106a235740cf913487e321ec43e83b107ca35421a4cd131a120c9e1f281db10f90c6e06680f083f30c3c07881971a4638941d880cd061e371c14f829503e235540ed887a820703c409f81410206390418780330039040e6e580f1032e04fc0a0810303f2067c72c8e0f212a00cc9128715003a38a46c08e65086222040ed80cd1ab107e669380f1032e0c8429e8057028204f40628d5900fa1efc1f68e610b1217c42f3803322c1040e14f8295019a07c2078c29f052a050409e832706360c9c0788cf1032e040c0ce8dca820707e41908589032e040c19383f1069217bc29f85e701e233c4720804b0e660a7c14a81f10fe2372a0fcc32707e203c45278cf081e3139439980f1032e0fc439683f70f6a1e4c1d881f91a451e4e712804b07ca35444e58dc28e6704fc0a090950b851cb627283f10e5a348c1ae8197064e4c2c06d472d89ca03c41d4819702060c9c1f8834906420ec43da8e2506ba1cb48be87328e5b065c081832707e20d2407883b10f6a1394712835d06421cb42f787339c6a40540ce8dc28e5b04fc0a088db003a00f40bc8d7901ea2d4a272c0f1027e050466683b10f2503c6190819702060c9c1f88349092604fc240814101e2333484a83d519d21cb4272400786a200a41ff920b0f76001c39980948e5b45f429f85ef027e0504464801d02de275c67244e599da0d440148141027a33f41f1853522ca1cb466887bb0f72031483487fd03ae139418e431ba24e036a078c32707e2293c0cb83f101e2348c989804b032e04fc0a090950b86347c036872b20d20c7427190d103f30f949858d0881e303c40cb832702060fc41a48493027e12040a0909507aa07e418d84e78352382a18dc141027e0c6c4e28859003a00f40bc924f1af90c6e0ce8dc683f3050409f90950042065c02581f90f461eac834873100da06746e1831b01ee380c6b641f989260c9c2408141027e42541ea80f1032e040c1f883490642012c0a0813f212a00840fc84e70f3e2154873833923a6370a42ac3e307ca47f4249829f09120a54240848f028204f40f988688f3f4894025879f0e6201b40ce885489cf012c01084e7107706746df472d87c60ffa273c141027e4254703806d138a2164395801d20d200f40bc831b1aea03e44f141f98096066c0d48dbf239614f47408d4c81e300840cb83270642040c1f883490a2a124c09f848102820714458872b0e5a41a43de909507aa)) (q (ReplayFast.packedGroup 6 0x145435491428a3b04dc6ce44ed8e3a463a221c52103a60612103c20700b6040a103c20700624c7a103c2071b3a04d46ba4401818e03c21fbc1e307da08265608940840f066c14f8295040e040c006805900ba016c0f88d951b3235046d1819f03b636ac3f892250e2a36c41048d6b1b6a0fb46cf83f188622bea199c3ed0a390c9e3509170840f081c006802f01e1040e06c80d30205081e06c819b0a42061c0c281d3040e03c403892b2864315142f3420987124aca103c1d301e208c438a8521033608240388206841303c4038832101e2017402c82088643124c24083d501e2016402e8def1a92345c6f38deb07ca110a104c295053e07c4078804310d2082426a887a8413041c244848f027a1704131844b07e225e2103c48f01e2017402c8043002a071414d87f10e7a18645c382090b460bbc282852907ee0c8497f82070ede17ac85c8199048239a490d8e548643124c24083d501e2016402e8def1a92345c6f38deb1162110a18dc03101f904561338126816302c418d81151b5e016c0318320822b045472e80d908010c86724836119f102c608a8e5d2606374c1938cf906420c6c0588daf00c6392429e81151cba035c6fb8d2f261a1f6a058cdd3064e33e4190831b0086045472e80d71bee34bc0ed8021246601f405887288643045472e832109da0ccc73644ed834637da199c4ed1c620c6c00681151cba48a40cd829f066513b66fb84ed0636010c6e9832719f200940ce87b51c9214f43d081151cba041c06880648f6b37dc6e9832719f2067401284ed0636010c08a8e5d00c2018c6b08daf03b601b439480d7016201f469747a19b5e017c6b0870f8e5e1f6a276c32706da33e2193c1151b110c8606c8cf88637045472e80d701e1045608a8d2f027e050401c8dd306420c6c84a801d1c620c3c72480570a7a37dc19380c719f200940ce8e80864f04546978141007204fc18d8df7003a0c3c7248dd3053e0a546b081f1064d0c6e18d8daf0f4237da18dc4ed1c920c846e98107063635843878df68f4313b472483211ba6017c02d8d6119f20674416470f853e0a5405383e503b601940f8807115c113b60318daf00ba100609b8cf886430c841b98cf886430c841a781151a5e00e402e8e4906b60d447368e310356489c05091d6864304546978039027e050484a801d061e38c41a88e48863704540648d2e822b0c6c6e984ed19f204540ce8df6822b13b467c84011ac20fd4044870f1cda0c84010804900da1ca485c85eb0e56059c249848101120f6409e806100be39246d78e17060e14f489b833b0352045c08a892f011a1c4a387c4ed19f20084024806d0e5242e42f5872b20d210046b0813f028214c485391ad1c624254030805f1c9247846d7431b89da33e4044831a89db10046b080890f691006044840119f213b41f28e4900ba0c82276cdd3014e0fd4249848101120f6414f828d052a07546fb81f103b6278c575444387620d440388c0a8803029c1fa808900ce036a18dc3f5092612041ec835d06ea0da47248e6d1c621464809800d0641044e0f1853707ce2082058c1670e7217ac0ca8191016213b4089870e84130824249848106360f6414f828d052a03c40ea800d0086036c2e0807100ba13540f884011a2e35246f78df71bd621541d983e523ae302c1a88de68803124c24083d9080239746938d591b9607240ed8443148110062008d091a26348c3d081db110110064e28d611ba6392403e81db07ca10044f1c093148527161d981c9138a298c0ff8a40841308244ebc0bd01e124b6264815484130c6c14f828d0f6a075410447b580b20c82104c9d706361ed472e8d2719e23904010892d1bde0724104492d9b9614f40248e59125a0d8c8cc89d48f6b0c6c3da49d780c244ca4e9c35d26211ed6078812f001a01843da8d171a5e348c91380fb245e34aa3dac49309020f6409780f1001a274c4eb89e30392489c90a8dd31c9239b43da8e310a7a44d24f1c9d31bee0ecc91392150bee0e444f949d7892612041ec812f01e200344e989d71bee0ecc4e292270bed275e078800d025e08243da89c3242a0e424eac5090342154a4e9c34f06ea0da41ae8e4523aa38924e3d321261238a2496ce590342372a18dc31b01a20c6c0788059025e0184527831b0be203c40308059025e271c49649cb9bde398488f8dca938f17ec1ca49c189560ae4361492d8bf624b23acc7591bf524b614f829503e604f42fb89d1125a27ac4fa82c9055624a685488c1a0560bd218dd21d063522ce22c88b187ce0f94726445989261224240848f1ab2424c1f18d548637036c078805d00b6010c006829f0be20a540fb8489091e112c2e0807109aa17ec37d885504f64bfc18d89d108ba276218dc86904624acc18d83f11b8e1164722488187ca275243dc31b1b8e067c72248699aba067c6a2431b90d239641f2831a90d3067c4338dca86370c6c6c280f715f5219e1ad910e90ab37cc6a48def1b7637ac1f2835b21b117de42a85f71b7521560ce81a11be520ee26492af204a42aa3fec28d053e17fc0ea47b5833a17de0d18dce84130824078800d244d08260d480f1001a04bc3da8209053e0a546a685f703e236fc0d781db138117de70b820901e2003409787b51a9a1ff42b485751a360a7c14a80db0bee103c0fb8e1b0656077c70383b71481) (ReplayFast.packedGroup 6 0x21a6025806d0e5242e407888550676017c2f58dd724aa36c242ac5350a7a375a3d0c3310f424bfc92e4663802a14542c485ef0a7e14142bc85e50536123c33192110c310e161c2932a8ee30c5498f87708fc70324078469b809201b439485eb2172447c4e591cb1c990c862fd91f0862b003401c80f081f70c541bb831501f602c41a7915b1c5a0da406b8e58862b03ec10383151be61a6c71680251b9e1f8c72288550a7a012403683211c721ca242ac3151b9e012407d869b1c5a00940338207016201b439585210886074c0c49069035e08c41198d8523c639d23f1c3151b9e012407d8df30d3638b40128207016205043f1800d00c23574036872b0e52074c83485eb014a47643f8c3a923a51f8e18780fb027e050401c801c8d3702c42fbc51f007621a218ac0fb0162050434d8315003e00943ac85f6862b1a6c42a80fb01620c543f1888101f61a6c18a87e3040e04fc0a090951b8622c4024806d1bce4bfc3f847e381621d640a0800d0bed0c5634d885501f6081c0588141062a00340218061079637bc3f18dca862b1a6c42a80fb01620c54440c9411b9601244404941853e0a5438e80cb03e122064a082070a62220474087e39ab21cbc3f14881840e02c414f82951101250610380b1053e0a546dd8def009214c4440c71d1d0207c218ac50d062a1a6c42a830f01f6081c4409325006e1dc2440c8b125fe2204022806d0fe31ca488985eb0fde0f743f848819a8a2204497c049100922c603380a71102032c2958dcb0092271a440c4930912120424790930196398234dc0fb00721a6a43dc50d0fe714c42a9469b90f6215418780fb040e02c409f814111020ea41e888b100da1cac39490690bd61fcc8598dc30fc60074030869a916304fc0a080430039220649780fa90f703ec03380b1003e0094011887b1af2148422181d3031208c40d7485581f602c442a801f004a008c45883d11af214840e981890462381a42ac8550072081c0588881009601b43959069125e0ea43fe8758925f02c4458c1410bed220605881411c820f2e1e585f690ab00e410388550e5601b402580450192355242ac0b1028241a4440885521660ea42fb4881816221ee28f886987a20cba42ac2070162389429790d101920f9434d47f387520f2c1e88def2166379a3acc3cb07a238a234dc1411aa20f442fbc1d301490c86024800d003e3a02099c3d1072103ee10380b101e2010c099875900be03ec2fb83210d36344c6e38d95004214bc91b806c8d37081c078875901f602c409985f70642017c3f985c30042008c68b8d2310aa34cc68691750a16346c34d8d368fe703c402f8043040e01b439485eb07ba1fcc0ee81371b311fce078805f23090c8607880431be634ac6e78e71004234fa07dc75901a21fcc058858901e21d6402f8133040e21ec4eb80fb1c8a373c6d587d3064239e207dc1330eb221ec0788043001a081c434875f222603ec0364869840e04cc3ac87f313ae02c42c480f100be452419088691b8e368c0298e5490d303c43ac805f008621a243dc9d31cb20d8c7204869840e2154010886906c2373c6d587d31cf121a6294836300da1ca488990b90fde155c2a9868d0a1621a46ca8da7102e36da434c7d11d1a388411992e290ab34ac6888d131a760d8c3e940fb804203ec68d47f38be202c23acc133040e02c43ac8e451bd6355469187f324661ca42f5931690330a6c24786c50c311fce1ba8e41069e0dbc98a475982661d64297836301e2010c10380b1053e0a540f888190042345c6848d130fc61fcc416875f1a66349c3d485890be60cec19084371a75206603380f100ca14bc1b18043040e04f403687290bd642e419d843310aa20646a2485586c614bc0788043040e01b439490b9067610cc2f58295053e07c40338065027a45ec42a8dbb1033206489b48558a5e081c1b190d107ca02c488a92751b9616242f985e7219e3a22410c3a90ffb143418e475981e2010c1038df31a563574010836100da1ca42f58dcf0a7a1f6a2fbc361069e39141ba836f262a39022e0c537223e06540f18d4882670a540788061053e07c40318043001a019c10380b10b8206bc3ac871d0f6a04cc6fd8de71b7635246f98d1706de436a099c207026617dc6b18d5d1a8a476c6a845f78bee1ca488985eb0fde1fc43f1921f1ce11fc66e78dd72342370a3dac379260d1c762c485470be6179a099c0b1069e4c1c38e836f1b3e27340998d788eb3019c078873d80c2036a38ecdab139a04cc6c245f780da48cc07d45c181e2018403385f71be6036c68b80f100c235246dd804300ce081c058871d21b617046fd471d869e0dbc9838de68bef03c400680b10a42061414a8061053e07c403382070b824bfc06d87fd13b9170614a80f100c20a7c0f880b10b12151c2f385f301b514766e581db1ab1081e058851d0bee081c0cd8443025d14760cd8443040e04bc2e0871d0a39170639e85410336170238ec2070336110c09780f100c6017c38e87f100d61d6407880430f42067468b8d4903c601f48bf8dea8f4349d46dd473d8e7a0a54244853f0db21e840cd8515088603c40068187040e04bc38e82330a86489c2fd858106021c2c3829041247613841c747a18336110c103812f0d521c7239ec19b0b82066c2218207025e1c766df819d1bc5110e01c84428b83)))) (q (q (q (ReplayFast.packedGroup 6 0x72e0e587670e8d3526204920e9a8b198c3a74d418966125269dc457192534de31f82389a67131c8554d2fa056053a695c2cb1182139a693d02b02a933461918cd09a470a64145829f1a010306060801c878b0e541e283929a3f2e9c08789649a37086430c44ed89da215268bc239007a0612437c86f0a09344e48785049a2319ac8da4d0d842e0072684d033043214120f5d0a905aa07aa59ec67d16793416668800d006a41d41ca41c387420e8c0e14d01a40e0a9267ec039244d33961648ce499f340ec13e4cf582da09e2672c2c7158d338610c82a499bb0c34187838c99b30a940dd850499ab230485546138c261412668c397071a017483a40838106070a666c22b0549201e4038630983f134c17586d8970f178c2824b3d8cee1412560c1bb23bd2af6163903c94c71c9c17a4a4f85960552524c5e123bd291617182a494831d9c0e549eb8986054a4f1c7d1030a00cc1cb49d784b2275633386710a0917662ec85dd0a09274e1a8920a86ab1ac4852432186aa0c8214ac3770529273629889d493970ab497a49c786c2433a4e2c52b23d9040e285810292f3132494548b385624a1a440c04924591d9602791d88e430c2c39046b386161d9220ec30b0839084e0b582128b0f1acc2c3471982d61c620dac16903691a8615a86a08cd3132433445c185a617021eec2b907b921de02b925c830714940c1487589464aea434c36d2275215601591e2901f067c88a47f187da14d40ef91908fc31a4c7fe43c18a420f023e8c04124291e860d592628ee30e248eb47598082440239ec2d9205220ac264866902a6192c38ec10708991a8625492f88d3712a417a903b25f119a616c86d08cc70ae42558743103e051c84187de8b87128c07b82b9028d1706260927c8a3b199c33892f689cf130c087815289c7029c0aa4489a1461b4222cc2e103e11006156928487bb12ac0a443cd8cd2455a1e5c2eb23990f0601c81d303110dfe1e083cd09290c8629780250a1a0c84881846908be44a418f4321804a1fac3f4906921720c7c125c45724b10926125827f04910c5602483dc852b143489d8695240104be237846d08be307a089c5470bc9040e296868f0aa903ee8db819481631a542aa404380be031201bc0b1053e0a5407d8043020633440898cf1062a0c84676854303e200dc1f387e119f900de07d8043064233b418a812f0162457414a8103053e07c46708cd119ba076c01b931f06fe33a201bcce119a233740ed8295053e07c4097915d19d200dc1bfccd5085a2bea190c04301f6044c678810319a233841038359105a337218ac0fb0086044c6788cf506e233840818cd1025e081c0588141062a33740ed90d5222a33a43ae83d10ee622c4052431599e233d41b88ce1025e00ec67490d519b90a6e286836b1009044e0218320820703ec14d804380860164200404386fe040c037805b00ba0364244848f08960a5414f81f1069e081c058838522b6010c72083151b4e10e44ec404380860d3c10380b106b20dc46aa8d231b8e391403e8663022639321c2c3851c820d94712438586a60d64714437f840e040c14f8489052a123c09e805d00e2016c03781f1089627448ee8d991b2a076c6a0432181f6035c09743158a3a37ba14dc0c9025d03ee05880fb062a0a6c1908235070a293a190c067064203c403080db01f60a6c18a832101e2018c05883850a2a150c1a785fd0af21224247837f0d4211341a2437f86da381a190c29b069e02c48ad80d7101d0a6e3b88315016203ec28a8207053e04fc14a8141064217f42e183cb061e150c1bf8ed903e215e438e801d0086018c06b8295053e07c497f887510ee0a6c036872b0e5217ac39c84590b82344c6a28d9510d21aa412b8abc88b3124c2448481091e34cc6eb9093249236c21e5c0b101f60c5419085c3070a17f422c87710a2a081c71283cb01e20054021806d0e561ca483485eb1b8e447c72685890a7e179428285e70fa2075c2de87f103290f2e058814107950c8622c83210d3602c407d84e708850c861878315028204fc00e869b01f602c48ae83150ee2081c14f82950282010c03081f10e7a4bfc22181d3035202941d48e07004a01b4395872920d217ac1908025063a138c28981951bb51cf62a187e08d37019c078873d040e1dc422c80f10d36010c00a80b101f61454691802100da1ca42f58dc7223e39342c485ef0a7e1d6234dc0f100ce1e8439e80f1008611643b880fb040e02c46918663004201b439485eb0d351e8685b80f1008611643b880fb040e02c41bd8d23004201b439485eb0d3617bc29f888100be371c6d1919f2272395234dc0431c9a447c6e3445981f6116401080230d3634349128d1a8eb317942de87d10a091a6e058831508b200943b882070282074c05283d10eb2370c41680c91aa1170e0a083850796170a22cc315016205043d083cb12f21e843b882070192215419890d108b222cc34d8dca92f303ec29f80b10bde16243d0829f052a179c4a0c0c903e122c60e282049033005428247d18dae20623d0c0f1016203ec3d0888100be14fc2c485ef0096081c0368729217217ac2f385e503ae49746ca87d10dae377a440c53f0b1217bc14f8295216921a603e92468f43012c103806d0e5217ac3b887a1009601b439490b90bd603c402f8855067621a488f84391b29) (ReplayFast.packedGroup 6 0x68c70a4de39bc6474a903c2ab029147f629085c4a3ef48c41eb4c0d88ca30328f9c107089547c6232845b17c13b0616092e50d91378e6f18ec1033e3aba760cde31d8147be04f801ca3c71484930451f8a3e180a8f0c239057e061266cc2bf19b1477620f86750899476e5e786a114dd47663a186a0a26b0b9436c467785ca19dc89a51d7855a0bd23a6c74d02a5349e1658d26999b08bc66651d58d6e08548f751d39f1a3adc0d08fbea39f11b4232846b1831473624e849b17a1472e68682a4a3771ec426b51b789f613c431f51b588da46d281cc2ad207146d6232899c88031004156903ca353135c3a68154a33f11b42328be6a32f127424d84991881367611c860f1a6f367469b519388b6464623684651915463e22d846d17e11db64159029036e0b843b6518b8d42461681d8e48a2ff0b3416589b2a06303e481890a2a2fb1524225502b8fa24b1c32183d69a3f189c81549a39346347a8bac51520b519062928640a28f45d48a38b6ca2eb18948ba517b84da46cc22c4ee18a4a191a30ace9302723b82309d0370c261252110c6150441053e086814e85030b8414051758c462d6a09dc13b02a545c615686c2a18b199420f84489b2b1084075829d09291dfe2a490c48ea3362432987510efe36528aec2d105b22eca6cac20d1b29448627d91209c6b0b6471a929e8f1733e445942499af21e2c124515b85860a926e3c5691b8d455e29085bca0570ac481590a2a28f189c64a422981ea08a28a1c20b22770ac407a9031116544e682587888c2f185c210822083db0b7415e81ec9d0b0b647425135843a096273ac2cd1ce9108e2118618a26740a4415876ca25313042628c6aa24f0a9c88141e1841a078288ad0a3209a21d2887cdf7116536d66da8cbaa05703e48154db59b6a2c6a867c111219d0786358865303c1440e16682f4a1b70c1c86d5101858e0b345d950ef838e1e0286fc60f0d0935c61728d70844f03e43138226a1bb150c2824e1785c6385a738c45903ea0a6473850db80ae46a443b50d98aee06ba86ac2e104d243543aa88350cd24b2c32585c925a9435613482d9099224b40a980a7020e43468688458829f0b44814814f014e07c2868c29921fd42ce85990a4a19f0b4c32e90ef0b8142de2908033030d0a06814882b1ac60a643b641ed836e412c417874f0ed907a60f6828103d142d62ca83d6a1671d2c414903ea14b12ac45950a38562129407c8146a0b312ac07c9058a0970ae42558743103e412a3b6c2d90ed920c6106882f10621de43bf8227026a091a846c7411165412e1ee904b0d85420e0209218a0631d14817c77b044940ae8308226a04f209c17c88b2a02b0754809c0391de138c601e90ac974f38c45d38bb29c6338c465f8655195538c6329865d194d2e1e71887868bc317845c34dfb8e8220ac6fd86d09ffb0b0439f86c89cc342b47304fdb8582004497291be9f3f132416c8152925b0b6449645598bd60d3c2ac4ed9806a0f5a6c6c0331cc11e166c68c1508d2308a1ddc3bb0f0a1f3a746c5170c7e3a2627d857a9d0b0bd48158d889d030cfc1ca49a3822204344d14e7d8b9239e605381f49ceb359c3694e718dae0962736d0ff00be07d2734c4cf0db1399696582d90992409a730cd9d03093976827818493af14842df463b842a18ec4eb4ddf8d76437211fc82b1bbe1ac41689029105624b411f80a70f0206c40fb411f823e046400e423f85a61324334823f02a5338635c8ce09cb311a46434e558c3a1c42728c60f20a618fa726c4210929392615482f69b330b8c6cc48c7918e0072722cd9d2489070e0e183d89ac7132416c90291056358a6cec525047135361718d9c948b08545224d179a9a1d3a39fc5211a2d04ee3a8873f0275390641a86d49c7312c42d786c89c6b20d43aa84e69c6320ac3344e2d8a42416a0c7c1231ba506360c7818d2585383e16b8e0e83c30b3c415877d03c21e02712c4d102b93886336825a9c3740bc3ef4db781ee36da70bc4d102460572709c5490d09383e6b58a869c170b3c16b8bb29c0f0be441a45a18bae16826fdc4c517b136fe29f8dbe9bef40ec17a4deb894a37aa6f9c7f70fd937be25282ab1bd703dc0a34dcf857e08ac6e74de789fa14042f24de3834606747cf4ddf8b924b2a6edc2b92061375e20f86650c6a346a324c2d9099219249654ba7975e19445d34da785b2369a6e9c21504ad357615c84ab1ab9373e0e782a49b97016c0934dc78abe14126e1d0c10af636fe2a086d89b771d0c1ee4db7857240c43a592bc822f130c16c85c1022e19226dac5d318e536c641382f90b8536be10a866d04b136ae02d812c9b4f06dc0f89055014e17246cf892c9b470d3c2aa4d9fa04a4b2a6cec11f04ad34261748d089b3319cc091825a9b2b04341234d8d88de119c6494d89899242aa6c2c4a707661b0a6bec6570cb61c448e74d6d82f635b26bcc2c705e935d615686c09ae319fc36c41e183c21b3a0d2c18b034935b610a903505c21aec4eb45a18b42477a684c5e30bc234226b5c4c52511359e53188369ac719a493581529ac348c423d848b07b51db6965876d12593576361904d07b935660448595200d355623c92b49aa31aec0dd82a4848b15340d741e1850607841224d4d903e1b0a3b3c13f042e40ca061c4ab05721d9c0a340c1818603023b3d04d0fbd)) (q (ReplayFast.packedGroup 6 0x14dc11d87e921720642387c049255e08ec6b48d3d00da008c6c9823107820cf44e687e9217243942198111249a36e22afc5310d721ad4394911321721fbc87285570aa61a3432a850b0a763a3a29bd30f0a8a151c40786b90d6a355c72b80531b4a14dc88987ef0206155c729868d0a7708cc320453780be0124957806d1a4a008c03f925f1afd064687284330a62469c09c91551b72364c9268d68820309140d48349033637d467b8dd102021cac29b853b061a010498785290a8e15147238e7b0fa636b443c875f0fb6357c87a81908a7714dc395824503520d2467b8dd1009237d40cd86bb05420a5c35b8e2f004a14ec0f88d5f0bda14a4387453b81a2157a0c8c0490d761adc0c88e7b0a7606548d681d70bda151c7238c2b0f561cc495a4c2ba18e43920c8c6bb0d721adc2a290490bda08ec0eb81908a6f157c395824503520d2467b8dd1009237d40cd8e73223e1d7c88985371c5e1a1601292b48a6f37440248df51ce6447c3af9113255e34b401c87a90a6e0c3429387e71c8e439c1f691a71abe36b487a8d3e8abf1cac12281a9069233dc6e880491bea066c2af8e73223e1d7c3df9113038a01b401280231c5e361c11887588abf09140d483491cb61cac0808dd1033620b42af85471fee4c3c1cb455f835237d41a4819b1c8e157c9878685185639ea2afc1a91c8e14f46fa834919ee01240cd84fd0a8a39ec3e98dad1856010487a92b50abe1ca2863c4330476431a87ac05f0042008c69690f51b0d30ae723853d19ee396c02486b71c5e0e4401292b5102e1ca461585eb217246b432e90e4905b37446fa86bb05420a5c35b81f11abe17b441685471c8d1cae12281a9069233dc395836d1c5d1cae1a79230820309140d481011b5a06a41a4813719ed0406122826d04e606a46e8834919ee37d40cd93231c5e0094891836d256a0c3c1a48cf70092066c35d86b90e561ca483485eb223e39cc2a38505262605dc0808d86a24733dc71780251ba237d472393031a7e14f401280490d6e4ad439485eb2172065487281d70866448c8aa8e7a9a7f37440248df51a7e39ca991c7590d3e37449908e471cf64c8c6968021138d4c8e9908e4700820c3406b8df51cb60d744168d5f00be01fc00e80e31b0e008c4e35321a61e151c73981c500921efc6fa524d80be038c926525b8272361a342c6b90d6e1a0c34284330476437686190e49bcf1aec35c830f21b92b9e35d84910546121c23f8e3f1c4e0c3c3bf476f8042008c687455f8bd642e489b819524b60cea122c3490abe382498782451c1a150c0d742458abe3824987834919ce066c19882451c2a150429f8de51c461dbc3af88798f5245522afc349035e0d2467393211c1a0d5c6e082a1052e146c6f288790abe159429f81f31c3a077457348799bca370435d82a10d720a5c2828de703e638740ee88790aea221a6f3c5f50d6e379a990c6bb0d720c3c1228e150a364372122c34904894c7e1db831c82271aec35b8112a6371a348575319a0d221a298bd31719d60d84713531786a60db4677476f9b82387498b911e86930d240d3931906e203647084205840a1dbc3b985eb0fda21dc2a8850b1bb94c660d381ab1c294c5635d86b726290d260d381ab0692385298bce0d00ae37026a7cdcd00ae390a1a4c0cd034e0d246f285eb1b82203c6a753158a8e17b21a4c1a71bca1fa40d381ab03360d2470a53138d761ae498785051c5e149442a8e76a62315142f6530f8d761ae418685270a094c36287842b075e0c62982c1d70bd90d2635d84910546121c23f8349061e21ec293877f260921ee6e0887b1c114c2673f91a11c650d261a4930926164714704530b8a5e14c46e453098d761ae418685270a0a1514982ce230d26155a1a4ce0d1c3a14bc8d085530a1238246e0881b1c320d2470853039c8e38bc1ab8cf6a60314342858e3aa5ff013c0cf81db01f54bf621585130c614bee1a883af0a220ce4000831c81f714c407d4e4189920b5c85485d30eaa3902684c6b71a1104163a1881f020a1f7a97cc0250a220c7a809c23320254bd602d91868ebb1d9498e87350eb94bc61d083d8a57b00d497e52bb847617ac89b52af80424aba95ac049255f067403650e58a7a43928c6c3b700524c048c6528b9fc60d4c7ef5289a36240826b3cd67257d46ee25d91bb257d4a1e06983d6891312ec24450b58fae1d0c40f83dd1382022485a513d9bb644f40a950cf841a433a93ec4bb055a49d6166926b89ae298c3ee52638c72487292ec561071949662d291dea4ab0a9c17a524f815e4a32894c2d902ad36be1338dae8643012c190486780a2219a538c2ab14e135ae25d9128949306fc524442385ae35aa14fc2b125e1087e10f8422851b0a7c01b8595051a07528afc35122bd205e02b8816a48b0aac922524988b611ac2328c12959f0b3416482c7159d491e15b86c094e30ad453852459bee052291bcf99033a3aea919c4bb097a12dc4d5522f8e86170a916d04d0f9d48a63a183dd01120afc0ea82990cc5408e33183dd0532408a85dc2cb2175487e3eb84d68e9b1d3426b45938382164a90ec2c10d9146ee8dd88348913122426b521b89764afa90ac4bb059a11d2072c0e501f948466668df519c6482e0d08dbca4130b341aa51d3a3a63792538c2b914e1291609e8a448d370ad434d51d399ce) (ReplayFast.packedGroup 6 0x45946a3819d03ba27421b7c0d906dd0166150828f00b10dbe28d83310012121c2468ceb0c020dbc68183f70af615042248d0708561a4421b8c8a87ef0fdc34e8d0687ef340c675851b0662013c35d86b9090e12343258449085610dc60988eb07a71584282436f8a361ae435a863f0d4e339a1adc6bb0d6a17f42de41d38a7e3d7a027c04f03a60d3c918931684130024248847f07aa110c1e9405981aa0752027c1d301b2091406c836f03a60d3c00487d1261e42440e28297054201640f8805b051e1adc94885e9009e390c6ab8dc91bda393c1f3835a809f0a5c15081f10d6e17a402782091b2e366c6d48d4307ca0d6e0ed8b008413121c14b82a103e21adc2f4815d053a12341048df51a9636f46fe854104c2114c1fb42098d6e17a41048dcd1a8e37641f281df1601082624386b70bd20a5c0ae82091ab635940ee83e31601082635b85e9090e0a5c14e848d03b60d6c7398e630a820f94130845304110d6e0ed83ed1601013e1ad8df11ab637340278e628aa317f42be436f869e0dba1e0c16721b50916122836506a6390a122ce2706b238aa0e9c34f048a0f0400481d2848b09140ca83771c5e14ee0ca8dd100121f446fa819d26410f4691f925a86c71a343478e0906c638ea1e0c245069e19021b7c0092021013e0cf804f0f7d09161b582448693002403d4245801206541b68cf7069e074e02e9010832b146c6f34191804a47d2080c5f90bc902c635d86b513ae16f40e983a9199e00a43fe40058b2e00143ce4009801204041a48cdf01623714122819b02620c846e44131861e0dbc35d84910546121c23f81311bc21dfc2928ddd10d21a54902413186de143401286b90d6a14b4349932722a21fac6b790690462446c7708ddc81630d240048cdf048a014e02081370272365c9158d6e801304041a480b1001233bc1af80b1069204040cd81910fd217ac671800919de015c88f8cff10ee075c0ca85451a0e014c66d8531101e334c1e8823b217204c487241958d761adc2f64009878202c41a4810103221fa42f5853103361aec35c830f0aa214ec2a39315261e14140eb8ceb0a4a0654004842b1a0514ee058834919fe0d2412280b119c6066c0c887e90bd6447c00081dd0a7609cc2a887ed0ee61fac83486a51a06446c67588b10eb115460588349048a040429d8273069e0a84147836b06e233ac67985270fce1e4c3ac453b83360d2408085310162091467181910fd217ac1e8823b078242e43f583631a06142c2a88cef0a760d3c1b58641a46233aa29dcd03047619046838605061e41a40b386bb0d721ad429d930f0a0a33ac2908305085633ec3ce8c9f0b2e0c6229dc23b0c82341c67182a1052e151c0f98cff0a76077419f8ae88c831ae435b8e128aa31adc02b835f225a43948b18d068a77338c15082970d6e07cc67f81dd1656197458b43d1832644dc0eb81dd19de4c5467f43c18692091405883c1020106461a48245016204040c883c18d1a0d8c34a8d0286c71ae435a853a832304040cd855701620d240c88ceb020214c40cd834f0aa2142467d930706e233ca0c8c3490162040429881911a06066c34a90ae83230404298824503361ae435a823326361902058c245110204040c885eb0fd202c41b1819b078214c49808552878304040588363032217ac3f48531048a066c3e983c10fb638021e0c245020206443af91130bd61fa405883630fa601240cd92af139a1f9469c83d107823a0a058c1910bd61fa40808531048a066c35c86b501621ed4293873106eb149c18686bb09220a8c243847f0fe6142c3428e5306ea1dfc2ab86931d1d02c605887b591024c0429887b51a7e0dbc8e24d3f8d2a38ea3dac5310aa10de6286836f229502c61fa80b10fa61a12058c7d30a620de43da93071ca60d3c0584379a4620d3c1bc89cd1c951fce3f983750aa51fce35d84910546121c23f8e431cce1dfc8888e6a832304041bb81908d0b14242858e831cce1ed47294191848a22040cd82450202064461587f30fde444c342804903360914080819118561fbc88987e92172447c4078531235a08ec18a81d71c6e354c69f80531b42017c98a8e2721ca10cc84b806d004635ea69fce370d761adc9888e3e8fe74c040cd87f2985714c40248de9110238043ed80252331220635c86b510f1064608082450336064429b487984661a9432045378a6e14c43ed87d31c011f6e28585528fa7149c35c86b50e6308cc3234537a61e1fa485c85371bfa151c2a28ded22aa381229bc8811a961fbc889804900da00840648d18832301240808531048a06a40cd911f032214dc11982311d0e363c28580230e1f154c8ca92b48a6f012488f880f1aca149c1868531235a08ec35d84910546121c23f86b70e1e3a2c3bf8e4f0e564abc69a83c11cfe27343f490b921ca04446d9805f0a6d1cae394911321721fbc872855708661a34343470f8092447c4078d65261e1ae435a864b00a6152c6d980610a6e34d495791130fde040c2ab8e870d1a190229bc049078201fc73f9095139a038c3f78d8f2226466a0c8c101101e4c3c0cd8531009246b412286b90d6a151429b855f255e1c3c0c889cd02060f4439883c10e5634e2398c6b90d6a3a0c395d1890c810f4629386bb0d6a08cc0b68e831a720f442e241918202066c1228531009246b4407930f0a8a))) (q (q (ReplayFast.packedGroup 6 0xa5c6ea81f303ba21f22eac51b07c61aec35a85d50b7a1964320c2a1052e07cc3204659875e30c2320cdd51bf2077458045d58a36013c35d82a10d720a5c2ae8647075e17ec6ea8df903e6077457043d3800a082435d86b507a638bc28d85d50f2638ca2eac0051c561a9c71b83e30d4e38dc29a80050c820f4c717851b1c56082402786bb0d72191c2ea83b3100634843d4833900961962353c6410b2a0f4c717851b00121aec15086b9051e14fc2828011030a07546e2824b1bd2067432cc0c719d517561e98e2f0a360014104804f0d761ae43238de90baa14a429f8e371b8a16148a645d58d761ae435a850511c6236c2cb85f51c6e14d42ea81dd1b89191e6188c0b117e1574282464187a638bc0028e2b009e354c1f286470f4a19046f44647a1ce3712320c6bb0d6e1ffc3f88e370c5b14fc2fa85e487a7092c6e2819f1bd10f4602883e5222d092e002824b04120cc402780090d761ad41e98e33088614842de8d211bd218b41e883910be238dc8b280cd1aa518b62f886471c550f4e002824b0412013c00486b50d6e0f4c717852f0a12154c3f486a713fe27cc2ce89c30c5a190471f86591b8918b602780090d6a14940bd862d1c751a9e1e9800506620e3232cd0b90bd60c1c0b3913721ca196432e8711147e165c50843d38496001402780090d761ae428d86a707a20f4c71f854110c21412353ce2b0d761ae442b85050a7e191e71b83e313e90f4e28d80090d761ae41bc8009009e0014125851b07a21adc51d86530ca243746e243d19c561aec35c855d0a0a17d471b83e310b50de61bc886107a628da1bcc5710aba218c282424b800a082402780090d761ae412586470a360de41d789f310b214142ae8a0a86f3191c28d8379000a013c00483d10d721ad431f86a71c210f4635d86b91cce0f44218885d0a0a157450f464784960de401580050412013c00486470a4a1f9c29787db2496399a3edd1f520be1f6a3f3ce5b1cee0ebc2188a048c8f0de40278647049614442ca8379005600141048331009e0024150828f1cb60ebc4f9831d07221e6401987f7030a07148b38e7303aa031c416424b86f20014104804f0d761ad41258e5f0a4216f42fd8e5b0c8f14bc53c424b86f20014198804f00121aec35c86470a4a0dbc21689f710ba092a323c379000a0cc402780090c8e15341c6842d13ed191e1bc800504120cc402780090fce1f4c21889f710ba0e3432380090d761ae435a84430a4234b4282855d0b791f9e00483b101ee28123edc52f23891f4e0048e83088634e23dac6bb0d6a1e4e2fd85bc87a310ac4fb437987a20de492880051c21173e014931e87a30de42e783d08c8f146c02780090d761ae47418df90c8e141429f8dd50d0f206c73f4647885621722e7c3b1075e494468e8009088638622aac0d31a610f4600282090012281400480050412216402789f306621aec35c8487091a0e3428d85050ac21504506844908aa281a1bcc00504120cc402780091b060de44f98d77140a0e3c21587151b210de600483af07620c866c584431a1d092e92e850483a715c466e4005809e002435c828f0d6a0a7400283d10a5e074c292923f06de1a34323823304960c848a88cd71b1a0de434b8d9286f30cc4243848d0c9610dc224837913f1092e0e98009247e35ec06c824a86f31aec35a8415081616f402c424b827233aa0e9c3d10a5e00140e98331009e4c042e78d3f0aaa1fa485c837901b2092c67545cf87a2001419085cf0856036468145cf800a074c1988379809e00241bc43d1800a074c198804f001238bc1e88e7708560de21e8c1d31c5e0014198804f001248fc6c3842d06f327dc06c8392800b074c00480d9000a33dc1e8837903a6001471780d919ee0cc41c9804f1cee10ac4348c190f2a42e48aa8e7b0d3e38521bcc1d3000a38bc19880d90726013c35a868d06de39dc968842b0d222cfc70a8e7b0462173c6c3400581b2001434686950d0e0dbe292836e800b03640028ceb034637a2002c1d301b21ae435a91d310f2074c06c852f23a614340278009000a14842be87931a060de466b479383461d7609c8d72800b074c06c8331072614bc8e98307009e0014343cd0303463802002c42b18320a5434f80051a0d1a1621b8de08c8342e42f586bb0d721adc42b8a010a0a15146e28e3721ce174c43b45cf9c5e144c6e880570a7a059c18386b50d6e10c442a87950bd642e432090e521ce15142198e730d0e08ec0cc85d30b9e328472a8ca28c831ae435b8683086643946e8462d93fe27dc31589e086f3480442a40058a1a1814347854f0fd641a44048379063e0c64316800519f515f601e922283a7074c20a857d0ac21ae435d851b0a0a190434288f508561a7471f46858d3a1a8c74746418662121c246864b120d15f60e984150d6e104c2a8c6b50e050fde72a879486df1ae435a863e86b73a1c91f8d8e8667362c91f8e8283a7034406b80090a36074c14b82a103ee013c1998d191a6a342c0ef83ed15c10cce004851b03a60a5c15081f706de013c35d84910d720a3c243847f091a0d6c0ea92270022141429483331bfa424c71b906f1cfd0d6e01080090a36074c14b82a103ee013c35d8491090e11fc35a848d0bfa0d6c2a889d7075214a40e283331bfa3764849819d0eb90cce1fb8dbd1a9601f40f1833287ef) (ReplayFast.packedGroup 6 0x1674208820324fa2872058c04f0a9a474c8d087eb20d2002405887cb0856335c91f8d028197077466f40b1809e46843f79113000e0094022c0cb256a01b40228d46808f007c2848005009e389c8c68d25008e46843f590691c1a013c00490131ca621549288d7e808f001400f804f0a12389c8c68d2503460354677401f800a002400f8e271c96110c6928ded0052092c7238047033e3722023c00908863494014824b1c8e011c727804f23421fac83480b0808f00240238cef23c607142218d250052092c723804f0be617141d487fd0f321cd498e80cf1aad011e00484431a4a00a41258e471bda013c0d180472342393c2f985c5075237243fe83338f2e4ad2023c50d0012110c6928029009e1fac3f7906922260c7c03680471b4a03dc7188d7e849737b402785fd049633bc6e486bb0d6e067402492b50e5217ac88f93311c9d092e004838b0b021aa4706401f809e002435d86b9061e065400f8e2f1cde110c2908d2d0a0a37d40148dd10a52151c73981dd0326036467b4193833a012480b92b4803f1aec35b801f0203151c080401f803e00e46de81a101b2338a01cc19f0346036466f401f832600e435d86b5003e39fc4eb840f03f5007e02791a10fd641a400f824b004a00a467d80d51a61092e00f850d009e002418f824b030a06042928e8310aa362c1188e18849700f407b8d8a803f013c004929703f6007c4104193800a013c00482a1052e38cc71b8de90a422b9c6e281f306c6077440089d100920e046754039861e013c35d84910546121c23f803926124684290877f10f63a2c44081031d0d00e602780090fd641a401c8df90886346401480b18ffa0ea42ff85c480731fac834804f001200e473f84431a6a00a43e5911b06b500e63f590690a1a013c004852b007227f41c081930a42171405883a9004a0c720c9c00919f61f2c14a833280731fa42f582a1051e17fc0ea8dd501aa077418a8cfa800f001402780090d760a8424886b90546121c14b847f0d6a1adc1048e431c560c3c0ca8e5b000e00e472f85210b7a4b043bf8df10a52151c6e681f31cd6398c0cf81dd2342277c4e887e9067e17ac4ec865d032500e66e680051c86065472d80391cce1a5471581951cb61434027824b0fd641a42e78d291be24bfc0648d5a849714c42a740398d721ad429287311c21001e0028e43032a396c104804f000e34a40fd8e5f00720f4c7334039807238420fdc6bb0d6a47f201cc6951c5614342e790690fd60edc01c869f1cd614b42a7403994fe07246f84007800a390c0ca8e5b1c56013c00480390c86061411185251cce1a5470882311b06143442a84ed20d213ac9014005800e001412581fb1cb637c40cf8dcc87a700240c18e1083f70014104851b0f6a146c00383d304960014198804f0d760a8435c82971cbe07ec73183f70a0a15047358dcd1a9e0ffc6948df103e607740ce8cf31c22031c38a92251ab6399c6c183ed07e10ffe28885cf0f2a42e489643f7801200449138007000a397c0fd8e630b0a14d41e98511060e013c150828f0d6a075470892250d52404c6c18e670862215447f883907ee23ea0fdc5f50d7614fc35b85e4800f1aec35b80070c5a0f4c00481fb075e0ec41ff8e6f088634b21ffc00707a607ec1d783b107fe17c41e981fb075e092c6fc819f1ba90ffe00282090b8a39bc34483d083f7001c1e9800504120cc402781fb0b8a0ffc1e88df5181e0e440638d2d0ca21e4a1ffc005041207ec2e280070662013c00482a1051e1adc1e88689011207541ff80331cb90ffe1c88c0e87a30a8414b86b703e217a20fdc04f001219640fd84431a5a0f443448d0a83f719641e9824b009e1a9c7378df51a5a07ec6af8dd1033a031c67b41fb8a2201441f283ff22be1eec3dc80030fea41a485c873925f602d427481fb0b3d1a9e32c824b009e1a241e885d48d13092c3f386891b7a068c0638cde8d13092c0d0819f018e338a1e8c3e5234a0f4232cc00707a6092c3538689009e1ae46fc8df50a22173c32c87950d1a36f485c81a121ca338c6f284330e2a46ac86546898d4e0f4c003824b000a082402787930d1a1944853819f0f321ef420284d50d120c046e046518d1a0224150828f03aa1ae435b8e6f0a22173c0e487951506374485c90e5086619448d58e7a8f270224150828f03aa0cc432c8e6f03920e3453946a78be2001a32cc52f23f5190602883e513a517566af8d4b033e351a003c24b000e190432c8e7f1bfa17ec2ea8e728cb3001c125865919fe37f40ce8dd88cb30f4c1d785950c82001c00282090c06013c35d82a10d720a3c28d87a10c8e0f9432c8d648c83001c198800507a6082402786bb0d72121c35b848d0b8a39fc1d786411ce6146c4648c57181e14142a085611d16314c3288449188d190600386408cb3031c0ea4641849637f42eac19f1bb1001e002820907a60f8c00386590c82171635d86b522ad001e002820907a6175435383d307c60024221800504121aec35a85210b8a0714003824b0f260ec43f3cd19033e34523c9c3d307c60024221800504121aec35a85210b8a0714003850d009e1f9c18e90690f25001e0038d2c8fcf14840048443005600a468787db8afa34723c9c3e3009e1eec1ff46a7800a08241e986030bab0f8c35d86b90a36175428288bf075e236c2fd8df90542)) (q (ReplayFast.packedGroup 6 0x13c000801f032a00940c890690fd627346de81a3026221ea012ce2f1bea37440128511075e0ccc18e4005803e0654000804f000a38cc73780250a1a37546fc81a10a621c3a002c039003e06541878001000e0fd4104804f00121ae422185c503f64b042a38005076234b469a8d191a2a14344974005803e14840ca8001000a013c717804715ce37a46e2836300922002022c1dd032500e60008067003e065400383f5072e001c1fa8209009e00244f98039003e0654000920b1be900e600f81950002068c080401f8002019c00383f50412001402780091c4e007c72383910072392c2218d251bda0ec40d189f280730014713801f1c8e001c1fa800100ce0e44104804f00120ebc4f981a31bd9007e00080051c4e009400383f50412013c28d801f1c9614441d7831d0f321fdc01c81c522ce01147274039800a389c003801f1c960ebc0008025009e144418e87950a360c1400486bb0d72499c91380110a0a044c72982331c19000600383f50412001402786bb05421ae414780010a3606547138cef0f42007c72581d5075e01147278647018e00e2022c6bb0d7214fc28285f51191007e00383f5041217ec2e24001800a000400f8cee80730f9c6ab401f800a001c7138e471bda007c0698d24803f372498580588003001c004801f0072000467d8ceb088602c46678ce30a56016466f40018002011c05885550002011c05880450a1a001c85390690fd6013c2a785311ba902c6187800700121aec35c84430a42141429485471a6a37f46ec8059833e37fa023c30f0d761ae47198e370a42151c2824001800e0fd41048005009e0004719852103f62b9c6f481c51b8a0d8c0cf81dd08f900062958007009e002428680450a9e1fac83490a70f9600043e9923f06410006027852b000e1434022854f0fd641a48538009223600042aa84431a320a6c68a4045861e001c1fa82090d721a341b786950d263a0c74785c503f615249604039803e0c3c00383f50412013c00486bb05421ae414b8e6f1c5e110c2908d2d0a0a37d41d88dd10a8e39cc0f981dd15be0cfc577845715d9007e027801f0072011471780cd1abe034c6fa906f1a5901160228e370d721aec18785470a0a1494284804f1a7e3714298854f0fda1dcc6f4850925fe067c6a99315018e075c3cf8d20808b001c1d785090b2a0c3c1fa8209009e002435d86b9008a151c2828525008e36f46ee930d08561a5402c8799140a30f461f84e90fee1bf42cf82011791011e2988047033e380402cd30d0d2a41a43f591ec808f14c42a385090d761adc2a987eb20d247d4000930501f501166ec8dfd0c06067c5054039803e0c3c003804f0d761ae467b8cff19d6151c28285251a061a5401c91ed0fd641a4986403999ee14c466f401f803e338c003801f19d60ebc2e4859507ea082415082970196180c0f98af2803f001c2e4859507ea08240278009003e142401c860300b20ebc8c680b1018e011429280471a7102c650585c905420a5c0fb8af303be175202cc50900b2031c6a992ff1b8901662ca82a1051e075469083b3039229f201cc00707ea082402c85250071011e023930c807317242ca83f51bd2180c70083af0071016601980070b9216541fa820900120a5c35b81851bd2180c82a83af18ae2bcc2e98c30808b00cc0048185038a14240038005009e01145738d2106c60ecc4e28df322cd01160198009030a0714243830f08fe1aec24882a30efe14ac2848007009e0ebc8b387f90fea423c3f590a723da1a4c69e401f800e165471783af1bea38bc2e4800707ea0824301801f0a4a39dc01cc42b1879007e027800707ea082460785c900120a5c4f18dd120aa07745794007800a001c00f8595007202c402c8e47008a33da02cc19519de01643d040b18072001c00f8005009e00240588e271c8e0c14288851b030648944408d7f1ca621543ca81130c02453a089c5290a7e15047278e571b92161430281670e2102c60ca80391c2a00e408981951bea02c47398e2f110239dc6e88049223e4c643ad4113832a37d4080c19d1ba102c608080068073001c00280390162389c71b81018bf2044a058c039000e02c435d86b7040601140808cfe8407001406c8cee816300e42a68007000a013c03380b11c9e060c4408e53072610ac2fc8c168307001470640b18072001c00f8509016222040c18e871bb214c414a40cf8342033a0c1c6bb0d6e151c2f681d70306068c9054183809e04c4067c04901f502c618780070d761ae406785290a0a14940c190690161060e2a6806723a6013c3f5855701ab1a5470f40cf8a9a019c8e9801f0a12013c7db80b190d2033a01cc007007202c46f240cf8012382470f87cb247e35da058c0b1009e338c6de81a1185502c600280451bd9011e83486950fd6271201cc007008e00e4022c03300ba0e041a44039800e14ac00f8509009e00e467581a30aa61fa42f58dc503ba0c5201cc007003e14240278009231a02c40228ccf2026340c06790690fd600e48d040cf809e446c000880519bd01160278509231a165401281a323421fac3f7906922260114027800905420a3c0ea81831a722154687823124d902c6003801f009e14248c680cf01623472067c04f0a9a474c8d087ed0ee61fac8348007003e142400486b50d6e0c6497c83b50196288c4fb8a25143e) (q (ReplayFast.packedGroup 6 0x22420a840b0e1a0764049887111b60af425c904509ae221c3ea90292152057c42641d98d7a12cc0ec4205819606540c884ab07ba1d0c3eb84d70972080e23688e083f7032c25586bd0a0213dc2ca85ff138216f4381882707921adc3d884d7096a12f425c9037027a21020ecc311061a0f6c0d0c8cd08c6230a0cac4e1061a38ac71481128323032c02981910327140427e84f70a061054689419192261af427b8503061a23bc31f81838c464012098c4070321032e0658052820716541eb88c281970fd4187830d071a04c42b880cb02061e2415c86e90e02060c6db8905220622620c1c9232206229a065c3f5061a0c3c1c681310ae2032c4898db711dd04c606583f5061a0c3c1c7813103060646256804e8307006c00880fd0d7a140427b830d0b7a232447a80b101ee3d5406983b31dbd04c628084fd09ee140c689410387ea0c34081411389b6137c81b41038e86207c06783dd138202242ca83d70203170c46140fb8d3a15ea06ac46508da23ea067c2b90e86207c6c283dc819711941fa830d061e0e3423688fb0ae223d2029c0531172031e23288b681630ec41d78d5c80db41344e040598e86207c6ed84310fbd014e45b82b902c60584449883f059637dc2e1404f86220c3497383d50b2a02246ae4049885610b40614047a46e3ee200fc30f061a0dcc1b08ffe801316242c581f6800b07243df4001800a007c7088047000a007c00480012106088c98785270fa2013c119857d1cce360c91d842f0092396c2858053241e37c414786b5193209c41338a1f19362f945d081ff057235e489c8b0c80a7151c2a28e431a9e014c7354049800a007c0048001210608cc73385270afa360c2179231008e4c3c2ae85611931011e002801f00024c3c00490831c2208cc73386950d2239ac2a08e5a808b19bc224401f801200043e8923b078e0a841478732800f0ae481e89c0800b000491d8527000e48c4228801f0a9a4c3c00487d105420a5c00281f30a96352402280471bda37f41f18de518c61c542be8e01085e35ca022c64b0d6a1adc51d8a1513ba01142e9866f20da28dc34a8e86808f002400087d12462007c2a6923b000a3524293800708a2067c0638dc91bb21c542be83e31bba011c6b740458d5a1ad435b8a1f147628e450a89dd1452128c26285d305ae106c72786d507be1dda002c4870002149c0038451091a4c3c2a284492476007c2a6800500121f4414b86b7053a0124022806d247e15f406a82590d5637940638a37145627a451e85b30cba0cf2024c4870002149c0038451091a4c3c2a284492476007c00285290012420c11187d1009e0a8414780590e2a37949488048808b121c0008527000e114424684492476007c00280090fa20a5c14e8429085e02c438a82591bca011435a86b7018e28a44f38a3b1472170482386be818f067c6e0406d9afe35cc6c58d9300da35ba058ce531d0638047478ddd00db16cc21b819f1451016602c8e831c0216cc02440598a161a5402c80490a9e16cc3f48e4b1baa0cf485c8057225901666f68dbd1c0a015c029c605225a43ac3184049943e32240cf86851b91007e00380050002002429387d1003e0e2473780490e2a15f473b8d87247610bc2d98053019a0f42029cdd11bea0a8414b81f31ce607745864049800e000400f83891c2901162d98e18800f0004293800900b202c42be80c7000e14ec000930f0a52013c7238d7f0a7e008c6f68e4f008a3722003c001018e02c40298001261e002484180c70a9a001c058823300b200141fa8529009e0124067806d22261fbc1ba40c78012000484180b1046601643e881c5261e013c6778d03032a151c6718cf719be33fc34a819f019611f2058cce700b200140048e1908863834000930f0a52013c2a380b11bca38740228dc080b30004987804f00b2031c07d8df51bca48943ae40fb809e00049878059018e001429480090fa21adc07d853f1cde374422180b10326075c2f485b3247503ee07d8dd11b82489409c8d6e81f70014000930f0a4e00243e8804f0d761ae40ce881b1cfe39cc221854101f63a2c010881706f242442d989fc818f0a8414b8ce319be33dc29f81f319fe0f8c0ee8ae10aba2c0202cc04f00b2031c6718cdf19fe067c40d40c78a9a0cc4000930f0a9600140049083009e1adc0258007018e0404036802101f6110c3438df882031ca495d872a81f7346440d8d34818f00140048dd51bb2110c3968d1480b315340028001261e0024841854500b2001c0638dd51bc2110c05889c6818f002400090830a9a001c0258005009e033c0638de50e5e14da063c04f018e4ad2067c0010a4e002401180b10886362c2be8e18818f00049878545009e1ca488985eb21721fbc89b90e50aae19542af8e2281630004293800900421f6c3b7405980024c3c2a285c9060e001429480092106088c3e881c50a4e013c3568ce319be341c0b3819f19ce08cc2be8d0319ae181434781030a1608143f587e903b220243ce90b90c5e18c487290e70946109c22083df0b0e1f02023c42f18c500e63e880a1212100967038422803f48c4000400780ce0a84151829723a6068c90840058002165400487d105420a3c0ea800900021f44050923a8003001400f81950002001c02780250a1200e46f48dc50092033c40281d7262a38da01cc007000a) (ReplayFast.packedGroup 6 0x44760447d80223432230c0112395047e008811e88a3004431d444180221782060c011018110d60088d0888530044680441b8022348a209c0111ad910460088b3c879b00441e643ff802214721fbc0110bb10fc600889d487bf004497643db80224bda1eac01125c90f4e00892b887a3004487443c98022141200ec01100390f1e02e91c6877f099c84e428f80660a3a1dcc82b08450ed61568abd1ae90ece41b87271af10eb60088dc6875712ac922438b98da2c542e98cb0870b03dc0a2407f8022075403f907885bf0b7c734438180821f44803921886f3004404c91ee86c747c41b14375801e442a1b7c0110cee17821b1cbe306b7115c5f6433d88ca2a5a0e9c423204a42a206ac7871995014e1df8334803f02fc173907680230cf40298011003e014c008833d03a6035219ec05306790d261739276867b004423288f4866b0aac881433385b60cca063c2632139007e20a801f018d0cce131918286430b64273431d856a37aa18cc51123190c56166924483a7007c0e980c6862702fc70b4311856a07240a4429b8fba1c9c122c2ab1af108261538d7880931d3c00dc743053d00668ec87d6802b0fe426b4011848a012444f82ab0022006c00c8015121e082414d88c70952051c3a1878905ea082448782cd0dba246a14dc40f09620a6a0f5c1b3015e07aa024c50109fa13dc2818049122e1bdc689430f85d24152151c2bb05450c3631c8307858208e2182c21505ca3882181d03b028d0a8e10a826304710a761568d78852f0aac85e4259842a098c16d8256848b03dc477423585ca36ba029c23502c6096400f86f500a622aa11ac2590dd2096414b8259046a0b341228571061e0c4c02482ab053a238c49084c505ea1e1c41592bf253e192c102890a853b1bd412c429b86220c3496b429780921bd4493428f8356061a12cc2590de2091427e84f7061e0c342bc857b08260a3a14ac29507da0f8c78342959f620f94784428f80f20e3a12cc01f00a6247a125c0a107a90916187830d046a0eac1c94235803e22ec02986f51179081626584488407132c22541a185ba432200fc01f069e0c3c18681a1048a0d641018205046a4a2a122c2030342007c1a7830f061a08147ee823589fa13dc11a41a1803e0d3c00a801106a60d9410181a100f508d60d686a90afd08260248916840b0c3c186820520020dc47ff420586be0d64801420381b2007a0fdc2e51ce107661b0837706da4002089c4cf0929040e1a9835f1d95007e233801f08d623ba00fc30d061e4c5c00f811306a60d84674810283270dac7674113803e0c341879317022633b40814113803e0c341879317046a040e18883130205013e25e82d10e9901260278049061e0c340c9811309c20e120c9c30f061a1384122410389ba136424a4049809e0c3c18680490206007c0c981a106ca0dc480081ad1fb9068600f830f061a3ffc1b59009035a3f8a0c9c04f003e0c341ac835306be400c0d68fde803f007c187830d032506562ca80e08207013c1a78015002201ec024804f061e0c34081819383223b1c1ac8ec883230d941a98ecc82070124027801f86da007a024c049020623ba036c06d1bb504c691686a0820711ac02741018d66201a02cc16902d60a12024c04f08c2012488a83f50d7a140427e84f70036005400885030032223406b80f100b2231c25988d9073604042ca859d10de401c0008885206e040c3a085c2820740a441590a90846212c269891a820312ac95489c080b3140427e84f70a06103c689404f809e0164029804911dd014e0298131009e0ae402488c302061e240b181611132332c42340e19b622702065c2bb042a098c3314059819612ac070810100b2014c18687d70e86207c1ee89c1011216540c1c40b07ad040602781010fae040e3a1881f07ba0edc4e04101819612ac070c4d70972080c25a810080b3032c25580590342135c25a80e080b3013c3eb805911850386187831309ae12dc25d88c509ca233a027c04f0306040c06584ab01c2040426b922f0fad060e06584ab096a038426b87d70e86170c027c053009e105447a40e1809e032c0ca819300a5013e08180cb032a014c28084fd09ee0c3c281830d009e0e342b88d12809f032c1868103095603840278479020242d426b4101861e0c4c25b84b90976235427288e681c30c3c065830d1ffe38a4715819509561af43578303096640dc25a84d70faa1f5c3a1881f1bb60f743ef89c1004e143c080808d0b2e0eb43c180e10c0e10d42138721083a234c41c87c5066a1c7a081c0cb032a0ae4255819102060f743a1874b0fae20a426b84b911c24a14469410381120764065819503221af427b8503061a07ec10281030c7e060c4694103819606540c881d9011207ec102830d057212ac25c84d70fae207c4e0928502050816255830d119a23841eb84b90b2a135c83389c083f702240658195032212ac357809101260234102891d11c212e41cd84d70faa1f5c3c187ad103e0ee43ef85970c0e07ea102c0cb032a11b40c841fb903e27042ca87df0a1e1d0c6ed80cb061a07640ca819100a612ac35781fb040a082442d886b1f9648a4803830110fa07fc44a4209861e0c347ff830309721e0c0708fa902ce015c29e92c2840b13dc008818683f70c3c186901883b3032c0ca819100a612ac35e81fb040a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x217616682cb13551f263e487c2909f0b2c42740d5991e108c62f404d81aa0132277c0d509dd063606a818c8d5b0354356400b81aa002a38fc0d50e3d1f1606a87c48f8703543e1471b81aa1c6a389c0d50e250306263885a81470b9c09e85b3057e06dc0bd900719c2000405183f70ece030242dc2d1021a216607b913c8d9b0b1c56243ef8ba21b3429c83ee90af0b242a94855953604c4624485388da31ba428c29f16c5213e1638962909b0854331484b91662cba424cb170f9a2ad2423c18b03fe3e320e5c59d039521161cd90a9015e174c94648418ba639d241fc27b04b9206e16682a9084607f43a4481787f2174c90448098cc60c221d9c2ad076649ea403c2e11b4d0c462558741103a0c444e047f7850e358a184c74f105e19a47cf864b020e0cca06ac309100e03523f5c5490fed0c2640483090fd6240a404c6e30fd623ca402c7410faa20741ee8d8509ad1fd641c83c8878f0f1c225430981aa0c24403430b8ce60cca184c0d508ca23cc37e80d510120354185830925d61fd23fbd075069a01841e5466f8cde19941e447eb88ca035606a881b123223b440280d50fd62274155881b12321ac41858309094a1fda3f5c0d511da035425287eb0e8211a448885c30de624523f5c0d5103624643f58816907b0b2c9224839883e346a410c20d1a3d206e06a881b104120b633f85369043035448886e301aa243240dc46911d9205e0af88488fd70c2c18486b10fd5204626883df02b920262328896900f119423688f8900b131446b48038b7641123a9c3f30ea60552400c0bb016e00723ffd2cb07ce24b23fed2a90f9d1fee25485528ff3204431847f78f061d046f547eb89921e0a3f3c2ab236222ca284c509217503563f587e701aa058442982cd0fed1fae06a81610dbe21443f586e5109d1fde25188448feb1e2419a45098a121e223f9c2151b311fc63c492548fd736dc42247e782c603540b0883c81ab1fc43f580d50dbe1f9a3f8c0d50dbe0b2c3f584a312051fae06a86f50df21fac45147ed8e4e0cd23f5c0d50dea0b6425188f281ab03543f5816311511fae06a87ed124a0b643f547ed81aa1bb445482cb0fd7128c47e40d581aa1fac06a86af06160c2425582b90f061dd43a08787103a1d3c6ed8deb11661b04855861b0fda332c44b47ed81da04d47cf888f0546224206ac6af06160c2437284ab05721fb406a84c711a236dc46f47ed8dca1bb44528db7112d03563c180d48fd7131c26488e48fcf058c45743c78a920f1a3edc1cd0d1d1f4e2368bdc8f97325c660911516dd0c1e10a83068f8343dc8f38fee8f7f0a9c07a81439bee050a3dec5a507911eee25786c88f73451c5b58c930c5632f23dbc05d035a0e0c8c347b585c209a496a47ad8ba60d523cfc00d04bd1e7621d84371eed1e660de80868f2f3af47dd819d1f351e5605f81f48f2705844c0477f9eee10dc7bd46618c0a1a4433047778c3211ec24583d9247507460e881848ee7010439a41eb8ba607aa3b7c66b183d1cde39b87fa8397024c0e586a08eb720ac81484c90eb6054a3aec2bf23a91d6e95886688ea312c4364447d82f211f238bc033035d0136026807d0e2d1d3610d92cc8e73149c2be4477894e0e6c23b43bb8b3a0eea39ac2331de10036007800d02591cce2fc87088e6304fc1e9828c8e5f12ec73a472d88b628a2395c78706691ca684183d68e4b0b84864471199961c3e15587870f1240a43a1901f028f04d40a346d5a47e4102228c26708a1074600081d0870b12941c2410386c2040a2f7c5ef22e913f626884fc8a6f0ba429b40c785b6031a182c26706091afe264912888370a4c20d428f8a360a3a359c5a915810ad615a9030831b059c0c646ad8ca635f2228c2e108a11a9e16887508d2700046e7441384ce104a347c0011999106e150841a8d13133c850850509ed087610e86188d0f0a043c34685858616ec947465d8d6a456a32cc2cd000d17f62fe8cca8cab0aac695465189524912323c4bb0f6d05268d881488c7f0aac944463ba58a1b422f9c5f303e918be24e84dc8c3f0aac254814689df18a430f84ee831f0b8c0c7462d84ca42722fec787205220ac2e745f7855a332a1abc35704fe41622f0c4bd2155176616384a28bab386c17a45cf925a39f496545c583c6077c7c845c1893a40e22c5c5f5183d16265c3833484833c1478882411df5161e05f81f08aff3cf47a1819f1eb9157e2558557a04e27022aac4230e4a42fa2a6c2c70aa50da6106905886bb0b341abc54d10e90d461a883571eae0da47a8435786ae0d747a943519d463a841a88ea48aa70ac4887454d90521c9c92a453b897a13242638c788a6f177c36c45318a86468a296c13f02820072295c2dd036e14ac4a0828c8a57000416e9033036e05e4295847d017207c2295c2dd017a43220c8c1d9032207de0818ec6818303040fb451d9542119454a45119182054a286c2c903fa462a284c7431bdd14160df92588a0707f485f45018a2e41b227ec4210236113227bc67b0cea0f22275c16109d32eb42328ba089cb0b3494f87250669137615692ac86070aac181833489b30b34269c2a70956443a25bd24f2151128e1558df71bd507460e781d1054902560e4809489231f448f183d6868f01841a344878b12151c1e4403b807617dc19785230d9100460088cd888ff) (ReplayFast.packedGroup 6 0x9141f78af915ee239c16684bb09ae11b43ee8af50e4e495414e8ab10fe62afa1f7c2c907de30dc61a888f097612740ff81fd09ae280c53b87dd0e4e49540b68b4287df12e41f7860709ae1274540881b18b9181e3ea87dd10561c9c211850315050fbe25c82c9093e135c3ea87dd10561c9c21188a724aa28440b68b4a848b0694122846515d909160d288c90f5a09141f789410dc630c21f7c4b90c0e1274156846d07dd181e25c82c915020aa40fe919708e90fbe164847503fa29f43718a7e848b069446487ad048a12e414bc4651859091624f82c909ae1f7439388a724aa475c5a4816d141d06d60fe859d0c5d06963d688c9086609140d281b51356126c25c80150fae207c3a187d50f6620ac1cd86a1204237bc5268a4b10ca03bc90491bb25d60fbc8b885cb0c161c844b541b5836a1434109c465150906d616482ab093612e440b847503fa0cf20d2c245093606944fb849b097200543ee87270fae207c3a187d50736071421982ab2042481c6f788b301da03bc04682970d5e45c46ba829d0f06165c3038721036a084c3c08335159e2aec0918e170e9a02ec4544297866a2cb20d2c2970592126c155855313f227fc4f184d709762d5c3f98b9d053a1e243c687430ec605b48108a19027207fc0d249ff990a12ec93549f9859211b42a98c8316aa320444781ff02da285a4f4c2bf10dd26ae52181311609233e54581311901091612288cf123f119457d48cf91220aac85e87890e8637bc3718c62848b126c25c80150faa1ecc48f87dd0e4e1f5c3a18297048923264d587ad13d2232457584b9093e135c3ee8727119d2326164849f13f2127c25c84d70faa1f5c41587430846232481049e9893626ac3d689e9119a27e24fec465169927e64fc84bb094631a24fcc2ab24d527de58389f58976014c26b49e9893626ac3d684b9002a1f5c3ee87430e4e27a414bc49b097200543ee8727052d27a619a8def162526ae4d586dd13d127ce2368b0293d31b6c4f3c46d18f5278e3ee82ab14c526ae4d586db0dba27862368c52848b09146f78ac293571eb436d84b90936005436e87d70e8611b46f78c988f5b1eb443948a9903e27042ca83d3057e05e4454487388ca2f523d6d19f13561eb425c91cd08662b444398adb07361abc56b86e315ba005423287d50fae20ac3d987830e86207c1f78ddb0fbe270407786070a1e165c3e2c7210f891eb68cf89ab0f5a277e2328bc88f5b1a348e6843308ca27743d681018d5e0e6c25c80150faa1f5c3a1881f13821f7c6ed88b30f06166c30380ef02011eb63d68c0893bb1b8c46d49d997ba27565ef8db717a9274e5e88bcf1b6e2f224e8ca710d4237ac533409d85d6027404b80c91021247e2688d711c2e172448f49c589aa1c324d5c9ab138a2736377846d179d27165e689ab935627143778ad6938b26ac3778bdb13561b6c25c849b002a1f5441589c4935726ac2368ad8935726ac2368bdd180e126c3d649c597b6108c60149ab8dba26aa4e1c0f7166526ae2368bfe933b03dc5f247ad85ae1eb2281c2a90a0525ae2cd87c4923f029c48f488f893a223a4a0c46d186524be16382c91599164e1d28592924f1a7c226486f903e21ba492c8bb1179248e01a832e90df4a6443749038ce6240a126c6790d020932490c9150af5247e25c9294923b11b42328c3e923742ac56546c78d8e169c93748e580be41f2126c24d11c9044e35b8112923311945d1491788da11945104915867e1504227491388f24492488c29901d60f4245fd149117d243e2678d70921b0e541c785192181242e7de8fe9033e3e72483c41f06fd241627a9052920719fc38148ff8372021a45fc8bf0bcd23f614c81bb04b619e41e4421d883e0872032c34100c916f60ea88eb0b7923ee08e874c843b19e410e407f87a201fa47cc99d0f9a267a246c44f083e43b2110c2a5091a088422648f588f611e402248f3806a48f2477cdd70ad50416082874e91db119460b48eb8a42075230bc8610b51123624686170549239e24e849b15ed23966a883c891c70ddc1b58ec891c311b460348978572225a45bc0af116d237e5f285c31801236e2328be4912f0414417430d8c72225c18648d9871a00d41ca4897a37e42b2092c125023a225a2d0c1bb0b41235e2b3838c91ab15242a0839491a711b462d48d1859a0b1c4b548cf866a2be2466c2cd05922c1a464c0f71885231e258847e918b1104344482d899e20b2461c46512ed230609f8e4c912f225c04d801c917f06ec0ea48bd9d7e3e740ce8fbc917718046f148b98dae180a45bc4bd235110d621a81f29163119458748af824a047400e45a38b4616b427b88ab8be2307a454c3d103a9229e0ff827c8fe7099c3f948a5842a09822d4c5b90b520f2244bc8970039206634086791031228e31c9040913f1a5c34f8238913b04841ef83d1010d15ae2b0856b0791226620f844c912f0f448e44895802e1084937489388da1194650489188da1194632488f855a4852121c18b048522362ef8d10910f0a7c5b2488588da269a440c465191d21f62328c8890f7464c72c8ca690f333e46f747498e92108a0a4c2ab029121de2db85a7079121d619283d68d9b0b24366486b897a21aa38dc71b0f8921c624e84d720ce1f3a437c743204521ae25c898e90d3143c431c631101a1f0a430c6b9213d)) (q (ReplayFast.packedGroup 6 0x27844ffc24517392786166869a91c3126c47089e108da2ee404989f5858e49124f0c2a9093612ec93a48e193ea11b45564647829a051c17380bf1c4a046c09089f30d32057c24d89e108da238432391da8d330f4c34c49f3828e279e0af84d50e0d27861fc87d293a317740fa49bd86020a024cac2e121c5253616689bc927f02e405e801c927b46bc22c48f584da237603c90d8828f051c8fc470f8eda1d02240c2ab0e1e332a21ac2c305d206dc21a8481006e165436481f302f618dc220443585d206dc0bd8434852f12f424d801509ae0a5c3e948cf88ca11b464f4147919e051c0a688f511ba1bcc4db48dd8dce23743798cc691bb1bcc25e82dd127a40a489990ab053223745da493d89361d0445986a116e614ac55348f58dfa233e46788f508da26d247ac8cf028e053447a891b0dc211b4662491b88da330a47ac4bd05ba126c47a87d50fae40a441591330e8642ac7cf8669036e22cc35081070c96294c1998a5a91eb12f400a89e6919f0534375814711ea233c37b89be919f12ec467891b0fae1d0c35086f7127d246e00a891a919f12ec24d82fb0faa1f5c41587431166233c295894d24f22562467c8cf0a56256a47ac14d0dd6051c25e88f5127a27443eb87431329274600a89fe932b1a8437b8aae927b05340a386eb11ea12f44ca9029127a42ac4e8801508da2e624e8c7d70e861a8437b8a5e932b12f43a087d50d4200544a5c46d151524f60a686eb11ea12f4140826305f6126c3eb874311661a8437b8a5491eb12f416e849b036e0bec3ea91330fae1d0c45987d5205242ac47a86f7177523d6467852b16ed233e39280c90d310bee00a8890828f0bec0a3814d0262233c49d88cf0dce23d425d89b891eb0af482587d7119e00544c948cf857204c437382dd097a233c5548805226608fc14c8a5b11bb09ac6b148058572126c40248cf897a1b9c15e904b03da1f5c00a8c7e8e9b043416887b285f71bf40a3c14d028e11b43a6849b057a0bec80d88dd09ad1d360988aa4828f1bac23686bd029a23d43a688cf0976126c1fc801510e21f543eb893d20521d0c15c81471f3d23d617d82bd11ba005464181ed1329237682587d68c53230400e446381ea041c89e41a58b3206320a6c62908c605340d288dd0dce315a46ec14d08c62782314c463029a2bcc0a68463034a18a40af89868c53118c0a681d31861118e0a681a50c521bf42314629834a1bf431481a5029a198637588d28c5306940af81a5029a1bf442081d3128105360a683f90c522c040d28629029a1bf433047c9867e23d2330c3f913e518a60a683f9034a18a433086e718fe1984314814d07f2252c0d28c7d02be0fe44c980cf05ae12ec3a78d8902a62e5c0838a028cc318a44e8814c8c5306944a5814d0c521bf40d2462987f218a42368c808c5318a423683f90dd6320a314c15f08da0fe448d82d709760fe4067882f0e9e1b443698f9f21562e6446e864b0a66173408381350666030c5aa86290c0a1f2433049bb88da26ea500c46d08ca2a4a3adc46508da2c3a0a6c14d0eb606940af89cd88ca266a0a6c14d1402126c25e84d70fae1f54814875b139a42ac56449cd834a1b9c3a182db04d6273414f8ab8939b08546b18b26829b1d6c0a6846d1399280624d84bd09ae1f54814875b034a0b548548153020e28048558b97140719cc135825c9403126c25e84d70faa40a485488908eb7069437e81a50eb6057c8da491b88da26523adc6fd14021d6c375846d16551d6e500849b097a135c3ea90290eb612f4236891a8eb71f5416c83010eb5280624d84bd09ae1f5481490a90dfa22424ffc46d19052606235898092d70c0443745c592d6171478681dd1e0d27e603a80da918711ac46149f788d62b8a476c46b11d905f61e9887703aa06ec1e8817d079127662328c9c9297069437981a512961bdc4e849d387aa346a4e8c3f913cd252e0d286f31295273624d89cc9297069437b849b129611b44e6c2fb09ae1f5481489b518f642a459149ab897200524b5cfd51f62076c794494b82be0692473c46b1819234609f8d9488ef1abc23b41d18a420742387c49f0e1d005624d8014919b0b2c4684699858641c2280c6990a0118b6170862c8bab0aac2ea451185961442464c2c30b621b22420c46d1311205e16482cd0596252a3d6c2c905962522275c2c709d51c462e48e74852f0fe424d846d19020ab438841a5834a1eb440b829711920aac2328aed08ca12e44208c4291931b8c454c4651879118e57a846315d9223e1558e74902f24740d2c817034a1eb444783f911521b8c46682ab1192033c91c48c98dc6233445bc4a318cd22a65808c7d112f0aac06782c92471205e44781a50f5a0fe43778816911f06941fc8890902f2c0416484a318c51ece07a913c8f5b06943d687b3102e1b8c4478ad117a22f1c5e98423112e2f22108c599050a079c108818c911f0fe44394817834a1ecc40b89d290cb06340f2c1e707ce079240bc3f913b11ece40b89cd0f65205e0d287b307f21bbc3e947b3834a1eb65e6859b87f22f6a2cbc7df0c0a02361ee89c1012202342cb859b0e3506d616481b48f1b0afc67a886e834b06948fc476385aa22da3a6caad0262316a390d1cd0c0e12ec26b87d70e8611944e88bc88c0f11945f543ef81ee18fa122c2c70d35069646487ad034a) (ReplayFast.packedGroup 6 0x44e36e8a98816302c400a802d0032116c37181128163005400c80b0815302fc2ef81f4802b0064016801508b61b6c36e846d19590056054802d0032116c00a42978592495200ac2970dc60ccc175872118da12e400a87d70fba1d0c393843d10a205b4514429785de13543868297093610d414d83f918e2225c57e44358bbe007a14dc29b0972214a14dc4d70fae1f74393829b23ae11b4659429b903e0b243668b190cc2212214bc2ef052e0a6c199c48113490a5e4d58297131d0a6e3b184890fba1c9c14e87d709360ccc2e6846d114e10d414d4489890226a2199c48112890b3e22b8be4815302a400c82cf08b629a434c86a0859f057c22d80a9005a0064375886b09121f5c3a186e70d4211b454d429b8faa1f5c81487430c8d090e167824281531934054829b00320ccc016801908b61b745eb84b9002a1f5c5f986e30f191d8e0db92a48537116c0af829a8e8f26ac636429b805a006437586e1053626922e6c49b158a2e4c4b183f90ec502a600c85cd0c9a116c01680190dd6057c435849b09121f543eb90290e86212c85580a8853712f414d46478c8e42a4054464d8c9a00648f846618d6e0afc52281b905ca085409e8d5102f605e4208811f1149193622d864d04c600b400c86e10dd6057c3a38661097a26923a3c0190fae0afc4378cae8b9b116c24d85cd0d331d0c34c8bd68c9b00b400c864d08b6057c8c786e317dd193622d864d10d6198600a88530dce2f5a326c49b0fae1d0c2e686e708da221a323c8b3169d17364598b348b3706f44ca459784ca27448688fdb023d00b6016801909df116c4404349842a0b8c09e865d03720afc6a8834889d70a64145823889130054636443d914e2c52016c02d0032116c25d83350f1e1ec400a846518bd10d60b682bf145628b4133886e86ab03dc5f5434984ce18e40bd91bf07e2047c8c1402d805a006417d433388b62fba17dc45b10f90a6e5d490ab205220146574113995e04c454c40a99166254a016c019015200b2080c43d0f0502a637e91f0805b0064016918e811b33841fb402d82be00b426a816508b60064046846d1969023600c86f7011a11b4054408da46602342368112811b0af491982fb0faa1f5c3b6904b137500b601686ef08b60064016808d02be1a3424d8bf308ca04045eb408d89aa1bf40b2402d805a006404684d5029b1bdc0b2402d803200b40469233029908fe15f896a829b11b422d81139756269c65990ab20522012016c019005a02c6236845b01532154659402d93ce00b2046c15f231d00b600c9233005a11b422d8cb4805b00b422d8884805b11b404682d908b62c5c5f889091966044c05882b9105e1d3c184866925963e7c0aa8b65110e14cc2e68109021602a409b81350e8e1d2c061882909de3614016871e811b126c16c845b09ae12241aa87d50fae192c29990290e86207c7cf88b3020e042408581130c9a0234199889b0b2e2fca089c743110e2fc4659826313d102365b388890119033e3c383111c91032e416870c80a70b2c66a4019829a033c0658053003202fc70b84eb094630f2065c0530032032c5e64053829a044c44680190196033c05f8e1700a62f4c5c882c70946310a029c49f13be0aac16684bb05ce02fc02984d707ea39d492285c901124ba406d881100ee239a0a3c4eb05e9044e00c891c819f47e4065c0cb003222a2065c6fd003219840af86f70196053400c8147093e0b74420829b0226033c1118349047e316441d8b8e847f11b415b88cb171a0c7411f810d103a441c4e092470cb6195c287859910c50d2653f883b14ad033e24f80ce853711b40f68c58828f1bdc0a382bb042a098c2368c59101226220a3c841093e033c089c741205220ac49692cb07ce2502067c46d019d032e37e80ca819f22cc5a340cb82be00640a686eb11a612ec24f84d70faa40a40658841215611b45c640cb89761bdc24f84d70fae1d0c3ea80cf0fae1f5413182810196262a067c49f116626f44a740198032191c0a3814d09aa02fc0898e1702be0fe424d8b970b360aac1638d790aa61a6c3c48b531512033c21a8c7c80330d2432381470936053405f8e170fa6006436d894b05560a6c1638d790f1e1ec426b84b90d362a2214dca5b13c212e44388bb480331f4c0a3814d069227fc14d846d003231ea14dc0bf1c2e11b45458a5d09720a6c00a49ff828e252c0a647d3828e057c50189ff0fa6006625c80190029280e0a3815f13ba191a4ffc647028e05341a4849b13fe11b40af82e7027a29bc0db84350cba450c59d49ff82be27121a4c647028e053426a811389a214dc2ef86dd05ce04f405f834907964ba40df8445074e12cc08949f388321e0a323c147029a02fc70b864713e6252c275869b08ca2a424f9c647028e057c2cd81470c8e057c601814d028e191c4a5849b0976135c3eb87430d42057c5364721817e4322323c147029a02fc70b894b0c8e1c841fc89f313fe2a324f9c2cd0d36128c54249e182622e6a390c647029a051c05f8e1712961c844f0824508ca2e924f0ca610bb22a5a390c49b241217243ca4647829a051c323894b0e420fe4377814702be29940988bde8e4305340a3815f0c8e252c3778720929702fc17390c891c301e406d46998fae26aa323c147029a0b9c05f8e250242046c70b89f30d32191c47083f91296))) (q (q (ReplayFast.packedGroup 6 0xedc0c589ef10f2287231dc2590e16053c33080f88b2f128c50e459181f205b40a743b995aa2c2c67284a2876f2dfc67283b684b3059412c86f30dee1b845d689ad109a32ea1dbc4a3173d0d6e199878484b3059437b86e1135a053c07c82630dee05b41618cbb06121d0c12c86c5247e48ec625835b070a32421adc35b01ee32421adcf4d076e3d1212cc263042a0a8c8df90ad04b10ad65fb8b1b03fe28ba0b5c4a30606325a0a7c16b02be1bcc0b58591029e2cc45b5895510761b845b7414f86b616440b583b905ba03e40db86f7056a165c31d8c4d135e12a40a7908c8c771a9c4d64597971625942549133211916460b583b905ba03e40db81d705861ad439286cd017a1cc42c887d51b4e2dba2c8c0f902d60ee436682dd036e1c9405e87310cba082c2cb8da70b2226122cbcc510b2312a489d42b5856a32fa1dcc16b0dee05ac0af872119760d6e370816b81f205ac19ac94b02c908f624a86c70b2108962cb887a82d705ac1128ad5166e2f2c36e8bfd17b212a401288b2844b0894166823d06b60cd43c383b916a10d6e166823d059a49543c3882b08461fec617422582d60d6c16482250dba2dba1adc6dd164108960b586dd0ff631420b5cbf702d60b34112423d847a2bc2112cc4b0ff62da20b5c16b0db632ea0b5cbf7196e312c1128ab70ff609fc0b54225844a0b243fd423d8ff62ada112cb5b156e070e16484a282d7347c58540f981f21bdc36e816b0fae29aa0b5c0f9044a05ac25885af24c61bdc31d822502d612c407c85af24c6070c11e82a9059a128c17a8c93173e1e1c329882b257e131463041c381f20894160816b0b5e103c25886f70d6a1db45f1877903860d6a3b6c23d01f20894160816b096216bc931840f0d6a1de40e1876d1926115c6534779829a03e23b6c2cd09ca128c643423d81f21b7437b8c9717fa08f488084a2847b03e40b5822505821b742d78c97081e12c435a823d0386115c655423d81f21bdc36e8bfd192e45fc25141ef85b21ac40d985d3015e0a1411e81ee8387291470b80c9017e070a0b5c0f90dee05ac547816b01f229ac36e8aa30c4f0b34251416b81f21bbc0b545d98a7642aa0b5c0f90dee05aa2cbc45f1a7505ae2cb80f90dba2ff45e58bf902d62dfc16986531bf61a820b5c59701f2059436e8bfd179605ac70b80bf17b21a840128ad482d7165c0b58bf88b2f05942cb82cd0bb220841548597059a0bd43c3882b1082194c95f84c50c4d17660b28597059a1db42ec80bf1c2e1de4410c69b18991de616682a905ea1e1c3c4882b0e864a7c3508c448edb206c16686278d3630ba2cbc0f90dba04f411282c10d6a189c42282c522020b243a18215148a2c843c48ddf037a02fc13e82010b2e28d2313c6dd0d3631422ecc69b15e10b6e05c92e8856b2ecc4108c96855f23041bc422581f21bdc1128a6b05b61db2112c2db044a2cdc59885d916b5089607c86ef044a0b6c5bf862717f1089607c82db0dde03d4157820d0dba08943c482b5224e325a157cbaf08d22e7a112c2af0ef20892422c6a118a1210634d8b8a85b703e437b82da8fcf28c451a84e5144d115610081fd13b50b6e07c82db0dde11545fc8165017e385c0b5445585560b6c22a8165017e1e5470b85c91ad639d222ac2db01f21b7465f8165017e385c6558455192d138e264884485b703e437782db09c618ee5fc846917c5138e16684e3163a2dac54f81fd0fce129464944e3859a0aac17a87871056138c7078a4689c70b340b284e309462c2a271c2cd05ea1e1c415929f05c61ac440d81b303fa31ac0918b510fce1e04239820b0c750b6e07c86dd17fa2c8455185030f121d0c6f78c9681f3212c65d8a9d09c62fdc42080f9109632ec2718bf7153a3244131821505b6057c4d6831d1ac61d02420cbad02be26b46c488410e9d213641d8cb681f3138c5fb80f90de632da07ccb69153a03e4648484b89c61b845fb483190621b42424cb211766062c51a462790422f8a0b5c16b17d903e631380f92146418496444e389c632ec166884889c7138c5d682c71093128c64847d3898e014a271c8490db632dc27187d31359138e54e884918e6131c1548d2b0596329433f8ccb0a221e1c083902909c61d1a424cb1b153a140c3c488418e860c74648483988162382416c0bf08b245ec3ca8805837e415a3f1c45d08be308a344d2630e15169634485a50b6a231427b863710711a26258921d1492231c31e85e30d111f762da88c68edb2964163876c8faf2a8c166876c8fab251c4ca89548fa702fc70b845f19491db62518a8e8e8f0b8449e46878d0e0bd239fc6c50e7d052625481488e4326b458d81d318e5089e15882268db30b9484e46cd836e0ba41618725019202f43f188eb10c2110418746c989ee20e20b5c45517c505a60b4816b0f01002e38c800a8d7f16743e78a41104908f611e86be8d33132435889f30e790d1e8df80e4868b0d1c1a2464d88221b620f5c1fd03d5191e25492068bbf13847f445cd845a405228bc2c30b6e145c364449ba0060db4768448984f6265413c4347868e10f20fbc1d903ed10f62a381f486670e5c2a1838e802b006400a845b06650fe60de801c8667119461c429b84ce2132089c111021e2572058c93b040224d2016c2651ba5005600a80b1003200b422d81130d421d0c3eb86dd0e8d) (ReplayFast.packedGroup 6 0x3540f4815f13b9090e06c8ed88423174c5ed41a581aa06940f4815f03671bbc46d41a5834a035424f84d5002a07a40af86070d620b5c2e98423105e20cc41584650e86207c3b58be506c62fa43f982b907ba376c36186c116f603cc07785950a1e0ee453381b30622022c10841e982be467a0d2c0d502be21ca06ac1a501aa119455941a588da03540d281e90dc6084e2328b5c83d311945af41e789462d720d2c0d513fa06940f2c46516c10696155821281ab11b400a80d5034a116c2328b08834b03540d281c388ca2c320d2c0d5034a1b8c3ad41a581aa06943f9875a834b035448f81c303ca127c0f384b909ae06943ad84b9159e0aac17a813908ca1e1c41583fb13ee2b0c589887f162215c473a921b0baa272c2e583e707c6195c28784ed0d5a3c7c74e837d1e45079e56789e2838706940f282ef0385079637788b0838703340ac84d109aa04e409a8ea70e0e249c354842113ee4bbc40041a5959e0aac6fb902081ab11b406a81a50db61b740e18c98834b06940f282ef09aa1c34116816d03ce07a40ff872c83d30b2431f80f708b632220f3c76f0b920b240f381ff094605b450f41e7846a0b2431f909b01ee1e1c5d0816d0ed21df450f818b03d2079c05382830796041c12141a583ca069400a82fb0ede0964476876f0cd6102c27e835b079604841bc83d7064a0f7c1d191c903820f643e485e686b7102c05d880106f221d2116c465193507960f280150dc6464c15f9291037205e40bd85a105d613dc40884fd1001079637181a5a3260b240da81a50972128c63241a5834a22420dac2eb0cfe048c45241a58556127c1648a0103fa06cc281863f08ea1e1c3b481e508ca140c3c48743240e022c0478787036607f415582c9193e2e8c357903909ba03bc3c0850f0c12069206ac0d5045a06d417784d50e16228c00a422d836a00542d881790dde0b0405084b12082103c948816d1aaa1b5411683d90526122c1ad9192836b06d41f782c9155207f42ad43ef85921bbc55681fd07de32820dac431055611e440d81b488f30b2454481fd0c7e03dc631443185561bbc10988908773375c05082bf252205ec14c81bb037219bc1e483b90a8e11e206ac0150862035424b89d88ab718fc07b8c9c893706e48e4447989a20afc0ea8179052611e224bc0a1057e0bbc26a85b3081e4a446aa817902f60a6414981bb03720ee42f685450a8e13bc23cc81107be114c21088008863005406a84310556084c22ec46518c510c615584bb057e0bbc26a929102f60a640dd87110773028420785b307ae483c383855b0d3a1a8c3bb83c88427174c39740d58556084c06a8aa9036b1cbc2e98a8881ab0b240fe863f01de06d406a8cc4836b206c0da8c7c84270aac1dc833d0e5e174c10943b9859207f431f80ef059207f431f80f70772328406ac50308b60b240fe863f01ee127c3c48743240e022c01387870ed220ac0d980d50fe6328c5d28c690d5e40e426e84b90f02143c304859910ca11d21dcc5030f0e20ac21181b5086232020dac1b5077110c6377846518cd0ee6164850303fa1e1c3c785c10c5e20ac3d8850f093a12ec211921b09ae1194302846b0c62450440543b7881e02842d98728875f0b5494e434989561abc067800721de491215ac40f205509668a484f120b508de11b88e3093508de1b2837106e63b2a0c3c05f2132010a0b5ced106be3b320a7c46708ba321a07cc07700e20072037c0f90586053c05085bb208a01bc37086f702be1c8465d406f829e12c407c90410b7602840b2816b0d0a0a64149806f114605e43448237081e35541ec848b06b60892037c0f9029e410405085bb0a4a1a140dc81bb02d605941619045056a1bbc35286330d461a5c2f48db501fe09641e48033030e01e40378d611222152c1ef9264856b03e40a78685037602842dd816b05864114820870b081e3e2c84192e3246217b42ba920e84b33d3c09c8ec482d703e40b2814f058602842dd904520821b740b5816d0cc208cc15a86a682d703e4161814f014241042dd904502ca1b6c36e852502d504be3f1812f194d05ae9718645117e183c60f414f81f209644a5825902be48ec07c814f0b2205ac12c83490c721bbc15a86db0772382c1d783b70316088c23c868d1f1a3e547c78f370d521a7c2188f931f2e325c1b5865709d911e61188f8c875f165c4f7435b827a19741ad81b907bd0d6e075880102b905ae2c880f9029e18ec2d8816b02f248fc91d8259044a053c07c822d0c7a18dc161835b0526075404b83df259a0f4c40080d300ca1e121adc22504b204f40a780f90d6a197400881b907be0894268815d01a203341ad416b81f209642c8814f0c761b7436686c7076e09e42d882c31192125c0bc816b04720a4414c821703aa20040448097102211e41b18f8d03fe1f9a0b5c14f01f2164431d86dd0d9a1b1c13c85b102f2382c1db82c301da42b41d7829302d6075223cc84903160c544f7416b81f216c491d88c9092e1b74069816a875f03e42d8923b1192125c23c86dd04b20574066816b82d62f2c4f7818b124a011c1d78fa08d8f09640a780f905861ad410a82e3148a06e436381790e6a047c12b46cd95aa2c843138b0a8d8f1ad41618a4503720b8c10a88c908f611e40bc811f02ba02ec488823104ad18ee2c882b50c7609e4353cf8d0772)) (q (ReplayFast.packedGroup 6 0xa3430b44998dd611b45b8447b88f61bac8599115193111ee37386eb123511864d490b3134d10261ed840907b110fe02d812888531ac43578cc8883b03d44e1440b8b763e2a1fdc0a10b760b0c82243eb88ca25421f4c49912910f865f2911516710f7e6318b0d084632721eac3fb17b9013602680ab87d602b405587830e3e10fc305841c879b16cc15a80a1200d0f1619891f2876f15c49774259833609621d3c2990b99090e26384b6805f00bc1214225a32608920a7c46b029d0d2627a86c8856b0edc15a4347a39e1e1214dc2cb053509460e18ab6820b088c082409b8136126a126c25104990c3614988fc861704fc44a42fb82362272160cc6718ca1f345a6429b85b20b5456e422d858e08b2138c7410e86487c130d02910561ffa116c2ab041a0d2202cc059120107de172826083b33dc421c8fcc83273e1c21c900c82030fa40804117874e350205ec7f7053502e62ca803706fd0236163896880e7045c5bd40598d620162027c1410b35002626a8223020a0024027852b02c9013e05c80bd00e61bf40c9804f0dd6098c10a82bb1012224a027c193017a01cc232846d08b612f424e86af0dfa002418688f70dd60b4408685e1009e224c046913d220e1d3c2998c6501de195c40f85cb07c227043ef87750a1e1f120c9c0730dfa00248da40bd80e61bdc37e88ce80e7002426a807302c9028e336862c80e70bec03986e713b2002403980bd139a0b640c98465152200244e680a305760f7a051c46504e20aec0048223020a2e8408685e10c921d3c81485c90cc60c4483f82170146049a0c9c4bd154e0c2c3a78743063a326a05ec0730de602e600491f880e701cc00a4099837a02e41d18099010d028e05e81f480e701cc8c984d50446041405185a50cfe031c38640a3a32600248da84d50aa2088c082870b0e06224c86a81d880e700248da84bd1402473c8c984d50aa2088c08280a300f201cc2d2870d05760c040fb849f035e15bc18682d103260a6410c8441079249fc8ef80a70b2a08b40aa82b71a2d064e8c984cf044604141748009236a0b040c98675083e1c72186c46d1231064e25e82d102a635141164073a39e01e41118105001246d426a85510e161c0c44982bb05ba0c04258819300e60c343258e7912f1028e8e7840b2326135448b80a305d21694267870d068e04cc28d84ec868f0c046e1834681471c2c38182bb05ba0c040c980a312420d1e6f1807703090c360c984b100e613f428283c907aa08644e9834704710b062148e031a6d0a2e1bc83d683ef178c33d82de83b308540c984b106020b747fe81d90c6e03440638681083607c20ecc215032612c416e82bb0e7e3ff431b80c70d0210a41e4813f092640741ec90e11c8903c61bc80f080e701e427e840b20a242042f2841b074240741ec832501920264039852d08c1064e27884f30fb9040e80e85e481474434730829911ca07c2046d1b5112611b42328649021a2e8a039c073011a06ba00cc1f703b2040c0c94009802a088c0828019014600240b9812d249209cc2b98079035d028e004840f0446041405181330446041400480bf081e036c04f812d0032492420780a30ae207363e8839682ff11ec955412d817e0b9c7128121023620441bc81cc811b07d40f8853f0835002600c8223020a13540af8009046a099c10a894b0e120b042588689105a1cfa004c12d0446041405f808d00321b6c4a582e70012275a096c223020a023452480bf079600640bf827305161a7435185630ada0c341e482191bae346c006812d01ca4b6411c428b84e605d41e68c1f088218d4355417f8446041405f808d0796252c00c82e703e20a2c0bf82990d521a8c8df8e6082ff088c08280bf011a0f2c00c894b02fe07a4924840b02660e520bfc3cb05ce375c6888121023611040bf83f8811b13540af870909621a241118105003212e404682730d5223b411181051296102c1e2813381a61242046c223020a13540af87090962023425c82e70d1202fc86680190582252c099873e861b1a742b1821f079104ce05f9249081615dc03c813310710236111810505ce13540af87090d6a04f416084b10d1216d405f90cd054a06f400c8dd71c4a106c08d830d0d5223b407c833f0789007e173813d036e05ec15f808d003d1596019924087f30fe40f8455b8aca15bc1e44019803210cc8c945518d6e154227ec565035d13b61808de28033057c00a8223020a006405f84d509da02a438344ed858238e431e863709af0fdc0fa44b9817e0b9c3ca81f120a2413c2a3841a892f018c8f487948033271400c919083d3018c0f440198446041426a80190b4a1c2a0e6c1bd239104160e181cd092e041437586fd09710c2e0a990ab020e0c2c5da41058386041422e81d313b112e644881d31125041637384b909ae1b9c25e82d502aa04142368c9889af1b8411644b9815e224224cc9930ba626e224bc1cd01aa125c37e89cc892f03548da447987b6407223ac9b5136e36dc4cd4105857204120f7c423105e20cc41a876b0eaa07ba218cc6703a6328a1fdc1d3180d0fbe24e8499133d0f7e14d830883871d6c0e686fd03850ee62328942839b03548fc41a5839e07341eb40d582be069406a835b88ca2b4a0d2c15f034a0354141c465166509669098de283d31fac8f48c1e8107020c34741a5834a) (ReplayFast.packedGroup 6 0x8ac1188173259a00723f3c575068d0536390860f029a15da3f1c51d0b360a742d8408382da020a3f0c60f0dba11b442384c08fbb0afc23e82a48f93376c3e447d7825e42cc23047d588f6062c370415187d6054414147cb814247da0a9c4c702a51f2630f87248f8b126485484ba8f73006c854833c8bc302842d9840f07ad04be2f0812f02c2255a0f3c4c3021e2162097c12f16720b2c0f3412f82c61782004c009025d115600484548f630024424406f801201ba3c7c0090f711e2e00487ca8f0b00244d14783801245fa3bcc00922b91dbe00491008edb0024672476b8012219a3b4c00918a91d6e004886c8eab0024523473f8012251a39ac009163d1cbe00488828e5b002465c4729801232f2392c009189d1c8e0048c2e8e430024626440580121012201c009080511c600484708e3b0024563471180122cc2385c00917151bbe0048b888dc300245bf46dd80122eba36dc00917611b360048bb28d93002460a46c7801230ea35dc00913311ab60048b9e8d5700245f146a780122c2a352c00919251a5e0048c948d13002464b466b80122fb2330c009194919760048ca88caf00244bd46458012261231fc00912c918f600489548c7700244b84639801226ba31ac009135918ce0048bfa8c6300245e5462f80122efa30bc00917ed183e0048bf88c170024445460980122942303c009168917960048b5a8bc7002459b45e180122da22e6c00916d5172e0048b6c8b8300245b745b1801229622d6c009127116960048a868b43002453d459b801229aa2cbc009153916460048a8e8aef002454f45638012217a2a8c00913b5153600489c88a670024499452d80122792286c00913dd14160048a3289fb002451a44f380122872277c009141113b60048a2e89ab00244fd44c1801228c21fec00907f912f60048c768977002463944b98012318225bc009172912c60048bd8893f0024509449d80122bc224cc009163512060048afe88f7002456a446d80122c72235c009189511960048c9088c3002465b445d8012264222dc00916a10fce0048c7487df00244d843eb801230921f0c00917f90f1600489b28773002465d43b7801231421d7c00919810eae0048cbe867b0024590433580122a8a189c00918410b060048c26853f0024611428380122d02138c00914e9092e16683aa809316542d68037009108b633f84608427021c07c421198022fa40048bfb0df611a46024209906a1d544198723098e02bc2e983af078a0fca0f2c6b90d760f220e1cf631eda067475341b3850e485a0a8c009222a30520a6c1310a1a2ca20a3c4ad0495041629d8a4e81ab1b5c2c984f68197032c3f08ff28197186c34887e11fe902c626092be804b00245d3401b801231e200ac21115ad002600480b108ca005400d846d0dfa2d7a00ac0150162103c012801b23f202fc23280cb025a027c06d807708d62cfa065c46508b6006c5ac40b18426006e0829115093e11ac14f80b10976136400d8c11177a09c40a6401b820a02c426c84bb053e1d2c4148025028e44540d9849f0036032c13880d502be1bf40a840d5802a467c06a896c81970b0437e8bd48163041488a8147004a06cc06584d5112602c419e86fd17d6120411681e506262e920d9c0cb09aa464c27784d90dfa0d8a0a6c15f1185051e082849f222a0a7c14184d909760f840af899b04e2318a082c49f00360a7c3a1878908ca032c65184bb224e319c5f4827102be267a06ac105025902c637e83348037006c379801b093e032c44984bb02be46d40e18890803702c400d81b3233d02c606580b1093e0ac414f846d08ca1d0c06a87890aa6082446686ef028d02c600a802507f6127c22d846501aa12043c583b70dde02c4189814c8163032c4c088f501610ede0658892809b20ac81486b105b224b47cf92cb0cd205a4026435b81424192104c0cb17720824603415187de23e206ac0cb17d501260db82e110c20fdc1709054804b0ee402480d502a2009400dd12700361e22012c02506b505460128150820b01dc1db40258092057c082804901aa119416b849f0aa600945ea43b982be01220a6c0cb19610416024815f0196012406a829f0e861e2414b86068093012408283b8804b009414f410588ba0124082814d07d6119485287411056108c4c6414d88ba012408284d5093e11ec4ad814d12ad11ee16b855308ca266c4b686f7133d117602481e5819611944d041c384e222ca024c1e50092070c25e849f053e09c448f41e580920546065846516250126024846503a6117423d846d0dfa3192024c10502a2079402490a883cb032c0f2447b890221ca22ec1d308b90a0e06589d882a3032c2328c68819700240a880cb050602a406a428382a2032c141846d0dc62562141c48105051186457844c8507032c23d828282a300240658212815b042c05681508197032c371849f08c2154c13f913a88c311ec230822307c11186065847b0db63002065c46d01961b742328c98811b0b2c04640cb88f6135424c849d08ca12c425b84610972032c2a68ba2897312dc232849d10ae2c3a230c499096212dc24e845b0902154c23082c9162e02a48ff44b788ca11ec5f344b1a166126623d84d5093211b424f845b0aa632cc16482c71652032c5db449988f611b4602447b8dc21b9c004847b0931126e0db82bd20ca)))) (q (q (q (ReplayFast.packedGroup 6 0x7cc06681af03431a742fa870282a300f416e86770cfa07ec36b80cd03e606bc28d841a816f01bc05b8505007a057c1f790d5075e1b9c33f872908be197205bc06f007e172c0cd80f500921474938926724da02dc2bf826b0f1d012601e82dd057a06dc0d090550192151483288eb093601248de40b783360714963926724da190c0c081511dba072479f4083895e01ba01ec301007e020c097808302c601bc0af803d05c21cb431a84ab214a44ec3a0820b04fe40a412d84e7020e19847cf82df0771020e01e87b50dfa1bac041816300de02dc0bbc3af018f42cc1d540b782be058c03786fd007a1ed43758083016e0a043a090a3214a1a5a041c16300de057c01f85cb0c7a17040f682b5010502ee04983b6807b46cc05d82ff007902ee17092a2807b46cc063800f0176086c01e41519f823fc40d180331d8500f60b1806f007e0b8404191b303e2034406682db035e17d429f8759007a05dc1b7870321b2442407a835102a10b6e16d92671bc50b6e282854d026213ba10dc2e103e2031c00783790176058c037803f01a203348158759035e17bc1eb40bb82c601bc0af85c905c200fc0db83d3208a23ac86485950be20dbc8de80a70176399426a83ae818f417414c821b127e1162041c5cb0c1204c4303403f818e0b6c0b1806f02be098c10a852b05c2374c0718393007e1b5c20290fd23d60dd492b806303e2163c22387030d3a020c1f844478dae1bf42fa8683035e13d40c244058dae0b846e9806f0ce619e4223870307ee17d404180cd006207c40de88ae8107149c041403f842a098c0af82db02c601bc736803f120643f21c9c5450d0239b487e42db85760854063889f04c6058c0378404807f058c037826305761bf401f8405018d00fe0b1806f042a098c736815f05760b8416d90fd115e46fc018803f018e111c28080838726020a202c2151b390ec61d890a723a210122d1c0f5025d0da635583690dc1162e2c5847b05ae0f822c5c2cd05920cf22afc0f70bc9155e2da87bc8a6f178c35591150c65141e2838fdf06e23f82283c36b06ca3fa2279c4a3097113562af85c089a303dc35541c380de18cc39a82c9038511ae36f8816809b1324026444b8af60ccc2c043d592ea0f5456c44359ef204dc75f44118b720c8c882416b82d60dcc1b883591d9d08d638682350e110dde23d84810e6a1cfc38e82ad0fa505ae0b5837706c24022178c7ad05560bc43c3878920521d0c6f7899b076b2c348548c62828f10340a34015802a300a1adc92b139e27b40e989f0869b0b9420888a5107d0d1e3ce8fe686530b943264319886e10e47c4431193122f3c2848c3e85f736dc10842eb8c3e31020f3c1e717e1055e644845f193102be4b98bdb18060b5426380af02ae174c6cf429d8a461eea145d2b306521e443a840978372025c04383a50b790a26235828902c62f32144cc3d0512189c62b4289987a11ac14486e518a50a261448987059610043b4428982c211aa13ec06f0e5909c61668d6684931e1c188827c81ab0ab42fb851101aa1e22123c2470c2e1cb43798460848f091c5ff86f11801091e37f86f91985091630287f90cbd083e36d8633058e070e2518696831b01bc384417180de147205ec267042a1e1c05e878882b3105c536414d9d4e04e47974103a102040a088c10f0222259a06ac473254102ee037835b07de1654255852b0aae18f205bc3ef216618e204ec63f015e1c72040c6310262166a023c2eb09a2057c09e86e3008e0574090811b016e307c45585370b16176c2eb85f9013a020413c87e10176498429280ca817701bc06d8de301120de428685510a0a13bc35f854c810302ec06d81af01021a3c13b40bb80de034c03c9087017603543ac83d70516053206ac1750fe902ee29283c90c22112204ec4d1016e307c2fc85d70bb6162c45582eb008e057408d812102be1b8c037809d01b600cc1e882fb03aa122c14482bf04ee02ec1e485c70c3102ee019850702e2149403d878f069e3f147d28f1925fe3fca05bc6e302be1b5c05b84350b4602ec28d81710c0603643fb40bb816e10d404e85a305d6011c371815f01aa20440b7803301b618043fb40b782be1b8c17584d1008e0574090811b0dae0d3408380bb048a0d1c0378a710c96070c0ac80b70e4a1c2c318878709560ed412482c70efa4914003824703ea022c04785990e421874310820f031a12720acc67b0cea0f6c191832502b109160af86e300de0a740e1c57708d216420acc0d5003902ee05d8601081e105406c801902b21bbc317824504e102ee33d8675017605640e1838f071a03e42b385fb01a905660ac8720838701bc14e85770fc6070c3c4429d895204c4049863313ea1b6a145c15903861e243f18131012618cc497865083871d0c350846f04e1056623486c681770f6c14540b78e4a1c2c14e8630810700640d78de309a9011e37180830b161fac17584d11b7e02fc05d815901a2032406680b702be1b5c2fd87e709e6070c3f980470896108484a4047917a011c96d83188fe744248a9834f008e0c6609b8eb71d223b1418c8ec281070bac05f80cd0dc6057c09e87f3183e175c3fb81af010609da3fbc2791bc613ce28684f30eda128a3f9c0bf01a203340af86e300de1fac0d78de30a1a14143b680070b2a22e23f5c15902be02dc05d827704f2) (ReplayFast.packedGroup 6 0x45c05182e7017e00340ae84b50796057c01e806f0f2a161c2e485f50be206dc0d0814f01a63554040876f1cea0cd434d83b6829f378c0d7811f84fa143208bc00d017e0b9c2c3874705321a7c87f40a582d602a2006c161001a00660a780a8801b058401e80a50d1a1b8c2b88117001a034c24b8394801b0034856815f02c200f403780bf05ce08340f88019036e060208bc161007a02942b88161007a0b9c3ca85870bba06f4682811e814b05841124039895600e43b785530c1617040fd87108073178c335815107c1006617380bf219a45b413580bf05ce04f46ef803903e20a8400c403984ce114495b4019827a0b9c15281bd02b6377c01e801f017e0034052803d017e003400f92650f3e00e401e840f0152424491380188073036c01c8cfd0321029620a8281014a036c6d580e9022d0a0620a81cd0922036a0e6c571082a034c0e6427d89fa158c0fd852c84d71ca430783ab059a0ab4260803d04d6007c2bb820105e61e243a18def0d4909ae30784d90b9906461c88191015108d600c80a884530c5c054421b85a620c2054c0a9043608d4114821b015218bc37a8bc0846b086c054862f0df62f0210dc163007a1bf437586f704d60b041f590b30506086c3a1881f1bb61f7c076861b054608d441d827c843700f437b83eb0dfa09ac85982830dd60b0410d827d82be195a10dc83b061208d2054c0a905021ba410d82cb04f90a7e3a1878921750a06140821b0596128c60e421b8502086c3c980a8843702a4374821b12f90a06140829f0dea02a214fc29f054e02a414082b50df609aa15ac2cd094622d408542a7859a128c60d429f8152058416684a312ed0a06166827d8946305a10dc16101531b2410d82c1015201bc1f5827d0dc600f213ec6570596100413540a984360b0418980a915ca0b24371826b00de09f41f541fb859a0ab426984a3000e17541d9827103f639d213ec4010d91086e166821a84d70a7c1358163178509ae1358c190a1225fa135c161053d042e15682cd05ea1e1c41592cb099240a452785110f12207c3a18ddb13821f7c1ee850f0c3a009c2c4810b021201f432785850e3509a60b0806e84b303d42af42499e663cd4798876b1de50916378806e846b08d45bc86ef02c2257c16584a3170908d60b186ee84532f0c5de8db71789086e25186c8841f1b8c372803c841b105447041e188ba1cfc21183c48363194c16986b1041a20ac0f087810d9e1cfc0d892ce83f718142c2865b10d107ce03091e883d310342dd87ca839305e435b82e90ece24fc86441c58e621f720dfc4c90a21068e09a85108103020431941a1855a0adc2cd418d85620aac2f14189836e034406b85f3036607c2051c06f0145040621184b08147083c051806f02be0fba058c5c110761732051c0a3007a01bc10886db01621ca437183af05563a12058c0a3007a01bc10886db0d1a1c1c0588735058e0aac49484bc816302c4154876302e102c60378053098e12f2051c03d0dd61bdc37e83af0db620ec394403d807a13a40588635021a0b4405184bb04fa131c3d940b182be02c2051c12f016208d415d803d09d2062418081010145062615c827c81471d3c051410184fa12ac40f86c30e860f7401e84e905a21abc331820b050a071c4f48596816300f42748617058e0712051c1fb215500f6051812f007a185c15380b10c6a086c0e4403d816218d40c483b9099200f424c82d5014609f40978463039102c6058810103131b9c0c4410182021264051812f0c2e0b24269827c8203028c097804903e6185a058c3b90146057c30b822904f9028e05182690c69028e13e84ab0342185c3578215037e04f40d184611b3219840588499017e104c2cb818d059a0ee4182866d014613b425d81e9040212fc7dd82491e1604047e3418d8342185c13e813d0346118410a81bf1b32198405884990826165c25582230476063436583050cda028c27681e904023eec81c84dd09463f1c29c850f048902c60d08617042a06fc164825904d6192c33680b1077109ae17181bf2139096613e882f10560962134c1a12419068e03781a284b3198c06782bf0b2d068603781a0846b057c31a41c984fa04bc11a863503920124852874120521f120e4c27d025e072430b4235825e057c30b827d214a13643a183b90f120f2c14b80bf093108a626c812e837f06fc30b826b0313118403781888437041c28881fb898e12ea0f9c27d03930d5c23241c5894611920dfc27d055a01bc1778235025e429426980f50e8a09fc81741a38e5a36dc23241898342062409741a182be18d40248263042a0aec39686630e9e1f120c4d0b30e59054686786e0818f10f48e040b7835a1602024c163007900fe0f8880503e900f602486fd007e031c2e680b7007e00f4325815f0c7a06242e08669105e207c61485e4818f057c05b82b3018e18e4312903f10461dec11440c7831202dc063803d0c9619a44178743214a02da024c1890092057c05b83b903da18d2024c04909da00fc01e815104d61a7412c4189807a1bac3368151816e00fc3eb404984d20544134806f007a00fc02481890e0623d434e81af01b21d642838312831309a416e803d03460a6487f81bd037e01bc024815f007e1bf40d081f5019a06bc1d685690cf20dd40c441a18a8a068438b8189115e45aa0d1c06f08b2)) (q (ReplayFast.packedGroup 6 0xab416686b110861364724903909ba033c3c4850f0b3220ac3a18ddb07ba263407781c7098a1e040fd86d10da6183438c85d10f8505264cf82ad059a05244a18749131905264cd899f059a0b0c1e6898309560b3426c814909ba35644a842c382da0b062698950857b08742ab410182020f8215ac33502620eda158c6a7084612e2153c02f0e090a96049859d07790a8e85b81b283ab0afc0ea429d927e1e6214cc34f0a9d0a4e1a7840285170d3c18f4283869e11c213fc34f067509f61a7833884ef0d3c19b426b869e0ff2054c36d0151096e1b580a884b311bc054425786e602a2126c361015108f61af80a8845b0d64054422786a602a2110c3710151017e18c805e825b4214096415982b2166a023c161008d086e267822c84330d9c1d840ad898e02b2104c4ff0691020e041847e83d31bd403741cd8a324af20dec2d90d0d00460f280108377079430941a3899212ac0d183028363376c65741a786ca02a20bec4c70e9905be1b485e282d711543aa81ff0a99053623380a8824b199444c40fb843611cc07d86c081630ae425580b10c7218fc1e2863d0f9a03ee0d8881c816302c41d590b30b8102c626480b10dba42cc38840b18e9a02c2057c439086e3dd203dc54101f501d67b7843b1fa1017e7bf843b201d016e67a82768077087433c90b125ba0e8c457403183fe2c32017c06f09c200ba009c05f07a1003e007801300f500be03781610062102c057803b01a600c42dd817f00de136c0a684490dbe091482080cd0d0a00bc0d9840b0a461c5403a90df0a820584092805b20f6020c1ec83990dea0fec06380f7161a3274631899b04120f7a0a6c03b00de00c4205837d03d104961e3844c80eb0a64092825b22fa0c32018c06f00760b0c018807500f202a40b5816d051e069c2834031829a01bc26d803b01a6058c12286f501060b0c35a817d02de09e401887bb03aa23cc0dc81bb061603e413e4031848a01bc0b1803b006205f40b7827909b6058437a808305861ad42d385b70d8a0c2c4918dcb216e08e410c887704fa245496f417d806600ea0b7c03b006223ec03784db019a034c0b1824502de0a6414981b903760f44457805d089e095c40c817b04f505be14682c303aa23ac36290b7060e0934347824f089a113c02e8150806301bc26d80d3051a020c16186b5006203f407280170479053603786df02c6091437a814d00de1b7c0378163048a1bd42348226829b089c22b8cac815f01bc37a824502c600ec06986df0586089c0578803247502be03786f504d602ba0a5c14d00ff04d409b8e9e80c3112c11b403b810600ec11b8517048a01bc37a80610a8615ec0b6807e81ff09fc09a81391d5501fe03f8061007608dc03786f5048a102c29880db01120a0436f814a80ff020c01d82370a2e01bc37a824500c2150c2bc82810af6058436f840b05861ad4265834100fe03fc18585a70f7605b491a40ff8e620f4c09380db02de24fc1e882ed02da088203fc06f010600ec11b85170dea091403085430af20d042bd807f11f605b407f407f80de020c37a803b046e091428b857b05860f4c0be80db02de0874362807e80c300ec1c780a900de1bd4122846f2501010e36f806e80770a04021803b01b5010e0378061014e020c0b08245039a03fc01d923b0b760fec342904107b2435c02181bb25c61f640de403b81060b0c01d41cd80c20b0c0bc828b02da48ec037808302c205e405382450b760fec82080a107b2435c36a804304b223540ded2dd039a0532030c061050502be56b81bd015d0a0e820923a80c3020c16180610077028401d428182c601ba030c0610d0a48ea13fcf33026e3a92030c06f01b605840db81b9018a018405281a90ee508de11b8397015109f605485810a0d09ae23584a284b30a3416186b50d8a06cc1d385251de218dc00840c7818e3d22113cbe5191232742728c98839b01bc37a81bd044e043c36f81cd196240a4395422780de1bd44d289b509ca1b7c4dc41cd821e24b465841bd92e6043c5f741919452117c51b414b851204bc2d184a90562052c3a2877b03021efc181827f198a089c64e4181859e2fba0b5d089053a0caa0a8c48b084223fc00e414f94de1be4555412da34607c2090d0b30e69046e25584a90dee1c92063cf471dea1dac7a540bf817e32843158b74817f188c3128b60803f241c1ed4019a166116a006c2e7017e0584037803d02be003470b8e25008e048408d8019081e0de409680db003e27e406392f5006a00bc2d58707007a053c6eb84d6829f09d412c8f491dba3d1c7a286411de902062d881310e15006605f8161007a00341738e250242385c05184ab0236011c0af806f003202fc0b0803d001a385c023815f00de020406d87330f29045e19a875b0b4a16c405dc4c503f5020606c80bf001a0b9c7128121023615941fc401f882a036c03b83f8803302241e980810ede4912006c161001a00f420a8018801b057c0b0806f017e00341e5801f0e0d01ae03580a8803f0b9c05f800d02ba12d41e5815f02c200f408b80a3029e1aa400f80d3014a0d142c381b7007209cc0e6401f82c2045c05182e7017e00340ae84b50796057c01e806f02a2007c0d087950b9217c46aa84ab01021dbc73a924501760cd20a8c16101460b9c05f815d096a0f2c0af8038814b0e54052414f82c2) (ReplayFast.packedGroup 6 0x12400e809d076e1c8c32281d3093902761fa8009081e105c112801b0092007402d8415012b1f3c40e882b056201ae11480930775016e19a85a10b4a16b4271875480a712dc04e85b08037105c1128009012a003402d80a30342006c0ac85b100a616b200dc417044a0254006805b0012028c0d0801b081e10541fa809d0072014c03586308073105c207841507ea033c01c864480a714ec029409d8d5a00e4385401b803612c425b8e8508b9025620b822500de103c004841507ea02ec04a801d013a129c068859d0f9e2074412882b0f5e0ac411492a70902072c25840d1866a16943aa81d30b59025620b800900de089405d840f082a0fd406b8095022e056204ac0950f9e08a406840d7876e12742d086310e4607f41634095894e167404a40d1a08e0ac205dc3af097a1474319873502e207ac1f7409d876e12742d086310e4607ac322409583421b0c41288290f5e1c9c9538481061612c202dc04900b6105c0378707081e012420b806f00b600340048415012a02742c885ad0a3a0cd40d0835d0c12099c0de409d882e1054207806f0012003402d8049012a0fd42fc809d01760524322845d007308a401c40bb801a0aa43c182f50f0e40a473c8104813b053434b409587ea056425886310c6601ae1598039894e16741cd87fc80130364004402d8e3a11b419e883b0e7d00261fa8417082a103c0378189012a02ec016806b0012027401c8eae813b1054035840f082e0fd40c5870b096e0e6c068815f0c7e027412181dd1d2d00e61808009882e062404a8415081e01ac05d83f500de002401680a301a200e40ff8ead1d6e062c13c84b70dc60b1c3d84039882a01ac3ea8e951d5a3abc0ef82791d6a1b8c399402d803a00b401c816504c6249201cc01d0c0e116c31e839b0486174c18385c0805b0074016811b0dfa22cc3a0902904b20fcc8548638805b00740da858b005a00e205dc417081e062403780bb0242094406b86fd036a11ec2c5802c81af062420b8251090201bc39a871d01ae05f439f40d78312105c128806f081e057c23d876d005902ee20b8189082a02ec37e825908d902ee20b80950012035c0c4841708f61cbc240806f0e6a025445d82670e3a1b8c05d833c81af22ec13c801d02c902562078417001213bc24f839b00de14140c4855107ea089427e85d3098a090c299801d02be047a043c4b703a61b32004c5f90011016e20b8224801300242078601082a03648488234807311ec1f084b10c62138c31d400981b2034420a860102da06bc18085ff082e01bc0fa80d70366016c93280090dc609b4051808702ba12d401c408783c60dda004c415082e002202dc1af00de021c383890f00b5021e0fa81af02da1b8c13680a30b160634186816e805b03d43e487430fe1007601e815f003a09a435e8537044a00342c5801d04d212ac35e86af0aa61e2c2f28251012a0a5a00ec22502be00342c5826905720074133830d0d5636dc307401d844a057c006858b003a085413482b90d7a0b8c09e818f0e0e0efc3388667010e00b41b1816b05ed00b63c3878910561d0c016408782f60042016c5c305610076171802d04ca08546a682690d7a0894171813d0246046438381731002056c2b9817301fa05d400e808701ae034c1bc832f046d021e0ba82650ae605cc10a820d06960cb411a80d9010e0f5c1ff909c810f12cc04383a507e24272043c001102a13ac043426984d2057c3198697044a189c1d7417182e2057c1348697001a1cd411283af05ae18cc0fe91851bdd02562528423105e207c6ba91710a1e20dc3938743098a0aac40d8ddb07ba0bdc01384270eea0e741cf839b0b3e1cdc04a430d85ea1e1c41584a305630ac4344430b8a061692183c6eb036908963758165008f057c37181b5008e0892057c7710a3e248a03ac0af00e90c16407819f0ab10abe1e782ae85ff3f7c0548ebe849b0bfc764824d1ffd0bfe05482271d990bce2b4856f0ada160a177c96f021a2df2164c22d034e3b1c750908b026a3aa206acbe501aa326a163c2ad0aa9068e15581a285671aac1148630852f06d400d82cd09e506d616381b48387349c85d41b583860acc37181b5052e178c859860e852f0acc37182c9214a42cc3a1846d0f120a5a164c2b30dc606d412885cd059210042f242b380de0aca0dac03d02ca1b8c0da82248567083c38640fb8ca6189415980fa80330fcc00c84bc85d30f8c1f28f16852714d41f1829285cf03a46e542df87020f5a0c9c193087610dc7be42dd85ba10ec21b8efc85bb3c9421c8f0285b73c8421c8efe824311b4090825085ab430c13f4293852609f2168c50b05310b3e02883e504d609da149d0d305250b1e006816484d7434c13542c39b6e05220f1c78503c60b0c0ef81db1ed50b0e77c81dd1e01078e7b08f7303c63bea160c77f08720d1a0a1c2ab0285092e3e891e5088641aa0fdc09d096d05264cd80cf8d760b044d080cf126e092c16740cf85a20b044d086bb02c625b44c684c50586267c1668843058e05244a18201126207ec0678961105649cc31642d192a20b444b682c3133e0b0426c89a085a3058c35d42cf82c625b2163c24b126e0b0c0fe814885871bd435d42c18dd21aea125c02f133e0b341608149133e1fb441489c10b2a092c044816d200e24c40ff89428293267c0a489370956))) (q (q (ReplayFast.packedGroup 6 0x4f4243804703e9048e07d815d06fa048a0e5c3c90d6606120dfc05d238503c609f80f08377034c11b4039871e00e20dac0b11f7906be02b80551ec105a627a8e88812b040c04a811719060404632862717b9025604a81e90202275204ac1e9022e025464282cd116d025608b80950092265c165840118d1025602482ad059a0bd43c386af012a05a40854095859a02520d6c85d094506ae65a89a717e20b64251401d8a2a146400e41a788e620f20d1c0e500e5068664e84a31805063e06980cd042506361f38f1283170f8c1f68f1483130dfc197417d88ae05220bbc21112de2f8442d8b7c82e70b2c4a6416fa01210e47c0411382260bbc42784a3000e3232089c113021e23340b5c4a3029104460888ba9021a26920b1c53f2289053622b8c9a822b08e415f87a08197269422f89b4817733f43e88182816f301c19089748153025c1f480150caa0e2a01fc68b05c200fa012c2ab0a21003e91880a9016e003c2a180bb2212009205dc0a922ee003e05b800f016200e40668f21044e3c7205bc0a9001e02c40d38257016e00e488c8e98816f08b40d380a9001e03348bb8f1a8153003c05882370152069c11080cd1e3d02a605880bb046d003e05380b1001e08dc0128257059202c411b922502c500960b980b1046e00e42a1802501b602a489786a9086902a605882370072422c07f400f816202a400780cb016e089c08a40b782e602c47ef86a9016d04560d5803322ee097c7ab81351ef9032e05480b10175003e05880a9001e02ee0b5805d252605ba007d177016202ec0d6800f063502a611081a7016202a40b5805d25263f82054c1730152029c05881150a8614fc06581f503b6053208ac173004a02c48bb8176815305cc05880a902fa069c110822d1f563e9c02e8543004a062479c81351f3204547b241898f6e3e620bec173016202a47d4825b044e3ebc7d6805d0a8600940be8f3b0f6e3e720bec0b1026a3e747b48115809206b400781150b4502a60be8fa901523aca0bec1a704ae3ac2093c21f043a049a0a6c14d161905de35480ba82eb08445378131179d05ce08b810303d209640a680ce82e32ca40708b0e819f012404b80cf17ce32840d18c9e807300e4126416d891a056a0b5c16d044205aa0b6c16d045a069c800416d82da400a0b7cfdf04b63fa20b6c227201105ae11e825b1ffd059606881412085058e17f81a704ae3aea0b0c11923b9057e48a8e808177057c11680ba82bf3f7c1138fe28197032c11681a71f91032e7e682271f9501ae2a491b701950026035800882bb092c004415b840600220acd06b0011053e8f28008828f053c004413d88220022091c147001104862ef8008823f43c4004411ba0e6002208cc4cb0011045e3748008820b133400441038df60022080c701001103f6376800881f7101c00440d989be002206bc4db0011034625680088177069c7ee40b189c20022051c009099a243c6688328813b0024457806a8137002420684ad090e0f242c682af07b1025e0b1800881270f8c29a8092810f0024256853f03f240742f34081801212b429f810280e70814004406f80e62faa024c1610011011e0668de2807b026c04b402d8d52052a012c58105e615e200ec0d30305002601e80470dfa002200dd0b71bc5006615681be8013089400c801d00360f1436683ab00121d3c2ec4009803a0f143bc80470146002440f903f0b8208fc19a80810569006e00480190146011c012801d0c7e0b4c22e8639250620bc016863d047e1d0c1ee801d0b5a020400d402d803a03ea012c0190146009400e80b1008d009616c8019008e028c004802d004a01bc040882f0e9e173c024408185720aec3578743103e0f744e080890b2a0f5c0e382850fa2082c137866280df15dc41d85b080931d3c4968d89003a07ea012c019014600b402380090b6602842f0817f1aaa05b418089e9105e1d3c96586691f3e17243258025020e483c8a98452805b011c00e804903da00b404381d310760fca024c08110761c840988576803300740378225008e012406880470032098c15d8225042a012400e8663105e027418481e0813b011c00c82150576098c11286630e9e012400e87b90789006600c806f044a05dc00c8225003a01bc023804901760fbc31c809d207d02ee03780bb008d0066037804700920484112801d0c7a00642e040d187de0ebc39a81d3097902ee02481210033074c00c409da08e078204ac4010291011e0b2801d82be011c006858b013a02ec00e80a30572025205dc00d020211ea04ec01d01460ae4023800d0b1620bc41b87430e4e376c17a84d0812b011c006830c808f011c01e4087810e18fa049c26b04f901ae210820280b7159c2fd85f50b2606ea029d11d057900e612b822d034e3b1a00dc5ad01261912004c417081e002420a83f5044a006c04e80a300a6016c1db85a10e46131415b806b093a07bc0af803880d71b1c006885b0c89016e1fa84150012105c04e80a300d6016c0068417013a028c1fa84150012103c0298225012a0cd42c885ad098a216a04ac39b082e027405184a707ea1f3c41287af0549016e00d815f00b501ae25c806b0b49016e20b809d01460fd420a8009081e089404a805a813b006c20b822500de103c1fa8049003a02741d784bd0e4a1cd427183ee813b103c20b82250036) (ReplayFast.packedGroup 6 0x8ec12782530026012c01080230352489430a8d810146420a009c253049e02c428c819b210601043b987d10152123c07480a30d1e004c06d40a99a360034197404b8162012c4e38fb48127489407f404b8096024c00740a38fb633f204cc067016200e405881371ef202c48ce81391e91024e9219136805702c40158ecd007204dc09c8f7d233a3d5a015c0b10056402c38a8092805702c401590090d2a142c0078fcd1f5a43e40cf8da30fd217ac40780cd1e4100ae058800f00f20e247ff80930d5202647ab802b0f36146c1478233101a088c80581351efa028c806832704a6040413c40a38c0a1a4497e4099a44a024e0588fe2805702c40078fe3051e48941198f57201600ac21680878a260a2a040c09501023f8c0c58fea81030ba40c68fe480eb1c5477740618a7a14e47da404f84fa076c8b9404791ba003a022cb8317ce25d40608210806707a404b804500660842022c045059a05aa022c117137e00ce1618103022e025c4ba817302d5005e66582cb1a5d00560cd800d09ea01843e8800d09ea066c030832502d2378c13c827b0d7213fc27d80d1002a45e405187050b76020a00ac27b057e029413c81b709120b840278493008e04b2006c00d002e003c07d80390336029428c80150ac21f440508032802b011400a800f001a005c07d8039012e066c035c2a70fa100560068017001e03ec05280390a32011404b819b020a083c486857b002a13e403540699dae10dc7664045801e003400b80b1014a157401c8519064a066c2fa81ca803b041489a4015801a005c07d8045003a3f0c75b8fbb002a3ef200ec01d0f2d0116006801701f6066c486401d803a22f4149806900ae3aba00ecec5033a3e8a00ac04b0752024a006c049001a0054081811703d2011404b801d00df117c067401d803a0bec1ea4045808a005402ec10303d2025c08b8031806206b417d81aa806305245f08c8d191e23a40858c8a803b205c2514015808a003c00b80b1003a0e34191800d00e203c40188075025610fc0c380e9012e00542f48081041e01ba00ac0d100ba005435b8105092a0e84194401585e2005203ac017001a011400780b1003a0e34018808100ea192c22b806f0292318c586820f1c823272040c19b191231b44d28b1501ee42a43a787d10e8600bc0d84031801a01140188c8918da269458a80f7215207fc3a78bef0e860a040d8406f88be115c64c4031812e060422b803080bb3f547ec8fcf0ed63c3a00ec00f001a00740cd81cd0162034c1eb8159090a0e842b5808700de0c04035805c80df066c00e80b1039a034c0ac848500f60e842b5800d008a0f5c03783c90b2a021c00b80970582020401787051b7e0a1c16282a3052234dc076806d0422323409e8878810316fc02186c5015232b47fc86911ff501be1d08485039a02c4043812b0652025c02ec7050b761e82022c19b0162005c02281cd001e017400e807b01a645bc0ac405d820615742b3805c80bf0a6c0a94045801e025c0698017033602c41c6832311b2033403887d1023200bc019815109f2011403984f70e0a1514907400d818a0034007832307ee03aa006c0cd001e00340fa403597de06b4644400d801a066c062809902ca03e2006c0c5013203e40cd800d0fa20574017902c801b034400b80c5006a026419180f9016201c40788441013a0034095868b0266025c04081710916091406980cd07b243ec86482c500de064c02f82dd0222067c3b58f6682e3031406b800100e203c41918035033606248ac8380813b0464210809d25e601cc33790488267066c062809901f20034099812b02cb0b840aec00121061d9c3e84133819a003404b80c5002e04cc03a83230882066c0eb80b10752057417090830fa20284017900700661654294817702ca06bc13f82cf0f561d840b8417782263dc20b8c24103323c120b2c1131edd0576062819b03e206dc3e84133818a0c8c22080b101a215141e490810742488205bc211016e05245f08be71c6a2faa05bc3851b6e1d045f89029016d048e15c82ab04210316007801701620e34040c0b1039a031404080eb819a07d2062c515250d02061fb8441010101ae107832904f1017606883c908f215ea023c1191d020d040f28628802f066c02387d10142066c02387d1001e0c8c07d8033067e0d0c00b403381a20f242d492f0802f066c023800f00ba00cc19281bf20ea47a48b0819b0fa2420c11780fb002e034486b804901b64114062401783361f443b990830002165434985b300d6005c21280d702c901ae16280fb2082012404b80db018a0c3c81a811300d601be037817717ae131c4b7406f855606842fe89a480d7115c0a484c300de1444156814c808f066c007805d006603ec02384f1067e15f403585950886081c08d848b074608dc93080f9216e012410b80eb0d26093c095406b81f601aa023c19b001e03ec023805d07921484035c1bb0305011e068804680bb03ec068854306f6146c1e480478742407422181588067000400780fb0336025c0248133005e02840238de300ba0df401981230bc206947c5929b074607142ca85a900d63efc0da8ee504323ee2035c549058a01ac12e86d9020e04f400a821100da0d5407b8649029104f6251803080d70bb4107806b02e207fc5ff41338fa204cc11b4047801e03ec0cd80a105be)) (q (ReplayFast.packedGroup 6 0x44007857501421f42008c049006602542638049001e00cc0f4801301620e2406d80a70021004e0818117012e0b641658c0705f62faa008c1e9012e048c024803302aa40a43c3801105ea0842008c74f03d2025c0918011103e1d0c02480330206045c04b8deb0fbe2fac5f3869112f100468148787009217dc01940098a2a0e0c03d8072800b34ac01840038162000c00880210012016a001c0d3019a003c008838900560014058801d1dce3bac76d8ee300a214f40ed827d0f461e94834873b016a000c00980751dd10076066800f00220e2403c802b000a02c400e8f1d1e0e00a429e805704fa1e8c83480131e56494c0fa85c5012a2c0200ec00f0162014400e827d04ee14d429e806108663ec434e85f502d246aa00ec07d001e02c43d187a520d21cec05a85c524a600f40ed8fcb003a3f5a01ec00f01623ea47d9801d8052004e21580868023003c05880a501a603341c6809700920014015801100263fa401580050092025c058800f071a029406680d30022004c7de802b000a012404b80b1001e0e3405280cd01a60044009852f001e02c478a805104fa1eac3b0880f1f39004e00780b100263b9c7768edb0a5e014413e8ee30f56067c3b087648027003c05880131fa63c9c028807d1f5e14f40274013801e02c429780131e1a3dc4028807d04fa1e9c3d587c701623e440b3800f00e201e438a87391fae43cc7a0842f0506009c219871f01ba04a2009c52f001e01e400e803d0e72004a00ec715003900f6013852f001e02c40cf8f0700a201f413e87a30f4a1cec05980b501de07fc0ef87130c92228408b88ac803b14bc00780b1003a3cac3f28f070fd2015c250401d8a5e003c05880511e5a09f43d487ef0fca3eca009c0b11dee01f479d819f070d004605880a5001e01e41c680050056015421c813504ee1ea43f780110e2a1ce47ad8f590d2a142c2978298802302c40158005014a03340078055087209dc3d487ef026a01e40638121247e14bc87b82d11fd90016008803d036a02c421a801d0056003c06680d3000a015421c8f9d1e2a3ba4009853d00fa04344094005802200f40da801d000a00ac00780b11dfe3da402883ed0a7a1d947c1875f0f5209fc21981930dae00fc89f403d803a0044015800f016200f403891b91f7a3e747a4853d00ae012406680d31e2a3ba43b281db00fa009c3af83c10f52037471e827e807b0084008805a803b004400e80b112150076008801d016222f200ec011003a00bc0cd8005001e02c40388077051e033406982bf0082012c2e2803d01f211f402e81150d463a3202ec0050336146c03d80b101c6068c0c98b14807b00bc01e404b8a7e22fa020c2bf03ea07240b19044803b025c0088005004200ac058801d0d963afc02080cd031501060cd800f01623afc7f580771cb9007600e80051806008e1078bff08d22f9200ec011000a02c47de82011552083c5528469152100460258023001e02c400e80a500f223641c680050042010400090830e721c5429387d10456047c017804901a600442ca81d1039e0bf4382826700ba120c24582e7031e23440668193043e044c124923b1f0a10bc0068a1a80bb008402080d703110046841822b0fa2149c058838103661ddc2f4854b0021012e011800f01620074052807100f223641c680050042010410780fd04f609e410a82e50e721c5429387d10d1e0f440fb88fb01d202a40c84023801e02c400e80a500f20e34002869f012e09e411d825300461b5c066802b001e02c414a85c50a7a015c0cc875f0f5209fc21c82db07da3e0a011c00f00f21a7c035401d801e008c354807700f2001428d818500f64304017809704f200743824023816200260048092802714f416a400980121aa40114009805602c40108eb300ae14f401c800f0476094c009806905a90016010802b01620024052803900b602c42fd85f51da63b541f68e9b019202c476a800f020615d404b827900963a4c002823101fd00160588eb900263acc02b800480b702c475f4009812e040c08b80b1009200cc263805b00120174083805f0b9217d432487c1004a301a02fc0cd0162020202ec03303d2025c081811701623de408780308013016c066810301620174004816d01010176083805b009200cc066800f03d201dc03c8103022e00ac05890ad00ba047407480e700e6062c7a48e51120a19247f691e101ea02fc5bb405d819a012400781170042010405880f91b96017403982550cf21a0402f8085074a0e8c0f885ed079202bc46b405f801e036406b84950542063a02ec0491b96003c24584452366063a02dc0490066131c007807901a607a403b80970206045c010827900b6041c8b4805d115e0474039916f0832107c14e81230536017c288813b0e9e1d5c108835506b60f5440f8477250a074c0068aec80bb040c02481e9022e017422b806e80b7003c03c8103012e09e400480a30131002600780d301b2035c03b811700420104058800902b6113c07c848b083e1a040c7829d00b610240e0838d0bda02ba051c00f009200cc066802b0162117c08781d905b60fb47b48f83060a17d40b74099820607a404b8117009200c2025c0b104f63afa020c00f0162050409f80f919e1008604c80670162029404980990162019c05286a9007200ac010802383524602010c0b100ce) (q (ReplayFast.packedGroup 6 0x164085874305d6310407984a90ca210c40264003800a002c00090bb0f12207c3a182ab1a560b2c251800f0012040c08b8097191e310c0f4869b0ca21fec30f8ca3152e02246c28b6101da001c3c6800311f616540bc834107a20752006c00b0012040c0008def15261a8461f400b8012040c08b80050002025c02481e90422002c603817517ce02541ea85c30e1e0112005c097001207a410881171b6e2fac0008005012e00240f482111b6e20ec4ea8bc916f6074c0988ad3100e299a004c009012e2f9422b8009012e008c06b8009000a000404b828917b62fbc60184a907361a643a086a114da00bc46f40098012002c00282cb012e083c0d0400b8002001416582890ff604bc0068def0d42002c3c48a91005e025c008878d002500460048001000a0b2c14487fb025e00346f786a11522191c044861f01da05ec14681790556004400e80970342085415f809705ca1d746a881b9115e0d32008c005001e02c403c826501b6029c03f8016801b0a7c0024009800a0b2c1558df70012001408c8001051212a46f7800b0f0e1a641cd8c62801742ec0024009803a001415582450596000414487fb025e00247428ccb094602f45d04009800a3a141658bb518fa099c49481bd16490016004800b0092052400284a501ee0c0c10789b880170084002804902921294000802f00120a249348315008626e2004c049006500160248097006625ca000c09700920004004896d0002025c0028211032a002a004c001012e0014108800b0b2a00244ce806c801300240008097022e040c0068bf508be301a006c1030012000404b800504220b6400681e717cd00360048001012e00141088db71c6a2f82004c0090002025c0028211001616544e0882705f220748148d5d00da009c20e82b90956170c0778bd5098e42a48558ad3009a2dec5f5890f022e072471640098002025c0028211001616544e0882705f201242e1896c800b00040058097009216bc4b98009001e0014122800b0b5e00bc0008097001a20ec5ed8b8114da2f94029831d067e1d041308002801b002404b8043000211a45f54009801616bc35e8001048d001600585af0002025c5f7845f0002025c22b824517cd00060008043001616bc02480250556025c16584a3034213244478c630386172449480a703ea2c32000c00b0b2a000408b820f00420b2c0038012800300040058595000a0aac04b8049006a34ac0a686591371001600082ab012e012408180050065000600080d3001100060058595012e01240008705001a0044023826d0b46233403680138946326a006c0010026003400a40018232002c2fd8000802b002c2ca80148027003c08c800b012e012405884f50d72107c05c8039046e0d042fd870500f6049435181268013003c08c800b0b2a00dc068809700f201dc0098705003e046c2458009002a003401d8dd704ea006a00fc00f00f20464005859506fa43140068015943e038451c4013801e01e400585b30b564982000c00b0b2a00dc00780b1046e3a04000801e802309cc023400b801e0054192801101a2025c02480b1001600a425280131aaa0f6486b817f073225cc5ed84c708ae2fbc0168741063a00aa016c097009225cc81486992156300c10d8b808057025c3a085c3042200bc1228469028d004e0088015001600a407b802b094a02240a2874120520324069800f0646025c02480b112e6300c1908f9f17de041c0af81e5002500ae2528089028a1d2c4148097041e010c1088123250a2ffa014c00b0022025c5f240138232003c06983c300ca0aba005c0490052004404b800b041e004c01a4029855634ac0be400b8022007400980430042002c165812f0946134c64d40138022012400980258292189c4dc401382320aac0078015064a004404b80b10596332c0d084a30f0e132474282710e7a14445d0864b02fe03940838013089d002e11180110556025c38280210596332c00584a30f0e072481483b48043012423a400b85560b2c66584a30f0e1e244788c9b1522326481487430d5e175430e800718c602b41ee8ddb038e054c699808f0116037c0058284803b01240ab8509019500560088049001e02c40c1808901a600e400e801520c60084970912b00c6052c1328029022200940654029812e0602010c09701a202c480e800f0306034c199801d0106004400a90630e0a08dc2ad809f0112053c24989130076058410481070c3600a40104025834e0092014c097009203dc06a81488043025c02480c3042202340a1401581a202c480e800f0306034c199801d046e004400a88ef0a3615ea00ac0b1001e060c06982370072004404b92e12256018c016801503210076058800f0306034c11b809f1f164b4a009c00f068223ec1bc4011816200447c5800f0306034c11b8575017500460688049001e02c419180110c06172406b81e90066004c00e83310a8e0df40f2802106820254078809b098e107c24a91590732036c05387528043012401980130206045c04b80b103e6036c04480b70246195417a81ad0f1236ec646401d802207a402480330162180c2e480a500ce025426380210026040c08b809700920074018402181620044052800f01a2034c86b80f900e2065c03c860306460c9408b809d0702448200ec097021e27ac324813b20520d5415591308023) (ReplayFast.packedGroup 2 0x1400582cb0012040c08b8001012e0124001800708520c4425190bb0952194464f8ca111ee1e1c18180910992223c2c4801901de070c0558094800f000c0058005005e0a7c0064003801207a40008005001642ec3c3902900063e7c08482cb09460aac00481170f12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31750 : (runProg 6 (evenMask 217) (s31750,get4 s31750 0) p31750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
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
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h56 h64 h72 h76 h80 h82 h83 h88 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u29 := Z1466
  have u93 := Z1467
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s31750 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,Z7735,(R u1 Z3 1)⟩,⟨Z1212,Z5381,Z1212,Z1212⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z5748 u56 56),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u128 Z2883 128),(R Z6484 u88 88),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4396 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1474 29),Z5479,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),(R Z5835 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3045,Z6678,Z3045,Z3045⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4669 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R (R Z5562 u56 56) u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2516 113),Z6018,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u128 Z3310 128),Z7064,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z5276,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨Z1851,(R Z5659 u56 56),Z1851,Z1851⟩,⟨Z2679,Z6202,Z2679,Z2679⟩,⟨Z3589,Z7371,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1304 u81 81),(R Z5400 u106 106),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 Z2122 109),(R Z5779 u56 56),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2957,(R Z6526 u28 28),Z2957,Z2957⟩⟩,⟨⟨(R u72 Z289 72),(R Z4537 u56 56),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1497 93),Z5501,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2334 45),(R Z5851 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3087,Z6754,Z3087,Z3087⟩⟩,⟨⟨Z556,Z4724,Z556,Z556⟩,⟨Z1737,Z5580,Z1737,Z1737⟩,⟨(R u113 (R u82 Z2555 82) 113),Z6064,(R u113 (R u82 Z2555 82) 113),(R u113 (R u82 Z2555 82) 113)⟩,⟨Z3334,Z7137,Z3334,Z3334⟩⟩,⟨⟨Z999,(R Z5297 u106 106),Z999,Z999⟩,⟨(R u109 Z1905 109),(R (R Z5689 u56 56) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2763,Z6256,Z2763,Z2763⟩,⟨Z3642,(R (R Z7583 u28 28) u83 83),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4224 u103 103),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1380,Z5422,Z1380,Z1380⟩,⟨Z2206,(R Z5800 u106 106),Z2206,Z2206⟩,⟨Z2994,Z6570,Z2994,Z2994⟩⟩,⟨⟨Z340,(R Z4593 u106 106),Z340,Z340⟩,⟨(R u93 Z1533 93),(R Z5524 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2394 45),Z5868,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3181 u64 64),(R Z6833 u28 28),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5227 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1800,Z5612,Z1800,Z1800⟩,⟨(R u113 Z2603 113),Z6106,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3451,(R Z7230 u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u93 Z1088 93),Z5313,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1956,(R Z5713 u56 56),Z1956,Z1956⟩,⟨Z2783,(R (R Z6408 u28 28) u83 83),Z2783,Z2783⟩,⟨Z3697,(R (R Z7638 u28 28) u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4300 u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1412 u83 83),Z5453,(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u44 Z2253 44),(R (R Z5818 u103 103) u106 106),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3023,Z6614,Z3023,Z3023⟩⟩,⟨⟨(R u1 Z415 1),(R Z4640 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1590 93),(R Z5543 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5982 u88 88),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨(R u128 Z3294 128),Z6909,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5251 u106 106),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u44 Z1827 44),(R Z5637 u106 106),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2662,Z6150,Z2662,Z2662⟩,⟨Z3506,(R (R Z7320 u83 83) u88 88),Z3506,Z3506⟩⟩,⟨⟨Z1161,Z5342,Z1161,Z1161⟩,⟨Z1980,(R Z5732 u106 106),Z1980,Z1980⟩,⟨Z2828,(R Z6444 u83 83),Z2828,Z2828⟩,⟨Z3767,(R Z7691 u28 28),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3843,Z7770,(R u1 Z11 1)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5385,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨Z2068,Z5752,Z2068,Z2068⟩,⟨(R u49 Z2902 49),(R Z6496 u28 28),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z247,Z4445,Z247,Z247⟩,⟨(R u93 Z1485 93),(R (R Z5484 u56 56) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),(R (R Z5839 u56 56) u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3050,Z6694,Z3050,Z3050⟩⟩,⟨⟨(R u12 Z513 12),Z4681,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5566 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),Z6030,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u128 Z3314 128),(R Z7103 u83 83),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z5282,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1860,Z5667,Z1860,Z1860⟩,⟨(R u113 Z2708 113),Z6214,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3615,Z7386,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1333 u18 18) u28 28),(R Z5404 u56 56),(R (R Z1333 u18 18) u28 28),(R (R Z1333 u18 18) u28 28)⟩,⟨(R u44 Z2149 44),(R Z5783 u56 56),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2964,Z6538,Z2964,Z2964⟩⟩,⟨⟨Z314,Z4547,Z314,Z314⟩,⟨(R u29 Z1502 29),(R Z5505 u56 56),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5855,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u128 Z3096 128),Z6769,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R Z560 u76 76),Z5193,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R Z1760 u106 106),Z5584,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2575,Z6072,Z2575,Z2575⟩,⟨Z3351,Z7148,Z3351,Z3351⟩⟩,⟨⟨(R u82 Z1030 82),Z5301,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1924,(R Z5694 u56 56),Z1924,Z1924⟩,⟨Z2770,Z6264,Z2770,Z2770⟩,⟨Z3649,(R Z7589 u83 83),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4235,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1384 u28 28),(R Z5427 u56 56),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R Z2236 u108 108),Z5804,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2998 u106 106),Z6582,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z4608 u56 56),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1555 29),(R Z5528 u56 56),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2398 45),Z5872,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3209,Z6840,Z3209,Z3209⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z5231 u56 56),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R Z1814 u103 103),Z5623,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2615 113),(R Z6122 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3456,(R Z7240 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z1111,Z5322,Z1111,Z1111⟩,⟨Z1964,(R Z5718 u106 106),Z1964,Z1964⟩,⟨Z2787,(R Z6416 u83 83),Z2787,Z2787⟩,⟨Z3733,(R Z7643 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4336,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1444,Z5458,Z1444,Z1444⟩,⟨(R u44 (R u12 Z2258 12) 44),(R (R Z5822 u103 103) u106 106),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨Z3030,Z6622,Z3030,Z3030⟩⟩,⟨⟨(R u65 Z447 65),(R Z4649 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1594 93),Z5548,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2495 49),Z5990,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u128 Z3298 128),(R Z6984 u28 28),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5256,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1831,(R Z5643 u56 56),Z1831,Z1831⟩,⟨Z2667,Z6164,Z2667,Z2667⟩,⟨Z3536,(R Z7324 u83 83),Z3536,Z3536⟩⟩,⟨⟨Z1171,Z5360,Z1171,Z1171⟩,⟨Z1990,(R Z5736 u106 106),Z1990,Z1990⟩,⟨(R Z2837 u103 103),(R Z6456 u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3793,(R Z7706 u28 28),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3850,Z7789,(R u65 Z23 65)⟩,⟨(R u29 Z1267 29),Z5389,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2073,(R (R Z5761 u103 103) u106 106),Z2073,Z2073⟩,⟨(R u113 Z2927 113),(R Z6504 u28 28),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u14 Z265 14),Z4511,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1489 93),(R (R Z5490 u56 56) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),(R (R Z5843 u56 56) u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u44 Z3055 44),(R Z6720 u28 28),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u12 Z522 12),Z4699,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5570 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),Z6038,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3318,(R Z7116 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z957,(R Z5287 u103 103),Z957,Z957⟩,⟨Z1867,Z5679,Z1867,Z1867⟩,⟨(R u113 Z2726 113),Z6224,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3619,(R (R Z7570 u83 83) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3883,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z1347 82),Z5409,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2156,(R (R Z5792 u56 56) u103 103),Z2156,Z2156⟩,⟨Z2970,Z6550,Z2970,Z2970⟩⟩,⟨⟨(R Z321 u8 8),Z4553,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5512,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2363 109),(R Z5859 u56 56),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6808 u83 83),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z564,(R Z5201 u106 106),Z564,Z564⟩,⟨Z1765,Z5593,Z1765,Z1765⟩,⟨(R u49 Z2579 49),Z6084,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3359,Z7179,Z3359,Z3359⟩⟩,⟨⟨Z1042,Z5305,Z1042,Z1042⟩,⟨Z1937,Z5700,Z1937,Z1937⟩,⟨Z2775,Z6278,Z2775,Z2775⟩,⟨Z3677,(R Z7608 u83 83),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4247,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1393,Z5438,Z1393,Z1393⟩,⟨(R Z2240 u108 108),Z5810,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3005,Z6590,Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z4623 u103 103) u106 106),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u29 Z1565 29),Z5533,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),Z5958,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3234 u64 64),Z6857,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5240 u106 106),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1819,(R Z5627 u103 103),Z1819,Z1819⟩,⟨(R Z2650 u56 56),Z6130,(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3463,Z7248,Z3463,Z3463⟩⟩,⟨⟨(R u82 Z1139 82),Z5330,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1969,Z5723,Z1969,Z1969⟩,⟨Z2804,(R Z6428 u83 83),Z2804,Z2804⟩,⟨Z3741,(R Z7658 u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4356 u56 56),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1452,Z5462,Z1452,Z1452⟩,⟨(R u44 Z2263 44),(R Z5826 u103 103),(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z3034,Z6658,Z3034,Z3034⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4657 u56 56) u106 106),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5554,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2506 113),Z5998,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 Z3302 128),Z7029,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R u82 Z922 82),Z5263,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u44 Z1835 44),(R Z5647 u56 56),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2671,(R Z6186 u88 88),Z2671,Z2671⟩,⟨Z3546,(R Z7335 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R (R Z1195 u83 83) u88 88),Z5372,(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨Z2001,Z5740,Z2001,Z2001⟩,⟨(R u128 Z2868 128),(R Z6464 u88 88),(R u128 Z2868 128),(R u128 Z2868 128)⟩,⟨Z3800,(R Z7718 u28 28),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3866,Z7846,(R u65 Z30 65)⟩,⟨(R u93 Z1287 93),(R Z5396 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2083,(R Z5771 u106 106),Z2083,Z2083⟩,⟨Z2942,(R Z6516 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z277 72),(R Z4528 u106 106),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1493 93),(R Z5495 u56 56),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),(R (R Z5847 u56 56) u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3080,Z6738,Z3080,Z3080⟩⟩,⟨⟨Z550,Z4707,Z550,Z550⟩,⟨Z1733,Z5575,Z1733,Z1733⟩,⟨(R u113 Z2551 113),(R Z6056 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3323,(R Z7125 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z962,(R Z5293 u106 106),Z962,Z962⟩,⟨Z1871,(R Z5684 u103 103),Z1871,Z1871⟩,⟨Z2743,(R Z6246 u88 88),Z2743,Z2743⟩,⟨Z3635,(R (R Z7578 u28 28) u83 83),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z3946 u106 106),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1356,(R Z5413 u56 56),Z1356,Z1356⟩,⟨(R u44 Z2198 44),(R Z5796 u106 106),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2985,Z6558,Z2985,Z2985⟩⟩,⟨⟨(R u72 Z329 72),Z4572,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z5517 u56 56),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2384 45),(R Z5864 u56 56),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6821 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z5217,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1788,(R Z5604 u56 56),Z1788,Z1788⟩,⟨(R u49 Z2589 49),Z6092,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3382,(R Z7217 u83 83),Z3382,Z3382⟩⟩,⟨⟨(R u93 Z1076 93),(R Z5309 u56 56),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1945,Z5706,Z1945,Z1945⟩,⟨Z2779,Z6288,Z2779,Z2779⟩,⟨Z3689,(R (R Z7633 u28 28) u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4280,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1408 u83 83),Z5449,(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u44 Z2247 44),Z5814,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3015,Z6606,Z3015,Z3015⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z4632 u103 103),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u29 Z1569 29),Z5539,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2470 80),Z5966,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3263,Z6876,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z755 80),Z5244,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u44 Z1823 44),(R Z5632 u106 106),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2654 u56 56),Z6138,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3498,Z7266,Z3498,Z3498⟩⟩,⟨⟨Z1149,Z5334,Z1149,Z1149⟩,⟨Z1974,(R Z5727 u103 103),Z1974,Z1974⟩,⟨Z2817,(R Z6436 u83 83),Z2817,Z2817⟩,⟨Z3762,(R Z7674 u88 88),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4384,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1464 u76 76),(R Z5474 u106 106),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2313 109),(R Z5831 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3041,Z6666,Z3041,Z3041⟩⟩,⟨⟨(R u14 Z478 14),(R Z4663 u106 106),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5558,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2511 113),Z6010,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 Z3306 128),(R Z7055 u83 83),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u82 Z926 82),Z5271,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1845,Z5653,Z1845,Z1845⟩,⟨Z2675,Z6194,Z2675,Z2675⟩,⟨Z3564,(R Z7345 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R Z1199 u83 83) u88 88),Z5376,(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨Z2032,Z5744,Z2032,Z2032⟩,⟨(R u128 Z2874 128),(R Z6476 u88 88),(R u128 Z2874 128),(R u128 Z2874 128)⟩,⟨Z3816,(R Z7727 u28 28),Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,Z7742,(R u1 Z4 1)⟩,⟨(R Z1223 u56 56),(R Z5382 u103 103),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5749 u56 56),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R Z2889 u88 88),(R Z6486 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u65 Z232 65),Z4401,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1477 29),Z5480,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),(R Z5836 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3046,Z6680,Z3046,Z3046⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4671 u106 106),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1659,(R Z5563 u103 103),Z1659,Z1659⟩,⟨(R u113 Z2518 113),Z6020,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u128 Z3311 128),Z7066,(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨(R u82 (R Z931 u81 81) 82),(R Z5278 u106 106),(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1854,Z5660,Z1854,Z1854⟩,⟨Z2680,Z6204,Z2680,Z2680⟩,⟨Z3591,Z7373,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1307,(R Z5401 u106 106),Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z5780,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2958,(R Z6528 u28 28),Z2958,Z2958⟩⟩,⟨⟨Z292,(R Z4539 u56 56),Z292,Z292⟩,⟨(R u93 Z1498 93),Z5502,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2335 45),(R Z5852 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3089 128),Z6755,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z557,Z4728,Z557,Z557⟩,⟨Z1750,(R Z5581 u56 56),Z1750,Z1750⟩,⟨(R u113 Z2556 113),Z6066,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3335,Z7139,Z3335,Z3335⟩⟩,⟨⟨Z1008,Z5298,Z1008,Z1008⟩,⟨(R u109 Z1906 109),(R Z5690 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2764,Z6258,Z2764,Z2764⟩,⟨Z3644,(R (R Z7584 u28 28) u83 83),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,(R Z4225 u106 106),Z88,Z88⟩,⟨(R Z1381 u28 28),(R Z5423 u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2209,(R Z5801 u106 106),Z2209,Z2209⟩,⟨(R Z2995 u106 106),Z6572,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z343,(R Z4596 u106 106),Z343,Z343⟩,⟨(R u93 Z1535 93),(R Z5525 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),(R Z5869 u56 56),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3182 u64 64),(R Z6834 u28 28),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z5228 u106 106),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1801,(R Z5617 u103 103),Z1801,Z1801⟩,⟨(R u113 Z2604 113),Z6108,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3452,(R Z7235 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R Z1091 u81 81),Z5317,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1957,Z5714,Z1957,Z1957⟩,⟨Z2784,(R Z6410 u83 83),Z2784,Z2784⟩,⟨Z3704,(R (R Z7639 u28 28) u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4304,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1440,Z5455,Z1440,Z1440⟩,⟨(R u44 Z2254 44),(R (R (R Z5819 u56 56) u103 103) u106 106),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3026,Z6616,Z3026,Z3026⟩⟩,⟨⟨(R u65 Z434 65),(R Z4644 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1591 93),(R Z5544 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),(R Z5984 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3295 128),(R Z6963 u83 83),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5252,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1828,(R Z5639 u56 56),Z1828,Z1828⟩,⟨Z2663,Z6154,Z2663,Z2663⟩,⟨Z3512,(R (R Z7321 u28 28) u83 83),Z3512,Z3512⟩⟩,⟨⟨Z1167,Z5343,Z1167,Z1167⟩,⟨Z1983,(R Z5733 u106 106),Z1983,Z1983⟩,⟨Z2831,(R (R Z6450 u28 28) u88 88),Z2831,Z2831⟩,⟨Z3771,(R Z7697 u28 28),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3845,Z7773,(R u1 Z18 1)⟩,⟨Z1254,(R Z5386 u56 56),Z1254,Z1254⟩,⟨(R u72 Z2069 72),(R Z5753 u103 103),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u49 Z2907 49),(R Z6498 u28 28),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u14 Z255 14),Z4449,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1486 93),(R Z5485 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),(R Z5840 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3051,Z6696,Z3051,Z3051⟩⟩,⟨⟨(R u12 Z517 12),Z4688,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5567 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6032,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u128 Z3315 128),(R (R Z7107 u28 28) u88 88),(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩,⟨⟨Z941,Z5283,Z941,Z941⟩,⟨Z1863,Z5675,Z1863,Z1863⟩,⟨(R u113 Z2714 113),Z6216,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3616,Z7390,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z1335 82),Z5405,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨(R u44 Z2150 44),Z5787,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2965,Z6540,Z2965,Z2965⟩⟩,⟨⟨Z315,Z4548,Z315,Z315⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5506,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5856,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3102 u108 108),Z6771,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z561 u76 76),Z5197,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1761,Z5585,Z1761,Z1761⟩,⟨(R u49 Z2576 49),Z6078,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3352,Z7149,Z3352,Z3352⟩⟩,⟨⟨(R u82 Z1031 82),Z5302,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1931,Z5695,Z1931,Z1931⟩,⟨Z2772,Z6270,Z2772,Z2772⟩,⟨Z3651,(R Z7591 u83 83),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4236,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1385 u28 28),Z5429,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R Z2237 u108 108),(R Z5807 u56 56),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2999,Z6584,Z2999,Z2999⟩⟩,⟨⟨(R u72 Z383 72),Z4609,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1556 29),Z5529,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),Z5935,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3211,Z6842,Z3211,Z3211⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5234,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1815,Z5624,Z1815,Z1815⟩,⟨(R Z2626 u83 83),(R Z6124 u88 88),(R Z2626 u83 83),(R Z2626 u83 83)⟩,⟨Z3458,(R Z7242 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z1119,(R Z5323 u56 56),Z1119,Z1119⟩,⟨Z1966,Z5720,Z1966,Z1966⟩,⟨Z2801,(R Z6418 u83 83),Z2801,Z2801⟩,⟨Z3735,(R Z7644 u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4340 u103 103),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1446,Z5459,Z1446,Z1446⟩,⟨(R u44 (R u12 Z2260 12) 44),(R Z5823 u103 103),(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨Z3031,Z6624,Z3031,Z3031⟩⟩,⟨⟨Z455,(R Z4652 u106 106),Z455,Z455⟩,⟨(R u93 Z1595 93),(R Z5551 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2496 49),Z5992,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 Z3299 128),Z6993,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5257,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u44 Z1832 44),Z5644,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2668,Z6170,Z2668,Z2668⟩,⟨Z3540,(R Z7328 u83 83),Z3540,Z3540⟩⟩,⟨⟨Z1172,Z5363,Z1172,Z1172⟩,⟨Z1993,(R Z5737 u106 106),Z1993,Z1993⟩,⟨(R Z2838 u103 103),(R Z6458 u88 88),(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3794,(R Z7708 u28 28),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,Z7810,(R u65 Z25 65)⟩,⟨Z1278,(R Z5392 u103 103),Z1278,Z1278⟩,⟨(R u72 Z2074 72),(R Z5768 u106 106),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u113 Z2933 113),(R Z6510 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u14 Z267 14),Z4516,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1490 93),(R Z5491 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R Z5844 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u44 Z3060 44),Z6723,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z524,Z4700,Z524,Z524⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5571 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6050 u83 83),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3319,(R Z7119 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z958,(R (R Z5288 u56 56) u103 103),Z958,Z958⟩,⟨(R Z1868 u108 108),(R Z5681 u103 103),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2731,Z6228,Z2731,Z2731⟩,⟨Z3620,(R (R Z7572 u83 83) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3884,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1348 82),Z5410,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2189,(R Z5793 u103 103),Z2189,Z2189⟩,⟨Z2973,Z6552,Z2973,Z2973⟩⟩,⟨⟨(R Z322 u8 8),Z4556,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u29 Z1507 29),(R Z5514 u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2381 u78 78) u106 106),Z5860,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6810 u83 83),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u12 Z567 12),Z5203,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1770,(R Z5601 u106 106),Z1770,Z1770⟩,⟨(R u49 Z2586 49),Z6086,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3373,Z7180,Z3373,Z3373⟩⟩,⟨⟨(R u29 Z1044 29),Z5306,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1940,Z5701,Z1940,Z1940⟩,⟨Z2776,Z6280,Z2776,Z2776⟩,⟨Z3680,(R Z7609 u83 83),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4251,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1396,(R Z5439 u56 56),Z1396,Z1396⟩,⟨Z2241,(R Z5811 u56 56),Z2241,Z2241⟩,⟨Z3006,Z6592,Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4624 u103 103) u106 106),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1566 29),(R Z5535 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),Z5960,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3235 u64 64),Z6858,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5241,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u44 Z1820 44),(R (R Z5628 u56 56) u103 103),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2651 u56 56),Z6132,(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3464,Z7249,Z3464,Z3464⟩⟩,⟨⟨(R u82 Z1140 82),Z5331,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1971,Z5724,Z1971,Z1971⟩,⟨Z2807,(R Z6430 u83 83),Z2807,Z2807⟩,⟨Z3756,(R Z7661 u88 88),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z177,Z4377,Z177,Z177⟩,⟨Z1454,Z5464,Z1454,Z1454⟩,⟨(R u45 Z2297 45),(R (R Z5828 u56 56) u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3035,Z6660,Z3035,Z3035⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R (R Z4659 u56 56) u106 106),(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5555 u56 56),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2507 113),Z6000,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 Z3303 128),Z7037,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨(R u82 Z923 82),(R Z5264 u56 56),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u44 Z1836 44),(R Z5648 u56 56),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2672,(R Z6188 u88 88),Z2672,Z2672⟩,⟨Z3547,(R Z7339 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R (R Z1196 u83 83) u88 88),Z5373,(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨Z2003,Z5741,Z2003,Z2003⟩,⟨Z2869,(R Z6470 u88 88),Z2869,Z2869⟩,⟨Z3806,(R Z7720 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1292 93),(R Z5397 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2084 45),(R Z5772 u106 106),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2946,(R Z6518 u28 28),Z2946,Z2946⟩⟩,⟨⟨Z283,Z4529,Z283,Z283⟩,⟨(R u93 Z1494 93),Z5496,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2331 45),(R (R Z5848 u56 56) u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3082,Z6740,Z3082,Z3082⟩⟩,⟨⟨Z551,Z4708,Z551,Z551⟩,⟨Z1734,(R Z5577 u56 56),Z1734,Z1734⟩,⟨(R u113 (R u82 Z2552 82) 113),(R Z6058 u28 28),(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,⟨Z3325,Z7128,Z3325,Z3325⟩⟩,⟨⟨Z989,(R (R Z5294 u56 56) u106 106),Z989,Z989⟩,⟨(R u45 Z1873 45),(R Z5685 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2751,(R Z6248 u88 88),Z2751,Z2751⟩,⟨Z3637,(R (R Z7579 u28 28) u83 83),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4196,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1360,(R Z5414 u56 56),Z1360,Z1360⟩,⟨(R u44 Z2199 44),(R Z5797 u106 106),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2987,Z6560,Z2987,Z2987⟩⟩,⟨⟨(R u72 Z331 72),(R Z4576 u56 56),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1527 93),Z5520,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),(R Z5865 u56 56),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6829 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z5218 u56 56),(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨Z1789,Z5605,Z1789,Z1789⟩,⟨(R u49 Z2590 49),Z6094,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3385,(R Z7219 u83 83),Z3385,Z3385⟩⟩,⟨⟨(R u93 Z1077 93),Z5310,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1947,Z5707,Z1947,Z1947⟩,⟨Z2780,(R (R Z6402 u83 83) u88 88),Z2780,Z2780⟩,⟨Z3690,(R (R Z7634 u28 28) u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4284 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1409,(R Z5450 u56 56),Z1409,Z1409⟩,⟨(R u44 (R u12 Z2249 12) 44),Z5815,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3017,Z6608,Z3017,Z3017⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4636 u56 56) u103 103),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1580 93),Z5540,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z5968,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨(R u128 Z3291 128),Z6893,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u80 Z757 80),Z5245,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1824,(R Z5633 u106 106),Z1824,Z1824⟩,⟨Z2659,Z6140,Z2659,Z2659⟩,⟨Z3500,Z7269,Z3500,Z3500⟩⟩,⟨⟨Z1154,Z5335,Z1154,Z1154⟩,⟨Z1975,(R (R Z5728 u56 56) u103 103),Z1975,Z1975⟩,⟨Z2818,(R Z6438 u83 83),Z2818,Z2818⟩,⟨Z3763,(R Z7680 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4388,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1465 u76 76),Z5476,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2314 109),(R (R Z5832 u56 56) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3042,Z6668,Z3042,Z3042⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4664 u106 106),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5559 u103 103) u106 106),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),Z6012,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u128 Z3307 128),(R Z7056 u88 88),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R u82 Z927 82),Z5272,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1847,(R Z5656 u106 106),Z1847,Z1847⟩,⟨Z2676,Z6196,Z2676,Z2676⟩,⟨Z3566,(R Z7351 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z1202,Z5377,Z1202,Z1202⟩,⟨Z2035,Z5745,Z2035,Z2035⟩,⟨(R u128 Z2877 128),(R Z6478 u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩,⟨Z3817,(R Z7728 u28 28),Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,Z7745,(R u1 Z6 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5383 u106 106),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R Z2056 u8 8) u56 56),Z5750,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u49 Z2895 49),(R Z6488 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4404,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5481 u103 103) u106 106),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2319 109),(R Z5837 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3047,Z6690,Z3047,Z3047⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4672 u106 106),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5564 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6022,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨(R u128 Z3312 128),(R (R Z7095 u83 83) u88 88),(R u128 Z3312 128),(R u128 Z3312 128)⟩⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z5280,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1856,(R Z5665 u106 106),Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z6210,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3613,Z7374,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1328 u18 18) u28 28),(R Z5402 u106 106),(R (R Z1328 u18 18) u28 28),(R (R Z1328 u18 18) u28 28)⟩,⟨(R Z2133 u106 106),Z5781,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2959,Z6534,Z2959,Z2959⟩⟩,⟨⟨(R Z298 u78 78),Z4543,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1499 93),(R Z5503 u56 56),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5853 u56 56),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u128 Z3091 128),Z6756,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨Z558,Z4731,Z558,Z558⟩,⟨Z1751,(R Z5582 u56 56),Z1751,Z1751⟩,⟨(R u113 (R u82 Z2557 82) 113),Z6068,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,⟨Z3337,Z7143,Z3337,Z3337⟩⟩,⟨⟨(R (R Z1010 u18 18) u28 28),(R Z5299 u56 56),(R (R Z1010 u18 18) u28 28),(R (R Z1010 u18 18) u28 28)⟩,⟨(R u109 Z1917 109),(R Z5692 u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2768,Z6260,Z2768,Z2768⟩,⟨Z3645,(R (R Z7585 u28 28) u83 83),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4227 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1382 u28 28),Z5425,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2231,Z5802,Z2231,Z2231⟩,⟨(R Z2996 u106 106),Z6578,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R Z352 u103 103),Z4600,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1553,Z5526,Z1553,Z1553⟩,⟨(R u45 Z2396 45),(R Z5870 u56 56),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 Z3195 128),(R Z6835 u28 28),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5229,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R Z1812 u103 103),Z5620,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2612 113),(R Z6118 u83 83),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3454,(R Z7238 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z1095,Z5318,Z1095,Z1095⟩,⟨Z1962,Z5715,Z1962,Z1962⟩,⟨Z2785,(R Z6412 u83 83),Z2785,Z2785⟩,⟨Z3706,(R (R Z7640 u28 28) u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4313,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1441,(R Z5456 u103 103),Z1441,Z1441⟩,⟨(R u44 (R u12 Z2255 12) 44),(R (R Z5820 u103 103) u106 106),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3028,Z6618,Z3028,Z3028⟩⟩,⟨⟨(R u65 Z441 65),(R Z4647 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1592 93),Z5546,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2491 49),(R Z5986 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 Z3296 128),(R (R Z6971 u28 28) u88 88),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z5253,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u44 Z1829 44),Z5640,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2664,Z6156,Z2664,Z2664⟩,⟨Z3524,(R Z7322 u83 83),Z3524,Z3524⟩⟩,⟨⟨Z1169,Z5358,Z1169,Z1169⟩,⟨Z1984,(R (R Z5734 u56 56) u106 106),Z1984,Z1984⟩,⟨(R Z2834 u103 103),(R (R Z6452 u28 28) u88 88),(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3773,(R Z7701 u28 28),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3847,Z7774,(R u65 Z19 65)⟩,⟨(R u29 Z1255 29),Z5387,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u72 Z2071 72),(R Z5754 u106 106),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u49 Z2908 49),(R Z6500 u28 28),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u14 Z256 14),Z4452,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u93 Z1487 93),(R Z5487 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),(R Z5841 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3052,Z6702,Z3052,Z3052⟩⟩,⟨⟨(R u12 Z518 12),(R Z4695 u56 56),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5568 u56 56) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2525 49),Z6034,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u128 Z3316 128),(R Z7110 u88 88),(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨Z953,(R (R Z5285 u103 103) u106 106),Z953,Z953⟩,⟨(R Z1865 u108 108),Z5677,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2719 113),Z6218,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3617,(R (R (R Z7567 u28 28) u83 83) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z61 u18 18),Z3881,(R Z61 u18 18),(R Z61 u18 18)⟩,⟨(R u82 Z1342 82),Z5406,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨(R u44 Z2151 44),(R (R Z5789 u103 103) u106 106),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2967,Z6546,Z2967,Z2967⟩⟩,⟨⟨Z318,Z4549,Z318,Z318⟩,⟨(R u29 Z1504 29),Z5507,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2357 109),(R Z5857 u56 56),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3105,(R (R Z6806 u83 83) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R Z562 u76 76),Z5198,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1762 u106 106),Z5586,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2577 49),Z6080,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3353,Z7165,Z3353,Z3353⟩⟩,⟨⟨Z1035,(R Z5303 u56 56),Z1035,Z1035⟩,⟨Z1934,(R Z5698 u56 56),Z1934,Z1934⟩,⟨Z2773,Z6272,Z2773,Z2773⟩,⟨Z3672,(R Z7597 u83 83),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4240 u56 56),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1390,Z5430,Z1390,Z1390⟩,⟨(R Z2238 u108 108),Z5808,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3000,Z6586,Z3000,Z3000⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4612,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 Z1557 29),Z5530,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2411 109),Z5954,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3232 u64 64),Z6848,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z724,Z5235,Z724,Z724⟩,⟨(R Z1817 u103 103),(R (R Z5625 u103 103) u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2628,(R Z6126 u28 28),Z2628,Z2628⟩,⟨Z3460,(R Z7243 u28 28),Z3460,Z3460⟩⟩,⟨⟨(R u82 Z1127 82),Z5327,(R u82 Z1127 82),(R u82 Z1127 82)⟩,⟨Z1967,(R Z5721 u56 56),Z1967,Z1967⟩,⟨Z2802,(R Z6420 u83 83),Z2802,Z2802⟩,⟨Z3738,(R Z7652 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4349,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1448,(R Z5460 u56 56),Z1448,Z1448⟩,⟨(R u44 (R u12 Z2261 12) 44),(R (R Z5824 u56 56) u103 103),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3032,Z6654,Z3032,Z3032⟩⟩,⟨⟨Z459,(R Z4655 u106 106),Z459,Z459⟩,⟨Z1604,(R Z5552 u106 106),Z1604,Z1604⟩,⟨(R u49 Z2497 49),Z5994,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u128 Z3300 128),Z7010,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u82 Z920 82),(R Z5261 u106 106),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u44 Z1833 44),Z5645,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2669,(R Z6182 u83 83),Z2669,Z2669⟩,⟨Z3542,(R (R Z7332 u28 28) u88 88),Z3542,Z3542⟩⟩,⟨⟨Z1173,(R Z5365 u103 103),Z1173,Z1173⟩,⟨Z1996,Z5738,Z1996,Z1996⟩,⟨(R Z2839 u103 103),(R Z6460 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3795,(R Z7709 u28 28),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3855,Z7835,(R u65 Z27 65)⟩,⟨(R u93 Z1281 93),(R (R Z5393 u56 56) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u72 Z2075 72),(R Z5769 u106 106),(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨(R u113 Z2934 113),(R Z6512 u28 28),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z270 u8 8),(R Z4524 u103 103),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1491 93),(R Z5492 u106 106),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),(R Z5845 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u44 Z3066 44),(R Z6735 u83 83),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z528,Z4703,Z528,Z528⟩,⟨Z1712,(R Z5573 u56 56),Z1712,Z1712⟩,⟨(R u113 Z2549 113),(R Z6052 u83 83),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3320,(R Z7120 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z959,(R Z5289 u103 103),Z959,Z959⟩,⟨(R Z1869 u108 108),(R Z5682 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2734,(R Z6242 u83 83),Z2734,Z2734⟩,⟨Z3632,(R (R Z7575 u83 83) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1349,Z5411,Z1349,Z1349⟩,⟨(R u44 Z2191 44),(R Z5794 u103 103),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2976,Z6554,Z2976,Z2976⟩⟩,⟨⟨(R Z323 u8 8),(R Z4561 u106 106),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5515,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2382,Z5861,Z2382,Z2382⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6814 u83 83),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z5204 u56 56),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1784,Z5602,Z1784,Z1784⟩,⟨(R u49 Z2587 49),Z6088,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3375,Z7182,Z3375,Z3375⟩⟩,⟨⟨Z1065,(R Z5307 u56 56),Z1065,Z1065⟩,⟨Z1941,(R Z5703 u56 56),Z1941,Z1941⟩,⟨Z2777,Z6282,Z2777,Z2777⟩,⟨Z3682,(R Z7610 u83 83),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4260,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1405,Z5441,Z1405,Z1405⟩,⟨(R u44 Z2245 44),(R Z5812 u56 56),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3009,Z6594,Z3009,Z3009⟩⟩,⟨⟨(R u72 Z392 72),(R Z4628 u103 103),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 Z1567 29),Z5537,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z5962,Z2435,Z2435⟩,⟨Z3237,Z6859,Z3237,Z3237⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5242,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1821,(R Z5629 u103 103),Z1821,Z1821⟩,⟨Z2652,Z6134,Z2652,Z2652⟩,⟨Z3465,Z7252,Z3465,Z3465⟩⟩,⟨⟨(R Z1145 u88 88),(R Z5332 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1972,(R (R Z5725 u103 103) u106 106),Z1972,Z1972⟩,⟨(R Z2810 u56 56),(R Z6432 u83 83),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3758,(R Z7663 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4381,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1460 u76 76),Z5468,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2299 45),(R Z5829 u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3037,Z6662,Z3037,Z3037⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),(R (R Z4660 u56 56) u106 106),(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5556,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),Z6006,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 Z3304 128),(R Z7042 u28 28),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u82 Z924 82),Z5265,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1837,Z5651,Z1837,Z1837⟩,⟨Z2673,(R Z6190 u28 28),Z2673,Z2673⟩,⟨Z3559,(R Z7341 u88 88),Z3559,Z3559⟩⟩,⟨⟨(R (R Z1197 u83 83) u88 88),(R Z5374 u103 103),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨Z2030,Z5742,Z2030,Z2030⟩,⟨(R u128 Z2871 128),(R Z6472 u88 88),(R u128 Z2871 128),(R u128 Z2871 128)⟩,⟨Z3811,(R Z7721 u28 28),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3873,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u93 Z1293 93),(R Z5398 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2107,(R Z5773 u106 106),Z2107,Z2107⟩,⟨Z2947,(R Z6520 u28 28),Z2947,Z2947⟩⟩,⟨⟨(R u72 Z285 72),Z4535,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1495 93),(R Z5499 u56 56),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2332 45),(R (R Z5849 u56 56) u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3083 128),Z6742,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z554,(R Z4712 u56 56),Z554,Z554⟩,⟨Z1735,Z5578,Z1735,Z1735⟩,⟨(R u113 Z2553 113),(R Z6060 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3326,Z7129,Z3326,Z3326⟩⟩,⟨⟨Z995,(R Z5295 u106 106),Z995,Z995⟩,⟨(R u45 Z1885 45),(R Z5686 u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2754,(R Z6250 u28 28),Z2754,Z2754⟩,⟨Z3639,(R (R Z7580 u28 28) u83 83),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4211,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1374,Z5416,Z1374,Z1374⟩,⟨Z2203,(R (R Z5798 u56 56) u106 106),Z2203,Z2203⟩,⟨Z2990,Z6562,Z2990,Z2990⟩⟩,⟨⟨(R u72 Z332 72),Z4584,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1528 93),Z5522,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),Z5866,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3158,(R Z6830 u28 28),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5219,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1791,Z5608,Z1791,Z1791⟩,⟨(R u49 Z2591 49),Z6096,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3390,(R Z7224 u83 83),Z3390,Z3390⟩⟩,⟨⟨(R u93 Z1082 93),Z5311,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,(R Z5710 u106 106),Z1948,Z1948⟩,⟨Z2781,(R (R Z6404 u83 83) u88 88),Z2781,Z2781⟩,⟨Z3691,(R (R Z7635 u28 28) u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4288 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1410 u83 83),Z5451,(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u44 (R u12 Z2251 12) 44),Z5816,(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3018,Z6610,Z3018,Z3018⟩⟩,⟨⟨Z406,(R Z4637 u103 103),Z406,Z406⟩,⟨(R u93 Z1581 93),Z5541,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2476 80),(R Z5978 u83 83),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u128 Z3292 128),(R Z6906 u28 28),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z776,Z5247,Z776,Z776⟩,⟨Z1825,(R (R Z5634 u56 56) u106 106),Z1825,Z1825⟩,⟨Z2660,Z6146,Z2660,Z2660⟩,⟨Z3501,Z7280,Z3501,Z3501⟩⟩,⟨⟨Z1155,(R Z5336 u56 56),Z1155,Z1155⟩,⟨Z1976,(R Z5729 u103 103),Z1976,Z1976⟩,⟨Z2820,(R Z6440 u83 83),Z2820,Z2820⟩,⟨Z3764,(R Z7688 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4392 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1468 29),(R Z5477 u56 56),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),(R (R Z5833 u56 56) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3043,Z6674,Z3043,Z3043⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4667 u106 106),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u128 Z1639 128),(R Z5560 u103 103),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2513 113),Z6014,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u128 Z3308 128),Z7059,(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨(R u82 Z928 82),(R Z5273 u56 56),(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1848,Z5657,Z1848,Z1848⟩,⟨Z2677,Z6198,Z2677,Z2677⟩,⟨Z3572,Z7362,Z3572,Z3572⟩⟩,⟨⟨Z1203,(R Z5378 u56 56),Z1203,Z1203⟩,⟨(R Z2051 u56 56),Z5746,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2878,(R Z6480 u88 88),Z2878,Z2878⟩,⟨Z3818,(R Z7730 u28 28),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3842,Z7761,(R u1 Z8 1)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5384,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2067,Z5751,Z2067,Z2067⟩,⟨(R u49 Z2901 49),(R Z6494 u28 28),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z244,(R Z4408 u56 56),Z244,Z244⟩,⟨(R u93 Z1484 93),(R Z5483 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),(R Z5838 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3048,Z6692,Z3048,Z3048⟩⟩,⟨⟨Z512,(R Z4680 u56 56),Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5565 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,Z6024,Z2522,Z2522⟩,⟨(R u128 Z3313 128),(R Z7099 u83 83),(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨(R u82 (R Z933 u81 81) 82),(R Z5281 u56 56),(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1857,Z5666,Z1857,Z1857⟩,⟨Z2705,Z6212,Z2705,Z2705⟩,⟨Z3614,Z7375,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1330 u28 28),Z5403,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2146,Z5782,Z2146,Z2146⟩,⟨Z2962,Z6536,Z2962,Z2962⟩⟩,⟨⟨Z300,Z4544,Z300,Z300⟩,⟨(R u29 Z1501 29),(R Z5504 u56 56),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2337 45),Z5854,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3093,(R Z6768 u28 28),Z3093,Z3093⟩⟩,⟨⟨(R Z559 u76 76),Z4732,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R Z1759 u106 106),(R Z5583 u56 56),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 (R u82 Z2558 82) 113),Z6070,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,⟨Z3339,Z7146,Z3339,Z3339⟩⟩,⟨⟨(R u82 Z1029 82),Z5300,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R Z1920 u103 103),Z5693,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,Z6262,Z2769,Z2769⟩,⟨Z3647,(R Z7588 u83 83),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4228 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1383 u28 28),Z5426,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2235,(R Z5803 u56 56),Z2235,Z2235⟩,⟨(R Z2997 u106 106),Z6580,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u72 Z380 72),Z4604,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1554 29),Z5527,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2397 45),(R Z5871 u56 56),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 Z3198 128),Z6839,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z5230,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R Z1813 u103 103),Z5622,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2613 113),(R Z6120 u83 83),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3455,(R Z7239 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z1105,(R Z5319 u103 103),Z1105,Z1105⟩,⟨Z1963,(R Z5717 u103 103),Z1963,Z1963⟩,⟨Z2786,(R Z6414 u83 83),Z2786,Z2786⟩,⟨Z3729,(R (R Z7641 u28 28) u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z141,Z4316,Z141,Z141⟩,⟨Z1443,(R Z5457 u106 106),Z1443,Z1443⟩,⟨(R u44 (R u12 Z2257 12) 44),(R (R Z5821 u103 103) u106 106),(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨Z3029,Z6620,Z3029,Z3029⟩⟩,⟨⟨(R u65 Z446 65),(R Z4648 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1593 93),(R Z5547 u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2494 49),(R Z5988 u28 28),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u128 Z3297 128),(R Z6974 u88 88),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5254 u56 56),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1830,Z5641,Z1830,Z1830⟩,⟨Z2666,Z6158,Z2666,Z2666⟩,⟨Z3531,(R Z7323 u83 83),Z3531,Z3531⟩⟩,⟨⟨Z1170,(R Z5359 u56 56),Z1170,Z1170⟩,⟨Z1987,(R Z5735 u106 106),Z1987,Z1987⟩,⟨(R Z2836 u103 103),(R Z6454 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3774,(R Z7703 u28 28),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3848,Z7785,(R u65 Z21 65)⟩,⟨(R u29 Z1266 29),Z5388,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u72 Z2072 72),(R Z5757 u56 56),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨(R u113 Z2921 113),(R Z6502 u28 28),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z264 14),Z4467,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1488 93),(R Z5489 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),(R Z5842 u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3054,Z6704,Z3054,Z3054⟩⟩,⟨⟨(R u12 Z519 12),(R Z4696 u56 56),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5569 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),Z6036,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3317,(R Z7114 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z954,(R Z5286 u103 103),Z954,Z954⟩,⟨(R Z1866 u108 108),Z5678,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2720 113),Z6220,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3618,(R (R Z7568 u83 83) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3882,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z1344 82),(R Z5408 u56 56),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u44 Z2152 44),(R Z5791 u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2968,Z6548,Z2968,Z2968⟩⟩,⟨⟨Z320,Z4551,Z320,Z320⟩,⟨(R u29 Z1505 29),Z5508,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2358 109),(R Z5858 u56 56),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6807 u28 28) u83 83),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z563 u76 76),Z5199,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R Z1763 u106 106),Z5592,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2578 49),Z6082,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3357,(R Z7177 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R (R Z1040 u83 83) u88 88),Z5304,(R (R Z1040 u83 83) u88 88),(R (R Z1040 u83 83) u88 88)⟩,⟨Z1936,Z5699,Z1936,Z1936⟩,⟨Z2774,Z6274,Z2774,Z2774⟩,⟨Z3675,(R Z7606 u83 83),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4243,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1392,Z5434,Z1392,Z1392⟩,⟨(R Z2239 u108 108),Z5809,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3004,Z6588,Z3004,Z3004⟩⟩,⟨⟨(R u72 Z386 72),Z4620,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u29 Z1564 29),Z5531,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2420 109),Z5956,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3233 u64 64),Z6850,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z5238,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨Z1818,(R Z5626 u103 103),Z1818,Z1818⟩,⟨(R Z2649 u56 56),(R Z6128 u28 28),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3462,(R Z7244 u28 28),Z3462,Z3462⟩⟩,⟨⟨(R u82 Z1128 82),Z5329,(R u82 Z1128 82),(R u82 Z1128 82)⟩,⟨Z1968,Z5722,Z1968,Z1968⟩,⟨Z2803,(R Z6426 u83 83),Z2803,Z2803⟩,⟨Z3739,(R Z7656 u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4352,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1450,Z5461,Z1450,Z1450⟩,⟨(R u44 (R u12 Z2262 12) 44),(R Z5825 u103 103),(R u44 (R u12 Z2262 12) 44),(R u44 (R u12 Z2262 12) 44)⟩,⟨Z3033,Z6656,Z3033,Z3033⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),(R Z4656 u106 106),(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1606,Z5553,Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z5996,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 Z3301 128),Z7013,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨(R u82 Z921 82),Z5262,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1834,Z5646,Z1834,Z1834⟩,⟨Z2670,(R Z6184 u83 83),Z2670,Z2670⟩,⟨Z3545,(R Z7334 u88 88),Z3545,Z3545⟩⟩,⟨⟨Z1174,Z5368,Z1174,Z1174⟩,⟨Z1998,(R Z5739 u56 56),Z1998,Z1998⟩,⟨Z2867,(R Z6462 u88 88),Z2867,Z2867⟩,⟨Z3799,(R Z7710 u28 28),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,Z7844,(R u65 Z28 65)⟩,⟨(R u93 Z1286 93),(R Z5394 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u72 Z2076 72),(R (R Z5770 u56 56) u106 106),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u113 Z2939 113),(R Z6514 u28 28),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4527 u106 106),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1492 93),(R Z5493 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2329,(R Z5846 u106 106),Z2329,Z2329⟩,⟨(R u128 Z3079 128),(R Z6736 u88 88),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z531,Z4704,Z531,Z531⟩,⟨Z1723,Z5574,Z1723,Z1723⟩,⟨(R u113 Z2550 113),(R Z6054 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3321,(R Z7124 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z960,(R Z5291 u103 103),Z960,Z960⟩,⟨(R Z1870 u108 108),(R (R Z5683 u56 56) u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2742,(R Z6244 u83 83),Z2742,Z2742⟩,⟨Z3633,(R (R Z7576 u83 83) u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1353 82),(R Z5412 u56 56),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u44 Z2197 44),(R Z5795 u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2979,Z6556,Z2979,Z2979⟩⟩,⟨⟨(R u72 Z328 72),(R Z4564 u106 106),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1509 29),Z5516,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),(R Z5863 u56 56),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6818 u28 28) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z5215 u106 106),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨Z1787,Z5603,Z1787,Z1787⟩,⟨(R u49 Z2588 49),Z6090,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3380,(R (R Z7215 u83 83) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5308 u56 56),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1943,Z5705,Z1943,Z1943⟩,⟨Z2778,Z6286,Z2778,Z2778⟩,⟨Z3684,(R Z7625 u83 83),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4276,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1407 u83 83),Z5445,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z5813 u56 56),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3012,Z6596,Z3012,Z3012⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z4631 u103 103),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u29 Z1568 29),(R Z5538 u56 56),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5964,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 Z3242 128),Z6861,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z750 u13 13),(R Z5243 u56 56),(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1822,(R Z5631 u103 103),Z1822,Z1822⟩,⟨(R Z2653 u56 56),Z6136,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3467,Z7257,Z3467,Z3467⟩⟩,⟨⟨Z1148,(R Z5333 u106 106),Z1148,Z1148⟩,⟨Z1973,(R Z5726 u103 103),Z1973,Z1973⟩,⟨Z2815,(R Z6434 u83 83),Z2815,Z2815⟩,⟨Z3759,(R Z7664 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4383,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1462 u76 76),(R Z5473 u103 103),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5830 u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3038,Z6664,Z3038,Z3038⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4661 u106 106),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5557,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z6008,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 Z3305 128),Z7045,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R u82 Z925 82),(R Z5270 u106 106),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u44 Z1838 44),Z5652,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2674,(R Z6192 u28 28),Z2674,Z2674⟩,⟨Z3560,(R Z7344 u28 28),Z3560,Z3560⟩⟩,⟨⟨(R Z1198 u88 88),(R Z5375 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2031,(R Z5743 u56 56),Z2031,Z2031⟩,⟨Z2872,(R Z6474 u88 88),Z2872,Z2872⟩,⟨Z3813,(R Z7725 u28 28),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R u93 Z1299 93),(R (R Z5399 u56 56) u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),Z5774,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2953,(R Z6524 u28 28),Z2953,Z2953⟩⟩,⟨⟨(R u72 Z286 72),Z4536,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1496 93),Z5500,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5850 u106 106),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u128 Z3085 128),(R Z6753 u28 28),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z555,(R Z4716 u56 56),Z555,Z555⟩,⟨Z1736,Z5579,Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z6062,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3327,Z7131,Z3327,Z3327⟩⟩,⟨⟨Z996,(R Z5296 u106 106),Z996,Z996⟩,⟨(R u45 Z1886 45),(R Z5688 u106 106),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2757 u56 56),Z6254,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3641,(R (R Z7582 u28 28) u83 83),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4216,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1376,Z5417,Z1376,Z1376⟩,⟨Z2205,(R Z5799 u106 106),Z2205,Z2205⟩,⟨(R Z2993 u106 106),Z6564,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4592 u103 103),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1531 93),Z5523,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2393 45),Z5867,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3179 u64 64),(R Z6831 u28 28),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5220,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1799,(R Z5610 u106 106),Z1799,Z1799⟩,⟨(R u113 Z2602 113),Z6102,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3434,(R (R Z7227 u28 28) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u93 Z1083 93),Z5312,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1950,Z5712,Z1950,Z1950⟩,⟨Z2782,(R (R Z6406 u28 28) u83 83),Z2782,Z2782⟩,⟨Z3696,(R (R Z7637 u28 28) u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4293,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1411 u83 83),Z5452,(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u44 (R u12 Z2252 12) 44),(R (R Z5817 u103 103) u106 106),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3021,Z6612,Z3021,Z3021⟩⟩,⟨⟨(R u1 Z408 1),(R Z4639 u103 103),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1583 93),Z5542,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z5980 u83 83),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨(R u128 Z3293 128),Z6907,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5248,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u44 Z1826 44),(R Z5635 u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2661,Z6148,Z2661,Z2661⟩,⟨Z3505,Z7285,Z3505,Z3505⟩⟩,⟨⟨Z1158,Z5339,Z1158,Z1158⟩,⟨Z1978,(R Z5730 u103 103),Z1978,Z1978⟩,⟨Z2822,(R Z6442 u83 83),Z2822,Z2822⟩,⟨Z3765,(R Z7689 u28 28),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4393 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1473 29),Z5478,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),(R (R Z5834 u56 56) u103 103),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3044,Z6676,Z3044,Z3044⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4668 u106 106),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5561 u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2515 113),Z6016,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u128 Z3309 128),Z7060,(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨(R u82 Z929 82),Z5274,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1850,Z5658,Z1850,Z1850⟩,⟨Z2678,Z6200,Z2678,Z2678⟩,⟨Z3575,Z7364,Z3575,Z3575⟩⟩,⟨⟨Z1206,Z5380,Z1206,Z1206⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5747 u56 56),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u128 Z2880 128),(R Z6482 u88 88),(R u128 Z2880 128),(R u128 Z2880 128)⟩,⟨Z3821,Z7733,Z3821,Z3821⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31750 ok31750)
